import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s2749861 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 125357211287616) (lf 548869) (lf 548869)) (lf 10920940892388331929608) (lf 7449731143) (lf 17114816731)) (node (node (lf 84122371432581) (lf 17047683198) (lf 84122371432581) (lf 84122371432581)) (lf 12953460905) (lf 135804250415303) (lf 3408169)) (node (lf 117108525670533) (lf 35738221977645) (lf 8523604055) (lf 3375457)) (node (lf 4362346513) (lf 8412670172895966150788) (lf 15906676909) (lf 16644243480))) (node (node (node (lf 4630585349) (lf 15436636262) (lf 4630585349) (lf 4630585349)) (lf 1433773) (lf 12396576851988690042896) (lf 17114718431)) (node (lf 9961593105863934074886) (lf 1387137825643986964) (lf 136903762043081) (lf 3473717)) (node (lf 712727) (lf 69823350956091) (lf 6913040483) (lf 3211631)) (node (lf 864779649611399312) (lf 118211393151111) (lf 1941681) (lf 12080930868))) (node (node (node (lf 2617368583) (lf 117661971955796) (lf 2617368583) (lf 2617368583)) (lf 12685025453) (lf 6107603027) (lf 3293443)) (node (lf 10403094675) (lf 4228177943) (lf 6376087635) (lf 3522881)) (node (lf 101715094446217) (lf 1441187619047702560) (lf 61029942616103) (lf 3441021)) (node (lf 88255274414894044026257412) (lf 114912455598217) (lf 2023651) (lf 17046986878))) (node (node (node (lf 40133852209159) (lf 126458870415456) (lf 40133852209159) (lf 40133852209159)) (lf 16040452263) (lf 119311307415701) (lf 3424537)) (node (lf 46732801122309) (lf 864792845361676440) (lf 630813) (lf 3244363)) (node (lf 4093878293) (lf 55531042021381) (lf 57731273269289) (lf 139647641436176)) (node (lf 88859811084653856798556166) (lf 663629) (lf 17114800375) (lf 12080144436)))) (node (node (node (node (lf 1204357) (lf 16644571200) (lf 1204357) (lf 1204357)) (lf 101716168335497) (lf 14966989007) (lf 1007677)) (node (lf 110512261111941) (lf 1466419) (lf 8191327264458147414166) (lf 3162411)) (node (lf 1237015) (lf 4362575917) (lf 140202833862871) (lf 3539297)) (node (lf 35736342732817) (lf 56630687899719) (lf 69826438291503) (lf 98966515908636))) (node (node (node (lf 11074084997) (lf 2031811) (lf 11074084997) (lf 11074084997)) (lf 1925295) (lf 123709085573265) (lf 2089185)) (node (lf 44533509398537) (lf 101716973740181) (lf 136904298930389) (lf 3408183)) (node (lf 83573018345606) (lf 4362592303) (lf 13134568226422340206660) (lf 3482023)) (node (lf 1351843) (lf 8486430125394151096454) (lf 1007699) (lf 1597603))) (node (node (node (lf 9597689991) (lf 14227955796) (lf 9597689991) (lf 9597689991)) (lf 1433647) (lf 6107586579) (lf 3449251)) (node (lf 14161240211) (lf 170427658059798) (lf 14698569883) (lf 3293509)) (node (lf 7969822190145161560200) (lf 581699) (lf 13208364209916567371814) (lf 3408255)) (node (lf 125906229469349) (lf 972888033719779464) (lf 2056403) (lf 13087604776))) (node (node (node (lf 40133852209157) (lf 139653010145376) (lf 40133852209157) (lf 40133852209157)) (lf 35737416622097) (lf 9002984002601856041108) (lf 3244315)) (node (lf 99516071190675) (lf 94905178124558541550665754) (lf 69825498701915) (lf 3211601)) (node (lf 846763051944411276) (lf 125907840344261) (lf 909419) (lf 98966247473176)) (node (lf 127005338427527) (lf 14027432133) (lf 17114783959) (lf 117659824472116)))) (node (node (node (node (lf 1335431) (lf 14227767363) (lf 1335431) (lf 1335431)) (lf 792726454291169416) (lf 13893165199) (lf 1720444884832075870)) (node (lf 110512261243017) (lf 483379) (lf 9076798001593970114710) (lf 3309867)) (node (lf 204823) (lf 106115557187765) (lf 1843297) (lf 3457381)) (node (lf 53330676293657) (lf 98531217785703672605851654) (lf 16040911055) (lf 109961632350236))) (node (node (node (lf 13221666949) (lf 117661166649416) (lf 13221666949) (lf 13221666949)) (lf 3288703013) (lf 15101206733) (lf 1843393)) (node (lf 7674638256168252850316) (lf 103915996881045) (lf 136903762026649) (lf 3522871)) (node (lf 1253401) (lf 8523341883) (lf 13134568226422339960868) (lf 3539315)) (node (lf 1351717) (lf 44535120453641) (lf 679987) (lf 15033172003))) (node (node (node (lf 11208351879) (lf 123159664394326) (lf 11208351879) (lf 11208351879)) (lf 7449485359) (lf 14698602707) (lf 3383707)) (node (lf 46730922074131) (lf 136902151184565) (lf 745557) (lf 3342663)) (node (lf 120407060603027) (lf 1630403) (lf 131407143297191) (lf 83572547584016)) (node (lf 6641602578041397330052) (lf 1695949) (lf 1728691) (lf 123156577386536))) (node (node (node (lf 40134926082057) (lf 15435915366) (lf 40134926082057) (lf 40134926082057)) (lf 11215841098488869093392) (lf 52232641372183) (lf 3359007)) (node (lf 117110136283283) (lf 12550824091) (lf 6510338135) (lf 3359063)) (node (lf 10551960982613844508686) (lf 125907571875973) (lf 1958123) (lf 109961363914776)) (node (lf 1384489) (lf 15906480269) (lf 16711884985) (lf 16644472884)))) (node (node (node (node (lf 873787397950718084) (lf 15033172035) (lf 873787397950718084) (lf 873787397950718084)) (lf 385069) (lf 44535523123217) (lf 14093884496544365527102)) (node (lf 112710479126669) (lf 12550824083) (lf 119311441764505) (lf 3326257)) (node (lf 5838675991) (lf 864795044787683500) (lf 15101321425) (lf 3457383)) (node (lf 123705863938201) (lf 127008023060679) (lf 16040960177) (lf 126454307012636))) (node (node (node (lf 1006706695) (lf 13422649416) (lf 1006706695) (lf 1006706695)) (lf 7315234853) (lf 14027399313) (lf 3195139)) (node (lf 1543675923) (lf 9002839869819446395028) (lf 136903761928345) (lf 3408193)) (node (lf 1261021641035644936) (lf 139650863194298) (lf 1062975421309026468) (lf 3219847)) (node (lf 55528894341157) (lf 12101532530700077023240) (lf 2007267) (lf 1925283))) (node (node (node (lf 13356032135) (lf 15772336214) (lf 13356032135) (lf 13356032135)) (lf 11879702695) (lf 1744981) (lf 3277077)) (node (lf 29138736029701) (lf 106115288604825) (lf 794701) (lf 3457353)) (node (lf 1286173) (lf 46734412161093) (lf 1108012517094375590) (lf 116557896908816)) (node (lf 2751782919) (lf 1794255) (lf 16712114357) (lf 15771959336))) (node (node (node (lf 110510650499207) (lf 2031723) (lf 110510650499207) (lf 110510650499207)) (lf 11879702673) (lf 1540282755446259734) (lf 3309861)) (node (lf 99516071190661) (lf 35738222026805) (lf 69825364451415) (lf 3490135)) (node (lf 4362346525) (lf 125908377182341) (lf 7315693645) (lf 125354526933016)) (node (lf 57727649128487) (lf 6376005711) (lf 1007675) (lf 109964048269376))))) (node (node (node (node (node (lf 548883) (lf 126456722931776) (lf 548883) (lf 548883)) (lf 10920940892388331913224) (lf 7449862223) (lf 17114816699)) (node (lf 110510650499205) (lf 11879653521) (lf 119311441649815) (lf 3424553)) (node (lf 117110136348821) (lf 35738221977629) (lf 8523604047) (lf 3440993)) (node (lf 6510092321) (lf 1630279) (lf 1067481769849749676) (lf 139648178307096))) (node (node (node (lf 2483200005) (lf 876611) (lf 2483200005) (lf 2483200005)) (lf 1417379) (lf 12396644407632502292496) (lf 9408965512754617893054)) (node (lf 113811198713999) (lf 1387141674136010772) (lf 119311441666201) (lf 3506485)) (node (lf 5838659591) (lf 4362592303) (lf 15504023779) (lf 3285391)) (node (lf 303139) (lf 127007486173319) (lf 1712305) (lf 12886237248))) (node (node (node (lf 2617434119) (lf 123159530176596) (lf 2617434119) (lf 2617434119)) (lf 12684992677) (lf 5704933395) (lf 3326211)) (node (lf 12013707411) (lf 1396149972701069334) (lf 6376087579) (lf 3547567)) (node (lf 7969714099905612644488) (lf 1441187619047604256) (lf 61029808365607) (lf 3539325)) (node (lf 99517413531813) (lf 972891882211819716) (lf 2023635) (lf 98967321215016))) (node (node (node (lf 13745036271621) (lf 15033262176) (lf 13745036271621) (lf 13745036271621)) (lf 8781505959783715618958) (lf 1098997070630109380) (lf 3473689)) (node (lf 83418980732527781374738436) (lf 1116998273120665752) (lf 12839366270349736509468) (lf 3293515)) (node (lf 88521223397525) (lf 97926090784102505085681668) (lf 57731139051561) (lf 85772107743256)) (node (lf 96218610196615) (lf 630853) (lf 16712130791) (lf 13087703092)))) (node (node (node (node (lf 1335429) (lf 139650862661696) (lf 1335429) (lf 1335429)) (lf 101716705222821) (lf 16040730831) (lf 892989)) (node (lf 92919001391241) (lf 434227) (lf 9076798002144061571222) (lf 3195179)) (node (lf 1677910035) (lf 4362575901) (lf 140202699612375) (lf 3375461)) (node (lf 53330676293661) (lf 47833655336967) (lf 13503516619794991923246) (lf 105563585773596))) (node (node (node (lf 13221568645) (lf 17046683715) (lf 13221568645) (lf 13221568645)) (lf 1532067) (lf 123709085556937) (lf 2089153)) (node (lf 79724190736521) (lf 103915996995749) (lf 123709622493337) (lf 3424567)) (node (lf 117657945956498) (lf 69823350956079) (lf 13134568226422340206628) (lf 3359091)) (node (lf 1368227) (lf 8486466157489704943750) (lf 1007667) (lf 13423108168))) (node (node (node (lf 10134560903) (lf 15772319828) (lf 10134560903) (lf 10134560903)) (lf 3288719399) (lf 14430150867) (lf 3457285)) (node (lf 7748434236364146507923) (lf 170428463366166) (lf 16846119067) (lf 3211591)) (node (lf 1269787) (lf 680003) (lf 13208337187768711561254) (lf 3441023)) (node (lf 125905424130181) (lf 972891882211819656) (lf 2056371) (lf 109962437656616))) (node (node (node (lf 22541666230281) (lf 15772450916) (lf 22541666230281) (lf 22541666230281)) (lf 35737416605737) (lf 1098995421161226388) (lf 3277083)) (node (lf 117108257235091) (lf 12685107379) (lf 6510338139) (lf 3391829)) (node (lf 846764701413179532) (lf 112713432342661) (lf 876643) (lf 105563317338136)) (node (lf 783718705347707014) (lf 15906513101) (lf 16577781975) (lf 123157382692916)))) (node (node (node (node (lf 1597575) (lf 14228676692) (lf 1597575) (lf 1597575)) (lf 828755251310133384) (lf 16040845519) (lf 1720444884832075838)) (node (lf 6198790635083801870468) (lf 417811) (lf 123709622509781) (lf 3326251)) (node (lf 5838675991) (lf 103916399665309) (lf 6510338129) (lf 3539301)) (node (lf 53330676293649) (lf 118211393167559) (lf 16040911023) (lf 116558702215196))) (node (node (node (lf 13221798021) (lf 123158724870216) (lf 13221798021) (lf 13221798021)) (lf 4094042157) (lf 14027432081) (lf 139654621561024)) (node (lf 7674638256168252850312) (lf 6936804533563976614036) (lf 136904298930377) (lf 3359035)) (node (lf 13745439023113) (lf 8523341871) (lf 130307497435301) (lf 3252619)) (node (lf 29140078370853) (lf 57729796874309) (lf 1666398938913718322) (lf 15033720928))) (node (node (node (lf 13355835527) (lf 125358687682646) (lf 13355835527) (lf 13355835527)) (lf 4228243495) (lf 14430134419) (lf 3227913)) (node (lf 29139004465171) (lf 101716973658265) (lf 745501) (lf 3375433)) (node (lf 120409073885339) (lf 1728707) (lf 1108016365720846534) (lf 92368640737296)) (node (lf 8412490009117514285188) (lf 1679555) (lf 9224480056518695862450) (lf 125355600674856))) (node (node (node (lf 79791760605864921497911300) (lf 15772467302) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11215908654132681342992) (lf 1540282755446358086) (lf 3490079)) (node (lf 86321931657349) (lf 16845856923) (lf 69825498701903) (lf 3408215)) (node (lf 10551960982613844475918) (lf 125908377247941) (lf 1925347) (lf 116558433779736)) (node (lf 26940786663461) (lf 1062963875027648652) (lf 1121531563521802424) (lf 139650057355316)))) (node (node (node (node (lf 1089541) (lf 15033983072) (lf 1089541) (lf 1089541)) (lf 483373) (lf 53331750412305) (lf 17114816751)) (node (lf 112710479093893) (lf 1482805) (lf 123709622509769) (lf 3375413)) (node (lf 188435) (lf 864795044787617948) (lf 15101321377) (lf 3539303)) (node (lf 106113677893777) (lf 118210990497927) (lf 1958097) (lf 16644276252))) (node (node (node (lf 2617319431) (lf 15772221512) (lf 2617319431) (lf 2617319431)) (lf 7315365933) (lf 15101206673) (lf 3227907)) (node (lf 1812111379) (lf 9002857884217955877012) (lf 8265118743802991411352) (lf 3440961)) (node (lf 1261025489527685128) (lf 139650863194286) (lf 1099004218327990436) (lf 3375485)) (node (lf 55528894275589) (lf 12101532530700077006856) (lf 2007251) (lf 2031651))) (node (node (node (lf 1122313) (lf 16644751446) (lf 1122313) (lf 1122313)) (lf 11879702671) (lf 1531270608053633044) (lf 3293461)) (node (lf 46730922074117) (lf 136902151184553) (lf 794653) (lf 3539273)) (node (lf 2214830107) (lf 55530505183301) (lf 1108016365720617126) (lf 123154966773776)) (node (lf 6912548903) (lf 1925327) (lf 16443547861) (lf 16644374568))) (node (node (node (lf 92919001325703) (lf 2031851) (lf 92919001325703) (lf 92919001325703)) (lf 106114751766697) (lf 12617996332616565440534) (lf 3211559)) (node (lf 117108257235077) (lf 35738222026781) (lf 6376087639) (lf 3539287)) (node (lf 2214797329) (lf 7822338331541218279556) (lf 7315693613) (lf 126454038577176)) (node (lf 57727112241161) (lf 7449747535) (lf 8523833435) (lf 116561118134336))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12885778496) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 92919941079177) (lf 7449731087) (lf 16846119099)) (node (lf 92919001325701) (lf 12953460881) (lf 135804653068439) (lf 3457321)) (node (lf 117110136283269) (lf 4362575925) (lf 123710025195735) (lf 3490145)) (node (lf 35736342732825) (lf 47834058006599) (lf 1957999) (lf 10940022812))) (node (node (node (lf 4630683653) (lf 1925187) (lf 4630683653) (lf 4630683653)) (lf 1925293) (lf 14027448521) (lf 2089209)) (node (lf 113261375774854) (lf 103916265447603) (lf 136903762043033) (lf 3522869)) (node (lf 118207768879251) (lf 532543) (lf 8634112179769926238370) (lf 3309935)) (node (lf 319523) (lf 127008023044231) (lf 130857723101360) (lf 548899))) (node (node (node (lf 4764917767) (lf 125358553464916) (lf 4764917767) (lf 4764917767)) (lf 15906218149) (lf 6107619411) (lf 3350935)) (node (lf 14161191059) (lf 170428463464486) (lf 16846151899) (lf 3178821)) (node (lf 7969822190145161576596) (lf 1441187618913386528) (lf 61029808136231) (lf 3359103)) (node (lf 125905692598437) (lf 7969930299079227113608) (lf 2023603) (lf 105564391079976))) (node (node (node (lf 22541129293829) (lf 15772418144) (lf 22541129293829) (lf 22541129293829)) (lf 1450033) (lf 972894631594852500) (lf 3490073)) (node (lf 83418980840616371454885892) (lf 4228358203) (lf 1826911) (lf 3342667)) (node (lf 720662262378037388) (lf 97926681079912863791333380) (lf 1925227) (lf 10939990040)) (node (lf 127005338443943) (lf 7315497029) (lf 16712130775) (lf 109963242962996)))) (node (node (node (node (lf 1597573) (lf 13422362691) (lf 1597573) (lf 1597573)) (lf 101716168319113) (lf 14966972615) (lf 208915397443644)) (node (lf 110511187435657) (lf 3959857203) (lf 9076770979996205891734) (lf 3244331)) (node (lf 1677910035) (lf 4094074925) (lf 140202699579599) (lf 3391845)) (node (lf 35736342700049) (lf 56630687948871) (lf 13503584176538449985582) (lf 10469531676))) (node (node (node (lf 13221601413) (lf 17047249022) (lf 13221601413) (lf 13221601413)) (lf 1053944579064430754) (lf 14027432137) (lf 2040033)) (node (lf 7674566190327676371080) (lf 103916265447589) (lf 136903762026697) (lf 3473719)) (node (lf 117657945956486) (lf 8523358271) (lf 13134550210374361710628) (lf 3391859)) (node (lf 1466531) (lf 1646665) (lf 811091) (lf 14228414548))) (node (node (node (lf 11208302727) (lf 16644735060) (lf 11208302727) (lf 11208302727)) (lf 4228259887) (lf 14698586323) (lf 3514795)) (node (lf 1220629) (lf 1396149972701069334) (lf 1126021967331868826) (lf 3227975)) (node (lf 10404369013426366930962) (lf 811075) (lf 13208364209366475784230) (lf 3506559)) (node (lf 125906229502117) (lf 972891882211803272) (lf 1859795) (lf 116559507521576))) (node (node (node (lf 40133852274697) (lf 16644866148) (lf 40133852274697) (lf 40133852274697)) (lf 35737416605713) (lf 1098997070629994644) (lf 3293467)) (node (lf 99516339626131) (lf 12685107355) (lf 53332690001999) (lf 3490133)) (node (lf 10551816850932691550222) (lf 125908377215173) (lf 1007723) (lf 10201096216)) (node (lf 1035920284480454790) (lf 15906480325) (lf 16712130777) (lf 12080472116)))) (node (node (node (node (lf 1335443) (lf 14362001475) (lf 1335443) (lf 1335443)) (lf 828759099802173576) (lf 1712209) (lf 1720444884831944766)) (node (lf 86321394720901) (lf 12550840499) (lf 119311441764553) (lf 3178801)) (node (lf 1677910023) (lf 106115557138589) (lf 6510338081) (lf 3359079)) (node (lf 88521223381137) (lf 127007486189767) (lf 140203773452495) (lf 117658213859356))) (node (node (node (lf 7231862348606289805445) (lf 125357748158536) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7315267629) (lf 15101206729) (lf 3162371)) (node (lf 7674638256168252833928) (lf 9002857885867424759972) (lf 123709622395033) (lf 3350935)) (node (lf 10330320810210796666888) (lf 1040447) (lf 1099008066820260036) (lf 3449251)) (node (lf 55528894308389) (lf 12101532530700077023300) (lf 2023669) (lf 15302156388))) (node (node (node (lf 11208417415) (lf 126458199326806) (lf 11208417415) (lf 11208417415)) (lf 7449468967) (lf 14698569875) (lf 3293455)) (node (lf 46732801122323) (lf 136901614280873) (lf 794709) (lf 3408201)) (node (lf 102265051635858) (lf 1859779) (lf 1108016365720846502) (lf 105562780467216)) (node (lf 1368103) (lf 1794253) (lf 16712114405) (lf 126455112319016))) (node (node (node (lf 84122371432583) (lf 16644882534) (lf 84122371432583) (lf 84122371432583)) (lf 106114751783081) (lf 1540282755446358038) (lf 3522847)) (node (lf 99516339658901) (lf 9224227824150620029082) (lf 6510338127) (lf 3424599)) (node (lf 1318945) (lf 117111747289221) (lf 2056427) (lf 117657945423896)) (node (lf 22542605918217) (lf 1695823) (lf 1040507) (lf 12885450816)))) (node (node (node (node (lf 1409359877) (lf 15302418532) (lf 1409359877) (lf 1409359877)) (lf 483375) (lf 53331750395977) (lf 17114816735)) (node (lf 918828892453707908) (lf 1387141674136125476) (lf 136904298930391) (lf 3391797)) (node (lf 5838659603) (lf 4362592315) (lf 1013431976446263456) (lf 3178861)) (node (lf 123705863938193) (lf 127007083520135) (lf 1958065) (lf 139648446742556))) (node (node (node (lf 4764803079) (lf 16644636744) (lf 4764803079) (lf 4764803079)) (lf 7315234829) (lf 1728595) (lf 3252619)) (node (lf 1812127763) (lf 9002857885867424645268) (lf 9150593986187843141784) (lf 3473729)) (node (lf 1261025489527668744) (lf 1581121) (lf 1099008066820014244) (lf 3391869)) (node (lf 88253503491431971867082756) (lf 114912455614661) (lf 2007219) (lf 2031779))) (node (node (node (lf 13745036271623) (lf 139652339056726) (lf 13745036271623) (lf 13745036271623)) (lf 16040468655) (lf 119311307530437) (lf 3375385)) (node (lf 46732801155093) (lf 136902151184537) (lf 696397) (lf 3162443)) (node (lf 1946378261) (lf 55531042054213) (lf 57731273498697) (lf 15771762704)) (node (lf 6912598055) (lf 1053962173398220994) (lf 16443547829) (lf 139649252048936))) (node (node (node (lf 110511187370119) (lf 17046683755) (lf 110511187370119) (lf 110511187370119)) (lf 11879686313) (lf 119311441748167) (lf 3309863)) (node (lf 117110136316053) (lf 4362575931) (lf 8523604059) (lf 3178845)) (node (lf 4362346521) (lf 8412634141899923931268) (lf 13429720636300764741676) (lf 10201423896)) (node (lf 10920940892388331929636) (lf 5436465167) (lf 8523833403) (lf 117660629778496))))) (node (node (node (node (node (lf 1106053) (lf 15772155968) (lf 1106053) (lf 1106053)) (lf 101716705222823) (lf 14027448519) (lf 1144052309766652090)) (node (lf 110511187370117) (lf 7084346957107568115856) (lf 9076798002144061571270) (lf 3522857)) (node (lf 6641530511650192507012) (lf 35738221912093) (lf 123710025162959) (lf 3514795)) (node (lf 53328528777241) (lf 56630151028807) (lf 69826438291535) (lf 92369446043676))) (node (node (node (lf 78582687194285503361908741) (lf 2031683) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1532079) (lf 15101206735) (lf 17114800321)) (node (lf 1187857) (lf 101716973740197) (lf 123709622493385) (lf 3359031)) (node (lf 118207768879239) (lf 8523358271) (lf 1876069) (lf 3342703)) (node (lf 417827) (lf 7896134315035445444742) (lf 1007715) (lf 1335363))) (node (node (node (lf 4765048839) (lf 126458065109076) (lf 4765048839) (lf 4765048839)) (lf 15906218125) (lf 5839151123) (lf 3416479)) (node (lf 10403111059) (lf 170428463464470) (lf 14967070875) (lf 3227973)) (node (lf 7969822186296669536392) (lf 565315) (lf 13208364209916567371846) (lf 3383707)) (node (lf 99517145063557) (lf 936859236700815496) (lf 2056419) (lf 11274838056))) (node (node (node (lf 22541666164741) (lf 16644833376) (lf 22541666164741) (lf 22541666164741)) (lf 35737416622121) (lf 1098997070630109332) (lf 3522841)) (node (lf 86321931657363) (lf 4094124083) (lf 53332690034775) (lf 3178833)) (node (lf 846764701413228692) (lf 117111747322053) (lf 893035) (lf 92369177608216)) (node (lf 127004935774343) (lf 893005) (lf 17114783975) (lf 116560312827956)))) (node (node (node (node (lf 1204359) (lf 13423370312) (lf 1204359) (lf 1204359)) (lf 828759099802173604) (lf 16040714439) (lf 2089087)) (node (lf 110512261177481) (lf 3557187603) (lf 9076798002144061472918) (lf 3260715)) (node (lf 47830433718291) (lf 4094074909) (lf 1144037465621479630) (lf 3424613)) (node (lf 53328528744465) (lf 56630687883271) (lf 17114718439) (lf 13087506460))) (node (node (node (lf 11074183301) (lf 116561655005256) (lf 11074183301) (lf 11074183301)) (lf 1417261) (lf 114912724066449) (lf 2040001)) (node (lf 7674638247921714299016) (lf 101716973625493) (lf 119311307448473) (lf 3506487)) (node (lf 117657878806662) (lf 8523341883) (lf 13134568224772871192612) (lf 3506547)) (node (lf 1859747) (lf 40136939708425) (lf 811059) (lf 14362632278))) (node (node (node (lf 13355786375) (lf 139652204838996) (lf 13355786375) (lf 13355786375)) (lf 3288719375) (lf 14295916691) (lf 3547567)) (node (lf 29138736029715) (lf 106115288703145) (lf 794715) (lf 3293511)) (node (lf 102814874558611) (lf 1614019) (lf 127008828350631) (lf 3539327)) (node (lf 125906229436549) (lf 12175328519692063703106) (lf 1859763) (lf 117659019165736))) (node (node (node (lf 40134926016521) (lf 139653278580836) (lf 40134926016521) (lf 40134926016521)) (lf 35737416572945) (lf 1761367) (lf 3326235)) (node (lf 117108525670547) (lf 16845873339) (lf 69825498701911) (lf 3539285)) (node (lf 10551960982613844508694) (lf 117111478853765) (lf 1941739) (lf 13087473688)) (node (lf 1035923583015338118) (lf 13758931085) (lf 16712130745) (lf 15772057652)))) (node (node (node (node (lf 1597587) (lf 14362894422) (lf 1597587) (lf 1597587)) (lf 828759099802157192) (lf 53331750412361) (lf 1720444884026638398)) (node (lf 95118293082253) (lf 12148170899) (lf 136903762043093) (lf 3211569)) (node (lf 47830433718279) (lf 103915996946589) (lf 1585320401457250336) (lf 3424615)) (node (lf 106113677893785) (lf 113812943986823) (lf 1958125) (lf 123155772080156))) (node (node (node (lf 1105927) (lf 126457259802696) (lf 1105927) (lf 1105927)) (lf 4094009381) (lf 123709085524113) (lf 3187075)) (node (lf 1204243) (lf 9002857885867424759956) (lf 136904298930329) (lf 3375425)) (node (lf 1261025489527685140) (lf 8523341871) (lf 1099008066820260004) (lf 3187075)) (node (lf 55528088969221) (lf 12101532526851584983048) (lf 2056437) (lf 15436374118))) (node (node (node (lf 13355901063) (lf 14362173526) (lf 13355901063) (lf 13355901063)) (lf 7449600047) (lf 8043744303020015894674) (lf 3178773)) (node (lf 29139004497941) (lf 136901614280857) (lf 6510256157) (lf 3424585)) (node (lf 119859250946194) (lf 1613893) (lf 1071983720075411622) (lf 109960827043856)) (node (lf 3154452519) (lf 1925325) (lf 16712114389) (lf 11275165736))) (node (node (node (lf 92918464454791) (lf 139653412798566) (lf 92918464454791) (lf 92918464454791)) (lf 11879702697) (lf 1540278906820018198) (lf 3178789)) (node (lf 117108525703317) (lf 1548349) (lf 8523620447) (lf 3473751)) (node (lf 2214830105) (lf 125907840311429) (lf 1941613) (lf 123155503644696)) (node (lf 26940786663433) (lf 5436465223) (lf 1007707) (lf 13087801408)))) (node (node (node (node (lf 2483101701) (lf 15435874371) (lf 2483101701) (lf 2483101701)) (lf 10994736881380318609442) (lf 53331750363153) (lf 17114783983)) (node (lf 5301739535) (lf 1387141674136125460) (lf 123709622509721) (lf 3424565)) (node (lf 188423) (lf 4362592315) (lf 1859683) (lf 3309933)) (node (lf 123705863905425) (lf 127008023109831) (lf 1941713) (lf 11275624488))) (node (node (node (lf 1543626759) (lf 139651399532616) (lf 1543626759) (lf 1543626759)) (lf 11879686309) (lf 5839167571) (lf 3260675)) (node (lf 10134659219) (lf 4228276263) (lf 778331) (lf 3506497)) (node (lf 84122774184073) (lf 1441187619047702576) (lf 1892455) (lf 3416479)) (node (lf 88255274378863047984037892) (lf 110514274869385) (lf 2056439) (lf 17046683683))) (node (node (node (lf 22541666164743) (lf 125359358771296) (lf 22541666164743) (lf 22541666164743)) (lf 12819226791) (lf 117112149942421) (lf 3408153)) (node (lf 29139004465157) (lf 136901614182553) (lf 696349) (lf 3195211)) (node (lf 2214830101) (lf 46734143692805) (lf 57731273498665) (lf 16644177936)) (node (lf 6912532487) (lf 1679437) (lf 16443416757) (lf 105565196386356))) (node (node (node (lf 110512261111943) (lf 17047576702) (lf 110512261111943) (lf 110512261111943)) (lf 11879686289) (lf 122610110881991) (lf 3375401)) (node (lf 99516339626117) (lf 4094124085) (lf 69825364418639) (lf 3318163)) (node (lf 6509830169) (lf 8412670170696942895236) (lf 15906676941) (lf 15771828248)) (node (lf 10920940888539839889416) (lf 6375989319) (lf 8255135803) (lf 123158187999296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x220e0bc83250681 0x11ca442c38908e5 0x1c0a443c38d09da 0xaf2444c6610e6a) (w 0x71c159c2b30b7a 0x17d430a45bd81fe 0x11d2446c3351117 0x16a430a488f887e)) (q (w 0x1c3639f870c9123 0x197432886f108f1 0x13c444ac13b1127 0xa2c06e829e912f) (w 0x17a428684869133 0x22763a386f09137 0x1d1c353489f8da6 0xb1c451c65d1143))) (q (q (w 0x229606e828b026e 0x1cf2453c4f71119 0xfbc0b448a98e7e 0x14e42dc853c9157) (w 0x17142e785548a73 0x22b608c81368a7b 0x5940b582ed02ad 0x22be44e865c82af)) (q (w 0x22c630a85ab058d 0x1924326874b0d5e 0x11d2459c6f50df2 0x3bc00c48b58b62) (w 0x22de23184670062 0x119623685bb08c9 0x484236c28b058d 0x22ee2f4848a9173)))) (q (q (q (w 0x122424585eb0751 0x22fe3a38744917b 0x230615d820d056d 0x48428088b308e9) (w 0x170c24748c3887e 0x141c1c984898912 0x4141b78468891f 0x231e06b829e918b)) (q (w 0x232640482df0f89 0x20243fc84ad0ff5 0x12c425c882e9197 0x20f4257884c919b) (w 0x12b43b948cd919a 0x233646687810ee2 0x233e25c84b71065 0x233c43384b51079))) (q (q (w 0x1dc42598776919f 0x119a467c8cf0f02 0x1cfc35c48d181fa 0x235616e88c891a7) (w 0x1f6a46bc7390dbd 0xb6646488d505b2 0x1d14464c7470e01 0x1cac2d948d58a2e)) (q (w 0xb5c3ed472b8ca2 0x1cd434f48d985a6 0x1c6439486f68d3f 0x236e450869a8def) (w 0x1bc2375c73f0dd5 0x194434d48c99192 0x1c16383870491bb 0x234c34e48df8d7e))))) (q (q (q (q (w 0x238e1cc848c91c3 0x1d9c3b582db0f01 0x16a430848e585b2 0x23a61b3846291cf) (w 0x23643e182df0fe1 0x23462ef88d091b3 0x1852475c39b0911 0x1d1c35b48ed864e)) (q (w 0x23c645086b691df 0x1e4a479c1c30459 0xada47ac78901fa 0x9ec11648f78b8a) (w 0x23e61b3846484f7 0xa8247dc6a70589 0x179442e48fd8516 0x3f43e148ff8bc2))) (q (q (w 0x23c41a147c38f9a 0x1fcc07e884e9203 0x1a4437f86e29207 0xada482c21f079e) (w 0x24260788907852e 0x62485c0f10031 0x1914349490d8736 0x16ec2464693843e)) (q (w 0x243e2f2839b0be6 0x11ca488c44b08cd 0x16bc29649139122 0x3d407b87e6922b) (w 0xfa41e548f591ea 0x1cfc34e49178792 0x1ef441480189233 0x1bb438386a29053)))) (q (q (q (w 0x1d1248dc45b0542 0x24761a188ef91de 0x2432376c7070dd9 0x6ac109490d86a2) (w 0x1414475491f8352 0x24860cc814291d7 0x1852491c7470e29 0x16c422d45fb8bf6)) (q (w 0x1a46348821e924b 0x11d2493c1e70429 0x23c41a049299122 0x194435382c89257) (w 0x1a7e34f8740925b 0x242a3a0c7350e81 0x189442e490b820a 0x113447c83dc925f))) (q (q (w 0x1192498c90b08ce 0xf7400c83670202 0x24ce45b844d089e 0x6249ac5830b49) (w 0x50a49bc0fb01d6 0x18bc3fe4939811a 0x24f62bb85a49277 0x181a49bc93708cd)) (q (w 0x8a411384c50c3a 0x119c15485d28c3b 0x23c416142a98c3a 0xc2c08483251106) (w 0x22dc1548763117a 0xcf417087730896 0xb0e22589368553 0x18763b982d70fcd)))))) (q (q (q (q (q (w 0xb1245ec6250f05 0x1adc1a04937864e 0x250631787fa927f 0xc9c4a1c92b0589) (w 0x234e469873c928b 0x1aea4a3c0f30291 0x14ea4a4c6830e6a 0x18142e9494b86da)) (q (w 0x253e21683cc929b 0x6ac498495186ce 0x1d8a498c5d7095a 0x12b4499895389b6) (w 0x1640d58351072a 0x624aac5d70efe 0x119c2458031017e 0x255e22584c508c6))) (q (q (w 0x162c1e788d70e41 0xe9c22588b691af 0x256602c81ab06a2 0x17cc4adc62f05c1) (w 0x25760f885d70bc6 0x19343a586f91225 0xb1435586af0c92 0x22f4324c32709de)) (q (w 0x1dd44ae88e50516 0x136c3b18959073e 0x25540ea83830ed2 0x19362f185d70be6) (w 0x1d2c37ac7350de9 0x16c447684731227 0x192627786490b56 0xa242e989570c0d)))) (q (q (q (w 0x1dd41cf844b0552 0x89c31287830c92 0xb4416a876b03d6 0xe0c1a885f30c9a) (w 0x1640ea81ab0bc6 0x175c22c877f0a9e 0xcb41a142a992aa 0x1b5e39a86d68c9b)) (q (w 0x1cd435549558e06 0xb144abc74b0d57 0x1ccc31d495d8c2a 0x2586002868d12bf) (w 0x222a341c7350d05 0x257c3704963865a 0x19224afc3cf000a 0x1dac3ba81d50706))) (q (q (w 0xaa615484970c5e 0xa72479c8f30571 0x1cf430649658516 0x259e39986e08e7b) (w 0x22f24b4c5a70a55 0x13bc23942a98552 0x25b614a822c92d7 0x14b24b7c28b0589)) (q (w 0x19143214971836a 0x191614b80ca8c87 0x72429b85a1042d 0x6ac0f5497385aa) (w 0x1dca4bbc05912eb 0xaa6154897989aa 0x1abc37cc7070df1 0x241e076890692f7))))) (q (q (q (q (w 0x25ba4bec5bd0032 0xcd44ae497f864e 0xd024c0c5f509ee 0x15fc29a48df91be) (w 0x11ce21f84729307 0xa7c4c2c8e10681 0x26264bd8478930f 0x81e12c820703d5)) (q (w 0x18324c5c6030459 0xc144a2498d91a6 0xb224c7c28b0322 0xa2c23c899192f6) (w 0x225a4c9c4ef0232 0x1cf244bc17f0226 0x3340b446478c8e 0x199e32786668e7b))) (q (q (w 0x26560ea828b1301 0x18ee31e863b0009 0x14d231ec65111f5 0x158c1db48fb8baa) (w 0x2666035813a932f 0x265a4cdc4511299 0x193c343499780e2 0x1ac632786b08d0f)) (q (w 0x8b24cec2970031 0x18bc3ef499f83ca 0x23f606e88fc9343 0x87a327c64f0d49) (w 0x18bc40546a592c2 0x268e312880a92c3 0x87a4d2c6250fe5 0x16bc162468d8d1a)))) (q (q (q (w 0x26a62d38528934f 0x8b2370c6e1079d 0x26724d5c3170626 0xaf615e82b7038e) (w 0x1e724cec62510fd 0xbbc47949ad8c4a 0x197a177c5750b96 0x1b5234ec69d0e7e)) (q (w 0x1c3434048f38e1a 0x26c612182b6935f 0x24061938901126d 0x198c36cc7290db1) (w 0x26d62d588ec9367 0x19443538745126e 0x26e614482ba936f 0x1d4a4ddc6bb0685))) (q (q (w 0xb2a4dec07100da 0x61c3c549bf8222 0x16ac30a49c18322 0x2716451813a9387) (w 0x26fa4e3c6eb0cbd 0x272619381d50d4e 0x18d631b86350009 0x26fa31bc2d512f9)) (q (w 0x227434d497d866a 0x1a1639486849397 0x46445688af08ed 0x264423b48ad887e) (w 0x273e08c828b139b 0x26844d2c6491349 0x262e2ba898a9343 0x19824e8c1150275))))))) (q (q (q (q (q (q (w 0x274e35d86618e6a 0xb2a4eac343026e 0x6ac10349d7864a 0x4f434e82a0840f) (w 0x276e14582c893b3 0x24c24eec0cd08cd 0x24c602c8351072a 0x624efc4ad0be5)) (q (w 0x174414b846b0056 0x70c12082b9042e 0x624f0c90b057a 0xae42e981c7089e) (w 0xf6c4f0896d1216 0xbbc24b84ad074e 0x79416a82bd0be6 0x242c2ec854f0bc6))) (q (q (w 0xaf61a881ab00b2 0xbbe23b85b10591 0x181a1edc6250fb9 0xe9c1ec896d8c4a) (w 0x14ea4f0c05906a2 0x6449a89e386f2 0x27842e9844f13cb 0x15442f182a5055a)) (q (w 0x8840d585d90a9e 0x101c1e88259044e 0x8a44988351074e 0xa5c4f242a580b2) (w 0xf4448582b913c3 0x17641a883a7080e 0x24d60e7893493cb 0x174c22789e78032)))) (q (q (q (w 0xd441d3840707a2 0xa944f282ab0bb2 0x88411482591262 0x6ac02c85510a9e) (w 0x16c423b42a58bc6 0x1a9c37882ee8557 0x89c4b682a485df 0x24c41a883a707b2)) (q (w 0xc6a152c0590452 0x112c45b85f305a2 0x178c1a882a5092e 0x8842ec80590356) (w 0x125c48842a5844e 0x16448585d90d4f 0x279a378c3510356 0x176415b82b3052e))) (q (q (w 0x278615389e092db 0x11a4299c5330b49 0x24d400c81d3089e 0x25b42f889e10576) (w 0x242c2ec854f0aa2 0x96411082bd0356 0xe9c20383d1054a 0x8a449883510de2)) (q (w 0x274c09d42a580b2 0x4ea378c3450a9f 0xa940f5490b80e2 0x7ae02c81ab057a) (w 0xa963128649109d 0x6ac0f289ab0c6d 0x44409d42bd8bb2 0x2724328865d0c6f))))) (q (q (q (q (w 0x21041cc882f00e2 0xe0c312884f0c92 0x1f34154819103aa 0x212c26d8793057a) (w 0x7ac26a835100b2 0x7ae26a81eb1282 0x213a15ec5d50a6d 0x18bc31287fb131e)) (q (w 0x7ac3f382a903aa 0x22dc3c5493189aa 0x1640d583510c5e 0x112c24b84db0bae) (w 0x424272848a916f 0x7544c788b6926b 0x24ea45bc9310552 0xaa445b8993131e))) (q (q (w 0x24ca45bc38303aa 0x6ac1a883a7095a 0x2562499c5d700b2 0x175c4998399092e) (w 0x24f24acc99d1267 0x1cec1a2860d04ca 0x16a417786510d6e 0x189442e89cf0232)) (q (w 0xe0c4ac8407073e 0x22dc498855103aa 0xaa618282a90322 0x136c15488b71359) (w 0xaa631788b71346 0xbbe23c88c90a2d 0xbba328c9b30275 0xde423248b789e2)))) (q (q (q (w 0x24f64d287de9193 0x75415489a10fd1 0x25661cf81eb0706 0x1fbc49984db0f11) (w 0x24c44ac81eb0552 0xaa604080ac83d7 0x24c625885d70be5 0x230a499c7470cfd)) (q (w 0x7544c048c3866a 0x25b6192896e92b3 0x24c24c2c9850539 0x112c245498f85be) (w 0xb0e1a882c29327 0xbc617982f10ba5 0xa2c19281831285 0x75416e880b060a))) (q (q (w 0x213a179c99503d6 0xbcc498894389aa 0xbce0f585e3132a 0x11da4cac2ed0631) (w 0x175c16149a192f6 0xbce31282f28587 0x269616b85d90be5 0x269426a82c30fcd)) (q (w 0x1642f181ab094a 0x1fa2161c2f303d6 0x75416b82dd127a 0xb0c17981eb0706) (w 0xbce26a87e685bb 0xb7449884d51281 0xa923f3c1eb0bc6 0x21043f3838303aa)))))) (q (q (q (q (q (w 0x178c16e89310586 0xa7a0f5c4d503d6 0x23c416542a591b6 0xfb429b42c38686) (w 0x12dc4d242dd8a76 0x1f9e1ab8464896f 0x7ac49ec62d10d1 0xc2c0c28344935b)) (q (w 0x26b631289ac9393 0x277a4e7c50111d9 0x125c2f949df8bae 0x27144df49e18bae) (w 0xc9c4f2c111138b 0x126c21a83c493cf 0x27ae39a874a93d3 0x27b62f185230ab1))) (q (q (w 0x121a387c7410e1d 0x141424347418a0e 0x114c24649ef88a2 0x1c4035875693e3) (w 0x161c2c4890493e7 0x27de21a83cc93eb 0x1c5a3a2c8dd0e89 0x1ca438c48dd93d6)) (q (w 0x1c5649987148e33 0x1c42499c087128d 0x17542f947118e52 0x15624fcc5e313d7) (w 0x11da4fdc1d50706 0x124c4c949fd887a 0x27fe02785589327 0x28062dc85cf0569)))) (q (q (q (w 0x280e2dc85cf0571 0x12502c3f10139 0x179c2aa46438c86 0x28262828488940f) (w 0x282e29185eb0ab1 0x1522506c2270635 0xe741e54a0f8a42 0x26c64d882b89423)) (q (w 0x4ba45dc5091175 0x2202097c009000e 0x1b0c3604a138c52 0x285621d80b48d83) (w 0x285e1c485210a95 0x4aa50cc4350795 0x1c5a095c12d001e 0x148c2a9412d8e6a))) (q (q (w 0x19d636186748e2f 0x2862361c5f50c25 0x17d44e74735873a 0xf3c4b386c6939f) (w 0x6ac0f6436586ca 0x181e2ba860683db 0xea21d5c3510755 0xd5429243a986a2)) (q (w 0xe9e1a883a68a4b 0xe0222bc35308ad 0xd3c1bd4381869e 0xdf61a7837c86f7) (w 0x123a1bfc34f06fd 0x6ac0f7448f8936 0x160e2b7858283df 0x7420e9c1a903a5))))) (q (q (q (q (w 0x17944f041d18352 0x15f62b3857c92cf 0xe420f0c1a503c1 0x68c0de43918692) (w 0x16362b4858c837b 0x162a1b1c34706c5 0x68c0df458b8ad2 0x7060d181c0837f)) (q (w 0x278a4a5c5db1295 0x157450b49e18bb6 0x243e250890e93c7 0x279a50bc12113ad) (w 0x15a44fa49e782fa 0x25ce2ec897293eb 0x12320c6410009 0x18fc00246398c72))) (q (q (w 0x9e3258026800b 0x87a31fc689043d 0x1a3c10f464b8d16 0xba635982e8843f) (w 0xf3a344c6dd079d 0x1b8c1e7468b8dbe 0xf3e37283ce8d1f 0x16ca359c72d0b65)) (q (w 0x1cbc2d946dd8e62 0x19c63a386708b67 0x1aca174c74705d1 0x1ca401346b38e7e) (w 0x19963838664804f 0x18fa339c7070ce5 0x1cdc344463f8e6e 0x18e639c86388d13)))) (q (q (q (w 0x1a2a325c7390c95 0x1ccc329468b8e72 0x1b1e39986c68ca7 0x12366c7330d99) (w 0x1c8c10f40058e46 0x195637f8654843f 0x19b232dc6ff0cb5 0x1bfc364466d8dfe)) (q (w 0x1b3e37f86ce8d93 0x1a3a320c6ff0c81 0x1ad4337468f8dfe 0x1a6635a86988cdf) (w 0x621a9c3530031 0xd4400c434f869e 0xd561aa801886a3 0x621e9c3d30031))) (q (q (w 0x207400c46b58f92 0x1b8e40780188dbf 0x62372c8130031 0x20b400c46ff8fee) (w 0x1c8e40b80188e0f 0x62394c8210031 0x206c00c472d8ede 0x1cc63f180188e5f)) (q (w 0xf7200cc78f0031 0x1ea41ee4017802e 0x3600683dc8e67 0x1cca009c01307b9) (w 0x6bc29243dd8f72 0xd560d783548a4b 0x1b7a35ac79f0d69 0x1eac37146df8f6a)))))))) (q (q (q (q (q (q (q (w 0x1b963d686e48dc7 0x1c1a37fc7a30dfd 0x1ebc39147078f82 0x1ca63db87288e47) (w 0x1cba396c7650e59 0x1e84398472f8f66 0x663c280188e63 0x1cce0da89150539)) (q (w 0xf3239ac07d0e69 0xa40e9473786da 0x1cca39cc2b91362 0x20a2399c9190e1a) (w 0x21ec0068013002e 0x10d41b883cc8e7f 0xc9409082c68e8f 0x1d3c35882c68edf))) (q (q (w 0xa542c0831a8f0b 0x280c15982b90a6e 0xada3c7c1c90bba 0x172c30189b10636) (w 0x8d41f289048b97 0x1ea6295852d0ace 0x172a3d6c1c70571 0x113c1a745cb8b6e)) (q (w 0x1f8e1ab85288f93 0xd8a3fbc111058d 0x11044af480f8d8a 0x229c44048138886) (w 0x1bac492829e902f 0x43431d481b9232 0x17ee27485fa903b 0x283a410c1f70595)))) (q (q (q (w 0x68c0fe482d83b6 0x34409b41a3834a 0xa4c1634915821a 0x4da4afc10d124b) (w 0x142c39f4a1b8216 0x287e2d882c6943b 0x152a002c0050cb1 0x40c233465983b6)) (q (w 0x226e1c9889a9443 0x1bfa511c10508cd 0x28960068013002e 0x289e038835d0775) (w 0x1c1a514c1d90591 0x28ae43f800d0026 0x28b604a80830169 0x2742198c3310c29))) (q (q (w 0x45440e49d180be 0x2086410813a903b 0x5ba517c1f70275 0x1832518c74f0cea) (w 0xdf2519c5670ada 0x11ac51ac3ef005a 0x28de2ef810302d6 0x40c51cc49508cd)) (q (w 0x112c2ef878b0ff2 0x23162ef88c49477 0x177c081844b1471 0x93412886129473) (w 0x28fe066813c947b 0x9ce139863f0d29 0x1b9a298c0250a61 0xe6424346e78d12))))) (q (q (q (q (w 0x92c1654a418bd6 0x140724a43849a 0x116022854a800b 0x2916128824b141d) (w 0x291e03380db0279 0x14a2022c0430089 0x5340b84a498a42 0x14c60db85309497)) (q (w 0x5ca51dca3b0ff5 0x154a526c24d049e 0x112c2354a4f8732 0x145c1fd861094a3) (w 0x8cc30643fb89e6 0xc841a04a538af6 0x26a64d4860c94ab 0x145a52bc0b90009))) (q (q (w 0xcc1a743fd87fa 0xbf418f834094b3 0xb043058340863f 0x292e1278a4a8583) (w 0x5b6126824f02d9 0x25a62bd896914a5 0x7fa529c1db03fd 0x19c1014a5b8046)) (q (w 0x12544714203836e 0xca41a14a5d8896 0x297e19283428653 0x4ec09e804314ad) (w 0x20fa0d1c1a30402 0x29863ce884f1472 0x11aa531c665026d 0x2962532c44b0206)))) (q (q (q (w 0x80c0d14a598352 0x80e4038a248347 0xd42512c5fd0c25 0x1c7c2be4a67802e) (w 0x1c9c2c54a698d1e 0x295617e8a548e4f 0x29ae133826b0d21 0x255628b89550775)) (q (w 0x1aec33086830345 0x22fc30a41a3868a 0x252410046838d6e 0xb040ff49498686) (w 0x4f452b81b70a62 0x1a1c38689d10276 0x1b6c36a86c10cce 0x20f41ab80710776))) (q (q (w 0x1e6c2ef8a3914ca 0x135426d8513109a 0xb0641387bb0536 0x14c60eb83231291) (w 0x202443682c110b5 0x1aec33086368583 0xbf418e86378682 0x68c184869094af)) (q (w 0x1a3c52b8a6b0a62 0xd5c0388955082e 0x40c51c8a51107a 0x133c426879b0bbe) (w 0xa6c26a84db09b2 0xb0441388790f76 0x68e404885b10da 0x136c4268a390f35)))))) (q (q (q (q (q (w 0x1ac416542c189aa 0x20f2298c3250222 0x216c0d185630582 0xd9c1e241a390da) (w 0x142c025873f085a 0x17a444d8487091a 0xd0244dc39b0896 0x1a0c1a04a578d82)) (q (w 0x199c51f8a508d07 0x145c4aa870906ae 0x198435d8340947f 0x29be4e9813c94db) (w 0x185a538c8bf0c2d 0xb1a539c34311de 0x26d645088bf136a 0xeea38ac7150401))) (q (q (w 0x220253ac6630db2 0x29e60d18a778c56 0x76c29689af03fd 0x13dc53c49af8a42) (w 0x107c0cd875e94f3 0x112c51f8315146e 0x136c426879b0bbe 0x216c53c883d09aa)) (q (w 0x1c443685630346 0x1c942c541a3907a 0x16ac05086190caa 0xb1c02081db03ae) (w 0x228445f817312fa 0x44409d865d0ce2 0x107c20b8041866a 0x20b4200854a8b17)))) (q (q (q (w 0x10060ed85210abe 0x186624a844b1481 0x68e0d182c110b5 0x44409d88a312f9) (w 0x1c961cc83ca8583 0x28de212842d0e7d 0x25f451fc957114d 0x199c4ee813494f3)) (q (w 0x68a53dc8a70e9e 0x3c423341a382fe 0x121c02b812914fb 0x176422584970916) (w 0x189441f4a7f8bca 0xd0c0fb897c9503 0x1d3c0fbc6c10d62 0x1c4312883f114e))) (q (q (w 0x1c43fc81a3064a 0x2a162c9855a9507 0x29fa543ca6f0685 0x13dc4584a898262) (w 0x228445f8625109e 0xc94088813b0cba 0x2a2e358871a9163 0x26341a04a8d858a)) (q (w 0x13cc274868e931b 0x228e45182ca951f 0x13a627984e90dc1 0x22c60d18a891161) (w 0x4c44588a7f0ff5 0x5ca458ca830346 0x1984338870307fa 0xff6088813b0cba))))) (q (q (q (q (w 0x104330826f1375 0x10608883fd0276 0x19fa1fec32709ee 0xc944f2463d8c7a) (w 0x21fc00b8a2a8e07 0x2796312886e9377 0x118a458c4d51161 0x213a515c44b092e)) (q (w 0x19545354a7f8c4a 0x5cc1a1831f0142 0x197433086710d76 0x189443e81110276) (w 0x158c4aa841f082e 0x13945158357064a 0x29fc4f28a810bb2 0x75c0d284e50082))) (q (q (w 0x68c381832503b2 0xd5c2c589548083 0x20042b184e51456 0x268c2ec87fb0ff2) (w 0x22c454181a30082 0x1c542a5404189aa 0x2862af852103b6 0xad22c5c40f0c45)) (q (w 0x10232ac1ad0352 0x1562020c1a30c5e 0x6238ac4910b9a 0x102458c103020a) (w 0xe6c533404182fe 0x116453049558726 0x18940208943075a 0x40c35349e58346)))) (q (q (q (w 0x1d3c0fb8a7a94cf 0x112c27b878b111a 0x299c0fbc3350222 0x1f8a533c4a10bb2) (w 0xf0c28f860b03f2 0xe642ac83410686 0x211c360870d1476 0x76c3a7874909aa)) (q (w 0xeb453c888d03aa 0x21120fcc33509ee 0x13543ac47e389aa 0x299c3f181f90872) (w 0x10425085e513ca 0x228416341f98346 0x3c41a847598d6e 0xc9427b89b493cb))) (q (q (w 0x7e626d81f89477 0xd121b5c36b0799 0x1e41e548d391a6 0xf2253dc39b14cf) (w 0x22c2540c9170702 0xc9c4da48b181e2 0x154c1308974936b 0x10e41e542618ab2)) (q (w 0x40c0fb4a8380f2 0xeb42ec86a714c2 0x189426d84590942 0x14962b9852483ef) (w 0xf0a049c0931501 0x1094530c3cb0056 0x123424484510a1e 0x24e04980090252))))))) (q (q (q (q (q (q (w 0x9bc05083fd10ed 0x76c53c40a180d6 0x2a26405880307fb 0x2861c183990142) (w 0x1094548c3810785 0x1224228850f07a2 0x1c540804b091a 0x18943f180a10126)) (q (w 0x17940f885110262 0x1040fb80a70942 0xd0a020c1f90346 0x24e19389b50d6e) (w 0x11a2050c1db0585 0x76c4a441f781e2 0x1f8e02583c483f3 0xd4a540c3250585))) (q (q (w 0x17d43084a9388a6 0x68c3178040952b 0x2640b5404182fe 0x2a6631281a2952f) (w 0x64454dc1db0e05 0x26ac15b4a9d80e2 0x19745174a9f8206 0x13dc53c8a3b0126)) (q (w 0x1043fe81910222 0x18bc0208a9910ba 0x9a419441a38346 0xd6c2bc85288653) (w 0x44419282c6945f 0x29e60f382109477 0x2a6620b84f50a2d 0x2a86088832502e5)))) (q (q (q (w 0x2a8e19181dd0589 0x190440e81df0591 0x163240ec6910d1a 0x9b41a24aa58e42) (w 0x2aa62858486954f 0x275a0dec2390379 0x26b42aa49d78222 0x17843078553135b)) (q (w 0x2ab6182860c9557 0x145a557c36d03a5 0x1d22558c18f083e 0x89c19d4ab38d66) (w 0x175c23443398672 0x27fe02689fe8677 0x52255ac5a908e9 0x1f41a94ab78102))) (q (q (w 0x122c20683a89573 0x1794229848d1577 0x16c0848146957b 0x5140258148957f) (w 0x2abe1b78aae9583 0x2b0e15c89b103a5 0x14da562c44d08d5 0x1552563c581039a)) (q (w 0x14da564c55303d6 0x148c47d4acb8a46 0x2b3e225848c959b 0x2b462f185231591) (w 0xf0a569c6f70a95 0x118a56ac4a10732 0x12842f94ad78896 0x2b6e249891095b3))))) (q (q (q (q (w 0x11da46ec8dd0c25 0x148c2e94add8232 0x2b86312882a95bf 0x1a8a571c28b053d) (w 0xc42334a6394c6 0x2b9e2eb8ae588c6 0x1d3c33a833502dd 0x251a574c8a709ee)) (q (w 0xa2c3b74947810a 0x2bb60c8813695d7 0x2bbe27783271165 0x2b72578c58515a1) (w 0x1192579c34b0692 0x1d1a57ac10106de 0x1cac49f4747810e 0x2bde1ca85528e57))) (q (q (w 0x2be616981c90565 0x293a04dc09b02ad 0x17ac24641578bd6 0x91612281d095f7) (w 0x1962471c5eb11c5 0x11a257ec34d0692 0x10d45304aff86da 0xe641e44b018732)) (q (w 0x29865308a909607 0x1c4a548c2df0be5 0x10342464b058c9e 0x125c2454b078916) (w 0xb5c15b4b098bca 0x1fde14587f69617 0x842586c2830429 0x189c3fa4b0f84ca)))) (q (q (q (w 0x2bf62b08afc9623 0xd0a589c7590681 0xe6448b4b1584de 0x2c2e2ec8b0a962f) (w 0x2ace2fa8ab312c5 0x209a58cc28b0d65 0xcd43fb4b1b8c5a 0xd2c14585b28fef)) (q (w 0x4ea2d9c5f5069a 0x15c2454b1d82fa 0x112c24b8057890e 0xc145884b1f8bca) (w 0x193c2d988991056 0x37422d86ef0dda 0x1aba2d9c3470696 0xc940b786ed8ce6))) (q (q (w 0x1fd2377c1111476 0x11440094a3b8c5e 0x245c24684890812 0x1542f284a10796) (w 0x1542464b11809a 0x2c8e4b187f49643 0x2c8a592c58f1555 0x25ac37c874d0c5e)) (q (w 0x2b841a5834909de 0x4ea593c8151647 0x76c3244b2980da 0x2cb627789629657) (w 0xa7a25cc4b91521 0x176c57f4a91819a 0x2cbe21283cc95ff 0x282e1d281e71415)))))) (q (q (q (q (q (w 0xf1621583690789 0xc94598c17d0681 0xa5c22980ca9667 0x4a59ac12501d2) (w 0x119a475c48f11d6 0x22fc4464b37889e 0xe6c1e288ea9673 0x2bfa1e2c07d024e)) (q (w 0xbdc0b348eb889e 0x2cf6291853a9677 0x2cfe2f583990ab5 0x20425a0c327058d) (w 0x2c441304b4389aa 0x1f1c020852313da 0x2c6c40c882505aa 0x10640a83990bca))) (q (q (w 0x15625a2c45311c5 0xe642f282611622 0x2d1e46a86169623 0x207a5a4c5231621) (w 0x10441587c707fa 0x17cc312876d05aa 0x2c6c40c85d9134a 0x10625085e508de)) (q (w 0x2d2e58d84d51031 0x1b743278a910d4d 0x20ac3fa85f5060a 0x20442eb86250c5e) (w 0x1043f0828b1696 0x2aca020c34d0696 0x20641a6834b09de 0x2054570828b1636)))) (q (q (q (w 0x12b45a14a918082 0x1ce2559cb1b1032 0x170c2e28aff0122 0x269416b80fd028e) (w 0x2bcc23d876d0212 0x258c408874b0dea 0x189441584ef09aa 0x2a443f085d91566)) (q (w 0x2c6c40c834b0692 0x10651d8041102a 0x11ee2eb80f70d4d 0x135426d88110f1a) (w 0x20645938b1b1032 0x118415c47399636 0x10cc04c80b48f1b 0x2c6c59188189477))) (q (q (w 0x16cc4b388109523 0x1ce43b687e105c2 0x16ce3178a91102a 0xc2c535865b01c9) (w 0x29541a08343027a 0x208c3d286c10cce 0x207a000c0030002 0x1d3c57e861315e2)) (q (w 0xc9c020880d0e36 0x20ac2fa862f0fea 0x7c42d981a30c4a 0x1db45488b1b1032) (w 0x135400040038e72 0x6442d9829b0006 0x18943fa882b064e 0x7c458d88190c5e))))) (q (q (q (q (w 0x1db4020880d00e2 0xc1439540018e72 0xc9c0c885f50516 0xb543fa882b0fc2) (w 0xd2c4b3862f0c4a 0x1db458d8819069a 0x1f1c54888150e72 0x2c6c40c8b430002)) (q (w 0xe29185348003 0xf0a000c001104d 0x62c1a0404186da 0xd2e1d4848681cb) (w 0xd3607e84991221 0x122a2d9c36d15ad 0x91429a465b88a2 0x9162dd85cd0a76))) (q (q (w 0xae238dc0eb11d5 0x143a395c0fd0bbe 0x165c29b473987aa 0x16062c085368edb) (w 0xd023d2c4610a75 0x22d4164480d860a 0x3400b86e49023 0x2a4a40fc84b0026)) (q (w 0x17ac244848b074a 0x251428a895c9047 0xad2475c3270bea 0x9ea548c1c9052a) (w 0x9dc10a427584ea 0x179c2a9427b83ca 0xf9c25f83ce9527 0x29762f58a5c9567)))) (q (q (q (w 0x2b5e2c785e70ab5 0x190a0e8c03303a1 0x191206ac0d501c2 0xb1a070c44f01e2) (w 0x22744508119116a 0x8c3218ab28c8b 0x2b8614e829f0c1a 0x2aa22d9c5db0b65)) (q (w 0xc62554c5e908a2 0x1efa18cc221044e 0x6944c047bf8c4a 0x1ec20d2c7bf034e) (w 0xcfa0d2c1a50c5a 0x1bdc23c41a78d6e 0x11e237bc38913c6 0x29b409b47b18706))) (q (q (w 0x1c41c488968f7f 0x1ac1378a869303 0x177c08287ac94db 0x2a1e1ae852c8f5b) (w 0x11d2578c1790681 0x174415c48e791ce 0x2bf60e7837a95e7 0x293a4c8c99108e9)) (q (w 0x97429e4a4f8a46 0x14f64ab861284bb 0xfb41bd4aff864e 0x24c42e2872a9637) (w 0x17d427786108e57 0x2a160f28a849647 0x2a42593c1090921 0xc4616785dd0622))))))))) (q (q (q (q (q (q (q (q (w 0x1554548c40f074d 0x176c1b6846a9687 0x2d362f189309697 0x25aa3f3c0cd0fcd) (w 0xfee1fd83f70b52 0x2d124b5c30511d5 0xcc1bd4b45824a 0x2d461ab852e969f)) (q (w 0xdf20d2c1a50f75 0x176c51a47bb87de 0x28d6233816b08ca 0x2d4e0ce84371459) (w 0x2c22353c5d70d4d 0x12542d94b098896 0x1c6e257871a8b67 0x2d121a6c5df0699))) (q (q (w 0x12d439a4b458946 0x29962ef8a648e6b 0x2b62564c5e31591 0x128458b4b558bc6) (w 0x1d1e25a8746962f 0x2aca511c5df1445 0xb5c3954ab38ace 0x29f62ef8a7c8e57)) (q (w 0x2af2550c17d1541 0x6041944abd801e 0xf1625183c48653 0x226a513c563144d) (w 0x177c54f489b892a 0x1bbe0be86ee953f 0x26ba536c18d14d9 0x8c44b449af8abe)))) (q (q (q (w 0x155c2e0855a92d3 0x156e2af882c8aaf 0x20a2416c44f14f9 0x27c253ec7db00fe) (w 0x14844b849f1817e 0x2e402286a492e3 0xa8414e824d05ca 0x193c4b782c903fa)) (q (w 0x76c14586b10d0e 0x8cc14e46a5834a 0x1a1c32786a503fa 0x7f2352c1db0516) (w 0x157c52282570c7a 0x190231ec55b03b6 0xb2401280450172 0x1c3445082a10a5a))) (q (q (w 0xa2c340867f1232 0x157c0da85210002 0xa82012c1a503b6 0xa2c32786a5003a) (w 0x110c36e40458002 0xf9432083630bee 0x14ac3d48021075e 0xf402287130a5a)) (q (w 0x1b2401281ff03fa 0x152c20080010d22 0x18f429081db0abe 0x156c2b481b50516) (w 0x112436e4025834a 0x204c36e44438bfe 0x1b8436385f906c6 0x203a224c1a507ca))))) (q (q (q (q (w 0x110c36e86350882 0x8d401284490bfe 0x14b429583af07ca 0x100400080450e26) (w 0xf40fe855b0ad2 0x76c2af854b03fe 0xa82022c1a50a42 0x227440843e58376)) (q (w 0x22bc56e44019142 0xa84582852c8883 0x4dc457888e8887 0xb9417382c48893) (w 0xb9e4d3854885cb 0x151e29083890a8d 0x11da2adc1190271 0x227c56e45f78712))) (q (q (w 0x18f608289e48bff 0xb22352c4d1079d 0x702363c11d0526 0x3e455b41c18462) (w 0x13dc278885c81f3 0x1b7626d879a8d93 0x186e30f861b0ba5 0x187e15c85d108cd)) (q (w 0x2a9a3d4c28b12d5 0x1d6419f480f831a 0x12223acc3270516 0x27ba408c04b009e) (w 0xb2a409c5eb0732 0x11d244fc3350242 0xe4227dc11309f6 0x173423546d18da2)))) (q (q (q (w 0x44c58e48af8b72 0xf861f0851692d7 0x18d24d3c1a513e9 0x69431c4635834a) (w 0x190e0d286428c73 0x190231dc1a50c75 0x6943484641834a 0x1a4e0d286928d23)) (q (w 0x18fa346c1a50d19 0x694325463f834a 0x87e0d2821e8c97 0x29aa482c1a51209) (w 0x69413949e5834a 0x160d2800484e7 0x2b8240ec1a51039 0x69406a49f5834a))) (q (q (w 0x69620b890481ab 0x216a535c32d1661 0x1dd2553c7810932 0x2a9e55384970962) (w 0xd6e482835b0a51 0x2ade42084a50ee5 0x2b8607380f31051 0x782582c36f0791)) (q (w 0x5c2598c6410cfa 0x1a4201fc16f007e 0x2a9c55b416f8c82 0x2d5e27b8962956f) (w 0x1d3a5acc0dd130d 0xcb45ab8a5794ae 0x190433c4b578306 0x19a452541bf837e)))))) (q (q (q (q (q (w 0x19a6320863b0d22 0x292e2f085e310ed 0x5c00680130e5d 0x190c1e74b5b90ca) (w 0xd1418e89e496bb 0x14f44b74b5f8682 0x14f60ee85890666 0x83a5b0c1b50541)) (q (w 0x267a014c2150052 0x2d8e2ab899f8356 0x2d9609388110285 0x138e34486fd09c5) (w 0x1a2641183a90911 0xa7414f8023037d 0x79c1d28558837f 0x128c49c46fd8bd6))) (q (q (w 0x13b427386e09273 0x220e478888296cf 0x11921acc35916b9 0x3ee1b780fb095e) (w 0x2da62e385cf05e9 0x2dae1458119058d 0xf5c29a8b4f0a6d 0xe9a1ebc5730ade)) (q (w 0x1b341c84b4f809e 0x76c4b746cd8dc2 0x26fe0ed89be96db 0x184c44584fd134d) (w 0x17942ea8ad896df 0x2c7c225834a96e3 0x8ec012434b8bca 0xa2c5b6829d065e)))) (q (q (q (w 0x19fc49188a11232 0x6d4340870d0a56 0x21ea5b9c55f0a42 0x2dcc0fe4b758c5e) (w 0x10020fec1b503b6 0x46423c4b778232 0x1b4632186d096f3 0x2b72393c6930e4d)) (q (w 0x14d25bdc2c90b62 0x15bc112853703a2 0x111c35941d18ae6 0x2dfe316886496fb) (w 0x2e062b985711592 0x30601880c106a1 0x13bc0c881190125 0x13bc57784788127))) (q (q (w 0x2e065c0887a9707 0x2b723aec2830eb9 0x18b443d4b85943e 0x1d760c6875c970f) (w 0x14aa5c4c3231209 0x21ea11bc2370476 0x1354432423b8c4a 0x22125c5cb871096)) (q (w 0x221644e88bf1122 0x24c3bf48918d6e 0x2e2c24b84b110b2 0x201c1328b8710ca) (w 0x8ec43f887b16ea 0x2386470833e970f 0x17643f783051132 0x2e2e5ba880704ca))))) (q (q (q (q (w 0x2e3642c809316fd 0x201c13285f30bca 0x20725c7cb8b16ea 0x774450891907ca) (w 0x1ae417c8301021a 0x2d6445289010d6e 0x99441285650686 0x2dd44038b8110e6)) (q (w 0x21ac3ae80dd0516 0x82c16a85370fde 0x15cc2b78b8b171e 0x1d62105cb75100e) (w 0x9943f783050222 0x2e323aecb75100e 0x212c3ae82d512ce 0x201c13283270416))) (q (q (w 0x21ec11d887f170e 0x170c468420b96ea 0x27d23aec2df1262 0x15942fa896309fe) (w 0x2464454828b104a 0x1ae408e8123117e 0xc1419f87590d6e 0x2164193875d0fde)) (q (w 0x2dd4403826512ce 0x354559456585be 0x18340ef858701ab 0x25bc30988ed053e) (w 0x228445f89191152 0xa2c19f86b70d72 0x1d6618285f5064e 0x99441285d90fde)))) (q (q (q (w 0x2e044398b75100e 0xae407a831a8ebb 0x230c42c4825856a 0x212c3ae85f30bca) (w 0x82c3bf82df0aca 0x8ec43f887b170e 0x219404981a28417 0x9943bf82e10c5a)) (q (w 0x15963ec8b75100e 0xf2a0fec55f03f9 0x1dfc41d875d811a 0x192404983830712) (w 0x168c2f2886510b2 0x201c13285f30c5a 0x19265c0887316ea 0x176432482d70ac9))) (q (q (w 0x99443581fd0fde 0x76c1148225050e 0x1f645ba8b8110e6 0x24061cd8a828acb) (w 0x114c225835307ae 0x18b4432809310b2 0xb5c3bf85ef0ba6 0x7443248033054e)) (q (w 0x15942ea88fb0a6e 0x15bc3dc857503b6 0x21cc40382650ae6 0x89414387d91702) (w 0xce105822916ea 0x12c40e8c4d51095 0x216424b81d08417 0x82c3bf82650126))))))) (q (q (q (q (q (q (w 0x2dfc5ba88070066 0x24e2ed85368067 0x2412019c03310f5 0x89617e820b8612) (w 0x21fa114c4a30eb9 0xd0a019c0330476 0x40c232423b8322 0x5f40898894850f)) (q (w 0x16d42e282b487af 0x15d602c8b208acb 0x2dfa2f7c0590751 0xaf2324c84b09aa) (w 0x2daa15ec5730ade 0x1e1430b475d9256 0x4641938aef116a 0x170c23347b989de))) (q (q (w 0x24ae49880fd1097 0x7442ec89f58962 0x2d661828b569643 0x189443f862f100e) (w 0x2672590cb210fde 0x1f643f781db0f52 0x21cc59082df05ae 0x201c2b985711592)) (q (w 0xbba4cecb7f0c5e 0x21cc20a83890232 0x2b240c885a509de 0x277c43288591076) (w 0x15bc2b884a912ce 0x18bc40380330ae6 0x74443f899d0efe 0xce5bf86250be6)))) (q (q (q (w 0x2e0c45a854512b9 0xc9c3dc84ef15de 0x21645bf81d18232 0xcc2f185e510e6) (w 0x201c312887f0bea 0xce4ce877f0c5e 0xce01985d70c91 0xb543ec81d10345)) (q (w 0x26743bf862f100e 0x2b2443985f50066 0x189443f85730ae2 0x15bc5ac87ee8adf) (w 0x189443f88070a4e 0xff43ec456f8c5e 0xcc4ce877f05aa 0x21fc2b88ac910e6))) (q (q (w 0x2612019c5730c4a 0x1fbc18283270516 0x21ac15e81b10066 0x18bc40381910ade) (w 0x189443f899d0efe 0x23cc1da403396fe 0xe2459542bd8a52 0x15be45a8784876b)) (q (w 0xc9c08c89631166 0x2db446d829c8ae3 0x6d414e45738516 0x7e619381f88c93) (w 0x116a1d4c0530751 0x13bc5bc477f86ba 0x14b40de85288f0b 0x14a614882c4837b))))) (q (q (q (q (w 0x184627985870c21 0x1f6606e835d1035 0x108a38ec63f0e39 0xd8429644238dce) (w 0xf8c1dd41b7836e 0xc845124361883a 0xeee03386408643 0x18ea21bc4370a39)) (q (w 0x190a373c68d03b2 0x18323f7c10f022e 0x1a322fcc5f905fe 0x2032039c0730ca6) (w 0xec5bd46538322 0x19ea403c119007a 0x2322406c1e10c96 0x754165481b8202))) (q (q (w 0x15262d385489077 0x13c409088b50edd 0x48c31d45a7913a 0xcfc0f9896e90b3) (w 0xce019887a90cb 0x1832065c0ed0195 0xc9c309486b8af6 0x7fc0e0820090e7)) (q (w 0x841d783648383 0x12fc23b813907fe 0x10fc22d83e3111e 0xd96184886a8403) (w 0x1a421d7c4350785 0x7452d445b8522 0xcc62fe833090d7 0x21ee2c785231525)))) (q (q (q (w 0x21fe26e84d10dc1 0x179c291858f0aa9 0x236e08e89249193 0x5860b0815f0681) (w 0x26aa116c0330459 0xcc00648f38066 0x4e0198012801b 0x2a7a00bc033002d)) (q (w 0xcc4aa49258066 0xf1601983c492ab 0x9d24cec0331621 0xcc5a442758066) (w 0x28960198b629357 0x1cc2019c033133d 0xc8c348499f801a 0x5c009872894b7))) (q (q (w 0xc543ce4a93801a 0x5c009899e953f 0x7160e28580933f 0x14aa2c0c62b0fb9) (w 0x16d447b4b118a42 0xd604a803491ef 0xa740df8231067d 0x2c861858786837f)) (q (w 0x2cae0d681a90571 0x2d262ee81c91679 0x1cba5b1c05d0275 0x8b2073c0e701e6) (w 0x8445bac27704fa 0xc040dc829c96f3 0x2dfe12981e096f7 0x7241888275042d)))))) (q (q (q (q (q (w 0x2e0626888d684eb 0x190a1acc35f06b1 0xa721afc0d101b6 0x28f419f4b878472) (w 0x2e3631d887e9717 0xa25a1cb430ab1 0x164c2aa4b8f84ee 0x2e4e4618a129723)) (q (w 0x2022569cad315b9 0x13544334b958c56 0x20a25c9cb93172f 0x1be41004b99809a) (w 0x1aa435786eb0cca 0x1bae46188808403 0x21a25cdc62d1725 0x2e4c26a8b9d8c4a))) (q (q (w 0x14da5c9cb9b1186 0x137c3cb4b9f9636 0x3d447982b29743 0x2e9631688329747) (w 0x17ca5d3c35f079d 0xc458d4ba98bc6 0xae4018c53b0a6e 0x12ea58dc5c10b8a)) (q (w 0x18bc3b54bab8c5a 0x2ebe26a8776975b 0xacc14a81c30459 0x2ece4798bb1856e) (w 0x1faa5dac62510ed 0x18a44334bb78c5a 0x4ea5ddc8811773 0xda429c4a7594ea)))) (q (q (q (w 0x148c5924bbd8afe 0x8b40198b90977f 0x258c48984729783 0x2e2a239c4ff070a) (w 0x101c1d544ff8656 0x155a1d5c3c9079a 0x193c0df49138b0a 0x170429d4b8b8d82)) (q (w 0x7545874bc38b6a 0x237646e8a0e961f 0xb22507c25903dd 0x18c44044bc583aa) (w 0x2f2631787fe978f 0x13444824bcb8c5a 0x1c742be4bcd89ba 0x29be53783408e3b))) (q (q (w 0x2baa5e7c17d026d 0x5f409b865d1142 0x22925e8c0dd0226 0x83a452c17d064a) (w 0x2d0a5e9c1a90356 0x5fc2244bd58bc6 0x112627880dd0232 0x2f5e1c7838d16b9)) (q (w 0x1d7a489c3831225 0xa2c5a04a2d945a 0x296e18e8a5a9683 0x2f3a5ecc65d026d) (w 0x248c0224bcf8226 0x7541c189cc97b7 0x2f6a5eec5550aa6 0x14ac389870b0d0e))))) (q (q (q (q (w 0x2f6e1458521036a 0x2662548ca9104c1 0x7544f64999831e 0xd1c1ac4bdf8706) (w 0xd662c28ac8868f 0x4e25f0c5910aad 0x1f44144be38d3a 0xdc40e7853a97cb)) (q (w 0x2fa602a855897cf 0x1eae3d58091123d 0xdc61b881cb1679 0x1a1438c81b70089) (w 0x148435486ad0e1a 0x155a0dbc28b036a 0x2c643f6491f872a 0xa8a2b5c56d0ad6))) (q (q (w 0xe545f0456d8d3a 0x163c2c889ba9633 0x2f960438be497c3 0x2db257bc59115ed) (w 0x2fae193855f036e 0x2c425edc55f17b5 0x23bc4e14b118abe 0xc9c4a2834117db)) (q (w 0x2fc60c2879697df 0x1972489c1d51225 0x6cc14e4bf38c8a 0x2fb65f6898697eb) (w 0x32606484c908ad 0x22fc48c89c3053d 0x115e19f86b70d72 0xa2c19388e1053d)))) (q (q (q (w 0x270e03a88288993 0x293a409c49b1025 0x157c4b84a4f8bd6 0x2f9e2ee8be692e3) (w 0xd2a27dc44509f5 0x17ac38a434b892e 0x1b461a486d08e2b 0x2eca13ac2cf04e9)) (q (w 0x19545d84b2b9656 0x1b361a486cc9763 0x2f5a58dc5b51635 0x44445243498692) (w 0x1160da8044914b 0x6da2a3c55d0a8d 0x1c42ad41b78abe 0x2ece20385528ab7))) (q (q (w 0x2f5e0c6806d0279 0x2fde49186850089 0xf2a5fcc17d0f01 0x2a2c2a54bfb80fa) (w 0x24b6496865c8a97 0xd02570cae10289 0x6443b14bed97da 0x16bc4e64bfd8316)) (q (w 0xf1a569c11915a6 0x50a5ffc13b00b6 0x163c5034c018102 0x281e0d581af0f82) (w 0x164c13d8b4f1449 0x341aa4227844e 0x2762512c013002e 0x298c15049d9836a)))))))) (q (q (q (q (q (q (q (w 0x4da087c28f021e 0xbc23248939126 0x1b42017c37913c2 0x148c4a546d187fe) (w 0x300e5e78808969f 0xbee17d83070d21 0x239a183c4471661 0x244e3c284011226)) (q (w 0x20a2602c0ef0e61 0xccc1834c0781de 0x2274322840108ea 0xd12183c1190002) (w 0xc0618082a30462 0x46444e88bf1225 0x11c23c491389de 0x4c00b834e9813))) (q (q (w 0x302e1bc837307ba 0x45c030838b1129 0x10046048306981b 0xd42183c89d0232) (w 0xd9c227844d07ba 0x119c1ca839d06de 0x302625683cb079a 0x15644ff81ab06a5)) (q (w 0xac1df85cd089e 0x12b4604846708ca 0x255c4944c098bc6 0x13bc1938b4115de) (w 0x30460c68b28981f 0x11d24fec38313f9 0x195c0714445888a 0x25ba071c0010c6a)))) (q (q (q (w 0x4a32bc33303ae 0x28a2609c3e90816 0x1f9c1514a298246 0xb7c5d447338e66) (w 0x238647086488fcf 0x118a60ac28b0c91 0x1a745714c17889a 0x262445c4c19826e)) (q (w 0x1dba45cc3350242 0xe2414581211312 0x262608c89988edf 0x20f22d3c8a10b4d) (w 0x19224ccc75f00da 0x1bba60dc5a70d36 0x2d82377c2930176 0x1c4c343864f10d6))) (q (q (w 0x157c0da8bdb1622 0x20fa343c1db0516 0x4f2588c7831302 0x10045ec456d8ada) (w 0xee632883b897b3 0x273416485ad0a95 0x19465e285588a97 0x19725e2c06d0ec1)) (q (w 0x2c943db4bdb8b4e 0x16c42a54c1d835e 0x76c4f1454b95a6 0x307e08c8c1895a7) (w 0x5ba45cc5011171 0x4642a54c218522 0x308e0ed83890a97 0x2daa612c0bf020d))))) (q (q (q (q (w 0x19744b542a5854a 0x76c4304c278c8a 0x30ae1c488609853 0x2f3a616c3dd06a5) (w 0x309a5e7c32517e6 0x2e125f9c3270a02 0x155c450889d0706 0x271409d81d50cba)) (q (w 0x14041eb4b858232 0x309e2b08c2287af 0x2d7a617c68f13c9 0x99c1a142fb85f6) (w 0xbee17d83231863 0x24a2619c1030ec5 0x4842b7c8b30ade 0x12bc5fd48b3866a))) (q (q (w 0x2fee1958c309253 0x118a13cc2790459 0x1e82618c36d095e 0x19c3f746558caa) (w 0x22741fd8516986b 0x5fc3b543fb917e 0x30e620e83ce986f 0x38a19bc3370c2d)) (q (w 0x47442c4c3b8046 0x15a42a3887090b3 0x1a2c12a8aa490e3 0x151e438854713c6) (w 0x11c61c184710ca1 0x194606c80cf0c85 0x252a33ec6cf0cf9 0x1472367c1a9035e)))) (q (q (q (w 0x13c1e1419f833e 0x240c3c14871879a 0x22ce28088b29207 0x324f1c30315e1) (w 0x11e2552c425085a 0x10da578c117071e 0x166c2ab4437833a 0x50a61ec1e70796)) (q (w 0x62c4c24c3f93fe 0x18fc34a4c418606 0x4645c1463f84e2 0x7445778ab48d2b) (w 0x22020e8c4ef0232 0xbe414e4ab59166 0x2cc433d81bb0c96 0xb1c0918b7b03c2))) (q (q (w 0x1ac4327896f11b6 0xe642ac41e18516 0x3116182898c9887 0x121a623c5910e2d) (w 0xcb46224c498b76 0x136c5db4c4582fa 0x1b9a5dbc2d70f12 0x134c07146e783ae)) (q (w 0x431d86e110fe 0x312e316879690ff 0x251417481b30dcd 0x5840af86b7130a) (w 0x37c069828b02ba 0xba4482415f8bea 0x12fc20183e702b6 0x1d0c4b18613155a)))))) (q (q (q (q (q (w 0x193c133826b117e 0x261c14f84c90d36 0x189443485f502be 0x4625862d10c6) (w 0x56e5db828b060a 0xb7c0ad862d0fa1 0xc9c312893c82b7 0x2d5c3ce415b82b6)) (q (w 0x2edc182862509b6 0x14544b1415b82b6 0x145a0afc69b117e 0x77446e41b38326) (w 0x25dc2a944c98666 0x8ac0aa45158aaa 0x6b40d785d282ab 0x5f40bd875491bb))) (q (q (w 0x55600a815482f7 0x29224bbc393090d 0xd745244bb78e1a 0x141c24d89769493) (w 0xd3c4aa83ae92ef 0x126c0098017001a 0x31362e684869897 0x3122627c91915c5)) (q (w 0x7409b4c498b6a 0x1bb450b4c518276 0xe601c803b1542 0x314409d84d5000a) (w 0x169c5e7865d0dde 0x145a376c11909e2 0x1974380813b0152 0xf3a054c1190c8a)))) (q (q (q (w 0x2a42768aa189b2 0xc2417e82690d26 0x2a626783410686 0x4ec26c803b16b9) (w 0x257c16584ed18a2 0x1aec45086450cc2 0x46426780a90d6e 0x10e413f80b48153)) (q (w 0x1c5e2f1871696bb 0x314e43d80591191 0x2fd262acc0b08c5 0x280c4f04bf5861a) (w 0x133c1e74c57839e 0x177c0818ada98b3 0x163c309870695b7 0x299400c4c5b8b0a))) (q (q (w 0x6626a84db0dca 0x28bc2fb84c10a8d 0xfe4386889d1246 0x4ec1dc865f0cba) (w 0x1574290853f112a 0xa2c15244c18712 0x17de2c185a4854b 0x1562517c1a30f9d)) (q (w 0xe6462ec1ab035e 0x267a62fc7af0bd6 0x26124cfc50d0a16 0x6d4182864902be) (w 0x2f4a0afc3270516 0x18b43d94c618502 0x88c2ec882498c7 0x209611581a9035a))))) (q (q (q (q (w 0x18943e08b5718c5 0x17944d28731060a 0x2c00a86ff094a 0x8c5984c638022) (w 0x7cc12580430172 0xcfc5a08965053e 0x1d3c36086b10c9e 0xc9c14587a918b6)) (q (w 0x1e9c008800b002a 0x1ecc3db83050bea 0x15ce19385728173 0x2b4a412c2d71049) (w 0x69a569cb6d1516 0x9942778885060a 0xb7c3168bd30f66 0x69e1938ad30f3e))) (q (q (w 0x1eac3d9815f0d69 0x4400580150c5a 0xbe438c802482bf 0x7f42b986ad04d6) (w 0xb7c35a81b516da 0x2c00a81a702be 0x1bfc3e083270022 0x20943988c630f5e)) (q (w 0x189400a800b0022 0x1f0431680b882bf 0x1ef42f18555183a 0x57c3db81ab035e) (w 0x1ef441287310dfe 0x2e600a800b0022 0x6ac2f185970aa9 0x6bc2ea81a90a6e)))) (q (q (q (w 0x76c47587b282bf 0x1ad431687c10516 0x2c00a84b90c4a 0x69e2ea83050022) (w 0x1f0435a83b50f65 0x24c431282df0c5a 0x540d386e306f6 0x14dc1f680110016)) (q (w 0x6bc2ea81a90a76 0x2db40ef81be834f 0x1ac4327897f11b6 0xa2c30687430d82) (w 0x17843e083270bea 0xc140af8729034e 0x1ed42ea85370aee 0x1e9c0d781a90172))) (q (q (w 0x1cc463187af0dfe 0x2c00887bd104a 0x2d0a05cc765002a 0x57e0d781ab0022) (w 0x24e0d781a90125 0x2e20d3c0a50161 0x2c0d5c8290c5e 0xd2a0dfc011002a)) (q (w 0xbe630383d9098a 0xb760d781a905b9 0xd2e3d088b10575 0xa2c34d8bf70d41) (w 0xb1c478823a87b3 0xfb64e58adc8477 0x195415c81030635 0x8ac0d481ad0446))))))) (q (q (q (q (q (q (w 0xc2c1a542238f42 0x440d682f7060a 0x17ac62141ad8352 0xa2c1828b128697) (w 0xb1c0308c208973 0x1aac09d8c5112be 0x36c32045738cc2 0x124c23145e181a2)) (q (w 0x1aae2ef84628cab 0x136426784ed1209 0x136c458846a8e63 0x178c130479f8bbe) (w 0x1eae25684628f4f 0x10fc2ad89c70efd 0x175c25884628eff 0x1ede25584648f6b))) (q (q (w 0x15a412c50700ad 0x177c56248858a0a 0x296c144823a9163 0xbf418482b713ca) (w 0x199435f8b5f05ee 0x18e211dc1190276 0xa1c3f94639819e 0xfb444c4287909e)) (q (w 0x308c52543ed887e 0x6041a248db91fe 0xc7439848eb84de 0xd141a08517049a) (w 0x33c0da810e8e63 0x25fe47b85f291ff 0x170c2f949c78bae 0xb5c495446988d2)))) (q (q (q (w 0x119a495c5d70962 0x213a4e5c4b10bae 0x17ca495c7f31256 0x175c16a884b9096) (w 0x2b4e26d8868958b 0x2b14081879d0c5a 0x139c4918546958b 0x225420b841d0cba)) (q (w 0x157429f83b90276 0x2c343b043b98712 0x7541dc805b00da 0x4644b081910a96) (w 0x1fcc16a87831056 0x21bc2ae84a910d2 0x20fc24b885d0712 0x2c321dcc84f095a))) (q (q (w 0x136c3ce454785aa 0x15ec5a8879e961b 0x1c3435f87090e62 0x4ec32f86650cce) (w 0x20ac43e862f1016 0xbdc08c88691102 0x25a41d9852e9663 0x228452182710af6)) (q (w 0x197c32e870d1152 0xf3c37886990276 0x107431784cf1016 0x20ac43e8b31082e) (w 0xbdc08c88691102 0x1a664b088808767 0x147c16481d517a9 0x22840f883b30b5e))))) (q (q (q (q (w 0x20fc440813b0cba 0x249a1d9c85d0232 0x4ac070492780ee 0x16c10a803305da) (w 0x249c383844f0766 0x220416a87610506 0x70c0e381b10f06 0x12a425681c910de)) (q (w 0x3864408ac5092e 0x1c1c03b81e70a8d 0x71c3b080e11212 0x38644085d705aa) (w 0x4ae15b825d1761 0x4ac12ec1031619 0x27fc10a85d705aa 0x2ec438385cf03ca))) (q (q (w 0xb542eb8909056e 0x1afc38487308257 0x9b409d86650cce 0x4ac17b86990de2) (w 0x38420f806d04ba 0x21dc525811902fe 0x20fc434885d0772 0x2b1425684a9092e)) (q (w 0x20ac43e81c9038e 0x24ac3c187f3109e 0xc5458640e19102 0x9ac398412b9016) (w 0x20ac43e812b0de2 0x1c2433286bf05ee 0x4ae08c813b0cce 0x133c405868f16bd)))) (q (q (q (w 0x4ac20b841d0c5e 0x46409d86650d7e 0x20fc434885d00e2 0x27e425684a9092e) (w 0xbdc440882b10fa 0x1074347823a85db 0x277c41f8071082e 0x178c415887d099e)) (q (w 0x178c4ef423b8bae 0x1a6411d812a8767 0x20fc03882b10346 0xab417688810766) (w 0x1e0c440893d0fba 0x175c25485f28257 0x61c54f880a8477 0x8ec43442ed8322))) (q (q (w 0x22042f1812b05da 0x11a2095c2ad0f06 0x158446d423b8bae 0x8ec55785f3107e) (w 0xac43c187dd0bae 0x217211dc243055a 0x8ec25684971622 0x21dc31688690fba)) (q (w 0x2252095c8810256 0x25aa11dc4ed070a 0x1c4317880b17b6 0x20fc42e88690fba) (w 0x1e0c25684a9092e 0x1432082fa855b 0x197437789d118a2 0x13c43228bcf0d6e)))))) (q (q (q (q (q (w 0xac6088882b10fa 0x2172176c39f188d 0x213c19282b10d4e 0xabc3ee892b0f06) (w 0xac63f982d11016 0x271a17dcc27107d 0xa1c3ce43b984ba 0xee4427428789b6)) (q (w 0xac415687f31102 0x1fcc49580e10256 0x25fa158c84f1102 0x202c3ce82d10206) (w 0x175c1588191030e 0x38409582ad0f06 0x213c44087f31256 0x276a070c881127a))) (q (q (w 0x1a7409d412b83b6 0x2612156c11912ca 0x60c19282b1860a 0x18bc40581b10516) (w 0xbba1dcc881127a 0x4ea20ec4ed082e 0x1840ef8469925a 0x3861dc80e08a8f)) (q (w 0x4ea1dcc07114a5 0x982322c0610086 0xe7c3a0469997d2 0x1484221439f8bd6) (w 0x113c2ef81f68d3b 0x1d0617f86e683ef 0x9c2366c3ff0d99 0x190434b811716c6)))) (q (q (q (w 0xd0412686910c96 0x26540b54117868a 0x6d434e416582ca 0x192e282865a84e3) (w 0x269234bc5d51679 0xa04107469d894a 0xe641d748db859e 0x24262cf83cc875f)) (q (w 0x1eda01ac3790069 0x26b438b47b781ee 0x261a495c5231496 0x25a6145818501ae) (w 0x21fc4b184030c25 0x8c0698043117e 0x261c58984e10d6e 0xa2c4a283410562))) (q (q (w 0xc2c19389690bea 0x119c01587c892d3 0x6643db8ac10292 0x1f260c08b148f6f) (w 0xe4e4aa83930019 0x22745bb89fb08f1 0x23d423344798232 0x227a4aac45909b6)) (q (w 0x26a4b5c9cf12ae 0x175c60b409b87aa 0x261625287e692ff 0x19624cac007020d) (w 0x4b417346598706 0x5f432642e78d62 0x32606482f0935b 0x1fc24e3c2910dcd))))) (q (q (q (q (w 0xb9c3a549db8c5e 0x17ca173c6130e9e 0x27ee2f18ac90b72 0x15be27781190add) (w 0xbc42e984cb0c0d 0x122c26285d28997 0xbb2262c0bf0186 0x15fc00142ed8bd6)) (q (w 0x18ea303cc0b0007 0x2a2525c06900c2 0x112c24340a98322 0x2412529c5e5092e) (w 0x13744d34a9f910e 0x1fc2557c5f510e6 0x2c462468ac58bca 0x1ce255cc0871571))) (q (q (w 0xe9457d473987a2 0x113c077846a95f7 0x2c4258ac5db06da 0x2cc622584950736) (w 0x29343488c510c81 0xd0c52a895f0612 0x197435886750682 0x258c4da874f0d6e)) (q (w 0xcd44ed87df02fa 0x1da401b87ed0fc2 0x15c2728b310212 0x112c3f28495158a) (w 0x118c2eb87f0949b 0x29343f9899f06ce 0x1f9424a8ac500ae 0x49c58840578896)))) (q (q (q (w 0x1254225839b00ae 0x3dc49040578fca 0x18b44aa87ea9243 0x112c24c87f10bae) (w 0x118c39c837c8933 0x183c2eb844b15ce 0x404602499f8c5a 0x136c3c48467149b)) (q (w 0x112c4cf83ad00ae 0x15e31687eb0bae 0x30924cfc5d71221 0x2c244cf8a4d15ca) (w 0x12642258057163e 0x2fc1a840578bae 0x267e5298b1f1612 0x8cc08580690cd1))) (q (q (w 0x26b45358137027a 0x1b04333867514aa 0x1854526874f006e 0x136c267832d0f12) (w 0x1a9c4cf80cd09ca 0x15c2d987e515ce 0x112c3d087ed0fc2 0x18b43f581910bea)) (q (w 0x276c3ef84990ed2 0x15e12a8690806f 0x1332085c00f1329 0x1fc2060c4630182) (w 0x63c5944037806e 0xdc24b87f08467 0x12662eb87aa806f 0x125c573899f0d4d)))))))))) (q (q (q (q (q (q (w 0x120431146698896 0x2a9c233447f88fe 0x2cc0ca809c8903 0x22a44d4409d815e) (w 0x3cc04d46238e1a 0xdea04dc1990012 0x1a5a016c02d07de 0x8241068559077e)) (q (w 0x18e2106c5e30a46 0x13bc1fd43bf81b2 0x18e6229812887f7 0x89c1e884070bed) (w 0x2494113c277150a 0xecc4b38ac90b9e 0xd8a1d9c5e305aa 0x10342c545f78042))) (q (q (w 0x11544a6440d874e 0x1da62ee8ac68b17 0x153e4d6817d0a9d 0x1e262ed8c0b0a69) (w 0x1eae1a8834f0791 0x19f61c8867d16fd 0x1e3c2aa81e511e5 0x7240188b1b15f2)) (q (w 0x1e3e16985230bba 0x6b418285df0f41 0x1e862ed8ade835b 0xf8428b84cf0349) (w 0x1f7e26c8904834b 0x1f861638b7f0591 0xc2419f82350c19 0x222c12b8a948fcb)))) (q (q (q (w 0x4644d082ca84af 0x179434e47ed887e 0x24ae29f892a8d3b 0x315a4a6c5db1861) (w 0x129c4744995820a 0x26862f1855291d3 0x260a228c4511109 0x12b402048858baa)) (q (w 0xebe24d83ae8083 0x3022490c4ab1241 0x40401a49a98bae 0x19f6023867c806b) (w 0x112393c5690e4d 0xf7462540458516 0x272e07e89ca935b 0xee21c2c3850839))) (q (q (w 0x157c13843b98ac2 0x43e067810e84e3 0x151a20ec11917b1 0x96c0524547822a) (w 0x236a12dc0b5015a 0x1da40e483110066 0xa2c5ee43118a46 0xda400148db8232)) (q (w 0x203e184880e8007 0x171c4c582590aa9 0x7245cf42598bce 0x171e29185dd1692) (w 0x14dc0158599042d 0x2d240e485c70f1e 0xb4c18885230bba 0x204c1b489ac85a7))))) (q (q (q (q (w 0x2832188c3af05da 0x176456c45998442 0x29aa3c7c5e505aa 0xd7a409c9cf11de) (w 0x23be09e813b022a 0x184321835f1435 0x231a1afc8ef00d2 0x49c39748c7861e)) (q (w 0xe8c62348ef824a 0x178c29188850026 0x8400e8442910b 0x2dcc4b281ff07b2) (w 0x6d4290828b03b6 0xc9c52b8872803b 0x3bc59b4443830a 0x2b7436684749317))) (q (q (w 0xb545d446cd8232 0x276e316883c935b 0x283603380db0271 0x16ac15f87e50dcd) (w 0x147215fc2930522 0x1a0a214c4290a0e 0xafc16546e7865a 0xafe0008327058e)) (q (w 0x2a1a50dc2090795 0x1c45f94a4d8e1a 0x2a1e0ed89e694af 0x24645b080d90089) (w 0x1ab438c86850d52 0x227a356c2c9008b 0x1514473471983b6 0x1ac43608864913f)))) (q (q (q (w 0x199c38483fa90cb 0x25c5ae43fb8cba 0x4e40fa88fc958b 0x264437d86670c9e) (w 0x10fc08c80dd111e 0x9bc4a441f58516 0x44e0898892911f 0x22ea563c5bb15e5)) (q (w 0x22ee24f812508a6 0x2b6609b8c350279 0xfc612383f10b05 0x299a12bc4ef04ad) (w 0x17fc4cb4a67873a 0x189445987f28bff 0x2bce277857095bf 0x2be617e82911625))) (q (q (w 0x228444e82ab058d 0x2c261ba84648557 0x1a4213cc27f04f1 0x2241b54b118bc2) (w 0x2abe45f8aae86d7 0xdae0068aa506d5 0x18943f9803705e5 0x119a01bc62d0fd6)) (q (w 0xd92179c44b133e 0x1fae184826b11a6 0xde01b8adf0fd1 0x1bb23f4c32701c9) (w 0xdc3f846ed89b6 0x1fc620b8516806f 0x2812079c0f31801 0x92428a4247848e)))))) (q (q (q (q (w 0x1340f745158e4e 0x87426e8b8083df 0xea620883a8843b 0xbd21c9c3dd0725) (w 0x175c24047f38c0a 0x1144412801291a7 0x267e2918768904b 0x177c50087a50565)) (q (w 0x46c08f80e28f4b 0xac44c38b130046 0xdf2071c3250516 0x175c233846b095a) (w 0x13bc45a8b12940b 0x29a245ac19115de 0x222c3098aad0806 0x1a6c32788bf0e86))) (q (q (w 0x193c43289649117 0x28762868a1c90cb 0xda552c12715f5 0xa4c4e345cb8b96) (w 0x119c2268202938f 0x80e2ef810311f2 0x9ca56fc5450f09 0x22843fb4aef80d6)) (q (w 0x76c3564afb8d36 0x195c1728aee8d5b 0x740ff8567046a 0x1a1c0fe8b73008a) (w 0x76c14581b50abe 0xa2c0228b6c85cb 0x100432e8988808b 0x1fda577c4ef0232)))) (w 0x298c4634a3f947e 0x35e088828b01ae 0x1f443e784490f99 0x14c7))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,67),(1,1099005318041018569),(2,207993875794555023565875363844),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,64986994743195018181247073),(14,38387232159458098866987049),(18,108202661339683947062591529),(19,128450877253388956818538501),(20,828759099802173573),(22,116561655931021),(23,1031448573979041925),(24,73752924623208216073109653),(25,1040433780048076967),(26,69218862224589580804358277),(27,1474612),(28,3468379734760782635015),(31,10551960982613844508679),(32,9187509990133973196998),(34,3800484176834949619737),(43,14905469169393964777511),(57,17613731421256547063769279142847102980),(73,129757741752483),(77,1013422626637553797),(78,4219246330294658315468693994274948),(80,31132238211055851418157078),(84,262472607989657015175258251281),(92,12886237208),(96,340322912878047118435229522254512094617734),(100,74357940935338842264133787),(101,63475284052849770200481939),(106,269899643688726556959907684358),(107,29139205857305),(112,139649050722388),(113,25389840558881911758618648),(114,11806353092076257116189),(115,8264848494286016135264),(121,65287897924442826694860933),(124,65288783476248604302254213),(125,117111478493317),(133,810733705035423879),(135,3209972179399069605907),(137,3468379737510031597588),(139,239478005721006349672821270983615739864671376789094404),(149,1396172512890789910),(150,3449191),(151,14362534021),(170,10940022939),(171,1071983720075550921),(173,1121498022511059009),(175,1108012516289085603),(176,1441187619047448597),(178,58035080944075843199729804),(182,10551758312384275628054),(183,262463237744553761983627837444),(189,105562780213273),(207,8302034751047790174353),(209,8412530502476195242009),(210,58488181990143065556479070402932736032),(211,515045322516465976012119834758),(213,734167012603887640),(214,117108927635517),(217,12986944728737795022865),(219,11474338740140002156585),(222,7221260807318735326679160785797124),(223,1335320),(224,6004316231099598000573751083728900),(226,1099004218327802025),(232,4685936918815998222361),(233,1026915284316102788),(240,589386673847065438610858665177498918436904),(245,1121523314164293729),(246,126455112851590),(247,126455515504777),(250,3468379745757778223129),(251,972894630655205523),(252,314468205850118609733897420808),(254,4685936921012739637289),(256,6308091860250353609142682482032660),(257,534854479872142645218675761216),(259,101716705206406),(261,2150158270771006118245676865765422),(262,75264155698207547941265545),(270,33551602663463482494042171),(271,1806001728584532012),(273,9002970480256356737076),(274,262470492037476332793661726766),(275,40878588655869047007023972055757717673),(276,7933036810931807658129),(278,102266259734690),(281,10330613570575056158737),(283,13134550210374361653293),(285,240186664672854735527751106568),(290,8449559153044570308740),(291,130302598029444),(299,1720444883154165807),(300,77078282337941328869294242),(301,62871743399174749788635270),(302,9371905355680884703329),(304,9076838540037124849798),(312,31133566403653505653219348),(313,32038895664264827462058000),(314,8449478080004202184840),(316,102266460979345),(317,1040432680737775752),(323,76774759421743597827555380),(338,3210012724991264759828),(340,62870046267194771252543621),(341,1860034479557951510),(342,26296350424617603303677960),(344,2398355981899552555040),(345,846777897163456660),(350,267426484283635819374929559620),(351,7708108024709214375021671574847492),(352,571978045544669192),(353,2398355979149968146454),(361,571997516975338931219116343449),(364,101715093749800),(366,134155788198051),(370,38387195256942410758168601),(371,38387896273771601955635238),(372,124826092160020613624643610),(374,127008962699471),(375,29319919505397767626555414),(376,9076897086833086128283),(377,616567892230443133737769386116),(380,628949409239668492462915649722),(381,76774168810668620150808601),(384,96725429056282854917668884),(387,1022576859608056048776135254020),(392,1040457423105220809),(396,105565801316527),(399,175926223003680),(400,1720444884026400827),(404,175926222905361),(408,210015244501051),(411,1720444884026638383),(412,17047224511),(413,9187451443338951557268),(419,262470492295739760873408970758),(420,262474421489161483201370275844),(421,1040455773166575782),(422,118211795656857),(423,887298196832829572),(424,896305396087570564),(425,950348591616016516),(426,124804368744580),(428,1121523315975774305),(429,32519615815150316170870776291770212797987491790892),(431,123622995615123215392964633),(432,12101532540046194319368),(433,11953868503918762827780),(434,1711434935388610605),(437,8043753306920064458885),(440,9003051565391755419781),(445,954875284611965060),(446,1026932878649892996),(447,1026937276696404100),(448,1026937276964839556),(450,3579060206902842753046),(456,12027736546106405347334),(457,8043748803320638677191),(463,8523409190731657134287),(467,963883583378350214),(468,126457260597391),(469,69521204585161854402232454),(471,1040455223410761924),(473,338960786671930494340168389144995450560609),(474,38387195238940657974779945),(476,10920936402532599889945),(477,122406174390860263425384454),(479,14499438108649850052614),(482,8449622213886123122823),(487,15053020595190753755202),(489,923326993851793540),(491,4685864846377076596744),(492,11400551763843016368132),(493,136900472979496),(494,119860593524899),(496,1585320401457225760),(498,11363649242107861958661),(502,3210116313280722411545),(504,15906668685),(509,10367642179909597126688),(510,572013784034779161),(512,1860038328989302806),(518,631424986976031819071848169606),(526,3468379719917845553172),(529,262472305868950137102397882384),(532,8302007728900203085969),(539,8302034751047320445073),(544,1265559329550417945),(545,38387896273750158592942105),(546,1540282755714834454),(548,436896998315434009),(552,9076811514592278274183),(555,314465182133603519358027825172),(557,1819512526996881452),(562,118761551593620),(564,1844845561750659186696),(566,170428463489046),(568,767597181818255697933941399602),(569,4685864854624353722433),(572,124830667713750492433276953),(573,1121514519010713753),(575,77078245444445487419154622),(576,9002970490149544837144),(580,999917878962077846),(583,1013428127551529110),(588,1121513419298119876),(603,1121531562246447257),(604,292768064196575254),(608,20937430271891785886033951411335774216),(610,4990076945549871644891738849583251),(612,38387896273771601955954735),(613,76775866442615785679896731),(625,262472305868963647901279993884),(628,119688342092277903713206338),(637,188022595969049),(639,115464222261428487545389103),(650,40878588655868440846612844506568409132),(658,15436906723),(660,170428463538214),(664,238048629800985),(665,8781681617762845589669),(668,129757741613220),(670,572024229797994543),(675,3800358069446904061959),(676,13208422760010325221414),(677,3837386685926659637273),(679,4685765755087962161160),(683,130857387475110),(685,10330568534579856220180),(690,1112492474403037348),(693,229260254863442),(694,18135842811238431282331656),(695,572010484828979225),(696,572008835561562137),(697,69952773394358380187920401386791182358),(698,9076770979996205637767),(702,1639370194458083372),(704,106114147401768),(705,130307430383788),(709,74357940935341589365407891),(710,1648386740299874350),(716,105565801275548),(723,227055661408321),(729,125908511531209),(734,6936804533563372576901),(739,69823915646403678127333508),(741,77078282130749906077515828),(752,14942245541958624911366),(759,1035941177416278183),(763,11953868503918762827785),(764,208914457518133),(765,1720444883154198590),(767,250090185097818263062808174617),(771,73752998423698609201070285),(776,14093884496543895789647),(780,1040453574143418569),(781,9408938487307757568178),(782,9187433413538822389784),(783,73752444949300110031093908),(785,15385071003414905258044),(794,1751936540138848260),(795,2398355985746635202568),(796,968389928563171462),(797,1787965337157812228),(798,7859209291242790887558),(799,32038674262801896899411984),(800,1823994134176776196),(801,1842008532686258180),(802,10330505465492771381255),(803,229256362557500),(804,11363649245956354228265),(805,9076811514592278274198),(806,1441221704109391904),(807,3547445),(808,15089733919008555704326),(809,11806353092076257058841),(810,9003024536098215444676),(811,1396185707030372393),(812,13208765030283403345961),(813,9076798003793396162710),(816,3449113),(818,3514649),(819,3547417),(820,1121518367436087458),(822,3318043),(823,3350811),(824,3383583),(825,3514655),(826,3547423),(830,30830486416546752706707495),(833,38387896201692564689485856),(834,3481897),(835,486445391383273513),(836,4503229787095005882048728666259588),(837,14499618272979467206722),(838,1783483730447679532),(839,14942340130748496445506),(840,1819512527466643500),(841,1842030525603495980),(842,4685909891719535009817),(843,1121523316177797284),(844,9076838540037124849815),(846,136903627546777),(847,3121461),(850,15053020592441974685762),(851,136903627808916),(853,972894631594852533),(854,31133566336097861371109398),(856,3547447),(857,1878068121400131634),(858,756685010740740136),(864,3547457),(865,210015244632126),(867,170430141087763),(868,139652338819167),(870,56826647007790112698964401252653539334),(871,125908377215139),(872,30831113605845255811284996),(875,3449161),(876,3481929),(878,16644276321),(879,1026900988382969956),(880,14610298737421724516418),(881,900800198816596040),(882,954843394345042004),(883,4686022485558174384160),(885,139654620438613),(886,29319661156396895972884505),(887,423374100778622995),(888,19647258394216945212899336),(890,3449175),(891,31133566520765789206003734),(892,3514711),(894,1040455773166313607),(895,864771401797632064),(897,292754868647698440),(898,3514721),(899,1143994578694602878),(902,3416421),(903,3121509),(904,3481957),(906,8523395679381877997718),(907,1121527164602982598),(908,1396185710386143273),(909,1031441426146336915),(910,32947139744644019507281964),(913,963850593599782998),(914,8523368657784785150088),(915,4095636594410358423596),(916,1035908187637710950),(917,1121513417351659673),(918,684627416702812184),(919,1008886589873487968),(920,479170743894688357843134381201371561295904),(921,69292256797301140698157940413340917796),(922,1040455222470844551),(923,8449581680390435315848),(924,139653010940109),(926,846763051944345621),(927,136354073264332),(928,2150098844510337037310529657520132),(930,3137845),(931,1031448023216103557),(940,38387195184885917037273136),(942,26296534932603932594405401),(948,125909249466541),(950,1099009716087701668),(951,3800452665382795747381),(959,30528587061584315375886356),(962,12618144956902162350105),(964,8707894651365021622478),(966,604180331256179953477579325604),(967,1121514518205604009),(975,7859258839086304116833),(976,75566940564456010818404530),(978,69219010019235597269770404),(979,9187519004479382159494),(980,572010483352510502),(981,65289410579971019784634500),(982,7859141737249454235781),(984,1540340480276619286),(986,1121513419298078873),(987,4949465081598539405483612038176916),(988,4685968444013389815833),(989,1026930679424852100),(991,19647332235236435579551764),(993,6198795141428650868776),(996,1441187619047546897),(1004,126034243319974085320417305),(1007,262472608100391523362531557420),(1008,93702598165043754723098630),(1009,65289669010057028514799751),(1010,14020966714974589665325),(1011,9187577554024525013145),(1012,11806488217657465602077),(1013,4501460453284643151904),(1014,3210116313280856506393),(1015,15089828501747556081668),(1016,12986944728737727979552),(1017,8080529691580627828890),(1019,170432825565209),(1027,12618969110132251762695),(1030,262474118076930293647676858374),(1031,1441187617906565137),(1032,999917878961578119),(1033,572004985794428953),(1035,210023768588385),(1037,1031443076219117701),(1038,421967749342159459622477478531062644752388),(1039,981901280825409620),(1040,767607451451925758543548063766),(1041,69823657410009289765077124),(1042,74357239914028594649202823),(1044,136349240836228),(1046,118761551470739),(1053,170435509993494),(1061,9187577545777986601108),(1068,1787976885251268612),(1074,15975173135897138208809),(1077,10920940888539839766533),(1080,972891882211803271),(1081,1720444884832075841),(1085,140203236565190),(1087,262466865185996300688509943812),(1089,170978420686877),(1090,9187519006129992007815),(1091,12618036870511105556559),(1092,2892057),(1093,3445638016888254230859873498492499922640085036),(1094,25636626526),(1095,257511175503508768520681955336),(1096,97020982960991158001016894),(1097,28412966809682178847457300),(1098,28412966809682178847457288),(1099,436896997308571656),(1100,1387155418501259289),(1101,9408956488511255027847),(1102,3383639),(1103,7748727257969004527485739950465046),(1104,3383607),(1105,154485544763414),(1106,46733606690841),(1107,25636626529),(1108,3416445),(1109,7564052382712138514580),(1110,3210116313278843133972),(1111,124808865546388),(1112,986405429537317012),(1113,1040471),(1114,314466089639638481471992438806),(1115,3579060207452397240342),(1116,69824827408437),(1117,1148541614467260563),(1118,136899399237656),(1119,3383679),(1120,73751411787513494880026761),(1121,8523538517),(1122,7969952822025367494789),(1123,1387137825643929625),(1124,140203236565158),(1125,977386677893398592),(1126,119302649348120),(1127,119303454654488),(1128,972894631594729625),(1129,9187437930886640353304),(1130,1724931989905735712),(1131,274854729019115366590001463342),(1132,101715093651496),(1133,609138438938087789090121883673),(1134,1126035163149123747),(1135,1589806406750928928),(1136,250083535267882063511752671273),(1137,8523368657784919367830),(1138,101709120864280),(1139,115465033918161135642271766),(1140,9003024534998502449353),(1141,1441187618913329169),(1142,1720444884831944769),(1143,8265109703064537825376),(1144,2629943),(1145,851279847053607069),(1146,689132662241525788),(1147,1112492474403037332),(1148,972894631259349140),(1149,1121526064957112516),(1150,1387155418031357977),(1151,30528586917451534510006291),(1152,972895730502082695),(1153,9371617095063800545304),(1154,262470492037476332793191841836),(1155,9002857885867424587923),(1156,1067471872433094792),(1157,10330505466592283009046),(1158,7933005284632488460420),(1159,9187446933140509212807),(1160,1098997070764351636),(1161,15238051006223510855705),(1162,1261054627055607827),(1163,972890232944377992),(1164,3416373),(1165,25692699239112873404039188),(1166,1724914395571945504),(1167,1071983718800367782),(1168,8301994186211859808392),(1169,3383655),(1170,64382089111547529435299997),(1171,8523224521153614848135),(1172,7859249834636969451655),(1173,1121527164602982526),(1174,154484739457046),(1175,136903559987286),(1176,1121531561441165465),(1177,65289410679057909577621637),(1178,9076770979996205047831),(1179,1396185707835703334),(1180,64987179116064012466552977),(1181,136903559659584),(1182,139654687866976),(1183,1855518784765788192),(1184,136903425425472),(1185,139652204839009),(1186,4685765761686709780512),(1187,65288783422205409042309253),(1188,257511175503540295367743766536),(1189,1031448573777617060),(1190,1031441426750709913),(1191,972890232944361608),(1192,972894631259349128),(1193,85772108308504),(1194,73752444949314401802657844),(1195,3137847),(1196,91817744539698),(1197,1121498024121794712),(1198,4686022485557972975654),(1199,170428463259667),(1200,139654687866944),(1201,210015244501057),(1202,169328817643556),(1203,136903627808952),(1204,4685950412020412317725),(1205,69824827367462),(1206,170428664815654),(1207,170428463489062),(1208,13134545706772720951337),(1209,9187509997278986576008),(1210,95668787273862),(1211,9076811512392852299977),(1212,116558433886232),(1213,2810167),(1214,170432825442329),(1215,1121516718235754692),(1216,3800466176181677662233),(1217,1099004218328064196),(1218,9187577554024457904281),(1219,19647332235247982129446932),(1220,10330613578272711319569),(1221,1098997070629675155),(1222,4501491978483175751712),(1223,1121531561441042585),(1224,3468379744108309430294),(1225,9076811516241478590614),(1226,1031441425005715589),(1227,99135643779503741924089881),(1228,1117002668414541833),(1229,74357940935341591244529842),(1230,9187519004480523280552),(1231,127008962420909),(1232,1121527164602958022),(1233,136902083592256),(1234,1121531561642467481),(1235,314470321470415540720478142508),(1236,9187518997333227937940),(1237,9187519006129790722216),(1238,9187577554024525111465),(1239,3800484180132679155720),(1240,9002839869819446468756),(1241,2695449),(1242,1860056471401144342),(1243,1860056471401144358),(1244,9002857884217016221747),(1245,1144034165945630846),(1246,756683907134595081),(1247,1396172513494769689),(1248,864776896871931929),(1249,9150274191577006022788),(1250,2287567419519688425480),(1251,32038969419713175794016260),(1252,1441187618107924505),(1253,1121513419297955993),(1254,3210102802481169088534),(1255,210015244443713),(1256,1261030437799796743),(1257,2629913),(1258,19647332181193240051105812),(1259,170428664692761),(1260,250079908047615781915729231880),(1261,15101132872),(1262,1098997070630109205),(1263,1121531561441304760),(1264,1031448573777313925),(1265,1441187619047645213),(1266,14905446628855839596585),(1267,571992889354297352),(1268,8302003217603390636168),(1269,1121531562515169464),(1270,1121523316177813670),(1271,9076811514592278274246),(1272,9076770979995400183955),(1273,900799093062967305),(1274,9187577544126772977817),(1275,1013428676904648840),(1276,1121523316177961144),(1277,9187550532426760912993),(1278,1540347084392816662),(1279,1108012517093875847),(1280,1022420481855627428),(1281,1022418282630906004),(1282,75264044945690460723249284),(1283,15503483006),(1284,8302021240249378193558),(1285,1040457422433755271),(1286,10330559509787341668357),(1287,126455716831366),(1288,8523368653936024158343),(1289,16644841598),(1290,8301827554674377588872),(1291,170430141308966),(1292,1013428676904665224),(1293,65289669010057027776749735),(1294,1148554259388358860),(1295,170429872848918),(1296,9002984002601855918237),(1297,972894631594729605),(1298,124809201172684),(1299,99135643833552435346219033),(1300,1396163716596441095),(1301,1121530462063993028),(1302,614081131044552416204174696464),(1303,68916667739741308687400985),(1304,14130629332913497522198),(1305,25502244924),(1306,534854480019712092008292262036),(1307,136354073288905),(1308,968391031363379357),(1309,7563957791726800871560),(1310,1720444884831576111),(1311,69825498357785),(1312,8523395679932775022793),(1313,170427591024662),(1314,13208337187768912715823),(1315,10330559509787811454981),(1316,107598382910852910686052425),(1317,14647043593583743614985),(1318,126034354072509867188887588),(1319,1071983720276877513),(1320,1098996520874180756),(1321,1121518367436087494),(1322,1441221704109482016),(1323,4685864848026344169497),(1324,108312969494662),(1325,1819512527936544812),(1326,1040449725718405270),(1327,175926222913568),(1328,68916741666351189388239046),(1329,67707742059738265008013337),(1330,968391031027835037),(1331,8523368653936024232071),(1332,269902968788186869195566759980),(1333,1441221704109490201),(1334,2398355975300804935697),(1335,19647332235236435579535368),(1336,1860056472475123774),(1337,38387453479834795660148768),(1338,257515709381282286892631638024),(1339,16644579454),(1340,8523188488507969568903),(1341,7969961828125110313095),(1342,9150490364358582894632),(1343,136903425769556),(1344,292760366608547862),(1345,972888033719361671),(1346,1108012515215138985),(1347,4685936901220724842504),(1348,76775275912547318051971097),(1349,2941239),(1350,197366498344998),(1351,122408425186410819356295234),(1352,609138741169542762574323712134),(1353,1035947774888738918),(1354,210015244632158),(1355,7564011834922329342097),(1356,1585320400450560032),(1357,3800322035702082773000),(1358,3800466168484559396889),(1359,3813571725788089097428966604677465285943738412),(1360,15053020599039849775170),(1361,1396172513696170031),(1362,8523368657784918974599),(1363,119311306506264),(1364,1148538315999994054),(1365,1148554810150936802),(1366,1711434935858372661),(1367,8376949634211279023532264699412524),(1368,12986944728737324933137),(1369,1837528577726857282),(1370,17047683159),(1371,1121515609998917656),(1372,7785431311701242953865),(1373,4990042280206309504225034221305990),(1374,75264118746180302954217619),(1375,7969822186296534294537),(1376,7969822190145161560199),(1377,604183654732200676539210301572),(1378,7416370328338242347144),(1379,950360688592978068),(1380,1121527164602957921),(1381,1099008066954502308),(1382,1121526065091354820),(1383,9076770979996407218326),(1384,1121527164602982497),(1385,139653010145309),(1386,9187518998432739565764),(1387,140203236311206),(1388,1012719580152844817852717539348),(1389,1013428127954018461),(1390,1540278906820018201),(1391,846789374361613980964590247961),(1392,614083548268930287712825688198),(1393,169328817643540),(1394,1098997070630109317),(1395,1121515068766961797),(1396,572010481137696790),(1397,170430141308981),(1398,10330613566177009647636),(1399,38386973832950486069878801),(1400,12618036868861837647879),(1401,572010484829003801),(1402,972894630990553221),(1403,1108012517094449353),(1404,292768064599228438),(1405,169883069751321),(1406,69218825511269061470101669),(1407,1400689311288770625),(1408,8523409190731657060485),(1409,8523368657784315347080),(1410,7969952817077363474565),(1411,9076770979996205965462),(1412,972894631258914949),(1413,9187325324955051303060),(1414,139648446742625),(1415,761198506106298407),(1416,2150145887743171632728846970822662),(1417,2398355985747843219478),(1418,1031441426146369683),(1419,9187518998432538239112),(1420,127007486189734),(1422,1261043631469543432),(1424,756690503667785768),(1425,1720444884026662999),(1426,140204444541154),(1427,9076798001593970114583),(1429,73751264213558706180432020),(1430,1720444883154165825),(1431,972891332455989384),(1433,175926223011865),(1434,968373436022988947),(1436,27717001310),(1437,720662262378037309),(1439,1071983719337238694),(1440,1396185707835727894),(1442,1040449724912705683),(1443,38387453493361538668937248),(1444,1040457421158785193),(1445,1031441426750709908),(1446,1121523315103957145),(1447,1040457422299799716),(1449,8301940153461960220805),(1450,9187577554024458166456),(1451,69825498456124),(1452,69825498456117),(1453,1008926177124515936),(1455,122113314174702019414401056),(1456,11363649242107862130708),(1458,67103352950413652806238343),(1459,119687567288493311217205314),(1460,1022421581635739802),(1461,1396163717401845785),(1462,1396172513494868009),(1463,7748194942240954458372908090081324),(1464,1121522215726686392),(1465,10957937993567776972841),(1466,102266461036706),(1467,1860038328989302809),(1468,6862949995027451101320),(1469,11363649248705133297709),(1470,15385134050510213890067),(1473,4685909891719535009814),(1474,71939609054679744297246728),(1475,11363685274753373192237),(1476,2150158270771006118245676999983148),(1477,589385676195812714953657517110199597547526),(1478,32039670517597259780112388),(1479,828758550046359685),(1480,1108012517094187174),(1481,712789),(1482,17114792000),(1483,16644833365),(1484,1116984526607818884),(1485,15100207189),(1486,136904231075936),(1488,123155772080213),(1489,55617266207344130883035289),(1490,136902620217416),(1491,2150158272886700134584116373004294),(1492,1121530463137759416),(1493,9187455947488468992152),(1494,136899398729752),(1495,123155503554584),(1497,9076870067985174896847),(1498,136904633729126),(1499,15385071003415039746116),(1500,17114792032),(1501,16644030560),(1502,125907840344228),(1503,140204444541157),(1504,74357461319977529968500898),(1505,135805055565988),(1506,9371594577064925274121),(1507,16644841536),(1508,136904230830144),(1509,16710893632),(1510,32039670517597262464794668),(1511,423386198090915860),(1512,391859901187923993),(1515,10330505479785952739345),(1518,609138438938087789090121859094),(1519,1121523316176773159),(1520,1076487319165960318),(1521,1391626030229389320),(1522,1117003218775326857),(1523,1031448572972146821),(1525,38387195256953956435664937),(1526,314465182133603519358027694100),(1527,4685896368825353682976),(1528,8264843959344669401113),(1530,1387137825644060713),(1532,136349642924065),(1533,11806488200064071442464),(1534,702645111263600673),(1535,693309293558915852772340604950),(1537,10331293679543891730452),(1539,9150544413602230616196),(1541,1031444175731146949),(1542,3468379739159299039239),(1543,4685909891719199367190),(1544,10330505479785952755729),(1545,1076480171736342663),(1546,1387164214594281513),(1548,2213847997219260776468),(1549,250093207596798706077256794153),(1551,3210003713942310035476),(1554,6641530511650326749316),(1555,463918595274252313),(1556,1035951066040311847),(1557,8486511133005321936967),(1558,65894242622850078675615876),(1559,2150158270771006118245676664365097),(1561,7859128210505706209304),(1563,864774697848930337),(1564,1010191112170163810792387452994),(1565,25388807397082652290990086),(1566,69823435981517065460711559),(1567,4990044759108739292304481195294855),(1568,29318849481636657039179805),(1570,4686022493254755721241),(1572,1103503968993730758),(1574,9076820523440800456902),(1575,229252201357332),(1576,1261025489527685125),(1577,140203236565127),(1578,73752924587181618950193358),(1580,15053020599039044452418),(1582,135255433986211),(1583,127007083225174),(1584,106115221495971)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749861,get4 s2749861 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749861 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x107258dc5b91339 0xa2c356441d83b6 0x1fdc4ab888c8d5b 0x287e3588a1e8fef) (w 0x2df258fc3970785 0x8842c1428f851e 0x2ca625388f88b07 0x1e4a528c5db14a1)) (q (w 0x2cde26a8b3189b6 0x5a59ec50f0921 0x1284581458b8b16 0xdde1bb800c9607) (w 0x204a5a1c5ab1559 0x17d46224813860a 0x1a7e34f8aac96a3 0x1a4a556cb1b16a9))) (q (q (w 0x1a7c14f4b1b8612 0x16a618285b10b52 0x115a34fcb43053d 0x24643994457865a) (w 0x7ac2464733836a 0x2d560d180369687 0x1efa471c5cd11c5 0x164c1d94b5d82fa)) (q (w 0x40c59582210767 0x18f40a082e096c7 0x1fc61e4b7d809e 0x16925bfc39d05c2) (w 0x27fc38345838b06 0x2e7e26a893c9703 0x199436688070271 0x137426888a1113a)))) (q (q (q (w 0x37444c869b0d46 0x201e182843f0232 0x14dc06488ab15f9 0x165c11688f311f6) (w 0x17642f187690b26 0x166c1e540c98a46 0x27b43d3804d11f7 0x7945c84afd8a46)) (q (w 0x26b62ec89ac9763 0x171c5a4802b12e5 0x83447d45c78a46 0x1bf45b48b7892e7) (w 0x261c3d582f703ce 0xc9435380cd13e2 0x21a419c8183098e 0xdbc20485191376))) (q (q (w 0x1f045818b170796 0x178c4ef82db1016 0x12b44d680370516 0x2e7c427861901c2) (w 0x27c423344c78732 0x131c03f80890e0e 0x178c2eb844b0732 0x131e5cf884f095a)) (q (w 0x1d840c683250eb9 0x21741828783011e 0x26b401b898f098e 0x277c16d880b095a) (w 0x14662f18b9f109e 0xdbc3d585a314f1 0xdaa30cc3cb0792 0xe543d5836f12fe))))) (q (q (q (q (w 0x213c25687c1073a 0x1f0430c8519173e 0x2e7c42784ad01c2 0x2c3c1a2436b8a32) (w 0x246445086b90592 0x1e740c288c70d36 0xc1428c836b1316 0xa2c263885d0232)) (q (w 0xb6c01b87831016 0x175c07089ad131e 0x2e7c42789df095a 0x3ac4ad436b8bc6) (w 0x113c2eb882d08ce 0x1ac13786f0898f 0x12b41b584c680d7 0x2e7c42785e313be))) (q (q (w 0x20c03c8706898f 0x119408282e08107 0xe743d5851981f6 0xb8230cc7c10792) (w 0x1e7423380f70206 0x10944dd8ad3089a 0xe741e583670bae 0x18bc30c836f0f56)) (q (w 0x131c2f189df06d6 0x2e7c42784ad0f82 0x27fc1a946198c5a 0x277c24c85190b9a) (w 0x1f041e084ad0bc6 0x131c30c8b9f109e 0x1aa1e0c62f06d6 0x4640c682bb05ee)))) (q (q (q (w 0x21c2e8878305c2 0xe745be87070676 0x1f0456a83c310ba 0x178c4ef85d701c2) (w 0x1f745cf884f095a 0x1d84317880b06d6 0xf0426386190106 0x199435f89c880d7)) (q (w 0x33408181350f3a 0x63442e81191352 0x12c3c182e114ba 0x1ac1b7870700fa) (w 0x20c3b0826f0782 0x18bc405861900b6 0x277c1b587dd098e 0x1ae5cf884f0bc6))) (q (q (w 0x21a45cf825d109d 0x27644fc886e8107 0x4c4038819105c2 0x202c0f8806b107e) (w 0x2c3219dc0370516 0x20c19d878301ee 0x3344348b9f109e 0x21745a182108107)) (q (w 0x16c084811904ca 0x1ae409e8137068a 0x2b8c35189190cca 0x26b401b80e1060a) (w 0x178c4c787830322 0x20c3ee8b9f109e 0x213c066846108be 0x20e434880b173e)))))) (q (q (q (q (q (w 0xd4c0f389ff0421 0x236c2ce8be106ea 0x1734227844d006e 0x1f0423389ad087a) (w 0x1a9c42e85d701c2 0x178c4c787830106 0x1bc219dcb9f109e 0xdae1328283178a)) (q (w 0x83c02d81d508d1 0xc141b58375842e 0x21a440581910516 0x2e021e0c7830232) (w 0x904019402b8056 0xa5c0158213042e 0x280c15c82b3052a 0x3842f883c1006e))) (q (q (w 0x263c035883f0bae 0xae5cf884f0bc6 0x4640c8830506d5 0x33c11881168067) (w 0x2b8c14e8c51068a 0x228448c86650d6e 0xc7400086a90d5e 0xa2c08c83051626)) (q (w 0xac19d41178322 0x20c353885d0fba 0xb22015cb9f109e 0xab437888a103e6) (w 0x46409d83050cba 0xa2c3c180710322 0x2f845ee41f3806e 0x178c135890507be)))) (q (q (q (w 0x21ba118c87d0002 0x19240ea838313da 0x227448c82c908ee 0xd1435b86b91142) (w 0x133c191831d0462 0x1ac41f83851626 0x60c09083050516 0x11342e6843d006e)) (q (w 0xac0f984b108ce 0x202c43486a710ba 0x175c041806b107e 0x187a118cb9f109e) (w 0x9062eb84b105ae 0x2f845af83df0d1d 0xaec56484cf05ee 0x119c2e885cd089a))) (q (q (w 0x8ec2eb887d0002 0x1c409d86650d7e 0x4640c8806b107e 0x217407082410f06) (w 0xcee5cf884f0d4e 0x2d7c23882f71371 0xf7c437868f132e 0x21f40008be11816)) (q (w 0x198c36c88a106ae 0x197423c86650d7e 0x164408c80710276 0xa5430287a08787) (w 0xf54502899f045a 0x2a442c980070786 0x175c3e085e31592 0x20fc038823b03e2))))) (q (q (q (q (w 0x1e0c08c819100d6 0x1a9c42e80e10482 0x2e7c427833b08ba 0x2d7c1b0868e8677) (w 0xaec43782f70ac6 0x419d85cf0a46 0x1b6411d85d710fa 0x4ec33286bf0cc6)) (q (w 0x644035883f00e2 0x38412087830232 0x2e7c42786a710ba 0x8ec27384448477) (w 0x46409d865d113a 0x9043c180710322 0x1a9c42e802b0462 0x38442788690106))) (q (q (w 0x202c035883f173e 0x2ea2015c62f0c5a 0x175c515408385b6 0x69428987308463) (w 0x199c0dc86bf0e12 0x16c09d82ad0cca 0xc8c18e81d50422 0xc140198b6b0592)) (q (w 0xce01b828b022e 0xac5cf8231109d 0x7c44d68032822f 0x1a5c437887d0002) (w 0x6445cf80e10056 0x21a4035883f0232 0xce08b885d0c5a 0x1f740f9829b050d)))) (q (q (q (w 0x21a45cf802b0066 0x20fc08b885d0c5a 0xce4b0813100d6 0xc143ee828b1835) (w 0x25845a682d7006e 0x213c2eb87e710ba 0x21bc08b862d10d2 0x2e7c01580e10d2e)) (q (w 0x7ca019c0330f06 0x25843ee883f04ba 0xcc25884a910d2 0x45c42e884f00d6) (w 0x2b1c235423b973e 0x8ec317880b03e6 0x1ac41f85d70fba 0x45c42e80e10056))) (q (q (w 0x12c425488690be2 0xae5cf884f0066 0xa2414a8b7506e9 0xdac0f3820e83e7) (w 0x1eb417b80f10e0e 0x1f040f982b50572 0xcf40c883c1006e 0x384035883f0bae)) (q (w 0x46425488690be2 0x213c01984b10f06 0xac08b885d173e 0xf4366402b92c2) (w 0xf6312802a8067 0x2be2035cb090019 0x7243d24117863a 0x136c5b1876283e7))))))) (q (q (q (q (q (q (w 0x12a43bb87650a4e 0x8ee3b985d71752 0x148c56881c90ed9 0x1ddc11d87790483) (w 0x1dcc2eb8ba90952 0xcfc12581e08477 0x10c08e86c11716 0x2cb43d48c0f0e9e)) (q (w 0x18bc015876b064e 0x8ec01b828b0c4a 0x2ea43ba84a90eee 0x7c4000853f12ce) (w 0x7863b985d70efa 0xc143128b570055 0xb5412ec0370477 0x38a143c1f111ca))) (q (q (w 0x1dda071c3050306 0xb7c143831d8c5a 0x18b45ac8842850f 0xa1c18281e1131e) (w 0x8c320433b8bc6 0xa7c5bd8a5b0246 0x25bc16486c7053a 0xa2c00086b10c9e)) (q (w 0xcee19d803c8047 0x2cac1108593044d 0xa1c26d88f50f26 0xeb455b846f0bb2) (w 0x12dc42189ad119a 0x178c19d80370ee6 0xcf405c877305a6 0xdc4d688cd075a)))) (q (q (q (w 0x173c5c842278676 0x40c59582b703ca 0x78417b830b0ec6 0xdc2ec8227131e) (w 0x78614385e30676 0x2502113c7b113d9 0x263c5d6428783c2 0x7862f181e1050e)) (q (w 0x214431288c30055 0x2c4a143c1e10c5a 0x13540f042d3864a 0x2eba143c2870677) (w 0xa1c34e89ad093a 0x255c5a0436183c2 0x123427281090c2e 0x21ca1b5c327090e))) (q (q (w 0x8ec3bb4375917e 0x8ee1b080370c5a 0x26142dc8b250055 0x251c477848a8783) (w 0x25743cb817509ca 0xc1426f85f5128a 0x178c564855503aa 0x26142dd85b90516)) (q (w 0xf0419384a505be 0x193c182829c8787 0x208c27286170e9e 0xa40d88351024a) (w 0x16741b58551041e 0xc9c31683c30b0a 0x16e42dd86fd0782 0x8ec16f84a5130a))))) (q (q (q (q (w 0x178c1b080370516 0xcf405c828703c2 0xb3449a888c8053 0x78619a86a90e92) (w 0xcec014862d0ffd 0x271c16540298c5e 0xaa11dc001058e 0x210a143c625066a)) (q (w 0x12c442882cd9186 0x1894015831d094a 0x99c470857c8677 0x1a3c46b871f0432) (w 0x184c25f83e70806 0x1d3c133c60d12c6 0xdc14588650e86 0x178c29f833b134a))) (q (q (w 0x218c143831d0002 0x1ffc2fa80290fa2 0xa1e312802b0c5e 0xcee29f85850a29) (w 0x1a9449b81d70d25 0x21cc3a786b109ba 0x11cc14485cf0676 0x21444678b0b1086)) (q (w 0x1a744d280f5169a 0xbf401b879705ae 0xbdc182830b0612 0x42f185f5050e) (w 0x18bc3ff8863063a 0x189401580290fa2 0x8de11b835a850f 0x1d0c3a78a3304cd)))) (q (q (q (w 0xa2c00085f510ca 0x130c1744267860a 0xba6201872711ae 0xd3a143c62d050d) (w 0x8c457380eb154a 0x1d0218ec44b0d4e 0x1fea1adc001061a 0x22cc3fe436189aa)) (q (w 0x12c4312802b063a 0x2e614380b906c2 0xc7631288b30055 0x2e65d6862f0171) (w 0x234a1e0c51f06b1 0x1dd422584db1866 0x111622684668787 0x99a22ec31d0ee9))) (q (q (w 0x27fc5084267864e 0x11a626a8ab688c3 0x178c4d28287063a 0x99c015446b88ba) (w 0x11ac01b853f164a 0xc743e788530a46 0x2692235c0b90052 0x11a614385e308d2)) (q (w 0xdc14581b50561 0xa1c192818308d2 0xa43e7846b08ba 0x3dc3c340298172) (w 0xa618e80288563 0x12342ab81091075 0x13541e1877288bb 0x1284471899c8787)))))) (q (q (q (q (q (w 0x29545fd872688d3 0x11bc34e83c288d7 0xa1c12e82870052 0x10bc1e640298172) (w 0x97657983608173 0x17cc1688029007a 0xa1e01b85e30bb2 0xc2c9858b0459)) (q (w 0x1e9c14b840f133e 0x1ebc2ec85e30e46 0x2bf21e1c52317ce 0x68c56883c3073a) (w 0x26b401482870f9e 0x2bf438b4287806e 0xf3631688508787 0xafa1e1c3c314c1))) (q (q (w 0x1cec32e86b1141a 0x2b7415586fb0d6e 0xafe21f83270232 0xf34015862d0599) (w 0x1172143c625050e 0xf0c3a7859b0d62 0x1394015873912c6 0x26742e68487064a)) (q (w 0x18943ff85e30732 0xf0e26a87cc859b 0x11bc014842f8346 0xb3222ec9ad1356) (w 0x26b4143845d0c5a 0x178c2ec85f305a2 0xc2c2214287806e 0xe744ff83c8859b)))) (q (q (q (w 0x11c60068c2c88bb 0x1cbc3918695140d 0x11e61c183510dfe 0x4a245c4ef0079) (w 0x2c6400944b1884a 0xac1938a6c896f 0x2a0c014875b0c4a 0xd3c066839d0fa2)) (q (w 0x11344bf88c508ce 0xb443ff87b3105a 0x26b42f185d90be6 0x1aac1b384b68987) (w 0x130c2f185590b9a 0xf2c48b84b0896f 0x12c626184b7009a 0x1e9c39785cd1189))) (q (q (w 0x12c641689ad0962 0x12c225bc36f0a31 0x12dc416872f073a 0x178c2ec85f305a2) (w 0x136c3c544b1935a 0xb4421282030987 0x80e2f185d90be6 0x1974263c9130079)) (q (w 0x4640668aed09cf 0x304c2a945138052 0x119c23285cd089a 0xa428981a28a2b) (w 0x144c26d87868a27 0x14541578103169e 0x17642f989ad0406 0x1ee401e42038bc6))))) (q (q (q (q (w 0x146601487cf0a27 0xa428c85130345 0x2622289c585135a 0x1f143aa87fd09ce) (w 0x13423485570a26 0x10453383cb0096 0xb444d680290406 0x12c42f185d90be6)) (q (w 0x1041aa87a68083 0x17cc16884b7105a 0x1064d685e30bb2 0x1041cc839d08f1) (w 0xa1c316882d096e 0xa42f185f305a2 0x10601b89ad0bb2 0x11bc2cb80930345))) (q (q (w 0xd440f5815f0aaa 0x178c39786b506aa 0x217a0f5c9ad0052 0x1f4441988510bfe) (w 0xde42078ac90407 0x112c23283a706ae 0x288c082843d0b9a 0x26b4014838303d6)) (q (w 0x173413041eb905a 0x7ac4d685e31446 0xa1c1aa8260850f 0x20b44d685e303d6) (w 0xa1e310873883d7 0xc74428437986fa 0x242c57987f8863b 0xf408c89130cba)))) (q (q (q (w 0x27044d68a2f074f 0x178c2ec85f305a2 0x2bcc01e440f8052 0x103c258c7c508d3) (w 0x178c2ec85f305a2 0x103e4d68029145e 0xe142678b890151 0x1f143e58753022e)) (q (w 0x2a608c80010fae 0x8fc11780af074e 0x5ac15d817503a6 0xf7c0f4805111e6) (w 0xdf41f7855913fe 0x119428a85d10b9a 0x28bc207810308ce 0x444d68029063a))) (q (q (w 0x17cc16881eb000e 0x155a1bec5d90bc6 0x294c2ba823106f2 0x1c2f1837d0896) (w 0xabc3b6437983d6 0x178c2ec85f308ce 0x302c442437d8a46 0xabc34b44b78b22)) (q (w 0x113425b44e788ca 0x7ac1bc871706fa 0x27e460584e686f3 0x4ec4f980a889cf) (w 0x8fc0ba822f015e 0x46415d816b03a6 0x2a45c888f28153 0x14c00885e3081e)))))))) (q (q (q (q (q (q (q (w 0xf7c2e68059009e 0xb4400983ef07d2 0x1c2e8845f1586 0x2b7437d86670bb2) (w 0x139c1ab8203145e 0x7ac1d283a3089a 0x26b421e83790706 0x11042ad40a98052)) (q (w 0x103c3e8883310a2 0x2a423280cd0206 0xa421e844d09ce 0xe941d18383135a) (w 0x265a054c1eb06f2 0x214442f855b1366 0xa420787d11066 0xde41d28383135a))) (q (q (w 0x334355835703d6 0x176405484670206 0x148c1be85548407 0xde402c80a90406) (w 0x1ff2054c5e303d6 0x7ae2fa8795059a 0x1f12101c3a50aad 0x18b4054422f9642)) (q (w 0x2142054c041006e 0x68c3e9423f945e 0x1a6424441a390be 0x73c1bb8696859b) (w 0xe2c27c8ba685a3 0xafc2b8847309ba 0x218c3e887ff0efe 0x974419885f1086)))) (q (q (q (w 0x8fe01b8001047e 0x11aa166cc4d0599 0x1f94439840302fa 0x1b4c36088a9117e) (w 0xe0c4cb86db0daa 0x17d429f84e5059a 0xd7a166c32706ba 0xfdc21183cf031a)) (q (w 0x1b5c2688997144e 0x1d3c3a5866709ba 0x1ffc1ae82cd12c6 0x20cc42188630fa2) (w 0x10bc01480010bc6 0x10411f846f0346 0xa4317862d0152 0xdc312802b135a))) (q (q (w 0x189427b802a8347 0x197419d8374847f 0x153c09d811704d6 0x17d4088817d0a06) (w 0x20cc3e887ff00e2 0x178c317862d047e 0x189401589ad0052 0x44458e423f8a46)) (q (w 0xcee3a78667059b 0x1f443ff807112c6 0xa4317862d1066 0x8fc312802b135a) (w 0x208c084882086bf 0x1d3c35886670a1e 0xc9c0c8861714e6 0x8b44cd83c306c2))))) (q (q (q (q (w 0x2b2c0d481cf054e 0x2b442c285930b2e 0x18b4176823f06be 0xa42f1862f0be6) (w 0x1764312802b135a 0x32211fc99f0a46 0x165c0f58acb055e 0x17cc12e8ad10b0a)) (q (w 0x189401580290c5e 0x8fc2f1815f0bb2 0x2a401b80410346 0x324157803083d7) (w 0x137c1c187970e2e 0x218c3e887ff057e 0x57c0f588511086 0xac0d18523047e))) (q (q (w 0x18bc31686250be6 0x178c4d680410152 0x10601b85d90052 0x1bd41658bdf15b9) (w 0x21cc3a7874b0d62 0x2a60148119064e 0x21cc0548a1f0e9d 0x2a60148119064e)) (q (w 0x10401481311755 0x2a62fa80a88193 0x15541c181d50fd9 0xc9c05485850e2e) (w 0x1ffc4288b250056 0x178c06484b31086 0x2a629180410052 0x24ac2aa81d513cd)))) (q (q (q (w 0x20cc03885230bc6 0x128401b85c70fa2 0x3260148041093a 0xac2fa833b10e5) (w 0x148c0648585164a 0x171c3e8883300e2 0x10424e84a1006e 0x2a424e87ff0052)) (q (w 0x5f401440a98082 0x173459389c48193 0x68e2ab855303aa 0x257c4e88a4702dd) (w 0x1ac43338a5517f6 0x5be19380010d82 0xe0c27285850345 0x1d3c4cb896310e6))) (q (q (w 0xc9c3f5816f0db6 0x324312802b0bea 0x218c2f187d100e2 0x217c250883306ba) (w 0x3260148041093a 0x95412881110585 0x21cc201821d0e4e 0x1d0c3a7836512c6)) (q (w 0x5be19385f50002 0x1d6c46080cd17ad 0x1bf449382150b9e 0x241c2de872f03ce) (w 0x99417b830b0f2e 0x1b0433383430682 0xc9c431853f02de 0xb54312802b02fa)))))) (q (q (q (q (q (w 0xdc2ec80290192 0x127442f84a11066 0x127442187ff0082 0x2142054c0a90082) (w 0x2a631680a91726 0x2a4064c62d1085 0x12a424b831c8153 0x1e32054c0410152)) (q (w 0x2d240e48bc105d6 0x5be291899f03e6 0x12c2054c62f0151 0xa20d1c65d1216) (w 0x18bc0d180a9098e 0x5fc05480290232 0xeca0d1c0290152 0x2cac0af822102de))) (q (q (w 0x40c2ec85e305aa 0xa4098846f0976 0x1041d680a90a22 0x1fca0afc1a3006e) (w 0x8b4226829505e2 0x2a442c984b711e6 0x28bc291899f15a2 0xa42f184970f5e)) (q (w 0x2a402080370bb2 0xbb43078b3c82df 0x8b42ec82951336 0x2b442c98037133e) (w 0x4c425d83a50d32 0x2a428880410052 0x68e29185e3075a 0x2b44de817b0581)))) (q (q (q (w 0x2b6317802902c6 0xbd405685f1056d 0x75402881a30b92 0x4c4f6802d07d2) (w 0xbb41d2888513fe 0x176414a899b11e6 0x4c40af816f0976 0xeb428880410052)) (q (w 0x164c01b899f045a 0x178c29180a915a2 0xd4417880ca805b 0xb4130847d0906) (w 0x8b414a899b05a2 0x267c29185d90bc6 0x5bc25d82ed006e 0x104014813102be))) (q (q (w 0x2b442c983ad0a22 0xdec34b402d8152 0xb400581a905ba 0x57c0b780370bb2) (w 0x2a401b842f075a 0xeb40af816f0052 0x125c1b0402d807a 0x57c31780410ffa)) (q (w 0xbdc31b40518152 0x16c0278355120e 0x2a145d8827b171e 0xb542f185d903ca) (w 0xc9c0148191006e 0xb4312802b00a2 0x79c101404f8152 0x29c2056cac906aa))))) (q (q (q (q (w 0x4f438a865d09ca 0xe9410a805b0096 0x16142ce801903ce 0x3b425d837f015a) (w 0x2cac066810301fe 0x1042ec8131009e 0xdc16a83ad0a22 0x14419380290322)) (q (w 0x2a401686250056 0x2a42ec82408033 0x660168019006e 0xce2016c01308e1) (w 0x6631780190c4a 0x130a027c4db0f29 0x4ec28b83b11706 0x244c277865d0e02))) (q (q (w 0x2cc424b804f0232 0x104312802b09aa 0xa431780191382 0x2bcc41840198152) (w 0x10401484ad092e 0x2102028c0190152 0x20bc3c780ad95e6 0xa4312802b00a2)) (q (w 0x14600c80a9006e 0x210401484690151 0x10400c882f0942 0x10400c862f1196) (w 0x1f2c1d388308197 0x64406584ad092e 0x232c02880290152 0x135402080190c5e)))) (q (q (q (w 0x125c41840198152 0x12844204041895a 0x2d82028c041105e 0x25cc52740a997c6) (w 0x32e4fc83991356 0xb8410689091599 0x4c400c829b0c5e 0x1c5a0afc9f90052)) (q (w 0x162a0b1c3bd0b36 0x11e400a8bc10532 0x57c0b184610796 0xb841068371038a) (w 0x32c317800315ee 0x178c2ea852313f2 0xa400c829b0262 0x46427788928007))) (q (q (w 0x25a2065c04f1382 0x1ffc3cb815f830a 0x3bc065816390c6 0xe0c1cc8467019a) (w 0x18bc22a80290032 0x23ea0b7c6250056 0x5bc4d085590412 0xa4098862f05c2)) (q (w 0x178c2f980190536 0x5ee077844482df 0x24001816f0701 0x115424c4009802e) (w 0x218c40387fe82df 0x1fea0d1c84310a2 0xac26a88410f72 0x183c01e41a98052))))))) (q (q (q (q (q (q (w 0x82458141a98352 0xd640d441c58696 0xb840e281eb8346 0xa6c01481310a7e) (w 0x5bc31783ad0032 0x178c2f980170012 0x26842cd8a608013 0x5bc1cc81ea82df)) (q (w 0x18bc00183ad0a7e 0x12620e2c0290032 0x11e4006836f089a 0x18bc0048399073a) (w 0x1eaa0f9c1c50052 0x15640f38209160a 0xb840e281f318ba 0xa409880090c5e))) (q (q (w 0x178c2f980190536 0x5ba004c5e315ee 0x5be00180090bae 0x64014853f03d5) (w 0x10fc5ee41c5875a 0x2b2442888430232 0xa400c828b0bc6 0x94c01d880c83cf)) (q (w 0x193c236813916c2 0xbfc37d86b10cce 0xfb423b89cd061a 0x210c08c80dd087e) (w 0xa2c428886310be 0x161419e81a88077 0xec224894103ce 0x6400183830732)))) (q (q (q (w 0x21020f3c53f0052 0xec0f381eb89aa 0x175c0b783830732 0xa400c853f0012) (w 0x7ac42840098006 0x4c40f8895a82df 0x79e01480190536 0x64014808314c5)) (q (w 0xf457987fa8107 0x79c04181a30892 0x17cc01480190a7e 0xeb42dc816f0bc6) (w 0x2aa43fb802a8107 0x640148b5b03cf 0x79c40f41f389ca 0x135427280190052))) (q (q (w 0x121c530840903e6 0xc2f180830732 0x256a001c0090b9a 0x10242ab83cb0412) (w 0x6414d81310826 0xe6424385f30052 0x79c51241f38bc6 0xe6424384e503e6)) (q (w 0x173401480190bc6 0x18bc5bf41e78b72 0xa409885e30be6 0x242dc80190536) (w 0x13c579878a83e7 0xd3c0bd816309b6 0xa400c846315ca 0x28940f9862f007a))))) (q (q (q (q (w 0x79c2dc85cd035e 0x1fda001c0090006 0x286a0b1c8510a02 0xb841ca8b19084a) (w 0xa6c01481310c5e 0x178c2dc85f30032 0xaa001c0030012 0x189428740098c42)) (q (w 0x16e40e283991892 0xf442f18ba913be 0x5ee317800307aa 0x6be1a58209162d) (w 0xc2dc85d7038a 0xaa0f3c17b0c5e 0x3bc06180cb0c36 0xe0c2278467019a))) (q (q (w 0x824044855908f2 0x117456481e70052 0x5ec0d781c506ce 0x253c2f180030c5e) (w 0xc0d781c506ce 0x1262061c17b0c5e 0x71600180cb86ce 0x8242ab86210a1d)) (q (w 0x20c1cc8b17090e 0xf442f185cd038a 0x30c0bd800307aa 0x17d457f8b408187) (w 0x2e604780b882f7 0x5ee00c817b0079 0xc9c2c28aab0055 0x1d6c0c68b1302f6)))) (q (q (q (w 0x1ffc1b383050172 0x64145853f0346 0x214408c8003075a 0x2e631780290186) (w 0x16ec624836b0011 0x18bc5d485850ffe 0x2e41cc81af02ae 0x30c00180190bc6)) (q (w 0x82414385568013 0xc1cc8b17090e 0x16e42f185f30b9a 0x32c04140b98012) (w 0xc00485cd0172 0x2ab44ef81a28007 0x4c42f1853f05c2 0xeb400c829b0052))) (q (q (w 0x6a2004c62f0006 0x2ab44ef89fb0b0a 0xc004862f05c2 0x6414d81310bc6) (w 0x1b32001c62d0052 0x12fc431891b07c6 0x7d4224843f1452 0x227445080dd0516)) (q (w 0x2142004c8fd0d36 0xa429f800909aa 0xeb400184a10966 0x17da004c019036a) (w 0x7ec296852b0af2 0x1c4431a82c90d8a 0x1a8402f80671142 0x45b080a90d36)))))) (q (q (q (q (q (w 0x232a041c1b50516 0x15ec52d80b98c5e 0x1b1426c83630a5e 0x2dac51486410c6a) (w 0x1a6c35088a10e22 0x210c0da828b0002 0x36425688490966 0x4642d684470106)) (q (w 0xeb4001800900a2 0x2e2041c0290032 0xa2c041829d060a 0xc0048019036a) (w 0x122c4c84083875a 0x12b442180190516 0x2402881190966 0x20c01483ad0006))) (q (q (w 0x11dc36884748187 0xd6c60a869b113a 0x19c05440cb83b2 0x64405c406781b2) (w 0x30c03380cb11fe 0x210c42481190106 0xa2c29f800900a2 0xc25684b30052)) (q (w 0xa92004c019075a 0x1aa41df86b30c12 0xe4428f82c70d96 0xe0c1ff85590cfa) (w 0x178c29f847708ea 0x641d6828b0002 0x19e014811903aa 0x2b8c0dc82ff1019)))) (q (q (q (w 0x94c33d83bf0542 0x1ac43278b6b0fc2 0x429f80670df6 0x46400480190516) (w 0xf0435940838052 0x1d3401e85f51646 0xec56e86f30df2 0x12cc014828b0a7e)) (q (w 0x6400184a1095a 0x15ac379403b8a4e 0xec02380670106 0x2600480190536) (w 0x128425684b302dd 0x137401940478006 0x37425f856b0272 0x210a019c1190536))) (q (q (w 0x199437c80330916 0xb244c886a90d5e 0x11c08c803b0012 0xa400c828b0a7e) (w 0xeb400184ad0966 0xf457980b88013 0x24023843f1086 0xc25684b30052)) (q (w 0x7541134009875a 0x1d2c35886f50592 0x16142778b230e9e 0x210c4228ad1007a) (w 0x12b425980190516 0xa408c80090006 0x1fe2001c0471726 0x35c00c40098c5e))))) (q (q (q (q (w 0x1ffa019c029030e 0x1894015862f02be 0x64014862d10c6 0x125c57340338066) (w 0x28fc015403b8896 0x18940148019007b 0xd941748872808f 0x19e4b184dd09fe)) (q (w 0x334476874515c5 0xec179846709ca 0xc142eb84970896 0x19a041c5f50032) (w 0x193c35c87490e86 0x210c44c87d90d36 0xac2fa83270106 0xa414580010a7e))) (q (q (w 0x218c3d980031066 0x643ff830510be 0xe317862d0c4a 0x1d0c3f24067977e) (w 0x2464327888b0d72 0x444c84dd09a2 0x20e19385f5060a 0x262c1708a0b069d)) (q (w 0x125c01d89670462 0x19c01580831086 0x1ecc43187970ffe 0x64014829b0262) (w 0xc2ea85270c5e 0xe01980470c5a 0xf2019c3250971 0x18b442880190c4a)))) (q (q (q (w 0x1832001c0030052 0x58a01dc30d170e 0x11bc0148019147e 0x1894316802b0006) (w 0x6616a80368007 0xa62fa83251319 0x261a015c3270971 0xeaa01ec28b064e)) (q (w 0xc5401b404786de 0x2a607b88f880cf 0x2c4205cc79f006d 0x1f6a061c1dd03be) (w 0x10cc05a40cb8c5e 0x37626f878681af 0x2d720abc6290fb9 0x1344557415f8222))) (q (q (w 0x2be409b83090cba 0x1efa0afc17d02be 0xac01b8103045e 0xcf419a80cd0222) (w 0x1f0c182803c82c7 0x1f3406681630ece 0x5e4158876682c7 0x58e3e6816302fa)) (q (w 0x1f120b7cadb006d 0x57a0b1c1630196 0xc3ea8111066a 0x58c06687c70fb6) (w 0x1f6a0afc0cb0f8a 0x2d643e8817b8c5a 0x57c3b380f5006e 0x58c06587c501ba))))))))) (q (q (q (q (q (q (q (q (w 0x13540ab87d08197 0x32c0ab40dd8196 0x40e081803682af 0x57e3e2822f060a) (w 0xc9406681110f7d 0x1f140ab87d10306 0x160406e87cd02be 0x313c3e141638196)) (q (w 0x58c1a087670d72 0x55c3e8818302be 0x1f1419280dd0f9a 0x32e06680cb0b02) (w 0x2a7a06ec4ed0fe1 0xd142d8828d049a 0xa7c18084cf0ca6 0x199448c889d0d7e))) (q (q (w 0x644182865f0cba 0x3d607a803682af 0xf6a0afc4d902ad 0xda0b1c30516ae) (w 0x1a9c1e14187934a 0xa5c01b40cb8196 0x175c46c89f48347 0x175c42541a9806e)) (q (w 0x6440ab813c835f 0x13540d487cc82af 0x6a437687668353 0x18bc3e281830f8e) (w 0x1f3c31787c502c6 0x176c30340cb8196 0x6a618b803682c7 0xda0e1c1c3006d)))) (q (q (q (w 0xad401b41c585ae 0x79e15c803683b3 0xda0f9c2b7006d 0xaec01b40fd81fa) (w 0x7ee159803683eb 0xda083c29b020d 0x3b401b40ff81fe 0x3a6074803681db)) (q (w 0xda078c0f1006d 0x176401b4105820a 0x8262ef80368407 0xda106c5dd006d) (w 0x71c01b421d859e 0x89e14a8036838f 0xda117c313006d 0x73401b41c98392))) (q (q (w 0x73e0e78036839b 0xda11fc29b05c1 0x23cc01b424191a2 0x9464d88036849b) (w 0xda129ca01006d 0x299401b425d9406 0x9ee416803684c3 0xda143c8c5006d)) (q (w 0x28e401b428d924a 0xa5e59a8036852b 0x91214cc29b0631 0xd3401b42458536) (w 0xa963958036853b 0xda07cc0f9006d 0x159401b42a78c7a 0x9d613a8036855f))))) (q (q (q (q (w 0xda158c8f7006d 0x241c01b42b39746 0xade5f38036856b 0x309215cc995006d) (w 0x1a7401b42bb8536 0xb064e58036857f 0xda0b2c29b02c9 0x7dc01b42c38d56)) (q (w 0xb3e458803683ef 0x42a168c769006d 0x2b1c01b410b8536 0xb563d280368537) (w 0xda16bc99f006d 0xc42340379442 0x48401942dd909a 0xb86375885a8067))) (q (q (w 0xba630182270ba5 0x7d2175c49b0e49 0x1eda178c227045e 0xbf458d42f38956) (w 0xc0657a8c0685eb 0xc4e48c88a90d3d 0xc561cd87e3159d 0x3ec07581bf06a1)) (q (w 0x6fc1e943178262 0xc6609880fb01d6 0x1e6c1458afb118d 0x12643c088810602) (w 0xc5418c86290586 0xd9c22588e90b6a 0xc06594849b0856 0x122400a80c1002d)))) (q (q (q (w 0x2b9415d8107091e 0x112c24d85b50b7e 0x126c48040c18602 0x192c1c9848c862b) (w 0x126c4bb88250252 0xf7428284cc8633 0x4a41a7848f02aa 0x4a094c3190b7e)) (q (w 0xe6c24d848f1412 0x18c418a81a082ab 0x121424d84350a3a 0x2b94231812902aa) (w 0x112c24d83190b6a 0x30432d41298602 0x2fc24780170a0a 0xc0424d800f04f6))) (q (q (w 0x4fc4f440bf8252 0x209418b834f159e 0x3ec180844b0936 0x30609881bf01d6) (w 0x118c1a7812702a9 0x3ac0df80c10b6a 0x112c24d813101f6 0x12c50c40c18602)) (q (w 0xc0424d839b02aa 0x126c57a85e51052 0xc6406080bf01de 0x112c06080bf01de) (w 0x1a9c41440bf8602 0x16d4412846506de 0xc0422580bf08ce 0x31c26640c18936)))))) (q (q (q (q (q (w 0x30400b85050cb6 0x119c2da85b712ee 0x112c24d8301017e 0x3062fa8b6e817f) (w 0x3ae09084f10ded 0x17142e881a30631 0x31e06388aa81df 0x4a62da85c503cd)) (q (w 0x50a09fc3691305 0x1f603e84a3024e 0x55614583031625 0x21440d0c1db0f51) (w 0x2154312862d10ba 0x1f3c31787fd0006 0x7fc01089708603 0xc56316885a8043))) (q (q (w 0xc5e0ed832705cd 0xc54428898f03d5 0x25540f5431990b6 0x17b42e185b510a2) (w 0x2d6442d83150632 0xc663fe831510a2 0xc6442e862510b5 0x216c180885b0c5e)) (q (w 0x210455b81ae8603 0x4c426d84d511ea 0x216c0e2831510a2 0x3d40a441af8602) (w 0x2ae425787368603 0xb218cc71b0d9e 0x14d41e483eb080e 0x1734257836d0bb6)))) (q (q (q (w 0x1c6c3678ab9089a 0x14e218cc94d0632 0xbc083431d8b3e 0x118c23285cd089e) (w 0xbe18c836d0bb6 0x4fc03f8b2f0025 0x1734226824506a6 0x1b3c231881b1316)) (q (w 0xbe017836d0bb6 0x9160098425163d 0x7dc36783530585 0x21c219dc36d005e) (w 0xa1a122c245085a 0xcea15bc2b70b9a 0xbc15b836d048a 0xade491854c848b))) (q (q (w 0x11341b6802f0585 0x1134016402f848a 0x7a45c84245889e 0x1e1444f830683d3) (w 0x2274277811916ee 0x1fc13a42c3917e 0xc1e5778a7684eb 0x2bc059819b048d)) (q (w 0xa1403c83c700a6 0x1f6c0ed83070ebe 0xeb446686cf04ea 0x216c253886708b2) (w 0x21d41b68539092a 0xbc2568007169e 0x232c0c886ec80a7 0x11641d688cd00a6))))) (q (q (q (q (w 0x216c2538867104e 0x2e40178495095a 0xbc25384ad10ce 0xc744a585cd06da) (w 0x13c442d405386da 0x12b42538867092a 0x199c5ff4079805e 0x20a401686fb072e)) (q (w 0x10f4227813f08ea 0x176c5a588af059e 0x136c3cd81030232 0x14c1b68079039e) (w 0x129c433849510b6 0x12b422c83ad119a 0x219c466817f005e 0x116401784ad094e))) (q (q (w 0x40c3cd402d875a 0x109412284db1696 0x12b4433802d085a 0x912016c02f094e) (w 0x176c5a588af027e 0x13645b3405386da 0x18c382863b0a2e 0xa8c2b686a300ba)) (q (w 0x10943af8053019a 0x21e441384150872 0x232c0c8810f060a 0x219c22c83ad119a) (w 0x1254256885b094e 0x27f2029c02d005e 0x1a6c5a583c7113a 0xab44b280cd00b6)))) (q (q (q (w 0x216c1b681191832 0x219c4668191092a 0xb418284a7095a 0xeb401784591196) (w 0x18e0d8805380a6 0x1e642d862b1569 0xbc2568063092a 0xeb40bf88cc80c7)) (q (w 0x129c256886708b2 0x13bc20e40af805e 0x21d442d862b1102 0x233405787db019a) (w 0x129c4338459075a 0x252c4578b4f092a 0xbc256836d00c6 0x221c56c83ce8167))) (q (q (w 0x133c26c815f0de6 0x64418283130b52 0x23343ed80b31196 0x21e44138459075a) (w 0x125442d84a710ce 0x12b45a78875005a 0x33429c8577005e 0xdb4031894b115e)) (q (w 0xf3c00f87ee8167 0x1bcc4438157026e 0x16a426784d902be 0x232c02983050626) (w 0x209c22c83ad119a 0x216c253886710f2 0x2d3c43a802d092a 0x14e42bb802f095a))))))) (q (q (q (q (q (q (w 0x18c4a588af019a 0x754496405386da 0x40453e8211026e 0x307c187879b162a) (w 0x14c14081190516 0xb422c83ad119a 0xbc256849510b6 0x18c4a588af019a)) (q (w 0x2bc05981f106da 0x227427788e6805b 0x140c271402f917e 0x7340fa405389fa) (w 0x2be20f81b280c7 0x1f6c0bd80cb0fa1 0x2e624f819e8167 0x29a438e84030641))) (q (q (w 0x13f428183ce8197 0x4fe181803c821f 0x5ee39f80031525 0x2eca0cfc5050e7d) (w 0x1bc44741b38816 0x91e2ae8a48839b 0x43608681150c69 0x14fc08ac4d505b9)) (q (w 0xa162b1873284eb 0xab6281809f02e1 0x1852167c6750e9d 0x18bc43343079462) (w 0x85e10b80b2861f 0x2ca189c06703f5 0x72405942818502 0xc3e318830e8393)))) (q (q (q (w 0xc7607481a303cd 0x2132190cc5f0f55 0x6bc14e833b89aa 0x49c414430f861e) (w 0x18bc1874127824a 0xd162bb83f2861f 0x2c4c35c85ab0c8d 0xb84426434b8682)) (q (w 0xc3e459830e85c3 0x22021a6c8b310d1 0xc3e315862f061e 0xd46318862710d1) (w 0x2af203dc07b0165 0xd562528003024a 0xd6648c89dd15c5 0x2ca179c0f705e5))) (q (q (w 0x2d1419042138426 0x2cfa190c4a308de 0xb442f435b8b26 0xd86201872686bf) (w 0x1dda1b1c00310a9 0x1dda1b5c18302fa 0x1d6a1b7cbfd17e2 0x1dda1b8c7510322)) (q (w 0x1e021bac18d0326 0x26ba1bbc79b030a 0xa2c35682710266 0x9c636f8b55036a) (w 0xde61a7862d0f79 0x1cba1bdc62d1051 0xdf6372837909aa 0x119c0c880cd0079))))) (q (q (q (q (w 0x6438387a3060a 0x1cbc4b386250c5e 0x112c2eb849706f2 0x9c4059438b869e) (w 0xde439783570716 0x1ef41be80030e52 0x20a2138c34f0e46 0x9c40df43918c5e)) (q (w 0x6ac1a74271869e 0xe4e31287c08357 0x1cbc31781d10f45 0x1ca40d5827106f2) (w 0xe4c1a787bd0006 0x1ef20d5c34f0f7a 0x3182138c7c10c4a 0x64401442db85b6))) (q (q (w 0x2cc16d87a3035a 0xc0df87290ac2 0x24c37185770f7a 0xde4397834f0d9e) (w 0x135437240298356 0xa6014837c8127 0x9c20d6c1910065 0x1cba014c34f0052)) (q (w 0xb6c3d18379035a 0xd3c0df838b0e46 0x259c317823e835b 0x6b40598c270e46) (w 0xc0df81310e52 0x6ac1a786cf0dc6 0x88e3178222835b 0x179446e862505f1)))) (q (q (q (w 0x8ae001822b0896 0x642a581db0165 0xe240df80290446 0x1ca42ea822b0e46) (w 0xd3c36786e30006 0x20a41be81ad0356 0x6ae316872e8053 0x3ca0d6c37506e1)) (q (w 0x40403540f3832a 0x4061e8816280d7 0x1c7201bc209006d 0x5f452f41638ace) (w 0x8ae2c484c88447 0x29a2062c0c50989 0xc9c45a423f8ace 0x762af801c84e3))) (q (q (w 0x315216dc5f509fd 0x8d453442f98bb6 0xb7e16f80b2869f 0x2ca13ec27d0165) (w 0x87405941c38386 0xa0e14180b2843b 0x2ca13bc2770165 0x23c059408b8116)) (q (w 0x24604880b2811f 0x2ca042c0850165 0x1fc059407780ee 0x71e0e380b280ff) (w 0x2ca0f1c1e30165 0x72c05941e583ca 0x22604480b28397 0x2ca102c2050165)))))) (q (q (q (q (q (w 0x83c05940198032 0x85610a80b2841f 0x7b2059c2110165 0x7c44ba41ed83e2) (w 0x74e0f881d28423 0x14ea0f8c1f105c5 0x17ca171c20d0392 0x17542f284a505be)) (q (w 0x1fe418c87fa86e3 0x97c10843759002 0xd4c3da809284bf 0x1cbc09881bf0052) (w 0x1c1a049c8290c5a 0x13540d541bf8c4a 0xa411841ab9052 0xa641481ab0dca))) (q (q (w 0x6fa0d5c3910dfd 0x6ac049872d15e6 0xa4391837b0e5e 0x28f431f40299052) (w 0x28520d5c3650127 0xa820dfc283033a 0x7e06c8139003e 0x7d2150c43505d5)) (q (w 0xa0c06b42eb8412 0xd4e317880481af 0xc1bcc62f1005 0xdf613e821686f7) (w 0x9f613e82770459 0x1e00384af008d 0x67a023c0910795 0xdcc29c419f8a0e)))) (q (q (q (w 0x112c32a438b8afe 0xe4e1ea81008723 0xa8c35186651805 0x3343c08809060a) (w 0x12ac61387808547 0x176c1c8885b10ea 0x12a4253883d06e6 0x6c415181c88737)) (q (w 0x15fc3c48539115e 0x216c25583d507a2 0x12a41b985db0722 0x2c2151c39b0c62) (w 0xa8a024c0b50092 0x40c18942a38726 0xb9419380448627 0x51c48780e6808b))) (q (q (w 0x22403f802881cf 0x1fe246891708a6 0x2b3a044c37308c9 0x72c4f041479576) (w 0x46435642e58a46 0xda61b4894e86e7 0x14da1c9c1c90549 0x184a1cdc2170b42)) (q (w 0x112c0a3439d923a 0x85c5078212828f 0xd36312834c8747 0x9ac4f28a5b0a51) (w 0xd361a68866874f 0xcae19585890d85 0x85a1d5c64f1829 0x78c026822d0386))))) (q (q (q (q (w 0xece0f28b908763 0xa2123c70d048d 0x83a1dec747078a 0x3401443b18762) (w 0xa2006c0170026 0x5e03d8013810a 0x85a1a6c34d10a1 0xbc413b83b10026)) (q (w 0x83418e80f50566 0xa2009c1c911b2 0x2e00a800b0022 0x10da008c1c306f9) (w 0x66418040158936 0x12d404888d90387 0x84c02c83a28567 0x76611381d880b3))) (q (q (w 0x84e13b81e50429 0x8b2180c195152d 0x6a403142e985d2 0x94c0184063841a) (w 0x6a6113899a8063 0x43409986770381 0x13740b1410d90d6 0x3340b241338c1a)) (q (w 0x2324629825e82c7 0x94e1458bf48383 0x124212fc8bb0779 0x2ca18ec5ef00aa) (w 0x154025837d8392 0xd2025c3a10922 0x26406b40358396 0xb5c0f282e880ab)))) (q (q (q (w 0x35e00588c90a46 0x72e10d823f0bf1 0x30da10dcc0b14a1 0x2444a8423f8322) (w 0x2f605e814c85d3 0x24121d0c17302e2 0x5ca19bc9a7066e 0x46c31d40bd817a)) (q (w 0x93c33a83a08237 0x162419b8a730e9e 0x161c5a341738432 0x2bb210cc4f3082e) (w 0x1494062424f9146 0x44416940c5801a 0x38c0c883050516 0x1d22071c4d509b6))) (q (q (w 0xcde47682d386b2 0x40617681010e7d 0x259a1acc1951271 0xeac389415b82b6) (w 0x21a42fa83368743 0x175c31284e50c5a 0xc142258669092e 0x115a064c0c90016)) (q (w 0x38c0644337860a 0x20e5f580828193 0x3241d5c8a50eed 0x72c09943bf81c6) (w 0x258c16d85f50a06 0x1adc3a78b9d04a6 0x1ac40db89191152 0x76c4b686a91142)))))))) (q (q (q (q (q (q (w 0xc4308819060a 0x6c452681e0836f 0x5c10a821703aa 0x148441983550aba) (w 0xc430837110be 0x12942f985bb0516 0x24ca0e5c5e505be 0x424477802b02ea)) (q (w 0x9940e5809101ce 0x206431288690eb2 0xc43084a505be 0x137426883bf036e) (w 0x32631680c901c6 0x2c1c2d983670189 0x42c15d8107028e 0x125c3538ae70bae))) (q (q (w 0x1794001844b0462 0x18a44b4884e818b 0x1e4c3b981851092 0xeaa062c0c51086) (w 0x32407180c50c5a 0x18b40ad8842818b 0x39c3168ba081cf 0x31607180c9018a)) (q (w 0x2d4434183e700a5 0x209c43c8bf9065a 0x5642fa83050f02 0x219c50980c501c6) (w 0x1e02029c0e3018a 0x14e0628053114a 0x67c04c8049034d 0x1d7c21d84290172)))) (q (q (q (w 0x1ae419f88eb04ca 0xa64182883d050a 0xcf424f80bf146a 0x3dc24085db10da) (w 0xcb4225846f0262 0x3260cc86291102 0x39e3af81810d05 0x1ac09389210116)) (q (w 0x127c27285070a0a 0xaa035c32d0bea 0x10ec084875f0302 0x324035851d1326) (w 0x18a418285b51102 0x11bc22580f70902 0x1ae0cc849f0262 0x504052822102c9))) (q (q (w 0x26451d80490162 0x9fc0b18336814b 0x2b82058c33d04ca 0x2640588049014a) (w 0xcb409380e7067a 0x220404d84310bea 0x13942838509033e 0x12624f8199060a)) (q (w 0x1adc4508b6d04cd 0x22043af832d0f92 0x12428e86290876 0x152024c49f0332) (w 0x17d419680e70116 0x1394284819f1102 0x35202ac3050332 0x263434180430a06))))) (q (q (q (q (w 0xa2c01e89450056 0x1d7c2fa832d0302 0x1474314843b1102 0x2134182804900aa) (w 0x66424f882700d6 0x314071886700a6 0xddc43c89688057 0x284c062802b0f36)) (q (w 0xf606280e310ce 0xfc30b840510fd 0x1adc33888bf02e2 0x278c06980df02ba) (w 0x13940bc832d17da 0xf4098830310f2 0x314015879b09c2 0x147421d875e807f))) (q (q (w 0xfc4b481750312 0x219c01e849f10f2 0x314015879b01c6 0x38c06288671426) (w 0x1ffc51f876a8057 0x1ffa01ec02b0c5e 0x1263fd803f89aa 0x4dc3058bb70cbd)) (q (w 0x1fe42ae81111832 0x302c006880106ce 0x142c2868357019a 0x19a411886a7047e) (w 0xc40588030092 0xac5d6862f0016 0xd443ff4053807a 0xf6015803d00a6)))) (q (q (q (w 0x14e20b88d50c21 0xf43c08a3f10cd 0xf4015880914ee 0x1562818904807b) (w 0xac40486310079 0x49a01ec03d0c5a 0x49400b406b810a 0xac16c8149028a)) (q (w 0x182c1d04017807a 0x2972052c68712e2 0x205a058c0fb024e 0xbdc399862b0e92) (w 0x2c441e8a350ac6 0x21b400b80a510ea 0x120423285db06ae 0x112c55380f7032e))) (q (q (w 0x135426d884d0f36 0xf4098846f10ce 0x2f1a00bc02b1012 0x1ffa00bc0170056) (w 0xac00b862f09b6 0x1e2c23d8048814b 0x5c317802b014a 0x5e00b862d007a)) (q (w 0xae17f830d0d19 0x93201ec00b0459 0x2c14640a58016 0x31600588228163) (w 0x1a22064c00b054d 0x2c12c40d58016 0x38e005827881bf 0x2432073c00b05e5)))))) (q (q (q (q (w 0x2c00941078016 0x42e005827c8027 0x46a005c00b0761 0xc0c3f4411b823e) (w 0x83c0f78216823f 0xbe4151873e8283 0x5260af8136828f 0xf3c525865102ad)) (q (w 0x55e26784ed16ce 0x7c2a1828f1039 0xa2c16483310076 0x7e54a88a90bea) (w 0x56e11988891561 0x136418683fb1209 0x46460f8137099e 0x5762b7832f0666))) (q (q (w 0x190435786f915e1 0x1a6c01d8691103a 0x36406782c30e76 0xccc27785f50516) (w 0x5220afc56f065e 0x194455041498322 0x2254177841b00ba 0x5c03c4163899e)) (q (w 0x255c32b40799012 0x2a2c095416584ae 0x237c0574025804a 0x15c30b40af8326) (w 0x10c2fe88bf0c82 0x1adc0dd81b901a6 0x4fc5f781550d06 0x62c181811f1882)))) (q (w 0x392021c3270516 0x270a02bc4ef1122 0xcc42d40818102 0x1e40c18079002e) (w 0x34e2ca891e8067 0x1ac43a789cf1425 0x219c00b885b15d6 0x19c0790066))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,67),(1,2040039),(2,207993875794555023565875363844),(3,69521130793681957050974341),(4,136902620020800),(5,56221839806623085169639464),(6,14631420108),(8,828757448319205416),(9,1031410636598706216),(10,8302034750497564631185),(11,1761333),(12,136901613223976),(14,4685936921013209440297),(15,2556488436820567262242249143015854500864697810245170438166),(16,59156649663194098976360092661241380869),(17,1072088114281993257530836820006),(18,31133566358617508976861206),(19,128450877253388956818538501),(20,9798992004),(21,1783483730649063470),(22,15369674953),(23,15237582622516415488022),(24,4949474983909448271591759215239220),(25,2031669),(26,69218862193057785738993704),(27,972894631594532916),(28,3468379734760782635015),(29,14020912671778255814701),(30,12483674284),(31,123158187909184),(32,1121515618521759816),(33,2576128493481046681453919061057565),(34,4685936921012739579929),(35,7969930299079226761256),(36,123159530963008),(37,40878406091895764278397132244477444136),(39,117658213949526),(40,1121515609998917704),(41,314473646016451016044577366048),(42,2576128491667399616550149602787372),(43,2576121064631516120100024168710173),(44,8486398591398317195304),(49,8449410521610939695156),(51,106115556941876),(53,9150553418602596343848),(57,17613731421256547063769279142847102980),(59,79723788034088),(61,84121834545192),(62,7933005263191407755399),(63,609131789255689585358728773672),(64,1116976830026489993),(65,314468810313118498387686400025),(66,84121834528808),(68,1031443076219510932),(69,84122371432488),(71,110510650499112),(72,110511187370024),(73,7748194942241065057763209997778960),(77,1013422626637553797),(78,4219246330294658315468693994274948),(80,31132238211055851418157078),(82,103915527053364),(84,7969952819276588228761),(86,64685353340880398324342809),(87,29319919442339125969518609),(88,7859141735599918260276),(89,792724804889280552),(92,8302034750498034360465),(94,47525620721578902731620967879788421134),(95,123709488275657),(96,945824577209174883543120560172),(97,2150190459327278751536607739977749),(98,8523395679932774531204),(99,61964717119177838510112915),(100,959376132037197876),(101,4259615214474626482376950595803867541219426348),(105,1148544912465666214),(106,549710667369995835210221011076),(107,631423777976501805285156225064),(110,12986944724889437282336),(111,9408970011955728621740),(112,139649050722388),(113,12483698833),(115,9003024534996757225625),(116,84122639949876),(117,3800484196078685069350),(118,86321663205428),(119,68010010372119423100321844),(120,117107988783156),(121,7969700589106730508421),(122,86321931657268),(124,65288783381669163299807284),(125,117111478493317),(126,117108257234996),(127,86321663090740),(128,9150625517982573060309),(129,117108525670452),(130,117107988668468),(131,968384434159108228),(133,12483698728),(134,49183545462248624122910700248628387861),(135,15053115179580162408514),(137,3468379737510031597588),(138,14227914849),(139,35738087587862),(141,218257487486980),(147,1117010915356762244),(148,1112490274037334068),(150,3449191),(151,14362534021),(153,940871305784118908812641288236),(160,8486331033006531444776),(163,74961850438322545028120782),(164,17614360272525975631232482474752917524),(171,9683596967740300872723095275014672421227149279238),(173,3579091728798478155793),(174,2576128492271751800849877088542740),(175,21103644623548494313357602417904132117),(176,1441187619047448597),(177,1182071540700682044065050791220543668959223825),(178,4685909891718394011689),(182,10551758312384275628054),(183,1013428127953821748),(185,1728750012462785400515650242660890895220494952491670306844),(189,119860593524838),(195,1121531561642238004),(207,1117016417613045964),(208,4685936918814521729065),(209,12013690932),(210,58488181990143065556479070402932736032),(212,74357940935341591244529716),(213,520014597561161864749607862475908807196688),(214,1008889889078911009),(215,14362550358),(217,1108012517094465743),(222,7221260807318735326679160785797124),(223,8301741978034784763944),(224,1148544913941979177),(225,68010047175511386971242548),(226,136901614051380),(227,90718635196456),(228,125905154768936),(230,257513593465923039463133675537),(231,125905155432500),(232,4685936918815998222361),(233,1026915284114505769),(236,9002857887516893413428),(241,96218475716648),(242,127005338427432),(243,9002839868169239298100),(244,1108012517094187143),(245,117661972045910),(246,126455045472297),(248,1116998273120534569),(249,9002857885867223187508),(250,9002857882567748780084),(251,972894630654926900),(252,314468205850118609733897420808),(253,846777896022474804),(254,4685936921012739637289),(256,6308091860250353609142682482032660),(257,16712114228),(258,91820295004200),(259,101716705206406),(260,16443416628),(261,2150158270771006118245676865765422),(262,16443547700),(263,828759099600830504),(264,95668719894569),(265,1040432680737505320),(267,828759099466383400),(268,38387195238936259928244256),(269,8449590688689537269908),(270,106115287646248),(271,1806001728584532012),(273,175926222913561),(274,262470492037476332793661726766),(275,12550823988),(276,7933036810931807658129),(277,4686022491058282995759),(279,103916399468596),(283,32519615815150316170870776291770212797987693215790),(285,93695662009124756369096708),(288,972894631594500148),(290,117112150016204),(291,15385071002865149583433),(295,29318849481628409024135188),(296,9002839868169843277876),(301,62871743399174749788635270),(302,1022418281489924148),(303,9408870925616027345049),(304,968391031027638324),(307,572013232131579945),(312,38386973832963681685807126),(313,32038895664264827462058000),(314,15503884385),(315,11879702568),(317,118761551192116),(320,12953460776),(321,11879456808),(323,7969952822025367101492),(330,968391031363182644),(331,968358592548855860),(333,950360687451996212),(334,118211795427380),(336,1040455223410761864),(338,1121513416210718772),(340,62870046267194771252543621),(341,1860034479557951510),(342,86442881931259165788028945),(343,1112492474402897972),(344,1112492474402766900),(345,8301940143016330559528),(346,9002857885865813893172),(347,15237506057474526461990),(348,1031441425005322292),(350,267426484283635819374929559620),(351,136903627317300),(352,1121513419297726516),(358,153935990169608),(359,3137823),(360,125909249400884),(361,115763650212103345333043253),(362,69219010019235597269631028),(363,127008962355252),(366,14227914836),(367,136901614051368),(368,139654621479124),(369,1031448572635545640),(370,1040457422299242536),(371,38387896273771601955635238),(372,7969952819276588195880),(373,7859159749997756579892),(374,127008962699471),(375,29319919505397767626555414),(376,9002853371271070253108),(378,1842030526073380910),(381,76774168810668620150808601),(384,7564011833272793464977),(387,38387896201690913408499734),(391,12953264180),(392,1040457423105220809),(393,7859182271294428389428),(394,15101247574),(395,38387896273771601955659817),(396,125908377215129),(398,4990042282019698233650276585496711),(399,175926223003680),(400,69823399088004176815374468),(404,175926222905361),(405,1720444883556638767),(412,17047224511),(413,16644735073),(418,936861435589394541),(419,262470492295739760873408970758),(420,262474421489161483201370275844),(421,3984789487985929486358),(422,15034138720),(423,269902968788186869195566759985),(425,16710983744),(426,1121514518138265747),(428,64987179102553213584441489),(429,1040449724912885926),(431,1008923428009050208),(432,4095636603756207259692),(433,136903559790678),(434,1711434935388610605),(436,1031443075682607240),(437,123155503390753),(439,1008892088639037473),(440,1121522215726293032),(441,3800484190578844966937),(442,7084238830028674629696),(443,1116978479695929377),(444,136904633532480),(445,16710942784),(446,8449401510561984184360),(447,1026937276696404100),(448,1026937276964839556),(450,3579060206902842753046),(453,125908377247908),(456,1099002018566676676),(457,9187509990130280988712),(461,73752924623192820494172200),(462,38387896273750158727315488),(463,8523409190731657134287),(465,8486331026406911295528),(467,122112945239820544485171238),(468,126457260597391),(471,1040455223410761924),(473,1108012517094187048),(474,38387195238940657974779945),(476,10920936402532599889945),(477,122406174390860263425384454),(478,8449622213886123122834),(486,136903559741526),(487,15053020595190753755202),(491,4685864846377076596744),(492,11400551763843016368132),(496,1585320401457225760),(498,11363649242107861958661),(504,15906668685),(510,572013784034779161),(512,1860038328989302806),(518,631424986976031819071848169606),(545,38387896273750158592942105),(546,1098998720098902164),(548,436896998315434009),(552,9076811514592278274183),(557,1819512526996881452),(562,118761551593620),(572,4685791280266009736590368900677657),(575,77078245444445487419154622),(580,999917878962077846),(608,20937430271891785886033951411335774216),(609,105563586043968),(613,76775866442615785679896731),(628,119688342092277903713206338),(637,188022595969049),(664,238048629800985),(665,8781681617762845589669),(670,572024229797994543),(675,3800358069446904061959),(676,13208422760010325221414),(677,3837386685926659637273),(679,4685765755087962161160),(695,572010484828979225),(697,69952773394358380187920401386791182358),(705,8781677114163687981231),(710,1648386740299874350),(716,105565801275548),(723,227055661408321),(741,77078282130749906077515828),(752,14942245541958624911366),(765,1720444883154198590),(782,9187433413538822389784),(785,15385071003414905258044),(796,968389928563171462),(797,1787965337157812228),(799,32038674262801896899411984),(801,1842008532686258180),(802,10330505465492771381255),(806,1441221704109391904),(807,3547445),(808,15089733919008555704326),(812,13208765030283403345961),(816,3449113),(818,3514649),(819,3547417),(822,3318043),(823,3350811),(824,3383583),(825,3514655),(833,38387896201692564689485856),(834,3481897),(835,486445391383273513),(837,14499618272979467206722),(839,14942340130748496445506),(840,1819512527466643500),(854,3800484171886341857302),(856,3547447),(864,3547457),(865,210015244632126),(868,139652338819167),(875,3449161),(878,16644276321),(880,14610298737421724516418),(883,4686022485558174384160),(887,423374100778622995),(888,19647258394216945212899336),(892,3514711),(897,292754868647698440),(898,3514721),(903,3121509),(908,1396185710386143273),(915,4095636594410358423596),(921,1032507282617047744532183425065),(922,1040455222470844551),(926,846763051944345621),(951,3800452665382795747381),(962,12618144956902162350105),(989,1026930679424852100),(991,19647332235236435579551764),(996,1441187619047546897),(1007,262472608100391523362531557420),(1010,14020966714974589665325),(1013,4501460453284643151904),(1014,3210116313280856506393),(1031,1441187617906565137),(1032,999917878961578119),(1033,572004985794371609),(1044,136349240836228),(1068,1787976885251268612),(1085,140203236565190),(1089,170978420686877),(1094,25636626526),(1099,436896997308571656),(1101,9408956488511255027847),(1102,3383639),(1104,3383607),(1107,25636626529),(1108,3416445),(1110,3210116313278843133972),(1111,124808865546388),(1113,1040471),(1115,3579060207452397240342),(1116,69824827408437),(1118,136899399237656),(1119,3383679),(1126,119302649348120),(1132,101715093651496),(1138,101709120864280),(1144,2629943),(1148,972894631259349140),(1153,9371617095063800545304),(1154,262470492037476332793191841836),(1160,1098997070764351636),(1162,1261054627055607827),(1172,7859249834636969451655),(1175,136903559987286),(1176,1121531561441165465),(1181,136903559659584),(1182,139654687866976),(1183,1855518784765788192),(1184,136903425425472),(1185,139652204839009),(1188,257511175503540295367743766536),(1193,85772108308504),(1196,91817744539698),(1198,4686022485557972975654),(1199,170428463259667),(1200,139654687866944),(1201,210015244501057),(1202,169328817643556),(1203,136903627808952),(1205,69824827367462),(1212,116558433886232),(1213,2810167),(1214,170432825442329),(1216,3800466176181677662233),(1222,4501491978483175751712),(1228,1117002668414541833),(1233,136902083592256),(1242,1860056471401144342),(1243,1860056471401144358),(1247,1396172513494769689),(1250,2287567419519688425480),(1257,2629913),(1258,19647332181193240051105812),(1259,170428664692761),(1261,15101132872),(1263,1121531561441304760),(1264,1031448573777313925),(1266,14905446628855839596585),(1267,571992889354297352),(1269,1121531562515169464),(1271,9076811514592278274246),(1275,1013428676904648840),(1282,75264044945690460723249284),(1289,16644841598),(1291,170430141308966),(1294,1148554259388358860),(1302,614081131044552416204174696464),(1307,136354073288905),(1309,7563957791726800871560),(1311,69825498357785),(1312,8523395679932775022793),(1313,170427591024662),(1314,13208337187768912715823),(1317,14647043593583743614985),(1322,1441221704109482016),(1323,4685864848026344169497),(1324,108312969494662),(1328,68916741666351189388239046),(1333,1441221704109490201),(1335,19647332235236435579535368),(1338,257515709381282286892631638024),(1341,7969961828125110313095),(1342,9150490364358582894632),(1343,136903425769556),(1344,292760366608547862),(1347,4685936901220724842504),(1348,76775275912547318051971097),(1349,2941239),(1350,197366498344998),(1351,122408425186410819356295234),(1356,1585320400450560032),(1357,3800322035702082773000),(1358,3800466168484559396889),(1361,1396172513696170031),(1363,119311306506264),(1369,1837528577726857282),(1371,1121515609998917656),(1375,7969822186296534294537),(1376,7969822190145161560199),(1378,7416370328338242347144),(1381,1099008066954502308),(1383,9076770979996407218326),(1387,140203236311206),(1391,846789374361613980964590247961),(1396,572010481137696790),(1398,10330613566177009647636),(1400,12618036868861837647879),(1401,572010484829003801),(1402,972894630990553221),(1403,1108012517094449353),(1408,8523409190731657060485),(1414,139648446742625),(1417,2398355985747843219478),(1430,1720444883154165825),(1432,116558702321748),(1433,175926223011865),(1435,14228357217),(1436,27717001310),(1437,720662262378037309),(1442,1040449724912705683),(1449,8301940153461960220805),(1450,8412152194057900466201),(1452,69825498456117),(1458,67103352950413652806238343),(1459,119687567288493311217205314),(1464,1121522215726686392),(1465,10957937993567776972841),(1469,11363649248705133297709),(1474,71939609054679744297246728),(1478,32039670517597259780112388),(1481,712789),(1482,17114792000),(1483,16644833365),(1484,1116984526607818884),(1485,15100207189),(1486,136904231075936),(1488,123155772080213),(1490,136902620217416),(1498,136904633729126),(1500,17114792032),(1501,16644030560),(1502,125907840344228),(1505,135805055565988),(1507,16644841536),(1508,136904230830144),(1509,16710893632),(1510,32039670517597262464794668),(1511,423386198090915860),(1512,391859901187923993),(1522,1117003218775326857),(1527,4685896368825353682976),(1532,136349642924065),(1541,1031444175731146949),(1542,3468379739159299039239),(1543,4685909891719199367190),(1544,10330505479785952755729),(1546,1387164214594281513),(1551,3210003713942310035476),(1555,463918595274252313),(1556,1035951066040311847),(1557,8486511133005321936967),(1559,2150158270771006118245676664365097),(1564,1010191112170163810792387452994),(1565,25388807397082652290990086),(1567,4990044759108739292304481195294855),(1576,1261025489527685125),(1577,140203236565127),(1580,15053020599039044452418)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749861 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e612d84110551 0x1dd2072c5850d85 0x194461c411f835e 0x44c2a3838505de) (w 0x55a089c28b0232 0x307c2a380cf09b2 0x4ae0c883050516 0x4fe26784d90691)) (q (w 0x77c2c682b70d35 0x241431d872116f6 0x14841458b670d16 0xcc00b893a82ab) (w 0x5c617d887682af 0x5d6427844910d1 0x55a029c4f300a5 0x5c01983cd16b2))) (q (q (w 0x55e0198017125e 0x22e20c4c62d0065 0x2b7c200418b8712 0xbe277889d005e) (w 0x1a6c358874d003d 0x1bec37986f90cba 0x14f408c8785005e 0xe2400fc5f509de)) (q (w 0xc40188050fea 0x1ffc0ab880b0066 0x4e41f28072832f 0x197434d818f0076) (w 0xcbc0ae838f0e76 0x57c00f853d005e 0x200414581190ade 0x17d40cb87f9005a)))) (q (q (q (w 0x1fec40188051016 0x189431787ff0fea 0x18b40ab80330006 0x18bc01f401f8066) (w 0x7e019801f0c5a 0x4ac0c884cf0225 0x21dc43e88690712 0x2f4400f402f8002)) (q (w 0x204c00f403b82ae 0x58c210403f82ae 0x1a2c0aa86e905de 0x3409f83f509b2) (w 0xc8c47c844510de 0x36406784ad005a 0x20fc08b8b13019a 0xbc0c88149099e))) (q (q (w 0xc142eb828b0232 0x213c434887710fa 0xc000803b007e 0xcc3168625003e) (w 0xdec019401f82ae 0xbe0ab801f1302 0x1ab43fd802d1001 0x1fe440181190892)) (q (w 0xcc001802f0c5e 0xcc5e5801f02ae 0xee00f8267005f 0x1c401d838907ad) (w 0xee00f802f02ae 0x18b4419804506bd 0xbc01d8a3f04ce 0x210a01dc033003e))))) (q (q (q (q (w 0xec31688630106 0xcc0178267147e 0xc5da402f803e 0xbc01fc0330077) (w 0x55c613803e808b 0x21ba01fc02f003e 0x1894039c83f005a 0xfc017815706e6)) (q (w 0x7e022801f0066 0xbc0ab862502e9 0xcc316801f0066 0xbe0168ba4803f) (w 0xa2c14f8c3b12c9 0xdec0c58960807f 0xcc00b801f023e 0xc4598876808b))) (q (q (w 0x33e0908c0e8107 0x1b24019876f0105 0x5c00f811f008a 0xc1da8846808b) (w 0xcc31280448107 0x258c18282d2808b 0x1e2c07b8a0481b3 0xb400385c309b6)) (q (w 0x1dac04882e913be 0x7c001800911ca 0x1e019862f002e 0x5c00f84f1023d) (w 0x1dc4016877881ef 0x1d3c327803e8227 0x303c4b1811d0246 0x1df43c181130086)))) (q (q (q (w 0x7c08f80450002 0x11a01fc305002e 0x24410b80590b46 0x170c06c80e1107e) (w 0xc01f82df0be6 0x3dc00380330bae 0x1e022801f119a 0x1c42780cf0ff5)) (q (w 0x7c08f80330c5e 0x1e0198625002e 0x1dec3b581a10f05 0xfe00f80330006) (w 0x9cc012806510b1 0x8d40ff82ff0056 0x740da855f0d0e 0x76c0fe8b7302ca))) (q (q (w 0xd4c1bd896106ea 0x5c00f811f0002 0x76019862f007e 0xcc001826710ed) (w 0x1c4c3408020804b 0x3054011873307b2 0x21f403981b50abe 0xc1401281db0342)) (q (w 0x233400b811f003a 0x18940038045003e 0x684427401d8066 0x18940198003108e) (w 0x18bc003801d0ff6 0x18b41a640078066 0x5c0198007003b 0x62426a834c800f)))))) (q (q (q (q (q (w 0x83a003c017000e 0x141400640178506 0x75400b8760803f 0x8626c8c58802f) (w 0x541b48507003d 0x1daa00fc49b011e 0x2d1401440238c62 0x2c041904025810e)) (q (w 0xa2012c735004a 0x1c1c9402b80ea 0xfe00381a88067 0xecc1718c0b007a) (w 0x17ac29182d705da 0x11e2021c007041a 0x83417280d7089e 0x1c629887b0bce))) (q (q (w 0x78c03b837c808b 0x27aa02cc00704ee 0x279a032c0070032 0x1794032407380e2) (w 0x2f0c4ef4075892e 0x1c00c81c906da 0x20dc0e8883280ef 0x4c168831a810f)) (q (w 0x7ec0f38227000e 0x83407e88d904ba 0x1c14e40cf8392 0xbaa06cc1af01af) (w 0x36207bc2890362 0x33a06cc7811166 0x47a067c007061e 0xd0a089c007053a)))) (q (q (q (w 0xf8418f80dd185e 0x60c26786b70e02 0x41a685a709e2 0x284c06ec32508de) (w 0x21e441e830f1012 0x278208ec0070632 0x44a091c007039e 0x1e0406c80cf023a)) (q (w 0xb1c0eb845a819f 0x3c40f340d98596 0x87418941138346 0x444067411d800e) (w 0xdf414989588257 0x314402d8061000a 0x1164095813b026e 0x644016883d0002))) (q (q (w 0x40c178810b019e 0x1c0e4879b041a 0x29543f287de8273 0x22fc35f832b0bf6) (w 0x197c32e86651152 0xc9c43c80010272 0x21d42fa819100a6 0xb4067883d0086)) (q (w 0xd0426c82248273 0x22fc35f832b0bf6 0x17d4029865d0cca 0x219c26d8138827f) (w 0x202408e86dc8273 0x1c0e488670272 0x20a4025831c8273 0x1401a837d016e))))) (q (q (q (q (w 0x314402d80611332 0x422c813b026e 0x112c016883d019e 0x40c178810b0086) (w 0x1c0e4879b041a 0x2a640ee820a806b 0x44eb8b33099e 0x1afc384819109b2)) (q (w 0x197433286671142 0x21e40958117006a 0x10c43a802d107a 0x7241c58a1d0bd2) (w 0xd600380cf0322 0xdf2025c88313ad 0x1c02d89990506 0x2e5426d80348257))) (q (q (w 0xd643381391102 0x33411c823d004d 0x32c321812b06ae 0x7540ef839108ce) (w 0xb2c26984e11566 0x22fc4af81110696 0x162435b86bd1142 0x110c1a086830b0e)) (q (w 0x83429385f5064e 0x112c01688790002 0x33c09883770926 0x1e6c31888090616) (w 0x10c43a803502de 0xd4509800710b6 0x1a4002402790b6 0x225c5e786ef181a)))) (q (q (q (w 0x1c0c8800109e2 0x136c433883d08b2 0x11bc02288750712 0x9c5798881067a) (w 0x219c016883d019e 0x10e0038112806b 0xae410b8b99041d 0x72410e80430502)) (q (w 0xd44048007041a 0x1164598a12806b 0x9a065c2ab127d 0xa2013c035008a) (w 0xfc0a8803d03d2 0x40c033821b02ce 0x148c09182d7041a 0xd600385eb05da))) (q (q (w 0x26dc1d384d9151d 0x4f4086867f1142 0x15840fc813f138a 0x644038800103b6) (w 0x18ca022c007064e 0x1c19e816f0c1e 0x44e0388a9a821b 0x6440168027107a)) (q (w 0x1c067816f10ce 0x180423f84448273 0x40443d858f0382 0x434440813910ea) (w 0x1c0818027041a 0xb2407b83b88203 0x197433188a10d0a 0x5fc09d800703b6))))))) (q (q (q (q (q (q (w 0x219c08180710222 0x1c3cd806702de 0x44427b815a81ef 0x66c315875f1102) (w 0x202407b8875006a 0x219c41e80270202 0xb4067879b02de 0xd5c1304035800e)) (q (w 0x1c088817f14ea 0x216c26d803481ef 0x12fc1a7898c8203 0x2fbc4a4840309c2) (w 0xc2c0c28327062e 0x2f1c2fa81db0002 0x20f42b0807110f2 0x9c06785271426))) (q (q (w 0x4044338035005a 0x3244f7403590b6 0xe7c0a3846708a2 0x124c01a88750bd6) (w 0x216c225810110ce 0x14ca01ac007041a 0x103402181f701be 0x7040f881b308f2)) (q (w 0x18ac2f38c5310f6 0x164409188b31102 0x309c43a852305ae 0x1114006883d004e) (w 0x144425e8089041a 0x33c098803508de 0x2260038103005a 0x219c3148a571101)))) (q (q (q (w 0x9c06780350112 0x219c5e3802d107a 0x22cc01a40898112 0x3242e5840c81bf) (w 0x314c43d81c103e2 0x37c440862b0bce 0x309c43a846f0262 0x20f401380cf006a)) (q (w 0x9e0038089005a 0x83c15c804d0051 0x7240218281042e 0x1b9a01ac007041a) (w 0x5cc17a404d89ee 0x133c01082fd0cde 0x13dc196804d09b2 0x61c3b840218bea))) (q (q (w 0x2b3a044c007004e 0xb1408485af0cb2 0x1d2c358812d0596 0x76c2b088a70e9e) (w 0xc15f877b064e 0x222064c0070bca 0x226013802d0bca 0x1c31782bf0ed5)) (q (w 0x3243bb40cf804e 0x9c03a862d057e 0x22606780070112 0x1c31282bf0f05) (w 0x116455b811f0112 0xff44194089804e 0x15a418b40c9906e 0x1162fa8561008a))))) (q (q (q (q (w 0x33e003844b006d 0x11406784db0f31 0x33c5438860819f 0xc29380c900e2) (w 0x9c24b8075005a 0x21da064c0270c5a 0x18945ce883f153a 0x1d401680030c5a)) (q (w 0x502064c0c9004e 0x14dc08185990b42 0x19415785c10252 0xc10681c90032) (w 0xf32032c007004e 0x1894418885d008a 0xc42a8527005a 0x32419e8065004e))) (q (q (w 0x168400540458112 0x9740f38537044e 0x13a45258a6f019a 0x1adc450895f09b2) (w 0x17d419386830682 0x64442b862510ba 0x6402182b90052 0x1c10681c9004e)) (q (w 0x72400c82d505ee 0x12a442880410002 0x2240648027008a 0x21440c88113000e) (w 0x215402280410952 0x22401380030192 0x6401a87fc8083 0x116003802700ea)))) (q (q (q (w 0x18943178a890ffd 0x9c04480030c5a 0x292020c041008a 0x1d8c3a8804580b2) (w 0xc9c2778057015e 0xae410680430052 0x640e482d505ee 0x1dc3b880030ef6)) (q (w 0x12a4237834d0066 0x10445e8007004e 0x9c19e80650066 0xdbc02281ac80af) (w 0x72402180290066 0x9c00c82b9041a 0x30ac0654033800e 0x4641938271010e))) (q (q (w 0x8bc13b800a808b 0x2c34005c007014a 0x12a416a862510d2 0x10c014833d00ca) (w 0x6415c820d0392 0xc0228007004e 0x15c17b80770082 0x72416a84a90066)) (q (w 0x9c00c833d00ca 0x136c3c84033800e 0x15e4598040808b 0x18943c180e10549) (w 0x15c003802708b2 0x1bbc02f83ba80b3 0x93c4e284f113ca 0x46400083250142)))))) (q (q (q (q (q (w 0x644613883903b6 0x309c0178191022e 0xcc02c802d0232 0x9c01d80270082) (w 0x2c261402f80ae 0xae4032802905aa 0x72400c80350086 0x1c013802f041a)) (q (w 0x2461383788067 0x9c001802d0066 0x260208059005e 0x24237801d004d) (w 0x23643c040098082 0x2419d401d800e 0xb608383ca804f 0x8340e480910735))) (q (q (w 0x1d3c3588719000e 0x6bc42785c1165a 0x233415f862513d6 0xb744a087730c3a) (w 0x135400383ad0012 0x4c598402f804e 0x2504417884f0106 0x189415f81af0012)) (q (w 0x9c01784d5000e 0xa2017c00912f2 0x3d40ca8ac101f2 0x8bc0ec4033800e) (w 0xc40fd4035800e 0x2dc4056884e8063 0x1c00480190c4a 0x29fc00482dd07fa)))) (q (q (q (w 0x18bc26a80090ff6 0x8201dc027005e 0x14c004884909b6 0x644312884f0bea) (w 0x1354004882f05ba 0xec31780010092 0x242888027005e 0x241068030804f)) (q (w 0x1c0e48019000e 0x210c316884c805f 0x79a018c0270012 0x1c0f9403b800e) (w 0x12600381f48083 0x3a2029c0070205 0x1c0784057800e 0x17e003810480b3))) (q (q (w 0x80a032c0070345 0x1c1044075800e 0x20e003820c80ef 0x73a043c007044d) (w 0x1c1204089800e 0x29600380a48123 0x982056c00704a1 0x1c13d40af800e)) (q (w 0x33e00382868193 0x2d52002c0070009 0x1c05840df800e 0x3a600382948163) (w 0xa92078c007052d 0x1c15840f9800e 0x40e00382b48203 0x5ba082c0071205))))) (q (q (q (q (w 0x1c15f4107800e 0x44e00382c0821b 0xa6a091c0070379 0x1c16b4129800e) (w 0xde0038036825b 0x712076c00701d9 0x1c07a4139800e 0x3f600380fc81eb)) (q (w 0x3fa033c00700cd 0x1c07740ff800e 0x4ee00382f081df 0x72200cc0070031) (w 0x1c187413d800e 0x50600388d8827f 0x4a0a3c007038d 0x1c1594013800e))) (q (q (w 0x54600381c28293 0x18a008c0070021 0xdc44334007800e 0x137c3cd4063869a) (w 0x4c031862d02ab 0x2f41564013804e 0x2f34087866d013e 0xca40c082f50d22)) (q (w 0x134426e830905fa 0x27e316878080c7 0x4c01380bd8eee 0x43443340138062) (w 0x1ada087c027069a 0x14743e484e51672 0x127c0cc83590ebe 0x2024193812500ae)))) (q (q (q (w 0x22040aa8057827e 0x18b412f8435077a 0x50c079802a82af 0x6040e6402b81ea) (w 0x4ec07180b481e7 0xac0938089012a 0xae07a80830102 0x1b0445487e50265)) (q (w 0xbdc3a787490522 0x13940b5888d12ba 0x98c1d480ab0912 0x53c0a1803d01c6) (w 0x3c409281ed000e 0x10ec015800f00ca 0x149c19c80f30ebe 0x17d4307883d093e))) (q (q (w 0x4fc3168809064e 0x16240aa80f50332 0x14fc2fa83170b0a 0x158409f880903b6) (w 0x284c3168157107a 0x76c4b540078c5a 0x18b4509400f823e 0x43c003800f0057)) (q (w 0x2022003c0310026 0x43c003800f8c5a 0x1e01380bd027e 0x9c430800310cd) (w 0x49c61f4013800e 0x1472040c5eb0052 0x26c565819f0b3e 0x66424f80830112)))))))) (q (q (q (q (q (q (q (w 0x114c26540898c5a 0x224040806501e2 0x137c3cd819901ea 0x21d429185eb0c52) (w 0x196041862d093e 0xc40328b9b023d 0x1e02009c013000e 0x1c009877b0006)) (q (w 0x4e08d823a800f 0x1bc428182351799 0x45c341898d00b6 0xdac1d182490222) (w 0x4c4000800b014a 0x24013884310c6 0xbdc2fa8327027a 0x2dc4434802f1742))) (q (q (w 0x1ffc00180190c4a 0x2401388430c5e 0x29ac47889be8017 0xf3c17a802f864e) (w 0x1d3a018c5890b0e 0x19619386c30a62 0xc626e84d10061 0x24421800100ca)) (q (w 0x218400581db10c6 0x9c31787ff0006 0x2e003802710ce 0x196098836b0e05) (w 0x9c433800b1739 0xe2404788328017 0x7544e287ed035a 0xc9c10b820f00b6)))) (q (q (q (w 0x189401a88690216 0x4c4041813d0032 0xc43080091086 0x3445c640358232) (w 0x8041c6838f01b6 0x76c19282cb0fda 0x149c26f8797006a 0xc43088630002)) (q (w 0x2401388430232 0x219c00588511792 0x18a005c007004e 0x203c1a080c1059e) (w 0xb2013c4dd031a 0xb607f80ed14fa 0x15dc45f80e50b49 0xbdc1a0898d0d6e))) (q (q (w 0xb409d80490216 0x7c077875f031a 0x20c21a849b177a 0x18b42fa813d0262) (w 0xf3c17a8b32803f 0x15ca01ac5890b0e 0x4440be897d03ba 0x22a43f28049864e)) (q (w 0x1d3c3a4874b0d62 0x137426880350d86 0x213443c85f50002 0xc9c00f883d0012) (w 0xd6005862d000e 0x4ac1db84d1068d 0x7540ef85410a8a 0x24426800710f2))))) (q (q (q (q (w 0x1b0c2c3897d107a 0x228445f86d712be 0x7c01a86b70d76 0x2c3168007064e) (w 0x18b4004884d02aa 0x2c3168a130016 0x15fc01f817a803f 0x17ac1d98acb007a)) (q (w 0x21d4291812d05da 0x18b400f813d0106 0x2d4c014401f8016 0x9bc081875f14f6) (w 0xbc05082f704ca 0x126c193811102fa 0xcf431681f10106 0x20f201ac4350262))) (q (q (w 0x5540ed803500e6 0x18b400f8009109a 0x26d201ac0070016 0x197401fcbcd0a06) (w 0xb3408b81d704d6 0x18e08889e70a9e 0x213443c800102fa 0xc4441e80710012)) (q (w 0x18b401a88750c5a 0x1e003800b003e 0x7e0988bf90e05 0x2c31680071425) (w 0x2431682e0800f 0x1e00580070c1e 0xaa004c1dd1799 0x2f1a003c00b000e)))) (q (q (q (w 0x1e003800b0c5a 0x1522005c0870079 0xae17385ab151a 0x216a01ac1110a9d) (w 0xe34456407386c6 0x512004c0c30012 0x3d40cc815100d6 0x1e02035c141093e)) (q (w 0x2bdc006408181ae 0x2134040811e8107 0x19ac267814c8103 0x19344af8a43043e) (w 0x1d3c18486b70d62 0x136c5748117136a 0x44427b88a7009a 0x6442fa8879064e))) (q (q (w 0x13643380811012 0x16602c805f0051 0x8202fc0df0ed5 0x132010c3270432) (w 0x7941ad404d972e 0x5a40a387ba8103 0x14c08e80e9015e 0x2ba40a584d5109a)) (q (w 0x4fc3c0817f0222 0x1b74433800700ce 0x216c43380df10ce 0x1c026813f0f02) (w 0x4344b38978809b 0x8402840678032 0x43fd82dd1092 0x56402684d502fe)))))) (q (q (q (q (q (w 0x642f285f312ce 0x146026806700ea 0x277c55181a51061 0x1c1402081010512) (w 0xbdc17e83090d62 0x258c341874f0e9a 0x215c40a801900ea 0xc9c03985f50322)) (q (w 0x14c27b81af0eea 0x1443fe804d03d6 0x1044b38b368083 0x104027804d0032) (w 0x1d2430582468083 0xc9c2fa89630d06 0xe1c1fc82bc809f 0xbf4184860b179a))) (q (q (w 0x1462ae835d0a42 0x1aec2bd88a10091 0x1441a0898d0d6e 0x15741158327009e) (w 0x2064024c17d0bea 0x210c086877710c6 0x17cc250883312ce 0x214403a85e50032)) (q (w 0x134001886110be 0x10602087ff000e 0x112c24b805308cd 0x18bc026404f80ea) (w 0x13c02640418082 0x4e406f8952809f 0x1340208967000e 0x37c4bc4051809e)))) (q (q (q (w 0x13402880410272 0x179403a85f3000e 0x7e2033c04d0942 0x64c19380a1157e) (w 0x3d4019875704de 0x11400388350abe 0x1dc4252813906aa 0x19c3fc883701be)) (q (w 0x1c02680410006 0x1df41b580208067 0x37c001877b02b2 0x86003804d0082) (w 0x82022c10d0099 0x17c01980450002 0x860038041008a 0x37c3b984d70ec5))) (q (q (w 0x104010810d000e 0x1343178051009a 0x2064018802a8043 0x13c421855f10c6) (w 0xc9c022877710be 0x8443081db0ffe 0x1c020804d0006 0xbe185802e8057)) (q (w 0x1e5c026800310c2 0x1ffc02287770056 0x13431780410042 0x6bc06f87748043) (w 0x1c01088510082 0x9141cb80288043 0x3ec02380910192 0x2c2015c4af05d2))))) (q (q (q (q (w 0x2e10980110016 0x12b44ef85c3006d 0x22cc01040118032 0x11341b380828043) (w 0xce04884650b9a 0x24c201bc0ad03a5 0x74a020c1390202 0x1042e18243019e)) (q (w 0x4e4256893101f2 0x92020c00701fa 0x18c40104025893e 0x84316886c808b) (w 0x5040734047800e 0x276c0128874809b 0x2132027c5630abe 0x1ac3cd84df01ae))) (q (q (w 0x146010862d0042 0x284132826f1459 0x2f9401481430212 0x9403e805710ea) (w 0x18b4193849f086a 0x96010819901ea 0x10ec180819f0171 0xab202bc0f50c5a)) (q (w 0x7e40eb87270ce2 0x1bc079839d0d6e 0x15c3af826f0f92 0x18b419381670296) (w 0xbf4010819901ea 0x11c2fa87eb05ee 0x137c3cd8025107a 0x8431680d7109a)))) (q (q (q (w 0x42400d80d480bf 0x147406c8013084e 0x1a3c37088a116ca 0x137435b84e50a06) (w 0x17c1a0868309a2 0x17d424f87eb004a 0x3d443c8327008e 0x213426f879b0332)) (q (w 0x4e010862d01ae 0x49c04a80790451 0x18b403e8359011a 0x6e21d819901ea) (w 0x1d241bf83450c45 0x67c446809b0132 0x15c05c82f709ca 0x6c41e835d0876))) (q (q (w 0x1c010862d109a 0x11c00981810ebe 0x35c42684df0f36 0x13a009c0210c5a) (w 0x8400080130c5a 0x47c04f8051008e 0x4fc00740138042 0x3e01080130046)) (q (w 0x298403f80a5018d 0xa841d7808114fa 0x2fc2f58b010732 0x1c24d8435005a) (w 0xc1c0a58b3a8027 0x84272851b0d06 0x4dc4e980268037 0x44408b83270002))))))) (q (q (q (q (q (q (w 0x153c13680c28047 0x44443c8001003e 0x48c3878364804b 0x17841ab86790d22) (w 0x9402d805d13ee 0x543af802301b6 0x2fe408881170036 0x56419388790002)) (q (w 0x148424d8435005a 0x55400988750456 0x8409880bf109a 0xc418b40238bea) (w 0x18e2012c0010bea 0xc652080c51022 0x19740a5873d0269 0x1a0c4da830705ee))) (q (q (w 0x16c01883ef09ca 0x2c0415083af0702 0x2fe4088802510ea 0xc9c24d88790bea) (w 0x8405f884d02aa 0x2f1c00380230262 0x12402340238042 0x2f32012c00f0002)) (q (w 0x153c20c824b04da 0x1d7c4cc8a7513ce 0x2fe408b88790002 0x21341ae81110262) (w 0x22fc0494031907a 0x4dc3df865d0612 0x59a024c5f513aa 0x29401e800d02a6)))) (q (q (q (w 0x25c2d285930b22 0x10ec0df8a3b07e2 0x13e003819d0506 0x197445488bf0355) (w 0x11c166854f0cbe 0x13a028c1110bea 0x124066805100b6 0x21d40188049814e)) (q (w 0x84083884d004a 0x11c011883d10f2 0x4c45fc8117064e 0x152012c00f0222) (w 0x1384269857b04aa 0x263402584430d06 0x943cd830b0063 0x4c45fc8111022e))) (q (q (w 0x402385f5001e 0x2132012c32710f2 0x1c443c800100c6 0xd82027c13117f2) (w 0x12c221868303ae 0x41c3cd830b005e 0x4443f58117009e 0x4c4023802117f2)) (q (w 0x9419385f5001e 0x11c0078023107a 0x8c02288088047 0x302011c0210c5a) (w 0x1ae445f88a906ca 0x543af80270d6e 0x4c01688750036 0x21e42fa849b086a))))) (q (q (q (q (w 0x45c19a8159104e 0x41c42684dd0222 0x9a401f40138042 0x304401a865d04da) (w 0x209c43c875f1332 0x21d4024883d0222 0x11c009883d0aba 0x84083884d10f2)) (q (w 0x4e0888117066a 0x21d4150805b00c5 0x4c2b1855f107a 0x209c43c8023008e) (w 0x2fe40108107109a 0x18c4404800f0262 0x45c01840138042 0x4440bb85f50616))) (q (q (w 0x209c3cd8bc7066a 0x3c009802110f2 0x3e010862d008e 0x22cc00783150041) (w 0x1c01b803a801f 0x5621a802a8027 0x6e404813f0f01 0x21b200ec0190039)) (q (w 0x28c04e4021800e 0x2f3c35b81608047 0x9619284f10b4e 0x19743778c510009) (w 0x13c401285a7179e 0xcea012c1910232 0x2ee442d878101ae 0x119a013c00f1102)))) (q (q (q (w 0x112c44d807700b2 0x3c440885b092a 0x15ec184834a805b 0x2ee4016833a805f) (w 0x3da016c00f1102 0x290a018c06d083e 0xc431f8a451516 0x44459982230612)) (q (w 0x21e40c8831f0aba 0xb4010883d10b6 0x77c002402d804e 0x275c09b8c5112be) (w 0x22843308111064a 0x116401686b70d76 0x56401381910002 0x3c5dd86dd0676))) (q (q (w 0x34212802a804f 0x1dc25780a9088a 0x1dc026402b80a6 0xae01586dc805b) (w 0x1e04015801510cd 0x545cb884c802b 0xac0a481548057 0x563c08015109a)) (q (w 0x1c2c30581dd046d 0x133c08b80cb070a 0xc940c185a701d6 0xe242ae85210242) (w 0x20f443c80210002 0x2132015c027002a 0xac433802d1726 0x32a015c781004e)))))) (q (q (q (q (q (w 0xe24090832502f2 0x20f4015879b0616 0x285a00ac027002a 0x13c40ef8af112f6) (w 0x43148867004a 0x116401380151102 0x13ec1a4402b801e 0x199437c8c51122a)) (q (w 0x285c3f686af09ba 0x46408b802f0012 0x21e4000832502fa 0x84013802b109a) (w 0x1b42604009802a 0x9d200ac00f031a 0x18a4433878101ae 0x2443a888110b6))) (q (q (w 0x203c3ef4021801e 0x199435f8329063e 0x56c60884eb09ea 0x12013c1110322) (w 0x1a4030816d0176 0x1abc00f824f0ce6 0xc2431f8a430496 0x6441a0831f0446)) (q (w 0x21e401383250222 0x2dc52c401f8002 0x2cc00288af074a 0x191402d855515ae) (w 0x2bb41668c5103aa 0x1aec45086610596 0x1d7c141801f0d6e 0x40888325004e)))) (q (q (q (w 0x179c2c7819110f2 0x20f4029815908b2 0x216c314886701d2 0x8400488751102) (w 0x18a443386dd001e 0x219c13a800f1102 0x220400488750c52 0x12bc0194005801e)) (q (w 0x1e0407e88810bce 0x48445b401f801e 0x107c1028ad70706 0xa43af80430326) (w 0x2c042807b0116 0x1e0403b801d1102 0x2443a801f107a 0x45436e800f000a))) (q (q (w 0xe45c2400b8012 0x64419284f1004a 0x2443a80010b1e 0x1164002800b1102) (w 0xe41664005801e 0x13c401285a70cba 0x2400281148017 0x3e2002c00f1776)) (q (w 0x250c007845901c2 0x1e0c002862d10d2 0x260028625001e 0x18b40088b0d10d1) (w 0x3c002884f107e 0x152c00a80168023 0x464008855d0712 0x400c896710ba))))) (q (q (q (q (w 0x21bc002800310ee 0x3c42780e10012 0x13540028625000e 0x46007893c8013) (w 0x1600280090c4a 0x2e52004c00f1101 0x268c00ac009000a 0x52002c00f000a)) (q (w 0x2202002c0050c5e 0x3c00280158082 0x3c3c1883f109e 0x66312884c802f) (w 0x216c00ec0e91079 0x9bc0ed8a80803f 0x8a010c193000a 0x74c09d803d01c6))) (q (q (w 0x2345628143025e 0x484010875f032a 0x11140548a37001a 0x1dc00d88cd107a) (w 0x6400f801d00a6 0x160a00dc007000a 0x24a40098211040e 0x2bdc06983950b9e)) (q (w 0x163c51b800d15ea 0x21d422280a90bce 0x1dc00d88cd107a 0x14003801900a6) (w 0x1b74433400d8f02 0x219c00b800d0027 0x20fa006c0170c4a 0x140078783002a)))) (q (q (q (w 0x54314800c802b 0x5600c884e801b 0x202a006c00f001a 0x20ac440862f0016) (w 0x3c002800d01be 0x444404017800e 0x37a008c00f002e 0x2a00bc005000e)) (q (w 0x34000c0170002 0x363128b948017 0x219a005c00b0022 0x2e008800b0c4a) (w 0x2e00586290021 0x220409c81290225 0x3c0708783020a 0x5c400188808023))) (q (q (w 0x21a41d6801101be 0x2c0038005001e 0x47c5538910800f 0x1dc312887901ba) (w 0x4a008c00500a6 0x1c00580110c4a 0x1940018c288023 0x2c038800110ce)) (q (w 0x1a000c011000a 0x52000c001001a 0x2202000c001001e 0x18a4000800f0c5a) (w 0xe22c80018002 0x18a443384d50001 0x3c4a140018012 0x4007893d0006))))))))) (w 0xc31280008007 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h27 h28 h44 h46 h58 h59 h62 h64 h91 h116 h120 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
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
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2749861 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4071,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1014 u28 28),(R u37 Z1970 37),(R u121 Z3143 121)⟩,⟨⟨Z178,(R Z4166 u60 60),Z178,Z178⟩,(R u120 Z1226 120),Z2204,Z3509⟩,⟨Z503,Z1511,(R u15 Z2401 15),Z3758⟩,⟨(R u15 Z785 15),Z1763,(R u120 Z2792 120),(R Z3937 u60 60)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4090,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1060 85),(R Z2034 u56 56),(R u128 Z3245 128)⟩,⟨(R Z323 u5 5),(R (R Z1312 u28 28) u58 58),Z2257,Z3568⟩,⟨(R u27 (R u15 Z531 15) 27),Z1557,(R u57 Z2490 57),Z3820⟩,⟨(R Z824 u79 79),Z1809,(R u128 (R u120 Z2900 120) 128),Z3984⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4114,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1104 85),(R u57 Z2070 57),Z3325⟩,⟨(R u65 Z437 65),(R u27 Z1358 27),(R u37 Z2287 37),Z3619⟩,⟨Z605,(R (R Z1629 u28 28) u64 64),Z2601,Z3876⟩,⟨Z908,Z1857,(R u121 Z2936 121),Z4016⟩⟩,⟨⟨⟨Z150,Z4134,Z150,Z150⟩,(R u85 Z1168 85),Z2158,Z3434⟩,⟨Z479,(R Z1441 u91 91),(R u62 (R u46 Z2349 46) 62),Z3665⟩,⟨(R u46 Z690 46),Z1732,Z2657,Z3917⟩,⟨Z959,(R u46 (R u37 Z1907 37) 46),(R u121 Z3026 121),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4076 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1023,(R u101 Z1986 101),(R u62 (R u46 Z3168 46) 62)⟩,⟨Z183,Z1235,Z2218,Z3517⟩,⟨Z512,(R u62 Z1515 62),Z2414,Z3764⟩,⟨Z791,Z1773,Z2824,Z3944⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4098 u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1068 85),Z2046,(R u128 (R u120 Z3298 120) 128)⟩,⟨Z372,Z1317,Z2261,Z3574⟩,⟨(R (R Z559 u79 79) u91 91),(R u15 Z1561 15),(R Z2562 u58 58),Z3830⟩,⟨(R u85 (R u65 Z862 65) 85),Z1814,(R u57 Z2924 57),Z3992⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4118,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1129,(R u57 Z2083 57),Z3333⟩,⟨(R u65 Z450 65),(R (R (R u27 Z1365 27) u28 28) u59 59),(R u101 Z2320 101),Z3639⟩,⟨Z617,(R u37 (R u1 Z1672 1) 37),(R Z2616 u59 59),Z3882⟩,⟨Z924,(R Z1868 u116 116),(R u121 Z2940 121),Z4021⟩⟩,⟨⟨⟨Z156,Z4140,Z156,Z156⟩,Z1190,Z2167,Z3445⟩,⟨Z488,Z1470,Z2385,Z3690⟩,⟨(R Z722 u110 110),Z1750,(R u37 (R u21 Z2716 21) 37),Z3923⟩,⟨Z981,(R u101 Z1932 101),(R u121 Z3037 121),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4081,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1038 u116 116),(R u101 Z1997 101),(R (R Z3232 u59 59) u64 64)⟩,⟨Z187,(R u57 (R u27 Z1248 27) 57),Z2222,Z3524⟩,⟨(R u27 (R u15 Z518 15) 27),Z1527,Z2435,Z3780⟩,⟨Z796,Z1788,(R u120 Z2838 120),Z3949⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4104,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1077 21),(R u120 Z2051 120),(R u128 (R u120 Z3310 120) 128)⟩,⟨Z403,Z1331,Z2265,Z3579⟩,⟨Z565,(R u15 Z1569 15),(R Z2567 u58 58),Z3841⟩,⟨Z883,Z1825,(R u57 Z2928 57),Z3999⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4124,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1133 21),(R u121 Z2102 121),Z3341⟩,⟨Z463,Z1433,(R u62 (R u46 Z2335 46) 62),Z3651⟩,⟨Z651,(R u101 (R u65 Z1698 65) 101),Z2639,Z3895⟩,⟨Z930,(R u101 Z1889 101),(R u121 Z2944 121),Z4025⟩⟩,⟨⟨⟨Z161,Z4148,Z161,Z161⟩,(R Z1205 u56 56),Z2188,Z3460⟩,⟨Z495,(R u85 Z1490 85),(R u15 Z2389 15),Z3716⟩,⟨(R u15 Z748 15),Z1754,(R u101 (R u85 Z2742 85) 101),Z3928⟩,⟨Z989,(R u101 Z1941 101),(R u128 Z3097 128),(R Z4047 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4085,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1044 21),Z2018,(R Z3237 u59 59)⟩,⟨Z288,(R u121 Z1280 121),Z2253,Z3551⟩,⟨(R u27 Z522 27),(R Z1548 u126 126),(R u128 Z2469 128),Z3789⟩,⟨Z816,Z1799,(R u120 Z2889 120),Z3954⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4108,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u21 Z1083 21),(R u120 Z2056 120),Z3319⟩,⟨(R u1 Z408 1),Z1338,Z2269,Z3615⟩,⟨(R (R Z589 u28 28) u44 44),(R (R Z1602 u79 79) u91 91),(R Z2590 u116 116),Z3868⟩,⟨Z901,(R Z1843 u44 44),(R u121 Z2932 121),Z4008⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4128,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1156 85),Z2117,Z3417⟩,⟨Z473,Z1437,(R u62 (R u46 Z2343 46) 62),Z3656⟩,⟨Z671,Z1723,(R Z2644 u116 116),Z3907⟩,⟨(R u27 Z944 27),(R u101 Z1895 101),(R u121 Z2976 121),Z4029⟩⟩,⟨⟨⟨Z174,(R Z4156 u60 60),Z174,Z174⟩,(R u120 Z1218 120),(R (R Z2195 u44 44) u59 59),Z3495⟩,⟨Z499,Z1501,Z2394,Z3722⟩,⟨(R u15 Z780 15),Z1758,(R u62 Z2770 62),Z3932⟩,⟨Z996,(R u37 Z1960 37),(R u62 (R u57 Z3112 57) 62),Z4067⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4072,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1015 u28 28),(R u37 Z1972 37),(R u121 Z3144 121)⟩,⟨Z180,(R u120 Z1227 120),Z2205,Z3510⟩,⟨Z504,Z1512,(R u15 Z2402 15),Z3760⟩,⟨(R u15 Z787 15),Z1765,(R Z2804 u126 126),Z3939⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4091,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1061 85),(R Z2035 u56 56),Z3263⟩,⟨Z336,(R (R Z1314 u28 28) u58 58),Z2258,Z3569⟩,⟨(R u27 Z532 27),(R u27 Z1558 27),(R u121 Z2516 121),Z3823⟩,⟨(R u21 (R u1 Z836 1) 21),Z1810,(R u128 (R u120 Z2905 120) 128),Z3988⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4115,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1107 85),(R u57 Z2074 57),Z3327⟩,⟨(R u65 Z440 65),(R (R u27 Z1362 27) u28 28),(R u37 Z2291 37),Z3620⟩,⟨Z613,(R (R Z1631 u28 28) u64 64),Z2607,Z3879⟩,⟨Z920,(R Z1865 u116 116),(R u121 Z2937 121),Z4017⟩⟩,⟨⟨⟨Z152,Z4135,Z152,Z152⟩,Z1180,(R Z2164 u110 110),Z3436⟩,⟨Z481,(R Z1445 u91 91),(R u46 Z2351 46),Z3668⟩,⟨Z698,Z1734,Z2663,Z3918⟩,⟨Z968,(R u46 (R u37 Z1910 37) 46),(R u121 Z3027 121),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4078,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1026,(R u101 Z1987 101),(R u62 (R u46 Z3178 46) 62)⟩,⟨Z184,(R u57 (R u27 Z1239 27) 57),Z2219,Z3519⟩,⟨(R u15 Z513 15),(R u62 Z1516 62),Z2420,Z3775⟩,⟨Z793,Z1774,(R Z2829 u56 56),Z3946⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4101,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1069 85),Z2048,(R u128 (R u120 Z3299 120) 128)⟩,⟨Z380,Z1319,Z2262,Z3575⟩,⟨(R (R Z561 u79 79) u91 91),Z1562,(R Z2563 u58 58),Z3833⟩,⟨(R u85 (R u65 Z868 65) 85),Z1817,(R u57 Z2925 57),Z3994⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4119,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1130 21),(R u121 Z2093 121),Z3334⟩,⟨Z455,(R (R (R u27 Z1366 27) u28 28) u59 59),(R u101 Z2322 101),Z3644⟩,⟨Z618,(R u37 (R u1 Z1677 1) 37),(R Z2618 u59 59),Z3883⟩,⟨Z925,(R Z1869 u116 116),(R u121 Z2941 121),Z4022⟩⟩,⟨⟨⟨Z158,Z4143,Z158,Z158⟩,Z1193,(R Z2168 u110 110),Z3446⟩,⟨Z489,(R u85 Z1478 85),(R u15 Z2386 15),Z3708⟩,⟨(R Z723 u110 110),Z1751,(R u37 (R u21 Z2719 21) 37),Z3925⟩,⟨(R Z983 u91 91),(R u101 Z1934 101),(R u121 Z3039 121),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4082,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1039 u116 116),(R u101 Z1998 101),(R (R Z3233 u59 59) u64 64)⟩,⟨Z188,(R u57 (R u27 Z1251 27) 57),Z2250,Z3525⟩,⟨(R u15 Z519 15),Z1532,(R u46 Z2437 46),Z3783⟩,⟨Z797,Z1796,(R u120 Z2839 120),Z3950⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4105,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1078 21),(R u120 Z2053 120),(R u128 (R Z3313 u126 126) 128)⟩,⟨Z404,Z1335,Z2266,Z3589⟩,⟨Z567,(R u27 Z1571 27),Z2586,Z3854⟩,⟨Z894,Z1830,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4000⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4125,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1140 21),(R u121 Z2106 121),Z3353⟩,⟨Z465,Z1434,(R u62 (R u46 Z2339 46) 62),Z3652⟩,⟨Z654,(R u101 (R u65 Z1703 65) 101),(R Z2641 u116 116),Z3900⟩,⟨Z932,(R u101 Z1890 101),(R u121 Z2945 121),Z4026⟩⟩,⟨⟨⟨Z164,Z4149,Z164,Z164⟩,(R Z1206 u56 56),(R (R Z2191 u44 44) u59 59),Z3465⟩,⟨Z496,(R u85 Z1493 85),Z2390,Z3718⟩,⟨(R u15 Z749 15),Z1755,(R u101 (R u85 Z2745 85) 101),Z3929⟩,⟨Z990,(R Z1957 u110 110),(R Z3102 u116 116),Z4049⟩⟩⟩,⟨⟨⟨⟨Z35,Z4086,Z35,Z35⟩,(R u21 Z1046 21),Z2020,(R u128 Z3239 128)⟩,⟨Z291,Z1288,Z2254,Z3563⟩,⟨(R u27 (R u15 Z524 15) 27),(R Z1550 u126 126),(R u128 Z2471 128),Z3792⟩,⟨Z817,Z1800,(R u128 (R u120 Z2893 120) 128),(R Z3958 u60 60)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4109,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1085 21),(R u120 Z2057 120),Z3321⟩,⟨(R u1 Z411 1),Z1339,Z2271,Z3616⟩,⟨(R (R Z590 u28 28) u44 44),(R (R Z1604 u79 79) u91 91),(R Z2591 u116 116),Z3873⟩,⟨Z903,(R Z1844 u44 44),(R u121 Z2933 121),(R Z4011 u60 60)⟩⟩,⟨⟨⟨Z141,(R Z4130 u60 60),Z141,Z141⟩,(R u85 Z1158 85),(R (R Z2141 u44 44) u58 58),Z3418⟩,⟨Z474,Z1438,(R u62 (R u46 Z2345 46) 62),Z3660⟩,⟨(R u46 Z675 46),Z1724,(R Z2645 u116 116),Z3909⟩,⟨(R u27 Z945 27),(R u101 Z1896 101),(R u121 Z2980 121),(R Z4031 u60 60)⟩⟩,⟨⟨⟨Z175,(R Z4157 u60 60),Z175,Z175⟩,Z1219,(R Z2196 u59 59),Z3500⟩,⟨Z500,Z1503,(R u15 Z2395 15),Z3724⟩,⟨(R u15 Z782 15),Z1760,(R u62 Z2771 62),Z3933⟩,⟨Z999,(R u37 Z1961 37),(R u57 Z3117 57),Z4068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4073,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1018,(R u37 Z1974 37),(R u121 Z3150 121)⟩,⟨Z181,(R u120 Z1228 120),Z2215,Z3512⟩,⟨Z505,(R u62 Z1513 62),Z2409,Z3762⟩,⟨Z789,Z1770,Z2806,Z3942⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4092,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1064 85),(R u120 Z2043 120),(R u128 (R u120 Z3295 120) 128)⟩,⟨(R (R Z352 u69 69) u79 79),Z1315,Z2259,Z3570⟩,⟨Z542,(R u27 (R u15 Z1559 15) 27),Z2537,Z3824⟩,⟨(R u21 (R u1 Z842 1) 21),Z1811,(R u120 (R Z2908 u116 116) 120),Z3989⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4116,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1109 85),(R u57 Z2076 57),Z3328⟩,⟨(R u65 Z441 65),(R (R (R u27 Z1363 27) u28 28) u59 59),(R u101 Z2316 101),Z3632⟩,⟨Z614,(R (R Z1632 u28 28) u64 64),Z2613,Z3880⟩,⟨Z922,Z1866,(R u121 Z2938 121),Z4019⟩⟩,⟨⟨⟨Z153,Z4136,Z153,Z153⟩,Z1182,(R Z2165 u110 110),Z3437⟩,⟨Z484,(R u21 Z1449 21),Z2382,Z3670⟩,⟨(R Z719 u110 110),Z1735,Z2700,Z3921⟩,⟨Z969,(R u37 Z1911 37),(R u121 Z3028 121),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4079,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1029,(R u101 Z1995 101),(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩,⟨Z185,(R u57 Z1242 57),Z2220,Z3521⟩,⟨(R u27 Z515 27),(R u62 Z1518 62),Z2425,Z3776⟩,⟨Z794,Z1782,(R Z2830 u56 56),Z3947⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4102,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u120 Z2049 120),(R u128 (R u120 Z3307 120) 128)⟩,⟨Z401,Z1325,Z2263,Z3577⟩,⟨(R (R Z563 u79 79) u91 91),(R u15 Z1563 15),(R Z2565 u58 58),Z3835⟩,⟨(R u85 (R u65 Z873 65) 85),Z1818,(R u57 Z2926 57),Z3996⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4121 u60 60),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1131 21),(R u121 Z2096 121),Z3337⟩,⟨Z459,(R (R u27 Z1367 27) u59 59),(R Z2325 u110 110),Z3645⟩,⟨(R Z643 u5 5),(R u37 (R u1 Z1678 1) 37),(R Z2620 u59 59),Z3885⟩,⟨Z927,(R Z1870 u116 116),(R u121 Z2942 121),Z4023⟩⟩,⟨⟨⟨Z159,(R Z4145 u60 60),Z159,Z159⟩,Z1196,(R Z2169 u110 110),Z3447⟩,⟨Z491,(R u85 Z1481 85),Z2387,Z3713⟩,⟨(R u15 Z745 15),Z1752,(R u37 (R u21 Z2720 21) 37),Z3926⟩,⟨(R Z986 u91 91),(R u101 Z1937 101),(R u128 Z3084 128),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4083,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1040 u116 116),Z2011,(R (R Z3234 u59 59) u64 64)⟩,⟨Z284,(R u121 Z1268 121),Z2251,Z3545⟩,⟨(R u27 Z520 27),Z1538,(R u46 Z2439 46),Z3784⟩,⟨Z814,Z1797,Z2849,Z3951⟩⟩,⟨⟨⟨Z87,Z4106,Z87,Z87⟩,(R u21 Z1080 21),(R u120 Z2054 120),Z3317⟩,⟨Z405,Z1336,Z2267,Z3613⟩,⟨(R Z586 u28 28),(R u27 (R u15 Z1572 15) 27),(R Z2588 u116 116),Z3861⟩,⟨Z898,(R Z1839 u44 44),(R u121 Z2930 121),Z4002⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4126,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1142 21),(R u121 Z2109 121),Z3388⟩,⟨Z469,Z1435,(R u62 (R u46 Z2341 46) 62),Z3653⟩,⟨(R (R Z665 u69 69) u79 79),(R u101 (R u65 Z1704 65) 101),(R Z2642 u116 116),Z3903⟩,⟨Z936,(R u101 Z1891 101),(R u121 Z2974 121),Z4027⟩⟩,⟨⟨⟨Z172,(R Z4151 u60 60),Z172,Z172⟩,Z1213,(R (R Z2193 u44 44) u59 59),Z3467⟩,⟨Z497,Z1496,(R u15 Z2391 15),Z3719⟩,⟨Z777,Z1756,(R u101 (R u85 Z2746 85) 101),Z3930⟩,⟨Z992,Z1958,(R u62 (R u57 Z3106 57) 62),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4088,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1050 21),Z2022,(R u128 Z3240 128)⟩,⟨(R Z298 u69 69),(R (R Z1310 u28 28) u58 58),Z2255,Z3564⟩,⟨(R u27 Z528 27),(R u27 Z1554 27),(R Z2483 u110 110),Z3810⟩,⟨Z818,Z1801,(R u128 (R u120 Z2894 120) 128),Z3960⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4111 u60 60),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1086 21),Z2064,Z3322⟩,⟨(R u1 Z417 1),Z1340,Z2274,Z3617⟩,⟨(R (R Z591 u28 28) u44 44),Z1606,(R Z2593 u116 116),Z3874⟩,⟨Z904,Z1845,(R u121 Z2934 121),(R Z4012 u60 60)⟩⟩,⟨⟨⟨Z146,Z4132,Z146,Z146⟩,(R u85 Z1159 85),Z2145,Z3432⟩,⟨Z475,Z1439,(R u62 (R u46 Z2346 46) 62),Z3661⟩,⟨(R u46 Z678 46),Z1726,Z2650,Z3913⟩,⟨(R u27 Z954 27),(R u101 (R Z1904 u69 69) 101),(R u121 Z2981 121),Z4033⟩⟩,⟨⟨⟨Z176,Z4160,Z176,Z176⟩,(R u120 Z1221 120),Z2198,Z3505⟩,⟨Z501,(R u62 Z1504 62),(R u15 Z2398 15),Z3742⟩,⟨(R u15 Z783 15),Z1761,(R Z2776 u56 56),Z3934⟩,⟨(R Z1011 u28 28),(R u37 Z1962 37),(R u57 Z3118 57),Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4074,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1020,(R u101 Z1985 101),(R Z3155 u126 126)⟩,⟨Z182,Z1229,Z2217,Z3515⟩,⟨Z506,Z1514,Z2413,Z3763⟩,⟨Z790,Z1771,Z2823,Z3943⟩⟩,⟨⟨⟨Z61,(R Z4097 u60 60),Z61,Z61⟩,(R u85 Z1066 85),(R u120 Z2045 120),(R u128 Z3297 128)⟩,⟨Z353,Z1316,Z2260,Z3572⟩,⟨Z547,(R u27 Z1560 27),Z2541,Z3825⟩,⟨(R u21 (R u1 Z847 1) 21),Z1813,(R u57 Z2923 57),Z3991⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4117,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1112 85),(R u57 Z2080 57),Z3331⟩,⟨(R u65 Z443 65),(R (R (R u27 Z1364 27) u28 28) u59 59),(R u101 Z2317 101),Z3635⟩,⟨Z615,(R u37 (R u1 Z1666 1) 37),(R Z2615 u59 59),Z3881⟩,⟨Z923,(R Z1867 u116 116),(R u121 Z2939 121),Z4020⟩⟩,⟨⟨⟨Z155,(R Z4138 u60 60),Z155,Z155⟩,Z1187,(R Z2166 u110 110),Z3439⟩,⟨Z486,(R u21 Z1452 21),Z2383,Z3689⟩,⟨(R Z720 u110 110),Z1749,(R u37 (R u21 Z2710 21) 37),Z3922⟩,⟨Z972,(R u46 (R u37 Z1913 37) 46),(R u121 Z3036 121),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4080,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1037 u116 116),(R u101 Z1996 101),Z3211⟩,⟨Z186,(R u57 Z1245 57),Z2221,Z3522⟩,⟨Z516,(R u62 Z1519 62),(R Z2432 u79 79),Z3778⟩,⟨Z795,Z1785,(R u120 Z2837 120),Z3948⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4103,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1076,Z2050,(R u128 (R u120 Z3308 120) 128)⟩,⟨Z402,Z1328,Z2264,Z3578⟩,⟨(R (R Z564 u79 79) u91 91),(R u27 Z1566 27),(R Z2566 u58 58),Z3840⟩,⟨(R u85 (R u65 Z875 65) 85),Z1822,(R u57 Z2927 57),Z3998⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4123,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1132 21),(R u121 Z2100 121),Z3339⟩,⟨Z462,Z1431,(R u62 (R u46 Z2332 46) 62),Z3649⟩,⟨Z650,(R u101 (R u65 Z1692 65) 101),Z2636,Z3886⟩,⟨Z929,(R u37 (R Z1888 u5 5) 37),(R u121 Z2943 121),Z4024⟩⟩,⟨⟨⟨Z160,Z4147,Z160,Z160⟩,Z1199,Z2170,Z3449⟩,⟨Z492,(R u85 Z1482 85),Z2388,Z3715⟩,⟨(R u15 Z747 15),Z1753,(R u101 (R u85 Z2736 85) 101),Z3927⟩,⟨(R Z988 u91 91),(R u101 Z1938 101),(R u128 Z3085 128),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4084,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1041 u116 116),Z2016,(R (R Z3236 u59 59) u64 64)⟩,⟨Z287,(R u121 Z1271 121),Z2252,Z3546⟩,⟨Z521,Z1543,(R (R Z2460 u44 44) u64 64),Z3787⟩,⟨Z815,Z1798,(R u128 (R u120 Z2887 120) 128),Z3952⟩⟩,⟨⟨⟨Z88,Z4107,Z88,Z88⟩,(R u21 Z1081 21),Z2055,Z3318⟩,⟨Z406,Z1337,Z2268,Z3614⟩,⟨(R (R Z588 u28 28) u44 44),(R u15 Z1573 15),(R Z2589 u116 116),Z3866⟩,⟨Z899,(R Z1842 u44 44),(R u121 Z2931 121),Z4004⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4127,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1144 21),Z2112,Z3412⟩,⟨Z471,Z1436,(R u46 Z2342 46),Z3654⟩,⟨(R (R Z670 u69 69) u79 79),Z1712,(R Z2643 u116 116),Z3906⟩,⟨(R u27 Z941 27),(R u101 Z1892 101),(R u121 Z2975 121),Z4028⟩⟩,⟨⟨⟨Z173,Z4153,Z173,Z173⟩,(R u120 Z1215 120),(R (R Z2194 u44 44) u59 59),Z3488⟩,⟨Z498,Z1500,(R u15 Z2392 15),Z3721⟩,⟨(R u15 Z778 15),Z1757,Z2753,Z3931⟩,⟨Z995,(R u37 Z1959 37),(R u62 (R u57 Z3111 57) 62),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4089,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 (R Z1059 u5 5) 21),Z2029,(R u128 Z3242 128)⟩,⟨(R u15 Z309 15),(R (R Z1311 u28 28) u58 58),Z2256,Z3566⟩,⟨(R u27 (R u15 Z529 15) 27),(R u15 Z1556 15),Z2488,Z3816⟩,⟨Z821,Z1808,(R u128 (R u120 Z2899 120) 128),Z3982⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4113,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1103 85),(R u57 Z2067 57),Z3323⟩,⟨(R u65 Z434 65),(R u27 Z1352 27),(R u46 (R u37 Z2278 37) 46),Z3618⟩,⟨Z593,(R (R Z1628 u28 28) u64 64),Z2594,Z3875⟩,⟨Z906,Z1848,(R u121 Z2935 121),Z4015⟩⟩,⟨⟨⟨Z149,Z4133,Z149,Z149⟩,(R u85 Z1166 85),Z2152,Z3433⟩,⟨Z476,Z1440,(R u62 (R u46 Z2348 46) 62),Z3663⟩,⟨(R u46 Z684 46),Z1727,Z2651,(R Z3915 u60 60)⟩,⟨(R u27 Z956 27),Z1905,(R u121 Z2982 121),Z4035⟩⟩,⟨⟨⟨Z177,Z4161,Z177,Z177⟩,(R u120 Z1224 120),Z2201,Z3508⟩,⟨Z502,(R u62 Z1507 62),Z2399,Z3756⟩,⟨(R u15 Z784 15),Z1762,(R u120 Z2791 120),Z3935⟩,⟨(R Z1013 u28 28),(R u37 Z1969 37),(R u57 Z3124 57),Z4070⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
