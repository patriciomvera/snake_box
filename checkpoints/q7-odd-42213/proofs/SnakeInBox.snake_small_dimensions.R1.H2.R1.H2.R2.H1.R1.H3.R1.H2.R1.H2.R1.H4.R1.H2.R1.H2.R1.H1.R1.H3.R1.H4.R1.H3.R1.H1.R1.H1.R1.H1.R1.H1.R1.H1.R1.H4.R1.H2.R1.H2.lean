import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2751072 : Store4 := (node (node (node (node (node (lf 57349) (lf 3691421747) (lf 140202833862863) (lf 3482023)) (node (lf 1187857) (lf 140200551866551) (lf 110016382146554406048989228) (lf 139648446742556)) (node (lf 118209782145159) (lf 7315529805) (lf 141304358969569) (lf 139649252048936)) (node (lf 22542605918217) (lf 14430150857) (lf 3424567) (lf 131955623329876))) (node (node (lf 2483101701) (lf 34638307680279) (lf 59930162274341) (lf 3416479)) (node (lf 46730922074131) (lf 1614019) (lf 9372026984762365821102) (lf 16107044894)) (node (lf 1286173) (lf 7449862223) (lf 3514795) (lf 13087719478)) (node (lf 1417379) (lf 15101141145) (lf 3211591) (lf 136354475212896))) (node (node (lf 11208302727) (lf 136901614297257) (lf 8121016421) (lf 131951059927056)) (node (lf 99516071190675) (lf 56630151028807) (lf 679987) (lf 14228414548)) (node (lf 1351843) (lf 62128917192721) (lf 3244315) (lf 14362001475)) (node (lf 15906250925) (lf 6510321749) (lf 3490133) (lf 16644923512))) (node (node (lf 92919001325703) (lf 103916332482716) (lf 8121098281) (lf 126454038577176)) (node (lf 47832447000599) (lf 12101424440460528091144) (lf 25502367836) (lf 17046683683)) (node (lf 1368103) (lf 1531274456545771588) (lf 3244331) (lf 116561655005256)) (node (lf 3288719401) (lf 53332690001951) (lf 3440993) (lf 3288719401)))) (node (node (node (lf 9518817198302440767492) (lf 3691405331) (lf 1585320401457348688) (lf 3539315)) (node (lf 6493974569610265067656) (lf 139650796011694) (lf 69826572574823) (lf 12080021534)) (node (lf 153933305790484) (lf 7315628109) (lf 141303889133792) (lf 109963242962996)) (node (lf 92919941079177) (lf 16711950551) (lf 3277119) (lf 14362116182))) (node (node (lf 4630683653) (lf 1396146124410372118) (lf 7449927751) (lf 3359103)) (node (lf 29139004497941) (lf 55531042054213) (lf 62129856946225) (lf 11275624488)) (node (lf 8117414157133615939732) (lf 14966972615) (lf 3178761) (lf 123157516910646)) (node (lf 1532079) (lf 1117010369560772760) (lf 3424585) (lf 1925220))) (node (node (lf 13356032135) (lf 136901614182553) (lf 7584145481) (lf 10200834072)) (node (lf 117108525703317) (lf 56630687883271) (lf 1745077) (lf 15033720928)) (node (lf 29139809902597) (lf 132506252353741) (lf 3178789) (lf 819267)) (node (lf 15906218125) (lf 6241820749) (lf 3424599) (lf 139654083887216))) (node (node (lf 92919001325701) (lf 8523341883) (lf 893035) (lf 136349643374616)) (node (lf 30238650327047) (lf 745551) (lf 69826438225983) (lf 11274838056)) (node (lf 56628540137479) (lf 1761367) (lf 3178801) (lf 126457259802696)) (node (lf 3288702993) (lf 69825364451415) (lf 3228003) (lf 3288702993)))) (node (node (node (lf 1597573) (lf 169328347856916) (lf 193520556818512) (lf 3424633)) (node (lf 1543675923) (lf 21475344432) (lf 69826438291503) (lf 13422362654)) (node (lf 6789122479188201341064) (lf 13758931085) (lf 3227907) (lf 12080414772)) (node (lf 792726454291169416) (lf 16711868569) (lf 3440961) (lf 131955757547606))) (node (node (lf 11074117765) (lf 105015642742935) (lf 13208364209366475784230) (lf 3506559)) (node (lf 46732801155093) (lf 97926090784102505085681668) (lf 1153054011731837136) (lf 12215148598)) (node (lf 88521223381137) (lf 53331750412361) (lf 3293461) (lf 15772074038)) (node (lf 1417261) (lf 104576584825608357357961242) (lf 3293515) (lf 15435915366))) (node (node (lf 40133852209159) (lf 11585104751532957909018) (lf 6912811049) (lf 100065759117336)) (node (lf 17044108140563) (lf 127007083520135) (lf 2105593) (lf 15436374118)) (node (lf 55528894275589) (lf 132505178546321) (lf 3326245) (lf 876611)) (node (lf 4228243495) (lf 123709890928797) (lf 3391835) (lf 4228243495))) (node (node (lf 110512261243017) (lf 4228243487) (lf 1941739) (lf 92369446043676)) (node (lf 84022336846697872777953286) (lf 1794253) (lf 1720444884026638398) (lf 117659019165736)) (node (lf 127005338443943) (lf 1540278906820018198) (lf 3375413) (lf 136352864600136)) (node (lf 7583703057) (lf 52232641437727) (lf 3309929) (lf 7583703057)))) (node (node (node (lf 1597587) (lf 103916265447589) (lf 106993846205060452603936802) (lf 3187075)) (node (lf 84672462880915) (lf 565315) (lf 132507192058063) (lf 819230)) (node (lf 10404224882845128286226) (lf 6376005711) (lf 3326211) (lf 131953475846196)) (node (lf 385069) (lf 16711852233) (lf 3178821) (lf 126458870415456))) (node (node (lf 2617434119) (lf 104465886920854) (lf 130857387475110) (lf 9664225296)) (node (lf 83417800140907063963435012) (lf 954873085387358340) (lf 1153054011597390000) (lf 1597603)) (node (lf 303139) (lf 62128917192781) (lf 3408153) (lf 13422362691)) (node (lf 3020201997) (lf 6510321755) (lf 3293521) (lf 139653412798566))) (node (node (lf 40133852274697) (lf 104466222637210) (lf 8121000009) (lf 116558433779736)) (node (lf 30238650343447) (lf 1646665) (lf 1007675) (lf 16107044899)) (node (lf 95119098552453) (lf 5704933395) (lf 3326247) (lf 16643981379)) (node (lf 12819243183) (lf 69825498701915) (lf 3211615) (lf 12819243183))) (node (node (lf 95118293082253) (lf 69823216672815) (lf 7584194637) (lf 10469802012)) (node (lf 100615582834823) (lf 1925339) (lf 140754602934462) (lf 11275165736)) (node (lf 127005875364007) (lf 14430036119) (lf 3506485) (lf 14227898452)) (node (lf 132503030800529) (lf 105785658228184424664121374) (lf 3342701) (lf 132503030800529))))) (node (node (node (node (lf 155653) (lf 3959857203) (lf 140202699612375) (lf 3359091)) (node (lf 44531361882121) (lf 140200551833775) (lf 132507057627309) (lf 286750)) (node (lf 963853893275631750) (lf 5436448781) (lf 141304358904033) (lf 100067638165556)) (node (lf 2751782921) (lf 16711868629) (lf 3506487) (lf 136353669906516))) (node (node (lf 4630585349) (lf 11437260579116744491030) (lf 13134568224772871192612) (lf 3441021)) (node (lf 29139004465171) (lf 1630403) (lf 9372022478413690945710) (lf 16643981342)) (node (lf 1279072873654468628) (lf 100949364644900102929432590) (lf 3547567) (lf 109963377180726)) (node (lf 1532077) (lf 16711950489) (lf 3227975) (lf 139653010145376))) (node (node (lf 13355786375) (lf 136901614297241) (lf 6913040457) (lf 136349106503696)) (node (lf 99516339626131) (lf 56630687899719) (lf 1666398938913718322) (lf 14362001443)) (node (lf 1368227) (lf 101553901283135817486237712) (lf 3440925) (lf 14362894422)) (node (lf 12684992677) (lf 53332555767837) (lf 3539285) (lf 17046683755))) (node (node (lf 110512261111943) (lf 1564735) (lf 7583899689) (lf 10201423896)) (node (lf 30238650327059) (lf 14027399367) (lf 208915397443676) (lf 17046986878)) (node (lf 30239724216359) (lf 1531274456545771540) (lf 3260715) (lf 117661166649416)) (node (lf 3288719377) (lf 69825498701903) (lf 3490145) (lf 3288719377)))) (node (node (node (lf 1106053) (lf 92484965266054652776169490) (lf 1585320401457348688) (lf 3252619)) (node (lf 7674638256168252850316) (lf 21475344432) (lf 69826572574799) (lf 12214255646)) (node (lf 1261021641035644936) (lf 14027432133) (lf 3162371) (lf 116560312827956)) (node (lf 101716168319113) (lf 15101255833) (lf 3350935) (lf 126458199326806))) (node (node (lf 4630814725) (lf 1396149973036613654) (lf 7449927719) (lf 3383707)) (node (lf 46731190542357) (lf 46734143692805) (lf 7584194641) (lf 12080021539)) (node (lf 8117414157133615890572) (lf 16040714439) (lf 3326221) (lf 12214632502)) (node (lf 1925295) (lf 6376104027) (lf 3162443) (lf 16107044964))) (node (node (lf 1122313) (lf 1116994424628740248) (lf 7584145449) (lf 10939990040)) (node (lf 99516071190661) (lf 98531217785703672605851654) (lf 16644735156) (lf 819235)) (node (lf 55528894308389) (lf 132505178579089) (lf 3195173) (lf 1597540)) (node (lf 3288719399) (lf 6241820701) (lf 3473751) (lf 139654620758136))) (node (node (lf 110512261111941) (lf 4228309039) (lf 909419) (lf 139648178307096)) (node (lf 47830836371463) (lf 12175328519692063703106) (lf 1720444884832075870) (lf 13087604776)) (node (lf 88859811084653856798556166) (lf 52232641372183) (lf 3211569) (lf 13422649416)) (node (lf 7583703085) (lf 52232909938719) (lf 3342691) (lf 7583703085)))) (node (node (node (lf 1335431) (lf 1387137825643986964) (lf 193520556802128) (lf 3449251)) (node (lf 3422724115) (lf 21475344432) (lf 61029808201775) (lf 14227767326)) (node (lf 17044376608787) (lf 15906480269) (lf 3252619) (lf 126455917625396)) (node (lf 828755251310133384) (lf 15101239497) (lf 3506497) (lf 136353804124246))) (node (node (lf 1543577607) (lf 104465954168998) (lf 131407143297191) (lf 3539327)) (node (lf 29139004465157) (lf 97926681079912863791333380) (lf 1153054011731837104) (lf 548899)) (node (lf 123705863938201) (lf 62128917192783) (lf 3211543) (lf 131953610063926)) (node (lf 3288703013) (lf 122060556427418) (lf 3342667) (lf 15772467302))) (node (node (lf 22541666164741) (lf 12819341499) (lf 8121098341) (lf 10201096216)) (node (lf 30238247673875) (lf 127008023044231) (lf 17249018041) (lf 1925155)) (node (lf 88255274378863047984037892) (lf 132506252353681) (lf 3211559) (lf 1597547)) (node (lf 7449468967) (lf 123709890863261) (lf 3178845) (lf 7449468967))) (node (node (lf 42333143965709) (lf 8523341871) (lf 1958123) (lf 100066027552796)) (node (lf 84023517438318590189256710) (lf 1695939) (lf 140203773386943) (lf 123156577386536)) (node (lf 100616656707719) (lf 1540282755446259734) (lf 3391797) (lf 139651399532616)) (node (lf 91882494582086001678942224) (lf 69825364418591) (lf 3178861) (lf 91882494582086001678942224)))) (node (node (node (lf 873787397950718084) (lf 846777897163456660) (lf 7315693637) (lf 3219847)) (node (lf 1220629) (lf 581699) (lf 132507192058031) (lf 15435874334)) (node (lf 102814874558611) (lf 7449747535) (lf 3350935) (lf 136351522422836)) (node (lf 483373) (lf 14295834777) (lf 3227973) (lf 15033262176))) (node (node (lf 4764917767) (lf 101717107974313) (lf 15503769766) (lf 109960827043856)) (node (lf 83418980732527781374738436) (lf 954875284410613892) (lf 1007699) (lf 13422362659)) (node (lf 319523) (lf 53331750395921) (lf 3424537) (lf 13423370312)) (node (lf 7315234853) (lf 6241869909) (lf 3375445) (lf 16107044971))) (node (node (lf 40134926082057) (lf 103916399665309) (lf 8120999977) (lf 117657945423896)) (node (lf 47830836387863) (lf 4899528773) (lf 8523833435) (lf 16107462768)) (node (lf 99517145063557) (lf 6107619411) (lf 3522857) (lf 16644595832)) (node (lf 16040468655) (lf 53332690034719) (lf 3318163) (lf 16040468655))) (node (node (lf 112710479126669) (lf 69823216672799) (lf 7584194605) (lf 126454307012636)) (node (lf 118207768879239) (lf 1053962173398220994) (lf 1153061708313116862) (lf 15771959336)) (node (lf 127005875298439) (lf 122609976533143) (lf 3522869) (lf 126458065109076)) (node (lf 797232803100295312) (lf 105785658223678075989245982) (lf 3211631) (lf 797232803100295312))))) (node (node (node (node (lf 155655) (lf 3557187603) (lf 1008928926708973774) (lf 3391859)) (node (lf 44533509398541) (lf 139650796044470) (lf 130307833036972) (lf 1335326)) (node (lf 1253401) (lf 6241755205) (lf 141303956250849) (lf 12080144436)) (node (lf 3288670217) (lf 14430150809) (lf 3522871) (lf 139652204838996))) (node (node (lf 2483134469) (lf 1396149973036711974) (lf 1892455) (lf 3506557)) (node (lf 46732801122323) (lf 1613893) (lf 1974385) (lf 17046683678)) (node (lf 1279072873654419468) (lf 14027448519) (lf 3358983) (lf 116560447045686)) (node (lf 1925293) (lf 16711753881) (lf 3293511) (lf 15435874404))) (node (node (lf 13355835527) (lf 101716973658265) (lf 6913040425) (lf 139647641436176)) (node (lf 86321931657349) (lf 47833655336967) (lf 2040021) (lf 14362632278)) (node (lf 1351717) (lf 132506252353743) (lf 3490077) (lf 15033172035)) (node (lf 11611185293) (lf 6510321741) (lf 3359063) (lf 17047576702))) (node (node (lf 92918464454789) (lf 4228341815) (lf 8120770601) (lf 15771828248)) (node (lf 47830836371475) (lf 13490512009) (lf 25502253148) (lf 98967321215016)) (node (lf 30239321546759) (lf 1531270608053633044) (lf 3309867) (lf 123158724870216)) (node (lf 7583703087) (lf 53332689936415) (lf 3514795) (lf 7583703087)))) (node (node (node (lf 1204357) (lf 1482805) (lf 193520556818524) (lf 3375481)) (node (lf 7674638256168252833928) (lf 21475344432) (lf 69826572574767) (lf 548894)) (node (lf 153933305790472) (lf 15906513101) (lf 3187075) (lf 117659824472116)) (node (lf 6789194545579406164104) (lf 16711868617) (lf 3375425) (lf 14362173526))) (node (node (lf 10000343173) (lf 105015777091751) (lf 6912794663) (lf 3408255)) (node (lf 29138736029701) (lf 55531042086981) (lf 7584194609) (lf 12080930868)) (node (lf 52228882915351) (lf 13893165199) (lf 3178773) (lf 126456051843126)) (node (lf 1532067) (lf 6376087635) (lf 3195211) (lf 16643981412))) (node (node (lf 13745036271623) (lf 4228341811) (lf 8121016393) (lf 92369177608216)) (node (lf 99516339626117) (lf 127007486189767) (lf 2039929) (lf 1335396)) (node (lf 29140078338053) (lf 132506252353737) (lf 3227941) (lf 15435874371)) (node (lf 4228259887) (lf 105180088500219139439820828) (lf 3490135) (lf 4228259887))) (node (node (lf 92919001391241) (lf 4228309023) (lf 876643) (lf 10469228572)) (node (lf 47832447049751) (lf 1695949) (lf 1720444884832075838) (lf 109962437656616)) (node (lf 88859811120685952352403462) (lf 1540282755446358086) (lf 3244337) (lf 15772221512)) (node (lf 3288670225) (lf 69825364451359) (lf 3457381) (lf 3288670225)))) (node (node (node (lf 1597575) (lf 1387137825643986964) (lf 9445746397716005126304) (lf 3506553)) (node (lf 10134659219) (lf 2621488) (lf 110620845065368920025317422) (lf 14362001438)) (node (lf 32437673631771) (lf 8707854109071898083468) (lf 3260675) (lf 12080472116)) (node (lf 828759099802173576) (lf 16711950549) (lf 3522881) (lf 139652339056726))) (node (node (lf 2617319431) (lf 104465954168982) (lf 15973802182) (lf 9663922192)) (node (lf 46732801187861) (lf 117111747322053) (lf 1085498367919390896) (lf 1597475)) (node (lf 123705863938193) (lf 53331750412305) (lf 3277079) (lf 136351656640566)) (node (lf 3288702989) (lf 1810525) (lf 3359055) (lf 131956831289446))) (node (node (lf 40133852209157) (lf 12685107355) (lf 7584129097) (lf 13087473688)) (node (lf 47830433718291) (lf 7896134315035445444742) (lf 1040507) (lf 1335403)) (node (lf 88255274414894044026257412) (lf 5839167571) (lf 3227943) (lf 16107044931)) (node (lf 4228243471) (lf 1826911) (lf 3293533) (lf 4228243471))) (node (node (lf 9887797121270329483268) (lf 8523341855) (lf 1941613) (lf 116558702215196)) (node (lf 100615582834835) (lf 1925327) (lf 140754603065566) (lf 11275108392)) (node (lf 127005875314855) (lf 14967038151) (lf 3424565) (lf 117661971955796)) (node (lf 132503030849705) (lf 69825364353055) (lf 3244397) (lf 132503030849705)))) (node (node (node (lf 1089541) (lf 1499191) (lf 7315693605) (lf 3375485)) (node (lf 15944596496403) (lf 680003) (lf 140203907735759) (lf 876574)) (node (lf 120407060603027) (lf 6375989319) (lf 3416479) (lf 139650057355316)) (node (lf 876591) (lf 16711852185) (lf 3293509) (lf 15772418144))) (node (node (lf 4765048839) (lf 101717107974297) (lf 130857387475110) (lf 116557896908816)) (node (lf 83418980840616371454885892) (lf 1630279) (lf 1007667) (lf 13423108168)) (node (lf 417827) (lf 62128917192777) (lf 3490073) (lf 14227767363)) (node (lf 11879686309) (lf 6241869853) (lf 3391829) (lf 16108052592))) (node (node (lf 79791760605864921497911300) (lf 103915996946589) (lf 6778593321) (lf 123155503644696)) (node (lf 30238247673863) (lf 40136939708425) (lf 208915397443676) (lf 16643981347)) (node (lf 6641602578041397330052) (lf 5839151123) (lf 3162411) (lf 17046683715)) (node (lf 12819226791) (lf 53332690001999) (lf 3375457) (lf 12819226791))) (node (node (lf 112711552966797) (lf 69823216607263) (lf 7315693645) (lf 131951865233436)) (node (lf 118209782161559) (lf 5436448837) (lf 140203706269886) (lf 131952670539816)) (node (lf 1384489) (lf 122060220711062) (lf 3359031) (lf 14227955796)) (node (lf 1080961229026328744) (lf 140202833862875) (lf 3285391) (lf 1080961229026328744))))) (node (node (node (node (lf 548871) (lf 3959873587) (lf 1843297) (lf 3506547)) (node (lf 44533509398537) (lf 139650796044462) (lf 1957999) (lf 11274616862)) (node (lf 1261021641035644936) (lf 7315497029) (lf 141304291786976) (lf 13087703092)) (node (lf 10920688686960707141640) (lf 15101255881) (lf 3359035) (lf 123159664394326))) (node (node (lf 2483200005) (lf 1396149973036711958) (lf 6913024039) (lf 3539325)) (node (lf 15944596496389) (lf 46734412161093) (lf 7584211053) (lf 11274616867)) (node (lf 8117288054694580748428) (lf 14027448463) (lf 3383707) (lf 117659958689846)) (node (lf 1433763) (lf 1008923978503880856) (lf 3342663) (lf 876644))) (node (node (lf 13355901063) (lf 136901614280873) (lf 8121098343) (lf 10200793112)) (node (lf 99516339658901) (lf 56630687948871) (lf 2039989) (lf 15033172003)) (node (lf 29140078370853) (lf 132505178579145) (lf 3522845) (lf 15033983072)) (node (lf 15906218149) (lf 6510321693) (lf 3408215) (lf 136355548954736))) (node (node (lf 110510650499205) (lf 4228341791) (lf 13282196226605658472488) (lf 131951596797976)) (node (lf 47832446984211) (lf 936859236700815496) (lf 2089087) (lf 100066832859176)) (node (lf 56628540203047) (lf 1531274456545656852) (lf 3326251) (lf 13422592072)) (node (lf 3288703017) (lf 69825498701855) (lf 3539297) (lf 3288703017)))) (node (node (node (lf 1335429) (lf 169328347856932) (lf 1585320401457348688) (lf 3408249)) (node (lf 1204243) (lf 2621502) (lf 69826438291535) (lf 1597470)) (node (lf 153933305774088) (lf 15906480325) (lf 3195139) (lf 123157382692916)) (node (lf 828759099802173604) (lf 14430052505) (lf 3408193) (lf 15772336214))) (node (node (lf 11074084997) (lf 105015777091735) (lf 61029808136231) (lf 3441023)) (node (lf 46730922074117) (lf 55531042021381) (lf 7583965233) (lf 12214255651)) (node (lf 52231030431767) (lf 1712209) (lf 3277077) (lf 12214689846)) (node (lf 1053944579064430754) (lf 6376087579) (lf 3244363) (lf 17046683748))) (node (node (lf 22541666164743) (lf 4228341787) (lf 8121016361) (lf 98966247473176)) (node (lf 1237015) (lf 127008023060679) (lf 3080313) (lf 15435874339)) (node (lf 55528894341157) (lf 123709085524113) (lf 3309861) (lf 15436636262)) (node (lf 7449485359) (lf 123709890977949) (lf 3539287) (lf 7449485359))) (node (node (lf 110512261177481) (lf 8523341879) (lf 1007723) (lf 10469269532)) (node (lf 47832446984199) (lf 1679555) (lf 1720444884831944766) (lf 116559507521576)) (node (lf 100617059377319) (lf 1540282755446358038) (lf 3309875) (lf 131954818023496)) (node (lf 7583703081) (lf 69825364418639) (lf 3457383) (lf 7583703081)))) (node (node (node (lf 1335443) (lf 169328347742228) (lf 6913040483) (lf 3539321)) (node (lf 10403111059) (lf 1597507) (lf 140203907735783) (lf 15033171998)) (node (lf 50029859676187) (lf 5436465223) (lf 3293443) (lf 15772057652)) (node (lf 828759099802157192) (lf 15101239449) (lf 3547567) (lf 15033204832))) (node (node (lf 4764803079) (lf 101167352037526) (lf 15973802150) (lf 98965710602256)) (node (lf 46732801122309) (lf 918844288368394372) (lf 1153054011731607728) (lf 1335363)) (node (lf 1335331) (lf 53331750395977) (lf 3375385) (lf 139650191573046)) (node (lf 7315267629) (lf 53332555817045) (lf 3178833) (lf 136354877866086))) (node (node (lf 22541666230281) (lf 12819325083) (lf 7584129065) (lf 109961363914776)) (node (lf 17044108140551) (lf 8486430125394151096454) (lf 1007707) (lf 1925283)) (node (lf 99517413531813) (lf 6107603027) (lf 3309863) (lf 16107724912)) (node (lf 7449600047) (lf 53332690034775) (lf 3342685) (lf 7449600047))) (node (node (lf 86321394720901) (lf 69823216705567) (lf 7584194661) (lf 123155772080156)) (node (lf 118207768879251) (lf 1794243) (lf 140754603065534) (lf 126455112319016)) (node (lf 127004935774343) (lf 14967038103) (lf 3473717) (lf 123159530176596)) (node (lf 132503030833321) (lf 105784551419033653416149022) (lf 3309933) (lf 132503030833321)))) (node (node (node (lf 1409359877) (lf 34638307680295) (lf 6778560549) (lf 3391869)) (node (lf 29138736029715) (lf 811075) (lf 140203773452495) (lf 1925150)) (node (lf 120409073885339) (lf 7449731143) (lf 3449251) (lf 12214362166)) (node (lf 10994736881380318609442) (lf 16711950537) (lf 3342661) (lf 131956428636256))) (node (node (lf 79187223900077411688054791) (lf 101717107875993) (lf 7584145509) (lf 117657408552976)) (node (lf 86321931657363) (lf 47834058006599) (lf 811091) (lf 14227767331)) (node (lf 811043) (lf 53331750363153) (lf 3522841) (lf 14228676692)) (node (lf 12685025453) (lf 53332555767885) (lf 3424597) (lf 16643981419))) (node (node (lf 110510650499207) (lf 103916332548268) (lf 8121098313) (lf 10201366552)) (node (lf 47830433718279) (lf 5436416071) (lf 25502367852) (lf 16644333688)) (node (lf 810742502000967812) (lf 1744981) (lf 3195179) (lf 17047249022)) (node (lf 1450033) (lf 69825498701911) (lf 3408225) (lf 1450033))) (node (node (lf 25840603766799) (lf 96114251522628260181950494) (lf 7315693613) (lf 136349911810076)) (node (lf 118209782145171) (lf 6241787981) (lf 141304358969585) (lf 136350717116456)) (node (lf 26940786663461) (lf 15101255893) (lf 3408183) (lf 15772319828)) (node (lf 1080961229026328720) (lf 140202833862871) (lf 3342703) (lf 1080961229026328720))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xdb23e6c26d051d 0xf741b647cf8586 0x184c2f047d1858e 0x42420687d38a76) (w 0x13ba3eac0b10782 0xd541b747d789aa 0x137425d83608fb3 0x1f7625d84ee8fb7)) (q (w 0x14dc29385c506e5 0xf841b947df821a 0x1f8e05882108fc3 0x18ac2e247e58402) (w 0x1fa6315857c8fcf 0x42411387eb8a6e 0x187a3f6c0b10402 0x1fc62ef87ef8c42))) (q (q (w 0xf143f9c40d09ba 0x38408447f588fa 0x1fe63f385368fef 0x12f411347fb86de) (w 0x18bc2c187fd89de 0x17242e6851f0a42 0x2006260836e8fff 0x3b4401c201044d)) (q (w 0x201e1aa8362900b 0x1874404c62b0c51 0xd5407683709017 0xfcc3ff836e901b) (w 0x842407c35501da 0x1f82408c4c10152 0xe6438547e181b6 0x1d82409c71b0e12)))) (q (q (q (w 0x1e0a40ac39d074a 0x205640a87710736 0x19a432b83990cb1 0xe8c3b24815902a) (w 0xe843b84817874a 0x197240bc8170f42 0x205c3348657073e 0x18a4315860c9033)) (q (w 0x18ac2dd481b899e 0x18842c7481d8b8a 0x208630d85ac903f 0x208e37783970de5) (w 0x18a4412c62b0bb9 0x149c30184c2904f 0x20a630985748c07 0x20ae3b2838f0f0d))) (q (q (w 0x20ac1c583a10ec5 0x20b63f485709057 0x16f2417c49709ed 0x20ce2ef88318c42) (w 0x20d628f8611099d 0x102c412c8250b89 0x20e62938570906f 0xb3c41dc1750875)) (q (w 0x20fe167843a907b 0x164c420c5e50bc5 0x15ca422c4111087 0x21261458847903e) (w 0x13aa425c6130b7d 0x20cc205484d8976 0x213e13784ee8817 0x1e5a428c62b0b19))))) (q (q (q (q (w 0x14cc07848538882 0x14ce3f4858c81e3 0x21562c88829042d 0x80410948578516) (w 0x1516290854490b3 0x178c26785210c29 0x15942ed85b08bc7 0x8da42dc19f05d6)) (q (w 0x131c384485d82e6 0x159a430c77110bf 0x183a2b3c19f0a36 0x218e26785730c42) (w 0x1f741b6486590b2 0x21a6131829290cf 0x21ae372823f0e05 0x21ac122823d0dcd))) (q (q (w 0x21b6310857290d7 0x1d6e36f875b0035 0x1704437c5e50af1 0xd94439c21310e3) (w 0xe3c1d2879290eb 0x1dc41c8876290ef 0x20cc209487790ee 0x21ee229865e90f3)) (q (w 0x5d421e487d8cce 0x220614081ae90ff 0xa52428c8510c51 0x17942e04883908e) (w 0x5040a18192910b 0x22263098610910f 0x20c4307488b8b22 0xd54446c4cf06ca)))) (q (q (q (w 0x22462608364911f 0x8da2b2c565033d 0x4741d9489382ea 0x1a14347801a8767) (w 0x22561e381248d1f 0x225e0a182370d61 0x1cdc07c80f50035 0x14cc14748998ebe)) (q (w 0x20a641486229137 0x85a44ec6130c45 0x220e0a581ef1106 0xa5244fc47709c9) (w 0x1fa430e48a183be 0x135413784e1044a 0x19ac27f86669147 0x229e136828c914b))) (q (q (w 0x22a6137889b0449 0xa3c40fc81f0c3d 0x22b60f882949157 0x199a457c26d0d25) (w 0xf8432348b188ae 0x22d613686469167 0x17ea45bc3df0819 0x17ee24a82eb1042)) (q (w 0x148431785cd10cd 0x8942c085830a3e 0x1722433c26f07be 0x22e631785c98c26) (w 0x12f4260884f06da 0xa4a433c3df10ce 0x184c2c048bb84ea 0x89445ec62f0b03)))))) (q (q (q (q (q (w 0x182c28848bf89de 0x230e00485611183 0xbac00488c10b5d 0x23163f884e09183) (w 0x80410748c78826 0x232e30585ae9193 0x2292466c4550cbd 0x138427284d508ee)) (q (w 0x233e1ef836c914b 0x892468c26f0525 0x209c27748d38402 0x146628d851891ab) (w 0xf9c28e85df0819 0x19ac45286470c3e 0x197c22a866709fe 0x146e26286590782))) (q (q (w 0x160c452c5e50b99 0x23662ee840c91af 0x17141b648db8782 0x236e1aa88db0a4e) (w 0xb3c32d88b3057a 0x131432c851b0cae 0x171429388d88a37 0x137246cc36d1167)) (q (w 0x9bc46948dd89aa 0xf0c05a836291bf 0x238e26a84e091c3 0x149c30e88e58782) (w 0xaf41ef836d0b8a 0x239e262865906aa 0x1932474c7f10825 0x228c0a5865102ea)))) (q (q (q (w 0x147c2ba8161041e 0x130426a84e10c46 0x188c28f85bf06c2 0xf0415484d509c2) (w 0x195c263864f0cbe 0x19ac473865b059e 0x1382473c4c50cb2 0x210c14748eb8c3a)) (q (w 0x98c476c40d1087 0xf0427a84f707aa 0x146c26286590866 0x160c115451b91ce) (w 0x3841b685cd0a42 0xf5415e870d06aa 0x13041b048e784c6 0x14742be85bd0446))) (q (q (w 0x10342ee85df0a4e 0x1c2434482a901b2 0x1c0c38888e7059e 0xf541e08161098e) (w 0x15c43f2422384c6 0x239e112857d0a4e 0x20cc20648ef8982 0x1c8c154836711e3)) (q (w 0x1f92479c3c10e56 0x170429088f58af2 0xb3c47988ef06c6 0x98c1ea83c102c2) (w 0x23c2477c2230162 0x239c39348f18782 0x23c41b184c106aa 0x2c413183d50782))))) (q (q (q (q (w 0x88e0b0822311de 0x13da473c35506d9 0x88e28d84330446 0xa3a477c8ab09c1) (w 0x23c61088847908e 0x1874293857d11a5 0x23de19e841291e7 0x23cc38682cf0e12)) (q (w 0x23ce30f851d0bbe 0x12cc192848305f5 0x13d247cc2a3096e 0x1032111c4330446) (w 0x70425848fb918a 0x36c3ea48fd896e 0x1f5635087190f22 0x220a47fc8b30fc1))) (q (q (w 0x1a2434c88838162 0x220c3c449018d0e 0x240447f86f10e1a 0xbe40d788fd0faa) (w 0xa041d3840505c6 0x13dc1ea832906ea 0x5d40bc84c709ea 0xaf41af83c10446)) (q (w 0x146c2198143080e 0x88e262877482f3 0x88c1bac37509e9 0x220e26286928fab) (w 0xa4a480c8d706e5 0x1c940ba86ef03de 0x14842c68583100a 0x1f842e285cd0a4e)))) (q (q (q (w 0x13dc385869304c6 0xaf43ea84c7098a 0x23f424248058866 0xb8c3c089038962) (w 0xb5417882f9098a 0xa8c27a8329080a 0x12dc3c042f18092 0xbc217cc39905c6)) (q (w 0x20142198369080e 0x5e43ea851b02f2 0x207c26f41798866 0x22a2202c29505e3) (w 0x235c11447d58402 0x3841008373100b 0x137a482c3df1153 0x148c29f490788f6))) (q (q (w 0x7bc23b84048a7f 0x242e22e87609213 0x242a486c4b105c6 0x11d420281df05f2) (w 0xbe64848781121a 0x1bbc0ba87d50e49 0x1354219816105f2 0x1314263870b0ef2)) (q (w 0xbe60bc84c50f0a 0xaa439382cf0e45 0x24261b1836706aa 0x187c28e858f11a1) (w 0xaa4170490b83be 0xb8c31b886100b2 0x1c6425881f9065e 0x242c26e847508ee))))))) (q (q (q (q (q (q (w 0xb8626a83c1057a 0x11d423b84b30e31 0xcbc25b87188c6f 0x219c137841311e6) (w 0x137430f851d0bbe 0xaf426682e10c6e 0x1c0c1e0843302c2 0xb8626a84c702ea)) (q (w 0xb82479c2a906c1 0x77c46842e18b52 0x164431184dd0c6e 0x147c17045a989aa) (w 0x131c381871d0b52 0x1c440ba83c10866 0x16a6425862285c3 0x18de27084bb06c5))) (q (q (w 0x147c29086230b82 0x1f94468c5750af2 0x189444289089217 0xf043ea84e10e56) (w 0x22484c4d50162 0x2422288c5130a22 0x1cda289c17502c2 0xb8405885131216)) (q (w 0xb861e08175098e 0x234410b814b0f5d 0x16fc1b145138782 0x84431184c10a3e) (w 0x1c02484c8d109c2 0x2c40bc82e10a26 0x2422289c2f90a36 0xbe428d80b10782)))) (q (q (q (w 0x1c42289c51309aa 0x2436372890b88ba 0x1a22487c05b021d 0x131c486491187ce) (w 0x146c0bc82f905c2 0x22cc46742e18a26 0xb3c386835507be 0x133426388610e3a)) (q (w 0x236a486c3c1057a 0x15c08648db87be 0x144c170890c9227 0x1c220bcc17905f2) (w 0x1c42170c6e51216 0x242217cc7090552 0x11d425a45138162 0x104c26e890b865e))) (q (q (w 0x147c2ef8623121b 0xf042de85bf0a3a 0x177430e890c8a3f 0xaa4391490d8782) (w 0xc1c26e49158e56 0xbe626382f8922f 0x243448cc1df0525 0x144c17c490d8b1a)) (q (w 0xbe616784d50782 0x16122adc5230ab5 0xb3c17045858a46 0xb8626a83c10a26) (w 0x14740ef858f0525 0x13041b085bd0a3e 0x2434293857d044a 0xb840ba870304de))))) (q (q (q (q (w 0x139c283843302c2 0xf0428982f9080e 0x5e428d84c709aa 0xbe6058885885c3) (w 0x67a283c5230af5 0x118c38c451f9186 0x15ee46882108a47 0x144c0588859897a)) (q (w 0x144a461c6e50a27 0x11543d7490d8782 0x146a48dc7730f92 0x67a48ec3c10a26) (w 0x16a41b145618ac2 0x118c22e87aa923f 0x16be2d782ea9243 0x96e12e825b035d))) (q (q (w 0x138212ec81f09c9 0x187c1b089238976 0x1c02492c51d0b7a 0x1dcc493c7af08ba) (w 0x24ae22b86ec9253 0x1c4427f84550e31 0xb8426387090e3a 0xb861678179123a)) (q (w 0x24762b986210a71 0x24b63b384570edd 0x24be3b789210df9 0x1c42498c0b10425) (w 0x364115493388aa 0x24de25e84ee926b 0xd8249cc8310a71 0x142c004493b877e)))) (q (q (q (w 0x9ec49a450b8a1a 0x14742de83628a1b 0x1fe41b849358a72 0xd5407087f7127b) (w 0x25064028370927f 0xdca4a1c0e10402 0x23fc3444945819e 0x23fc1f0868891ff)) (q (w 0x131c1e082bd121a 0x23fc289870c91ff 0x42247fc4c70782 0x24c249cc3631272) (w 0x146a4a3c139027a 0x14ea170c2e111fe 0x23fe2c8853b8c26 0x252e14989498212))) (q (q (w 0x1a224a6c2750d29 0x9b4115494f84ea 0x38406c869492a3 0x25561aa88ce92a7) (w 0x43a4abc0db0d15 0x804114495980aa 0x25763f0869292b7 0x257e1b884c10451)) (q (w 0xdc24b0c4630d21 0x17144af49638982 0x23fc086495f8afa 0x16c4b2c29511ff) (w 0x135413788ee92cf 0x1486290862492d3 0x1e0426f84770ef1 0x1e1429384ff0c3a)))))) (q (q (q (q (q (w 0x38448284bb12be 0x17144ae49059286 0x7bc14a858d0a4e 0x241439281750dde) (w 0x1c2c15e816102f2 0x250e28d82e1098e 0x43a269c4d30469 0x98c269495d815a)) (q (w 0x1e0427f87850fae 0x137c0ef890a89a7 0x177430e82950822 0x33c269490b8b1a) (w 0x149c2e2862906e6 0x1e1426a83df1216 0x1c944a1878109fe 0x10cc0b082bd120a))) (q (q (w 0x5e4263870b0a36 0x11743bc44d385c2 0x134c3ba82cf0ec2 0x1f543c2451b85c2) (w 0x226c469452789fe 0x1e0422a87788b8b 0x1bbc0ba87250a4e 0x1dd416787610a36)) (q (w 0x584385817909a6 0x5e626284c705c2 0x1382045c0790115 0x134e10882e1897a) (w 0x146e28e85730c3e 0x42429e886f0421 0x149e41284108a3b 0x36c348461f86e6)))) (q (q (q (w 0x6160c2829490df 0x24163b1845d0f11 0x242e3b9845d0f5d 0x134e312857909a5) (w 0x149a4a1c4630dc9 0x1c8c3998955067a 0x149e43383df0e4a 0x219e3c884550f11)) (q (w 0x1154391495f90ee 0x25b622b878092d7 0x149e15e81610a4d 0x58429387d50e4d) (w 0x25be13d880e8a4f 0x25c6469826d0d49 0x17942e6880d0d49 0x1cdc15e89710b06))) (q (q (w 0x21e447045cd8f2a 0x15ea1e1c3550786 0xf9c47d457b816a 0x21e626a83c1101b) (w 0xdca470c847041d 0x23ea459c3e11166 0x9d4277497389aa 0x25de23b84dc92eb)) (q (w 0xdb24bcc2750fad 0xf8446c497b8b92 0xbac41085d892fb 0xa521fdc3fb1043) (w 0x235c1b8497f83da 0x260625d836c91af 0x1c324c1c4c50e15 0x261615e88db0a4e))))) (q (q (q (q (w 0x5844c285cd0e39 0x1c2c29387848b9b 0xc9427a89030b9a 0xb5417a82ed0652) (w 0x131c2628391074a 0x5e421980490546 0x236c4af452789a2 0x246c1c882bd099a)) (q (w 0x117437745cd874a 0x257e3b087791237 0xc9427a89030b9a 0xb5417a82ed0652) (w 0x5d42628391074a 0x5e421980490546 0x1354427417989a2 0x149a4c2c3df0b9b))) (q (q (w 0xe8c3d1417982f2 0x13d419482d48a4f 0x149c1518375074a 0x20b410845278092) (w 0xa4c299822a905b 0x215c0f7879e8a67 0x1bcc0d7814b11fa 0x98c0a181750502)) (q (w 0x1ca242bc79d03ba 0x1e5c05888571152 0x20643c3870f0eee 0xb5416c82e3073e) (w 0x13dc27a83d50652 0x5841ba84c5098e 0x12415182bd099a 0x25c2171c1790866)))) (q (q (q (w 0x1f942b986210afe 0x1c721bac4c50f0a 0x1cdc1ba8573898e 0x149c17181610cd6) (w 0x242a1bac43302f2 0xdd40ba8701073e 0xb8e0bc82e30f46 0x1f2438084570f5d)) (q (w 0xb8c0bc87a30a0a 0x10ce262878486eb 0x15f431585710fca 0xb3c3ca80e10452) (w 0x5d439b820102c2 0x12ec1b2452786ea 0x179431185c109be 0xaa42ba85790c26))) (q (q (w 0x1e1423b80b10fca 0x149c3b984c50f5e 0x1f241ba81750e6e 0xb8c0bc87a30a0a) (w 0xdd41d1866a86eb 0xdd62b981790f46 0x149e3cf84570f2d 0xdd4280817909fe)) (q (w 0x13143bb457385c6 0x15f64a482948aeb 0x1d922bdc3cb0af5 0x250242bc2cf08aa) (w 0x80415e816101da 0x215c3c3869706aa 0x15cc37981750e52 0x1e7c3cb84c50eee)))))))) (q (q (q (q (q (q (q (w 0x1404263870f09fe 0xb8e0bc82e306ea 0x13821bac3f312e9 0xc3425945738b52) (w 0xf2c403430d896e 0x122427548578156 0x242e1e583629153 0x2506006800b0205)) (q (w 0xd8a4a4c0ff0eb5 0x1a4a4b8c7d9103a 0x24d4083497581b6 0x247e48f84e0926b) (w 0x261e0238049046d 0x123e247849110b5 0xb0c403881d06e1 0x45c091449186aa))) (q (q (w 0x18a641c8628822f 0x137a2f7c6010bdd 0x18042f6483988ee 0x180615e843a8bdb) (w 0x1384308c89d0c21 0x26263f3860c913b 0xb6016802f0435 0xbe3bd83550f15)) (q (w 0x224c5c0430875 0x116c3d545198a32 0x5ec11b498d88c2 0x1ccc07686a082f7) (w 0xdb40968122931f 0x188430985c70a86 0x2202096c5bd0b7e 0x77411b45438506)))) (q (q (q (w 0x165c2ca41dd846a 0x8d22dec2910b2b 0xd4c04645bf8a86 0xdd445c836e8c27) (w 0x22e626a888187e6 0x242a4c8c2dd06c9 0xd544b84993816a 0x18bc1f9897a92e3)) (q (w 0x170429084e492f7 0x170626a84ec8a43 0xa4a4cac4d506e9 0x9d44cbc4cf1116) (w 0x266e13184f89333 0x166a4cec4bd044e 0x232e15982eb1196 0x267e23284610edd))) (q (q (w 0x128a4d0c3f30fad 0xa8c16b44a388e6 0xb5615182d485af 0xada15dc2a10575) (w 0xa8415c42b78542 0x128623984a08573 0x572242c4710909 0x5040af415d8282)) (q (w 0x1206234848082bf 0x5aa0b6c13b02d9 0x4f4105416b8276 0xace14c82b28417) (w 0xac2165c29b0595 0x11ac24a42b18532 0x10662368418892b 0x5520a9c13902a5))))) (q (q (q (q (w 0x1b8c44c41558272 0x268e07689509133 0x123a47cc1a511f1 0x145c004448f88d6) (w 0x143e28780088a2f 0xfa004c5150011 0x15740cf403f8a4a 0x14962af819e8a2b)) (q (w 0x82a0cfc563033d 0x161c128420b8ade 0x15762d582ea84a3 0xbaa2afc5ad05d5) (w 0x16cc17545638b62 0xc8e2da832285d7 0x10621d8c5d10761 0x17ac20c456f8bd2))) (q (q (w 0x161e30284c28833 0x130a2d5c6090985 0x18ac01f44c38c0e 0x9463158250807f) (w 0xec2191c62b0645 0x18842c343b18c42 0x14f62f2853c8b0f 0x14522a3c5970a8d)) (q (w 0x18642ae45158c32 0x152e30d854a8abb 0x1492287c61b0a1d 0x186c2af45258c36) (w 0x1536305854c8abf 0x166a2aac60b0aa9 0x182c2d145978c16 0x15be305856e8b37)))) (q (q (q (w 0x67a004c5fd0011 0x176c298419f8bfa 0x16762ed859c8a63 0x16e22d1c5db0b49) (w 0x176c2ea45a58bb6 0x145e2ed85168b5b 0x15422b1c5db0ac5 0x162c2ac45518b16)) (q (w 0x14ae2c5852a8ab3 0x6a179c2f30035 0x1ad400d42a18542 0x16c63a9801a8b17) (w 0x6a14bc2970035 0xbbc00d42a38546 0xbde17b801a85df 0x6a2d9c6eb0035))) (q (q (w 0x1cec00d45b58e96 0x174639f801a8b73 0x6a2eac75f0035 0x1d0c00d45db8eae) (w 0x17a6390801a8bcb 0x6a2f5c74f0035 0x1d1c00d45fd8caa 0x6e383801a8c0b)) (q (w 0xbea00cc01905f5 0x4417d46078d72 0x5600a82fa8023 0x162a17dc6d70c0d) (w 0x1b542d8458b826e 0xa5e35b82968b63 0x15ba20cc13f0831 0x1aa42d9456f827e)))))) (q (q (q (q (q (w 0x16d636685b48b67 0x17422dcc6bd0b71 0x1b8c2ea45d18d82 0x176e36d85da8bab) (w 0x17a22f2c6c50bc9 0x1b442f545e98d62 0x17f632585fc8bd7 0x6a302c6c90c09)) (q (w 0x116c3b3401b8d5a 0x147a304c4650c0f 0x524305c2050406 0x1d6a30cc2170422) (w 0x1f0400880150032 0x3e407a875a8c37 0x9b407682268c43 0x18cc2c282268c57))) (q (q (w 0x264c09684908cab 0xf2c1618355016a 0x64c0de815e825b 0x133c445828e8923) (w 0x1c4a35bc2750d6b 0x144235cc7090586 0xdbc1b9835d058a 0xfc41f585628dab)) (q (w 0x9d413687368daf 0x1c1e100862a8dd7 0x1c8638c84530e21 0x1cee3d784530f91) (w 0x1cfe39584530e65 0x1d0e3b984590f5d 0x1d1e34c84590d21 0x1d2e229845f0ecd)))) (q (q (q (w 0x1d3e39584590e45 0x1d4e3bc84590ec1 0x1d5e3bc84530f01 0x1d7e22084530f69) (w 0x1f26348826d0e45 0x269638484590e21 0x1f34445c88b099d 0x3e407a801a934f)) (q (w 0x26ae0ba84369353 0xd5c46049ad892e 0x1fc447b48c186b2 0x224410849af89ca) (w 0x2422448c86d1062 0x34c288485990b2 0xccc19c82ea9213 0x26ce1ed840c9363))) (q (q (w 0x89a4dac1ef0529 0x34e06989b78412 0x26e623084570f59 0x26ee1db83d90819) (w 0x4224dec3b71365 0x89a4dfc0a101a2 0x1fa41b189c18982 0x42429c85371062)) (q (w 0x9b435149c381b2 0x271e13a86a2938b 0x14ba4e4c3e70d45 0x27428b452f8012) (w 0x272e0b28228813b 0x1f1400880150ba9 0x1dc033808c939b 0x273e19c841280cf))))) (q (q (q (q (w 0x274602780d70219 0x43206ec0dd1211 0x4042ea490980b6 0x1ff640487fc93a7) (w 0x27562f385dd0b0a 0x137a4ebc3c10825 0x20e24ecc46908de 0x11bc26e49db89aa)) (q (w 0x277e26c84e093bb 0x13b24a4c1011291 0xd824f0c1cd039e 0x15a24f1c29d0532) (w 0x15742db49e58a2a 0x11a44ee45b78686 0x2f629780bc93bb 0x14be02980af021d))) (q (q (w 0x185a01fc03f0a6d 0x14442b649e78a7e 0x12de24b84b68adb 0x27a6237846b09d5) (w 0x125c4f5c2cf0869 0x104418d84ea93db 0x11fc26f49ef87c6 0x27ce134828e93e3)) (q (w 0x16d24fac267051d 0x27de0088019002a 0x14224fcc1b709c9 0x27ee27c84fd092e) (w 0x10f24fec53d0211 0xc4415d49ff892e 0xc4613882928577 0x280617e83010fb5)))) (q (q (q (w 0x280e2b185f70901 0x147a502c5ff0929 0x27d429789d1137e 0x79c0f085950a7e) (w 0x280418c885a8a3f 0x104c20689bd13be 0x147c2e185e70c4e 0x147e1e081e703c2)) (q (w 0x1d2436587a70d32 0x281e22d84c90ef2 0x10342f385950529 0x10d2505c3c11413) (w 0x266434c4a0d892e 0x26345038a0d0f5e 0x182422787a5059e 0x1f4c0864a0788b6))) (q (q (w 0x284624b8436941f 0x284e0f081e70ac9 0x281c50ac45b0f11 0x4400a85e4940f) (w 0x13ba50bc78f0032 0x1a8a50cc58d1012 0x1b7426487830a3e 0x27d228fc7590f7e)) (q (w 0x9fa50dc9df103e 0x13243c1427f8b12 0x13544e488fa8b13 0x27b44e487ca943b) (w 0x147c50585889393 0x1dc422287b71392 0x1f1c3c987ad08ba 0xa3a28fca071372))))))) (q (q (q (q (q (q (w 0x286414745898b2a 0xd5e1ab83609393 0x281e29d8591051d 0x1ff2505c53f0a5d) (w 0x22ac47147fd8fd2 0x147e263851e9433 0x287e14789250b1d 0x1442510c0cf11fd)) (q (w 0x27464e889bf0a5e 0x13fc511c49709e9 0x23be1e388ee944b 0x2732178c2f1051d) (w 0x1a424e6c7c50032 0x24844964a2788ba 0x24b61e0840c9243 0x1032514c33b0825))) (q (q (w 0x115c3504a2b878e 0x16343f48226945b 0x28c614784bd145f 0xa52519c4d709b9) (w 0x1ff212ec47b04ba 0x20cc1b147fd84de 0x20242764833881a 0x28de420840c946b)) (q (w 0x209e206882709d5 0x240a51cc4d509d5 0x8ec3954a3b893a 0x78c1884a3d8dea) (w 0x290620d8360947f 0x104a521c5e30819 0x9b41134a458bc6 0x16742fb4a4781b2)))) (q (q (q (w 0x1f6a524c4810566 0x1fbc418847d055a 0x27964f281f28fb7 0x292e13581670449) (w 0x145c06e81690451 0x652526c5650ac2 0xa0c1194a4f83be 0x7a414a4a5182de)) (q (w 0x29561f2841094a7 0x133a52bc12f0819 0x296e4188a598c1e 0x10da4a8c0d912a1) (w 0x2976273843505c6 0xa2252fc8410c29 0x13c20d4c2850352 0x18c427642858c62))) (q (q (w 0x11f42714289914a 0x106020898a89c7 0xdba4c5c4bb06dd 0x1042412c40d104a) (w 0x114c37e4a5f94be 0x14ac03a4a618dea 0x14ae1f0882480eb 0x2092531c0ed0fb1)) (q (w 0xaca532c8fb0976 0x1392533c50b0b32 0x117c37e48e991d2 0x10d40bc843694d3) (w 0x1224452828482f3 0xf8420842858f9e 0x13e41bb82348913 0x29ae26286ee86ef))))) (q (q (q (q (w 0x146246ac8d50819 0xbac36a80d501be 0x13141d34a6d8b5e 0x29be2a184f8874f) (w 0x2092538c34d0971 0x29ce1dc83d706b6 0x29d61e28479135d 0x13b24fcc9f90529)) (q (w 0xd8a53bc4d51036 0x8921d6c3ab075a 0xdc209dc13b027a 0x26242674a7981c2) (w 0xa74058888c94f7 0x1fa4306488d8532 0x8041138a7d899e 0x2a0622e874894ff))) (q (q (w 0x15e2541c2010421 0x2a0439c49fd93fa 0x2a1641883609503 0x4224f1c3c113c5) (w 0x3b43464a878152 0x2a2614e829b06e2 0x29e2545c48702f1 0x278a546c29d0536)) (q (w 0x3b42954a8f94b6 0x2a4e30684ce9523 0x105254ac4590e91 0x116439c4a9786a6) (w 0x1a3413685889533 0x2a6e38f84cf0c2e 0x133c30687e71511 0x2a7e53d8370953b)))) (q (q (q (w 0xdc2550c617099d 0x13ea551c29d0536 0x183a24ec49d0802 0x842542c4cf150a) (w 0x1f9c4aa4aa5816a 0xe441b087410b76 0x2a9e14c829d0536 0x2aa61b887f90211)) (q (w 0x1032555c0b1127d 0x275613680d913aa 0x9b4556ca2f051d 0x1d22558c201155f) (w 0x131c3824ab38886 0x2ade13784ec956b 0x148255cc9510d19 0x1d244f183c108ee))) (q (q (w 0x14863a284c50e7a 0x1cf4473881d13c5 0x10f240ec29b098a 0x13c6278843d890e) (w 0x278e100826f044d 0xa6414e80b106c9 0x125c22a87549577 0x2ad255eca5d0e92)) (q (w 0x171c4188abf9576 0x1640864a8d951a 0x2b0e0bb843a9583 0x16145234ac585a2) (w 0x2b261008586958f 0x1ce2169c2d31585 0x206c4274a95952a 0x1854267484f89aa)))))) (q (q (q (q (q (w 0x3dc06080989587 0x222e44582949597 0x278a566c26d132d 0x2a343a04acf81c2) (w 0xe8c329871f0712 0x2a6c3ac83950e7a 0x194c555873c951b 0x2a342904ad18732)) (q (w 0x2b4e1f0868c8a43 0x1c7c14d83a515a1 0x2b4655a838d0e82 0x2acc3a64a819502) (w 0x20741ef875d157a 0xe443a08ad10e72 0x23240eca8d0e8a 0x5e21a5c34b00f6))) (q (q (w 0x2c40874a8d892e 0x1cf455f85c30a7e 0x2ad440e8653098a 0x6440b08ab89567) (w 0x131c38282f9028a 0x12c02c863903f2 0x170c2c285071566 0x1ba4262873d157e)) (q (w 0x1ce440e86531502 0x1c7c290875515a2 0x18e654787448a43 0x1ace3a886b313c9) (w 0x1d6238fc3e10819 0x1ad2290c5211536 0x8fc11b475184de 0x2b4c1b6481d82ea)))) (q (q (q (w 0xa6c267860d0fce 0x5d40c949e5853a 0x2a6e1d087389503 0x1ce2559c5031445) (w 0x1d7255ac443074a 0x1ce41e08aa7157a 0x1d34262873d074a 0x1d244f28759156a)) (q (w 0x1d041c78a9893cb 0x1d6254cc74913ca 0x27943a08a990722 0x27941d1874493cb) (w 0x1d2422c8a9a9533 0x2a643ac89e50e8a 0x2a6622d874893cb 0x57254dc1df132d))) (q (q (w 0x47404c415d838a 0x1a3406d8a9e823b 0x194c14e829b0e82 0xe0454a41c593ca) (w 0xe1c31c4a95838a 0x1cf40e284590e72 0x64a0e2c749152a 0xd1451d463980d6)) (q (w 0x8a251dc50305da 0x642e84a959002 0x2a9e3bf80150022 0x96c13082530465) (w 0x1282130c21b037e 0xd5454f41db83b6 0xc241d582ea8943 0xf0426a87f2953f))))) (q (q (q (q (w 0xf0426a8826956b 0x2af61e089249573 0x1fa40708801044d 0x182c1084abf8fce) (w 0x83c0dd84e48c17 0xdc2568c7ef10da 0x16143f38229007a 0x2b4e07786170c1a)) (q (w 0x2b5609c813d041d 0x131c423c6ab108e 0x18ca56bc68304ea 0x9d41ba8ad98b12) (w 0x2b5256dc4d506eb 0x28dc2bc4add90da 0x209251bcad50782 0x1f72412c3550782))) (q (q (w 0x9d453d836f1036 0x1104365481b87e6 0x2b860ba823295bf 0x2172503ca070211) (w 0x98c4cb485d8202 0x3e407a858a95c7 0x2b9e22086ce95cb 0x2b940ad80691502)) (q (w 0x131c36e823b0d96 0x8dc0ba8ae695cb 0x1b7411d86cb15ca 0x98c35a4ae5898e) (w 0x43a573c4c70dba 0x8d24f3c4cf13ce 0x2b0a573c23b15ce 0x2ba60848ac38a7a)))) (q (q (q (w 0x131c36e8ae7019e 0x2b9e04d8ae50c92 0x1afa40dc0db1035 0x14fc08480ab0992) (w 0x96c33784cf0c2e 0x1a0c06d86d3026e 0x2b9432484c70dba 0x5cc04b81028cdf)) (q (w 0x150c0d7823304b2 0x19bc10d81570b7e 0x2b9c11d86d3026e 0x1a0c40d86e106d2) (w 0x2b9432484c70dba 0x1a0c40d86e114a2 0x192411d84c70dba 0x56c0c7466f95ca))) (q (q (w 0x8cc07f81d90b16 0x8ec42e816f03ba 0x56c130818e94a3 0x4dc11b80ff0b16) (w 0x8ec42e8ae70da6 0x2b7c367413794a2 0x19bc361813702ea 0x12d209bc4c70dba)) (q (w 0x116c3654261869a 0x131c36e81370d4e 0x162e426836e826f 0x1a0a337c3ff09f1) (w 0x4ee53e813b04da 0x1a0e13788bd09d9 0x1a9e26a83df09d5 0x1aba369c3c1100d))))))))) (q (q (q (q (q (q (q (q (w 0x131c36e81370276 0x4ee19f8412826f 0x1abe21b832b05a9 0x201e09b8add0d55) (w 0x1b72426c6af1075 0x201c30784cf098a 0x201c52c485d8d7e 0x294624b8a5c900f)) (q (w 0x110c26a86cf0dc2 0x1aec47985bb0c06 0x4fc09e83a50d96 0x4fe42e83c106aa) (w 0x1b62367c8070db9 0x1aec3658455027e 0x1b741d183a50d8e 0x4f443a413f900e))) (q (q (w 0x201e09b86ab0272 0x1b1c1e0887306c5 0x201c15486bb073e 0xd5409c813d0d96) (w 0x192409b86ab0162 0x251a09cc85d027e 0x192409c86dd10c6 0x4dc355885d027e)) (q (w 0x4f60ba884c8273 0x83a09fc3bf139d 0x9d4147464990c6 0xc5c25d88ce8d77) (w 0x4dc42346dd93de 0xffc51b86c6900f 0x201c13184f907aa 0x131435f81390d86)))) (q (q (q (w 0x1b0a403c1370d56 0x201a09cc1390712 0x2b5c37046c389fe 0x4e436346c38d86) (w 0x1b2c23b84e50782 0x131435f86c30db2 0x1aac56a85070c4e 0x19a09bc6cf026e)) (q (w 0x194a033c135069e 0xa7c2b7413993ca 0xa7e14f84188adf 0x4e220ccabb0271) (w 0x11a454f4653911a 0x1afe1e487da8d57 0x972361c2f51475 0xf24500425d83d6))) (q (q (w 0xa161ef82848d8f 0x1b2e227845b0f49 0x1b3e37f806f0c85 0x1b6637f80630eb5) (w 0x27609b80a70139 0x88428c829f0c05 0x1f5c16282c301ce 0x1f9c404836d06de)) (q (w 0x23ac09b821d0a42 0x29e1aa82a90556 0xd54053857306c1 0x88609b8a66814f) (w 0x85a14fc503152d 0x1f9c54a457390e2 0x1fe43ec46e18fd2 0x16a448547db8212))))) (q (q (q (q (w 0x16a625e84c109c2 0x4dc0f986b30ad9 0xcf423b88e88adb 0x1fe63d489f68d67) (w 0x1c02403c0d506dd 0x17641fc484788b6 0xb0c1b843f98abe 0x39c10482288abf)) (q (w 0xf2448b83608bb3 0x2e2426c7ef1062 0x2e609b850b0a5a 0x21761f383e10f29) (w 0x217434a83df0d49 0x1eac22c876e90bb 0x3bc05c474b8e96 0x133a05cc0e101ce))) (q (q (w 0x28bc1464873913a 0x3ca446c26f0402 0x3ce11382250072 0x227626d83e909d5) (w 0x23ae06d83eb06dd 0x189a485c5a70595 0x80c3f149178b7a 0x251e06d810c8fc7)) (q (w 0xbfe20882ff0819 0x1862247c137091d 0x4dc2854619826e 0x2609b80088a17) (w 0x2302287c1370a1d 0x4dc28c48c1826e 0x144609b85108a33 0x159228bc1370a2d)))) (q (q (q (w 0x4dc2b34565826e 0x158609b85608acf 0x149228ac1370a29 0x4dc0cf4525826e) (w 0x1b5609b86d4833f 0x284a42dc13710b5 0x4dc4e849cf826e 0x2f609b80bc93a3)) (q (w 0x293206ec13701b9 0x4dc53649e5826e 0x4de09b860a93ef 0x1e4a305c33110b5) (w 0x196a500c669070a 0x28065008383073a 0x284e3ba83910cb1 0x2fe05f80c50eb5))) (q (q (w 0x31628b855702d5 0x28be2db81e910b5 0x284a51bc0eb06dd 0x25e2509c4cd1402) (w 0x3f440e497987ce 0x9d456c8978903b 0x174285852892f3 0x54c28b854e9477)) (q (w 0xf5c1db8832949b 0x4400a8604876f 0xbaa52ec79d0032 0x52c1094a678a32) (w 0x15742e983cc94db 0x8440138a4c8ba7 0x143c0784a4d841e 0x1f6e06d87da81e3)))))) (q (q (q (q (q (w 0x29f61ee83d70b5d 0x89a54ac54309f9 0xdba54bc20101c2 0x2aee1f98a9f81b6) (w 0x11cc21b80490869 0x16bc2cd82ca95ab 0x2b5e07e82368b37 0x29e26a83df014d)) (q (w 0x1f1256cc47b10b5 0x52c10b4add89ee 0x13a6274822a95bf 0xdca572c0e10dc1) (w 0x14644854ae781c2 0x8e415e89449217 0x8a42608a78928b 0x2bb6073836e95d7))) (q (q (w 0x1414577c3530961 0x11c423981790f3a 0x1cc4137899695e3 0x2bd6239843495e7) (w 0x1a7a57bc2a90f51 0x116c3d44af987c2 0x7ec37d8af10f82 0x6960d581a503fa)) (q (w 0x13f20d5c3d10829 0x11cc4d541fd95c6 0x1f043e28af3082b 0x1e740ef847302f2) (w 0x5e43e081fd034a 0x7f60ef84730f3a 0x161407089c114f1 0x270630687e70c2e)))) (q (q (q (w 0x98c13784fd0f89 0xb5227eca9b08e6 0x10d454dc389073e 0x11cc27e87c115aa) (w 0x1cc20fec1fd05ea 0x6940fe82f5882a 0x77c566869e83fb 0x135410088be89fb)) (q (w 0xb8c13784c70e2e 0x10dc0b084fd0f82 0xbd40fe83d508e6 0x1ea20d2caf5034a) (w 0xb8e3d981fd8882 0x10fc3d442f5834a 0x2c43ed44fd8f66 0x69422187b28fb7))) (q (q (w 0x33c11b48bf8f52 0x2b56486879c959b 0x21a2578c149041d 0x131c3e0486983be) (w 0x13443e04af385ea 0xf5427a4af585ea 0x1f9c4aa87cf0f8a 0xb0c57b83610b76)) (q (w 0x1e3c3b683c106aa 0xe441d2879d0efe 0x11cc57a83a3073a 0xbd43e081a50f66) (w 0x1db41cf8ad4834b 0x1f04262877f117e 0x1994579871705ea 0x25e434f41a5834a))))) (q (q (q (q (w 0x1f3e44d8a9685eb 0x11cc131826f15b9 0x22fe26a84de9137 0x13d41ea883711cd) (w 0x1ecc16182850f8a 0x5e41e08355067a 0x1e743bf878f0eda 0xe8c1ce8391074a)) (q (w 0x11cc0d284b30f7a 0x24343bf428588e2 0x199426384c50e2e 0x15fa41bc89b050a) (w 0x2c454b82a91122 0x1e3c26387170f52 0xe541c4876d0efe 0x199441b879d073e))) (q (q (w 0x1eca142c89b050a 0x1bec20a8665887e 0x12cc3de87a908ae 0x1cc42388473034a) (w 0x7ac42d4285850a 0x11cc0bc84fc8967 0x13f614284ff0f7a 0xbd627e82f50f89)) (q (w 0x10dc398816111bd 0x16143328473082a 0x1f1426a88390c4e 0x1ef426387170a02) (w 0xa1417a879d0a0a 0x13f422b86fa89fb 0x1e7414285050f7a 0x157a142c7a905ea)))) (q (q (q (w 0xd541b042f58fce 0x1406058889089fb 0x17343ff88010ca9 0x199613780e10cab) (w 0x20e238bc14b041d 0x11416b477f922e 0x1f161548364808b 0x2b43ffc09f13c9)) (q (w 0x226e06e8560906f 0x83a48bc3df15cd 0xaa444849558406 0xeec1ab49e58162) (w 0x2b5628a85f286af 0x297a56ec9cf0529 0x1e3c19784cf15f2 0x2b9e058821694bf))) (q (q (w 0x154028850f0ad5 0x74c2b34af383e6 0x15840b2851095eb 0x10441dc89b095ef) (w 0x37c28c4af9881a 0x136426f4afb81aa 0x22a626a88a895fb 0x2baa1dfc3bf0825)) (q (w 0x2bfe0708037006a 0x2c0613982690ac9 0x1ea2426c3551099 0xa143e08b0388b2) (w 0x11c42398260960b 0x1ea2130c79d034a 0x1db413087bd08a6 0x98614287c1160a))))))) (q (q (q (q (q (q (w 0xf8407688010c55 0x1ea61e28a288f3b 0x158234fc79d0d3d 0x5fc4694a2984ca) (w 0x2429a417f851a 0xcd442d400981e6 0xcf420440f3947e 0x12d44f58a5e8a6b)) (q (w 0x11943de87b30eda 0x11cc37d8461089e 0xa143e081a508e2 0x105417141a584c2) (w 0x6960d282850f82 0x185c2c2869f0f1d 0x1cc4267860d0fce 0x98414287c1034a))) (q (q (w 0x98605b8510834b 0x6944f58b030ed9 0xa143e081fd0f66 0x37c08541a588e6) (w 0xb241b841fd809e 0xa32142cafb0a32 0x28e2105c20b049a 0xfbc1b6824d863e)) (q (w 0x37c027810c85c7 0xeec26b8872863f 0x11c640d8686882b 0x11ce01182dd0441) (w 0xc7401182dd1195 0x1f641d683710216 0xd541b18365060a 0x1a7e01b810c85bb)))) (q (q (q (w 0xa2a37dc14f042d 0x8f411b4731939e 0xaac15f8a668edb 0x11bc23686028f1f) (w 0x136e26d82ea8c07 0x1ece1e483bb0b5d 0x1ef613382710ac1 0xd8c1b283050441)) (q (w 0x297e25e84dc8f83 0x1e3e15382c50f1d 0x8ca0aec03102b9 0x16742a74b038286) (w 0x26de07389b68b3b 0x96a0d7c1a5035d 0x694481425b834a 0x150e0d285429207))) (q (q (w 0x422dfc1a50b7d 0x69400a4011834a 0x660d28018802b 0x2a52537c1a514dd) (w 0x24407841a5834a 0x284436840f18272 0x2a560a186e30db6 0x15921fcc31d07f1)) (q (w 0x8045694b0584d6 0x1c0c0588650960f 0x2c2e25e820e9613 0xb141b84b0d89c2) (w 0x2c46058865e961f 0x3bc5874b138e22 0x19b40988634961f 0x19b60fc81948c6b))))) (q (q (q (q (w 0x42258ac04d0219 0x7dc0d74b1781b6 0x2a1a58cc19103ea 0x15240a94a8781b6) (w 0x3c605b80f09637 0x8921d8c4d70761 0xac3e041cb8396 0x1f060a7820e844b)) (q (w 0x265a58ec1b30529 0x5aa58fc26b03ca 0x17644db816b83a2 0x2bec18b82ea9643) (w 0x2bc20889bb05fe 0x1a1a591c29b07be 0x2bc28c4b25932a 0xaa416e4b278142))) (q (q (w 0x27841464b2986ca 0x1abe357843a9657 0x2cb633f80ab0cd1 0xdb2597c3e10d45) (w 0x229442087d91646 0x294438c4b2386aa 0x22e2599c7131663 0xfcc3514b3581b6)) (q (w 0x2ce61438b02966f 0x1a224bdc97b1329 0x2cee41885df0e3e 0x186a59ec49b086d) (w 0x14ac3514b3f879e 0x2d0e07686a29683 0x2d0c1e083551681 0x29e1e080a69683)))) (q (q (q (w 0x29f25a1c3e10d21 0x2d0c2064b458a22 0xf44854b478bbe 0x89c25e84ec9693) (w 0x1f5a5a5c5851012 0x2bfc0864b4d84e6 0x2d461e08938969f 0x57a56cc47915b1)) (q (w 0x6540de86af0016 0xf4c00c4b538326 0x12440ca4b55879e 0x2bfe57f810a8923) (w 0x1cd4137880f0d45 0x2d5e29f8946901f 0x2d66085802306c9 0x1a225adc1e50525))) (q (q (w 0x36c3514b5d84da 0x2d8651187b696bf 0x186a59fc3d3167d 0x288a5b1c3fd0802) (w 0x9cc5954b6587aa 0x2d9e4ca86469657 0x84224fc49f05a9 0x22e43234b699002)) (q (w 0x11c09e4b6b819e 0xac4484b6d9076 0x8a418e8b488057 0x2d261aa83710fb2) (w 0x216a438c8711549 0x1202552c3c90776 0x21c44c94ad595aa 0x1ef24c9c20110e3)))))) (q (q (q (q (q (w 0x202c4c24b6f8a22 0x102c1b1498591c6 0xd1e1a384b88817 0x5d409e804116a5) (w 0x3844ab40418482 0x1fb613687ec827b 0x1cda4abc3e10d41 0x29f25a9c72d14a2)) (q (w 0x50c0c745558aaa 0xb940ca4b718282 0x299a5b9c1751076 0x10f2533c2c9058e) (w 0x7ac14a443d857a 0x2c161328b0496eb 0x20c44488225042d 0x904449422590da))) (q (q (w 0x2de61f0869a96ef 0x12e2402c80506dd 0x141c10b435186a2 0x1ca41cf87228973) (w 0x2df648e810a96f7 0x1c3c5bfc39f0e11 0x1eb422a87c69703 0x2e1622d87969707)) (q (w 0x1bb2530c98d14c1 0x211c3d74b87933e 0x1aa42308a94908f 0x1e7c2298796952b) (w 0x221e03888869713 0x116c32f4b8b8d7a 0x2e3e22d86e4971b 0x542dc4b918e22)))) (q (q (q (w 0x1f625c9c0190022 0x262607084cf1312 0x85a564cac90e29 0x111c3d24b95923a) (w 0x107c10b4b978f56 0x2c5c3514b999122 0x1a8a5cdc5790a7a 0x214449b4b9d92f2)) (q (w 0x2e8622287b6973f 0x58421e4ba38f5a 0x2e9e58b8686974b 0x1a5a225c44b0f49) (w 0x10fc37b4ba9962e 0x20ce1aa88329757 0x83a422c8450529 0x2e7c4784147828e))) (q (q (w 0x100e201837c973f 0x23025d6c23b1125 0xd6c47548c1853a 0x88614c822091d7) (w 0x11ca485c29b1215 0x2c407844738536 0x16a61e585a881e3 0x166a14cc2991195)) (q (w 0xa6c3c7459b8536 0x232e2348ad88f1f 0x1fb2533c29b14cd 0xd6c1db47ed81b2) (w 0x2b660028b20876f 0x11ca544ca891691 0x38449c4473806e 0x2d2622e865e9643))))) (q (q (q (q (w 0x197a548ca910d49 0x25bc3234baf8886 0x2ec621f869892df 0xa3a5d9c2af1121) (w 0x11743d24b9f973e 0x2ede4e78186976b 0x4345dcc04b05cd 0x2ef638f868a9777)) (q (w 0x22025dfc3550a55 0x2f06351888181b6 0x2d3a55fcabf0b19 0x2d3e3f487e70a76) (w 0x242a5e1c58d0b22 0x38453c822b007a 0x2f164db8355015e 0x1e5a5e3c4430e21))) (q (q (w 0x110c3d54bc98886 0x7ac0f285669797 0x2f3e30486ec979b 0x1bda5e8c45b0d31) (w 0x2f4e36586f50882 0x2c8a5c6cb8d0c99 0x1bd2591c3df13d2 0x2f3e3048bcf08b2)) (q (w 0x267e4cf8a69170d 0x1eea531ca7b14c5 0x2f12534c6f908c2 0x262407082dd07de) (w 0x20c430b853f0b0a 0x133c30687e70c1e 0x2e1e058810885bb 0x2f163d784410f71)))) (q (q (q (w 0x2f5638884410e25 0x233a429c8530f31 0x1982300c7e70c02 0x1b425ebc65f0882) (w 0x1da25ecc6cd0882 0x1e925edc4590882 0x2f765ed8767089a 0x2f7e0a18a110dc5)) (q (w 0x2e5a5f0c2a30869 0x150c119475f8ebe 0x114c3664b9782ea 0x2f960cd8a4c97c7) (w 0x17425cfc9c7173d 0x36c3fd4be7898a 0x10cc3e547fb962e 0x2fae22e879697d3))) (q (q (w 0x193432f845d0cad 0x3544fe821297db 0x54409b40d5840a 0xdba0a8c6fb042e) (w 0x1f4c08446fb81be 0x27f618e890a8fa7 0x6ba0cfc19f04fd 0x214414a427f83b2)) (q (w 0x2fc6262872497df 0x98c24389450871 0x180425d87dd09d6 0x5d440487e707be) (w 0x1f7610182108c03 0x20241b9843d0b15 0x141c541443d8fce 0x162a4a2c4cf0c2e)))))))) (q (q (q (q (q (q (q (w 0x162e48b86e1174a 0x162a48bcb1d042d 0xf7c07087e71012 0x2c7613687ce8b17) (w 0x185c2c2862b0c8d 0x19625d2c4cf0402 0x11743d64bf3898a 0xa6c14e836c97eb)) (q (w 0x14416287de97ef 0x2fee231877097f3 0x233a5fcc0df17f1 0x273a14ec29b053a) (w 0x9a614a828f04d2 0x62467c45f0f01 0x25040af4bfd8766 0xfa41ad836e82bf))) (q (q (w 0x142c29680ba9283 0x3ac36a4bff8272 0xd745764c018a22 0x9e40b188d295db) (w 0x3be07789ca84f3 0x1a5a4e5c5671409 0x212438b4a058d76 0x300e10087169093)) (q (w 0x1fec29c886d1021 0x2a0a3fdc0a9150e 0x1e9a408c109123a 0xca416a4c058882) (w 0x21b43f38b68980f 0x2da608485390a6e 0x80407689010c55 0x1fa43f3879c8c57)))) (q (q (q (w 0x190c02c87708f3b 0x30265ca810e9203 0x29443684c0b8152 0x303e02d8946981b) (w 0x195a608c0e11021 0x2a5a609c65f08b2 0x52c605482d905a 0xcdc19882ea9817)) (q (w 0x305e0f08292982b 0x195613d80ed0ca9 0x30663ce85dd0e3d 0x1772139c273182d) (w 0x1c7c3434c178f3a 0xa3c0f58b049837 0x3946004c1d852a 0x14c57d46d58daa))) (q (q (w 0x307e029895c9803 0x20243f386dd0821 0x30864f487c28dbb 0x75e27581d70929) (w 0xdb41b7803b0b35 0xaf41b58bba892b 0x2eee3ce86a489d7 0x14925adc26b16b5)) (q (w 0x27c28c4c2384ca 0x168c2ab4c25815a 0x168e22086988aaf 0x1f9c370842d06e5) (w 0x1ee422687728dc3 0x19842268656984f 0x30ae4d186969853 0x30b606f82c906e5))))) (q (q (q (q (w 0x2f92403c35d100d 0x1f3434d4be58406 0x10dc02482d4985f 0x256428b4c31886a) (w 0x8ec119409d813a 0x116435e495982ea 0x2445ff4c338d9a 0x7cc28a8568986b)) (q (w 0x30e62218698986f 0x122261dc4430f59 0xfcc32a4c17982e 0x2fee5fd87c68cab) (w 0x29a422f883d0ed5 0x11943b5483d8f76 0x125c4d689eb0df2 0x8ec0c7483d907a))) (q (q (w 0xdf4279843894d3 0x1314486877c8873 0x294422a87ba89e7 0x1f0c3d3838d0ed6) (w 0x30fe2638714987b 0x1efa61ecc3d0f19 0x1f0c3d88c3d107a 0x1daa41ec72f0f1a)) (q (w 0x301441e4c3d889a 0x183c3f784de9883 0x31161e088729887 0xe243cd84f3187d) (w 0x13ce3c68c410f7e 0x198a61fc4c50ef9 0x30f43df44f389e6 0x20f4279838f0722)))) (q (q (q (w 0x20d431144f38f1a 0x20f613a82f0906b 0x13cc34e846f08d2 0x103e1f2840e89e7) (w 0x8e20b1c16315ed 0x110c3bc469d81fa 0x30f61f0869295ef 0x12641bc898705a9)) (q (w 0x261e21b843b046e 0x14f444288a51651 0x110c3c44b2986aa 0x311e22987889883) (w 0x31263b184590f11 0x89626082050449 0x312e35287cd0e6d 0xd9a507c05b141d))) (q (q (w 0x14fc057810f0046 0x31362ef88310bce 0x313e23d84771499 0x140c5068c0709f5) (w 0x43400f8108980f 0x14ec069851918a3 0x34e2c685910fd2 0x314e4fc89df0ac1)) (q (w 0x12650680491421 0xd8c01980231181 0x2306084810f06ce 0x31560f181e50b6d) (w 0x1dfa314c62909d9 0x1bba3bfc26f09aa 0x131c0204c5788c6 0x315c1d283910083)))))) (q (q (q (q (q (w 0x1e145288781102a 0x1a4c4bc8105099a 0x2a2e5458a3898af 0x315e1d18c570eed) (w 0x4142668af71029 0x40a62bcc570ef6 0x10448d4095812a 0x1de416c8af70ef6)) (q (w 0x904540491b86d2 0x20b6100882c9503 0x1b1416781430875 0x8040a588e08d8b) (w 0xbea62dc26f18b3 0x316c2d942fb879e 0x118c2d94c5b9716 0x3176136868488c7))) (q (q (w 0x1b6c62fc4570d99 0x318e1c486c898c3 0x5c2f482431671 0x6b40d38013001e) (w 0x3c00b8c5a835b 0x110c2dc42438026 0x5c0078013074a 0x135431488c89673)) (q (w 0x90c12485b30296 0x121c24c82d505b2 0x6b421d843704de 0x2ce43688c0d0dc6) (w 0x131c00d83910286 0x5c00780130dbe 0x11242dc41ad8d9a 0x4c0078017074a)))) (q (q (q (w 0x192c0d686db0dbe 0x1abc12488868487 0x16ca314c1430026 0x90c368862918c2) (w 0x192c36f8391035a 0x6b6009800f002e 0x17a2121c45f0db5 0x98c34e862998ba)) (q (w 0x50c009800f002e 0xbee1e982fa8d3b 0x121c53b8bdf0485 0x16e434e8143086e) (w 0x1b4400b8013001e 0x50c00986ae8487 0x90e36882430d3b 0xfda2e9c3090ba5))) (q (q (w 0x9d434243f79042 0x1c448c81909043 0x50c0a08a77152a 0x221e26786170b2a) (w 0x2a545c5823f0c51 0x3c00b88871042 0x121c12182d90026 0x90e0a186d1086e)) (q (w 0x1c40c885951141 0x113c26786a90c2e 0x1aa612181430282 0x5c354844d0b71) (w 0x192c1218013001e 0x2dc00441ad835a 0x982004c201014a 0xd641b14243814a))))) (q (q (q (q (w 0xb5e19282d684c3 0x5c007845f0eb5 0xf045f343598026 0x117c36f884311ee) (w 0x192e009800f002e 0x5c581824108c5 0xd641318013001e 0x3c00b86290c96)) (q (w 0x28ca1acc64b0026 0x2f8c3ad44638772 0x4c00b800f0c53 0x2dc403781fe8c97) (w 0x50c0a081a10326 0x13143254141834e 0x1b043f6868483ff 0x91c2f4801b03fe))) (q (q (w 0x3c00b81410482 0x1af432581ad0026 0x16ca0a0c4a506b2 0x3c00b814118be) (w 0x7fe63181418026 0x504364839f0d39 0x10fc2f5414183fe 0x4c00780170282)) (q (w 0x5c00786290d9a 0xfa437d41418026 0x27c1e6851706b6 0x16b405680b10152) (w 0xd661dd84e083ff 0xbdc2d6c4530ff1 0x16ce0a082ef05e6 0x2ffa2f4c2011559)))) (q (q (q (w 0x16b43ad46298782 0x13142d9875a8b5b 0x28405785168b67 0x1a161e084088c97) (w 0x297434ec90d0bf9 0x2e4c265839f074a 0xbdc2d985d1041a 0x132e0a082f305de)) (q (w 0x16b426584c70035 0x50417782f305ee 0xbbc17987f908aa 0x17aa265c14105ee) (w 0x12ec1b845ad8886 0x143e04f850e8b67 0x1aa6272881f1369 0x141c35ec7ef1619))) (q (q (w 0x247a364c5e70bbe 0x234410a84bd0982 0x1fbc17087168d9b 0x21b435e42e190da) (w 0x2b642aa8aec8d7b 0x27c0a580d48aab 0x1b461e2841281ab 0x1c7c35246fb866e)) (q (w 0x23419380888fdb 0x232448e810c864f 0xcc430f47f981c2 0x3fc4e9481f87ba) (w 0x1e141c087429043 0x6dc445484397d2 0x23460548216910f 0x17e168805f05cd))))))) (q (q (q (q (q (q (w 0x1922168c31d0b35 0x132438e49198402 0x247e42e8410923b 0x15ac06f8b1503e5) (w 0x7342b285250a2e 0x2b44e9c295051e 0x24741028203042e 0x16540a2875d0f86)) (q (w 0x133c30b85070a7e 0x11dc23f845b0f2a 0x1ebc5f488430f0a 0x183c3f784bd09be) (w 0x2472519cbe9099e 0x514519891d8c92 0xd0a519c78517d2 0xd0e209840d0632))) (q (q (w 0x216c36b82c706d9 0x6dc18483bd0aca 0x2b8426f88730f72 0x1d743e184bd0982) (w 0x18343f3860f0fde 0x1a944fa891d099e 0x19ac0a28737047e 0xa3c0e682631466)) (q (w 0x222c26786170b2a 0x2fa442187950f0a 0x165410e8c4a877b 0xef45f484cf0c2e) (w 0x8ca1decbe9108e 0x2464147873704c6 0x185c2ca84c90e3a 0xcfc48f46d7899e)))) (q (q (q (w 0x62c0c486d6923b 0x1e8a0c4c145108e 0x210448e818b872e 0x1dca36bc4cf0c2a) (w 0x28cc33586d70736 0x1b5e5f487851086 0x2ffc42e8a37033d 0xa3c10b89f1039a)) (q (w 0x12f42608203040a 0x165428387ef0fce 0x183432489191116 0x1e8c26786170c1e) (w 0x56c38e87af072e 0x1e540a287c3003a 0x19ac3c28be91086 0x44242ec3bd1466))) (q (q (w 0x247639b8899047e 0x18341cb8bbb0f45 0x4c442e891d099e 0x3243ca86d70c8a) (w 0x19ac1de86810312 0x1e145f488431466 0x8f45dd87368daf 0x5760ae87a30f2a)) (q (w 0x44242ecbbb1131 0x1e543d1885d02ba 0x86412f415d8192 0x49c09582550386) (w 0x1e8c42e811102ba 0x1fb20aec0c90f2a 0xe5c3d1815d076a 0x25fc322415d8f2a))))) (q (q (q (q (w 0x132412f42198262 0x49c09582550386 0x2104352871f076a 0x62c01884cf0c2a) (w 0x1654420821902ba 0x133c30b860d0c2a 0x3240c486d70e02 0x28cc33583bd0d02)) (q (w 0x2fa43c288430f2a 0x85c20f87ae8063 0x133c44786170a0e 0x12da064c0b10f96) (w 0x110c38941278a06 0x216c4e783108257 0x26f419b83310ac6 0x179c4ef89f90826))) (q (q (w 0x14f429f87ef0b26 0x13820aec3c10a72 0xcdc19885af09ae 0xa4a0c4c7ef0782) (w 0x179c2ca89f90f7a 0x277c4e781890826 0x30520c4c3c10fde 0x6242ef8413137a)) (q (w 0x242406b85170a32 0x5744e889bf0a5e 0x36c5df415d8782 0xf043638a448313) (w 0x70e267871a8317 0x25ca10cc483068d 0x283c208425587be 0xc4613a8a1884bf)))) (q (q (q (w 0x23ca1a3ca3105e1 0x28d42dd43bd8982 0x14be1e08832896f 0x2cca322c8c50811) (w 0x1a0638889330886 0x104a36bc3ff1565 0x2b0c08647d38fa6 0x20ce1c089a48fdb)) (q (w 0x210e384845f0e31 0x217602a80510a21 0x2316506804905a9 0x2e5a48ec4d510e5) (w 0x1f4442d491f837a 0x20ce419871a9267 0xd8c4b9c0290531 0x25443444a1986c2))) (q (q (w 0xaac01383649463 0xa9c49d415582aa 0x75e0eb84ee854f 0x286249dc0ff046d) (w 0x62250cc35507ae 0xf6c42d41898782 0x28d61988a549467 0xfbc58083090ac5)) (q (w 0x28e427684df09c2 0x141c4048627113a 0x143a44ec4d50ae2 0xf7c36e450f815a) (w 0x3e407a85d08dbb 0x94c0df827e946f 0x28e606787ec84ff 0x2574056802110c9)))))) (q (q (q (q (q (w 0x1b4124866c952b 0x2c03084908cdb 0xe941c884c70d5e 0x34406b8b6e8923) (w 0x34406b85108d5f 0x9c413385149587 0x2bb64ca869695b3 0x1b6a265c4cb0bb5)) (q (w 0x23fc4da45db8282 0x22ee47f88ba9607 0x16a247fc0470875 0x21c22bdc57b016a) (w 0x1e0433e879106aa 0xc841d585fa8b53 0x13bc27681cf0952 0x202430b8595051a))) (q (q (w 0x137c18489d90c1a 0x183c3f788e309aa 0x734180885a8953 0x277c14a828f09ca) (w 0x155c0b5487193f2 0x2f7c36d45578596 0x139c5ec81418282 0x2c3609a829e8db7)) (q (w 0x3844e0842d0455 0x182a58ac6170b0a 0xbfc20684110772 0x89c0b582288c17) (w 0xa340db84de82d7 0x15ce2b983649667 0xd5407088d70455 0x155e01e855691af)))) (q (q (q (w 0x207a4e5c46b1395 0x2fdc36a481f857e 0x1260248c068dab 0x676517819d18a9) (w 0x22517c9dd18a5 0x277443840098272 0x168e2d1869a90e3 0x1cb259cc34d024d)) (q (w 0x12825b7c723089a 0x185c29f810b08e6 0x183c4188363060a 0x11ce4478355099e) (w 0x11bc2368ac90e5d 0xc18e82989593 0x1f9c25084730fb2 0x882239c4cf0c1a))) (q (q (w 0x37c2394221860e 0x223c182841f044a 0x10544ec82170422 0x194c43e80b10a26) (w 0x1fbc30b850705b2 0x11ce1d084cf0c1e 0x33c0708bad0e7d 0x1c8457486538ebe)) (q (w 0x29841d0887d08e6 0x28434f890a96e3 0x1f6418e8b71015e 0x1c8421286530942) (w 0x14fc16c887d0ebe 0x133c30687e70c2e 0x11ce2398a610742 0x1c721fec3fd1565))))) (q (q (q (q (w 0x27744b946538192 0x137a34fc36106c6 0xa64447497388d2 0x1252001c0030126) (w 0xa8c50640939842 0x273400c80150022 0x2c5423582dc8533 0x1834404826f156e)) (q (w 0x18344048b2485bb 0x1b6c2a149cd899e 0x42c1528bb88db7 0x133c30b853f111e) (w 0xbaa447c4a1057a 0xdc593890b180a 0xd841dd83c90fda 0x2bc05084eb054a))) (q (q (w 0x1f6414d831d111e 0xd3416c83550942 0x20c430b853f08e6 0x133c30687e70c1e) (w 0xa6c06d85a28537 0xa6c1d08bd68537 0x137c23f8b008537 0x183c3f784a909d7)) (q (w 0xb8c447c56309aa 0x4e414d842506aa 0x198c30688090fce 0x183c32f86bf082a) (w 0x13da58ac3a1099e 0x49c571c1df15c6 0x2c961a684970a06 0xa6c5928b150cd5)))) (q (q (q (w 0x237258ac3a108e6 0x1a7c3f788311482 0x82a520c7ef1062 0x12040db81bb15ce) (w 0x17cc2c38003117e 0x1ecc2ae85630ade 0x141c2ca87a705ba 0x213452087ef0c2e)) (q (w 0x20243f382e309aa 0x133c30784150c1a 0x1054447400386aa 0x183440487e705c6) (w 0x133c30786bf06aa 0x109426a87ef12e6 0xfcc34684cf0c1e 0x105417186bf0126))) (q (q (w 0xa6c21282d906aa 0x183440487e70c1e 0xa049c4e7099e 0x129416c80930e92) (w 0x2c5414d842508e6 0x150c4c4872a8007 0x23f451184f707aa 0xd343d784970a06)) (q (w 0xc0a08b1508e6 0x4f43ec40938536 0x288c27b83d50a86 0x2c5423984970a06) (w 0x504267860d0fce 0x166a105c29b0006 0x12843ec803707e2 0x2eb435280cf128e)))))))))) (q (q (q (q (q (q (w 0x1f9c30b853f084a 0x1c743e184cf0c1a 0x2c540d484cd0192 0xb6420a88470536) (w 0x24c001820b0d7e 0xfe20d4c4cf0c1e 0x1cdc4c48a790f9a 0x165458a8355080e)) (q (w 0x1f0c30687e70c2e 0xc35f84150eba 0x24e267860f0126 0x6a404989590ca5) (w 0xa6c266820b108e 0x29a20d4c003162a 0x5d4064871d02ae 0x1334423809303ee))) (q (q (w 0xc58a829b08e6 0x140c47e40038352 0xa6c0d48003092e 0xa62001c473069a) (w 0xff447e83450692 0x68428184e7092e 0x125c024409397ba 0x24c1b486db17ba)) (q (w 0x1b8454940498006 0xc226869101da 0x24c531869a8127 0x1004462800316de) (w 0x124001836907aa 0x1245598bdc8093 0x126001874b0006 0x183440489950e8d)))) (q (q (q (w 0xc0248743099e 0xbac1f481d68007 0x2322024c4db0bfe 0x185c28388bf0376) (w 0x1382049c60f0fde 0xefa064c4d70756 0x120c18a41a1866e 0x82e26a89768353)) (q (w 0x29e414cc2d106dd 0x8743e4429b81c2 0x2a22168c0e1044e 0xa2453c42dd885a) (w 0x2182144c42d0856 0xb4616882010006 0x133a126c31d0499 0x283c47b40938126))) (q (q (w 0xc561aa87c485c7 0xefe21b8487156d 0x5fe2c2859502fd 0xfe60ba8b73130d) (w 0x10b42ab82a70aa9 0x39c2ec89b70942 0x282c2e140e786aa 0x60417c440195f6)) (q (w 0x173c29f85070216 0x38405887d9100a 0x7ea0c0c20106aa 0x20cc38541d983b2) (w 0xc7a0fdc70b098a 0x2c9c57d804f007e 0x10045a8403f815e 0x7440ea803f06c6))))) (q (q (q (q (w 0x158c42d89cf0526 0xf5c1ee835505d6 0xd841568b12807f 0xd540828b3b06c6) (w 0x2cc2027c70b0e1a 0x61a0eac2b308ae 0x75402d88f302aa 0x16bc38d87d10e26)) (q (w 0x1f9c44483b1099e 0x177c2ee85e10232 0x103438e827103a2 0x150453e82730526) (w 0x167c2a78565139e 0xc7c593864b0a22 0x165429f855b13f2 0xd8402787050e2a))) (q (q (w 0xd8c05780a10156 0x1c3438589df06aa 0xb8c22b8a188233 0x2bec3898a250e32) (w 0x1c6c38e82eb050a 0xf541ef83dd07ae 0x179c30b892d099e 0x1c1438a81190b9e)) (q (w 0xd8c05780a1009e 0x466385870d06aa 0x210418f8b451259 0x46431386250a7e) (w 0x1c541b180a1015e 0x1c2c38683550e0a 0x2c9c0844119809e 0xf741eb836b05d6)))) (q (q (q (w 0xc7c49689df007e 0x14fc2ef862513f2 0x170c41888850b2a 0x1c54385804f0232) (w 0x43a01fc70d0e0a 0x1b42027c1091802 0xf741eb82eb1362 0xc4c242411995f2)) (q (w 0xf7c5a641558392 0x72606d8b02830f 0xfe1af83c1007d 0x26c20e8c9d10f79) (w 0x1c3a0eac47708c6 0xe341cf8813007e 0x7ea142c4cd0e12 0x294429141fb8782))) (q (q (w 0x1c7432a8688855b 0x1c0c2288713055a 0xb8e1ef8664855b 0xab45c0803f1305) (w 0x624344403f86d2 0xc4e1038aac855b 0x164c42080d30231 0x16342c88b4f01c2)) (q (w 0x3843828715051e 0x3845e140d38e06 0x1f9c4b1822686d7 0x220434443b18fd2) (w 0x1c4422a8b7e8803 0x10a43198ab68857 0xa2411588d70b0a 0xa2613780e106aa)))))) (q (q (w 0x119c1628b271651 0x18cc02485630be2 0x15fc2c18585109a 0x58421d42c589aa) (w 0x1c1415e82c50456 0xfbc13780e102fa 0xa24389866507d2 0x133438a870309aa)) (w 0x58b 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,123703179010133),(4,51509329334359951176778211917119528966),(8,119860593524869),(10,119860593524871),(12,119860593524883),(13,810728206269186100),(21,15384967392581633867781),(22,846777897163235461),(23,1035945576267300947),(24,139649050722388),(31,75262347696549261574742041),(32,9187518997882446733481),(34,1035941177416278159),(36,67798375979969928268801065987965812802),(39,123622995624126564679229460),(47,8523332621290379026567),(51,8301940153461960220805),(58,15089778950056423038980),(69,62870636653085369849487502),(73,572023676820955181),(74,963853893275656326),(78,1002816059322052934992117514246),(83,4685909891720541708343),(92,215421516141055859897210675204),(94,207993875794555023565875363844),(95,9150292209824074612856),(98,252559716987521837668862312452),(100,25502146651),(105,450664580131162136031273582617),(106,3726634145196720463891),(110,14647012062339038109700),(115,31243389046602041788113370570550386203293647175699),(119,11437373169107428777991),(120,25691666153878105062809606),(121,435579043897361968613270922093486078681105),(139,10478165015062603079700),(140,123323420617485105863778370),(142,986374640124461203),(147,9408924972110761820336),(149,1035926877120307252),(150,31133049971391630768594973),(155,6247244621162274576897000062631940),(156,548888),(157,1585320401322975249),(158,100061396803607),(159,1585329197751640141),(160,15503483006),(163,1387137825644060713),(168,762603104460553606615871422470),(169,10773348923201055662084),(170,1941645),(174,262472607915901564626158215193),(175,7896017206049688977559),(177,2150098843603716459575852614696964),(181,767611684168060962188527058950),(182,10847144912193109417990),(188,136905171460193),(189,1040432681274491015),(191,15975159621249495539749),(192,28412966877248819520938009),(194,21475172361),(195,1720444883154165807),(196,436896998315253785),(197,14021056786419528933453),(206,18611342099260499994968271632409772081),(207,311992928758686608703401328670),(208,1585320400853246025),(210,9408911456361258516642),(212,72845898136035275568423052),(213,77379554490085665703985309),(214,1335320),(215,102266259734690),(225,206724830494772),(226,991299),(228,4169355996368008847368),(229,11437260579116744581167),(232,5679337158002905140103077129609241),(234,1010273924179175291839989817410),(235,945896811412547764048678862926),(236,860284847150923920),(237,1144046262788145329),(238,101167352111254),(253,968372882441478196),(254,10330568516986596392967),(255,551314261484843848226273820464185927213077),(261,1711437684973281372),(268,9445818445962918887597),(272,32946918257610494450909188),(273,136903559659604),(274,8458012418422933938065183636357126),(289,14647097636781151133702),(294,210015244378183),(296,15237560078127449128986),(298,69825498677335),(301,851279847053607069),(302,7584055341),(303,29319919473868719998050326),(304,1531274456545263635),(308,1819630179841818665),(313,175930383654953),(316,11437553313092724973609),(319,105016045478050),(322,9187289236226191990809),(324,38387896242237057507188761),(331,80273342496835),(332,465523892287816603229916375061740881362950),(333,465523892287816603229916375061739807645702),(334,1540300898059345987),(335,77077913344508114605703313),(336,887298196832829572),(337,896305396087570564),(339,12544222866021097775177),(342,6641264763533754007577),(344,11953868503918762827780),(345,11953940561512800755716),(347,112163609419908),(348,116561655931012),(349,116561454145668),(354,338951481041411007223736040752972478971929),(357,12027736546106405347334),(360,767590833813378582714012590105),(361,127008022798471),(362,963883583378350214),(363,1035942826683719814),(366,3813849393540797158159399038710991291710324740),(368,1878056576125149225),(369,572010484828921881),(373,15053020595190753755202),(375,923326993851793540),(376,8188166206),(377,932334193106534532),(378,15237474523479968129046),(379,986377388634980484),(380,11363577185613537116185),(381,1013431426018992285),(383,193520556818509),(390,1153054011731583152),(392,8523579423),(393,34088820334614),(394,12544240881519320178708),(399,1261055727171215367),(401,124825649582289029129879566),(403,7637744768020833730696),(417,871611341558262914637089013776),(419,59377789100054),(421,72845344589573134576918664),(424,9445818463005349118097),(427,186923084324932),(428,208915397304405),(437,1445703312832929799),(442,69827176357919),(443,9445881501854522081463),(467,1121519466880499864),(470,1531276106215890964),(472,15237402456538739040278),(473,999920078253432979),(475,436899197473169428),(478,12544240884268099248179),(479,14094352895096008949815),(481,3579060210201847570461),(507,2150173131189928875084353894891550),(508,8892371076209278582953),(509,2555846082063747991168796903096350),(510,1148550411634614491),(512,54406347905140023886250009),(513,1148538315932745878),(514,8188166192),(517,29319919527918515348176916),(519,12986944727638283509791),(522,8120918101),(524,186922681524277),(533,1121520014353899572),(537,139654687866964),(540,77077544364577448055324822),(542,124830114018639879542071318),(549,126451421315113),(561,208914457829467),(568,6198678032445377675289),(576,13429734148748914294828),(580,1585320400987488287),(583,314470321470415540720478142508),(584,9187518981387691802777),(586,56826647007791321735487001621160362056),(590,9445881516150522241214),(591,77077839584549018143350918),(592,544983389372465174),(593,1144045712428351662),(596,1697926885352685630),(601,2292174755704676234238832587186222),(603,1535797300109885502),(604,238047824478228),(609,1927607717301207090),(613,131951194325124),(617,235301662793748),(625,1711434935388831821),(628,93696436993080272397582358),(629,122115527878597795904266303),(632,115460939060763134205345854),(633,7181353014),(638,1531274456680013892),(640,1878047778421514265),(643,3547445),(645,1751936540138848260),(646,11437553313091718209561),(647,14499438108649850052614),(648,1787965337157812228),(649,50583239565337),(650,1751958533056086060),(651,1823994134176776196),(652,1842008532686258180),(653,229254348840980),(654,238718269719232532),(655,815204864639705113),(656,1491011),(658,1769972931565568044),(659,131956428505129),(661,3579082729299630088214),(663,436900846740611092),(664,3318037),(665,279253416688271382),(666,12987016787982040137801),(669,3449113),(670,3514649),(671,3547417),(673,1148522920622260386),(674,3514653),(675,3547421),(677,3219749),(678,3252517),(680,3350821),(682,465557787682868470582723969438175038078995),(683,30830486416546752706707495),(684,3350823),(685,3547433),(687,12618036865013211799574),(688,1783483730447679532),(689,14942340130748496445506),(690,1819512527466643500),(691,1842030525603495980),(694,18610368442077862137924355328336510980),(697,3136315825087020564500),(698,136904230830164),(701,5704687645),(702,26389956968468),(704,3449143),(706,3547447),(707,1878068121400131634),(708,3547198),(709,124830113842983000930181145),(714,3547457),(715,3252549),(718,2662693),(721,15436029982),(722,3318097),(724,72543445338190188596600882),(725,1945622115810689074),(726,8486159873128128094281),(727,14610298737421724516418),(728,80273342496875),(729,1540298698364862486),(730,80273342496868),(731,2271892346101135253292025345753104),(732,900800198816596040),(734,29058646064),(735,9408668240540165488790),(736,210015244632126),(738,34088551882790),(740,3449175),(742,210015244501047),(744,954843394345042004),(745,2211045119104011747347490360803356),(746,1143994578694602878),(749,1966243),(753,2891897),(754,963850593599782998),(756,34088551882774),(757,1035908187637710950),(758,3481957),(759,3481959),(765,2271904730338006202848682145497134),(766,684627416702812184),(768,124830114095224165166227543),(769,227056332455986),(770,1008886589873487968),(771,109959283540009),(772,13422764073),(773,7139670653093635932187386523795500),(776,3121529),(777,72846082459336082153635976),(780,6247244621162274576897001472032774),(781,1117012568181407864),(783,3579091736498750930966),(784,9150409303414520447096),(788,240188476179795579523613900804),(789,3468379737511575330847),(794,725163654659670032),(795,1711554781552222228),(796,7416419872882549883013),(802,549492487162134608),(804,66524010659876),(805,14942245541958624911366),(810,69824827285535),(818,572008835561480217),(822,9187564009137426866321),(823,1153061707440644286),(832,1148554806257328180),(833,1400689311288770615),(834,1585320401457291344),(839,80273342496798),(846,45944568198180356173242421),(847,63145226066664562002598953200854335560),(851,1720444884026662999),(852,62129655480361),(853,15053034108739421585474),(855,262463237929012188375112933380),(857,508962289740382281),(858,991294),(859,8523816991),(860,8486403092793753395252),(861,21475876895),(862,229254348840996),(863,229254953082957),(865,140203907621071),(866,127007083225174),(867,1711554781082427469),(868,194069976752164),(869,15436029993),(870,414377898519330836),(871,9150490359409638965264),(873,1531277205459083284),(874,119998505593084561550729220),(875,1148550411634614487),(876,74960817064825511073480744),(877,1148522920622260345),(878,15238595941778422685775),(885,139650191056927),(893,193520556679241),(899,1396163716932083743),(907,1387164214124494889),(911,1585320401323089951),(912,131953475919924),(920,14906410421716353761321),(925,139654083887225),(927,131953610137654),(929,139651399532665),(931,13422764062),(933,16107765881),(935,109963377582134),(936,8523817015),(937,116561655308372),(939,131955623403604),(941,1116972980930379896),(943,16108011641),(950,824258248752439446),(959,572019281861468208),(967,262470492369558262365773406226),(974,1860039978256883743),(980,193520556679185),(990,1783483730783207455),(992,1387164214124494893),(996,109963377180735),(998,21475287071),(999,391847256133115929),(1001,3579082725447514112020),(1002,69822679785510),(1003,210015244501054),(1004,1540282755446382614),(1005,3468379745757778141209),(1006,169328750534676),(1007,3468379737509561810952),(1008,12618009843414641926169),(1009,1387155418434150425),(1010,1387155418165714969),(1011,3383639),(1012,3383607),(1013,2547993),(1014,66522131382280),(1015,3416445),(1016,3121505),(1017,549498534677430364),(1018,549494686386733133),(1019,1261055728110739476),(1020,3209981195944441618440),(1021,3468379728164115685401),(1022,1860056471401062422),(1023,28317776302989068642130713966038496449290116964356),(1024,1540282755446104086),(1025,1396149973036736534),(1026,28412966863738020437475350),(1027,1540282755445891091),(1028,3383679),(1029,3137917),(1030,572024229395660831),(1031,9150404785519161172053),(1032,247727118241415188),(1033,810713909262090292),(1034,65976335400984),(1035,84120693375048),(1036,65977140707352),(1037,572023678968258585),(1038,1040449723704877209),(1039,436896997912944662),(1040,9371914363979785339006),(1041,756688856480907304),(1042,436900846740611094),(1043,4686022494356415168604),(1044,3121461),(1045,84119082680392),(1046,3210012722242485690388),(1047,1153061708514517182),(1048,3416405),(1050,3121273),(1051,3456759802610970293228846919682433648594984981),(1052,208915397484645),(1053,127006882062505),(1054,69827176529951),(1055,127008023060646),(1056,3514721),(1057,1080973873812283444),(1058,53332622835760),(1060,3726521555206640369705),(1061,3449173),(1062,1878068120661958733),(1063,69827109306423),(1064,3137857),(1065,126458870571104),(1066,176475173322772),(1067,1531271707766267929),(1068,50583239565332),(1069,262470492037476332793191841836),(1070,14647043593583743614985),(1071,136902620020788),(1073,2531449),(1074,544965795038658580),(1075,131955757334601),(1076,21476401329),(1077,833250047327371304),(1078,3416373),(1079,900767759061950487),(1080,114859759193977594887913538),(1081,8188272732),(1082,25692699239112873404039188),(1083,84120693293128),(1084,69825498619935),(1085,83571004809240),(1086,131951596871704),(1087,1071983718196240553),(1088,4686022481711024300057),(1089,16710795294),(1090,3514709),(1091,8121065517),(1093,991280),(1094,571987392802979862),(1096,1878047778421514260),(1097,1040432681274646678),(1098,1279075622433488908),(1099,101166009729078),(1100,9371635123209427206198),(1101,2150098843603716468584700197396484),(1102,93394205533679064938201132),(1103,208914793406556),(1104,2621617),(1105,572007733902327846),(1106,3514711),(1107,175925551824927),(1108,1720444884228038750),(1109,3121214),(1110,21475762193),(1111,116553870204983),(1112,1080947480230961176),(1113,3579082729298824781846),(1114,83567112019992),(1115,1585336894333091927),(1116,572004986935042070),(1117,4685689184548448026632),(1118,3137847),(1119,25502408812),(1120,6896712543703496560642099014475796),(1121,6641584521856076283929),(1122,9408924972110023606472),(1123,67076719607888),(1124,169328482099236),(1125,34156176199688194714189870),(1126,83570467610648),(1127,1080980466922324041),(1128,1387137824704405529),(1129,1396149973036736550),(1130,4686022487209388245054),(1131,26297272838396777641328665),(1132,3579091739247999860806),(1133,572010484829167686),(1134,208915732987996),(1135,1396185707164639270),(1136,34088417640484),(1137,25502408796),(1138,208915732897877),(1139,1540282755446382662),(1140,59380138213456),(1141,1540281106178498585),(1142,53332622934078),(1143,67076719362077),(1144,34088417640468),(1145,12544240884268099321929),(1146,1927587373450174489),(1147,1585329197751697481),(1148,77380144857956366622785709),(1149,67076719624284),(1150,1153054011731607725),(1151,127004734316679),(1152,9150485859658302169097),(1153,1153054011731607756),(1154,117661166649385),(1155,208915397484589),(1156,1261048030589820950),(1157,30830486416546749686530052),(1158,53332018634777),(1159,1261048030589820948),(1160,810717758425391156),(1161,1261030437330010129),(1162,900819986737045558),(1163,1441321209106374676),(1164,66524144902180),(1165,9187433412439512350793),(1166,8523817052),(1167,631419242290852760208438239394),(1168,16107765801),(1169,25502122067),(1170,229254349103172),(1171,139649252048969),(1172,139651399876734),(1173,900812292034961480),(1174,193520556818517),(1175,131954818482288),(1176,11363577184513824161817),(1177,3813571725788089097428966604677465285943738412),(1178,27808430166937916458303496),(1179,1720444882952634419),(1180,3394583760612538630164),(1181,968375087236694163),(1182,1265559329550417942),(1183,3210116313280386637844),(1184,1540300897656692758),(1185,810740299487322164),(1186,66524144902164),(1187,1261055726500126728),(1188,9150553435095270719608),(1189,279249566853939220),(1190,117656267702335),(1191,98964569841716),(1192,1396146123605008409),(1193,117651435364375),(1194,169328750534692),(1195,1080925489730412631),(1197,1396146124611698710),(1198,1261037034399662085),(1199,116561655693396),(1200,109958746415134),(1202,26389956968456),(1203,328789163828781078),(1204,8523579447),(1205,900819988616355894),(1206,1080980465580146729),(1207,5608382203394840256536),(1208,3468402264857574031380),(1210,954810955395702807),(1211,1711434936194211932),(1212,8523620383),(1213,572004986935361567),(1214,3579082729299630407711),(1215,21475172369),(1216,1540298698834763846),(1218,572010485164728375),(1219,8892371085005438771366),(1221,1540298698834763798),(1222,16107118633),(1223,1080963973643952151),(1224,102761830983071316857487369),(1225,382851051994652701),(1226,210015244443679),(1227,8120680496),(1228,69827108929567),(1229,140754602934335),(1230,93701196901639459355156502),(1231,131954818482297),(1232,1720444882482872351),(1233,1396163716931960863),(1234,109963243364404),(1235,8120623135),(1236,6752319063033396625460),(1237,130857387352233),(1238,1148550411634270377),(1239,508966138031079497),(1240,123314603042287727034376258),(1241,1585320401323122719),(1242,21475762217),(1243,1396163717401862163),(1244,16643924009),(1245,1585336894333083733),(1246,1585320401255964703),(1247,1261054626988498963),(1248,13909236883231651323929),(1249,27808430076882417189330964),(1250,136347495424055),(1251,136347965653055),(1252,69827176415294),(1253,33854018585804027250196524),(1254,756674564507492392),(1255,1819512527466668073),(1256,119996218156275477900419097),(1257,3568500366627193245553119452602600813567819780),(1258,38386973864503722148880409),(1259,193520556744784),(1260,3113067),(1261,208915733028965),(1262,25502244956),(1263,25502122043),(1264,1720444884831576111),(1265,1396185707164639254),(1266,15385039467770274029593),(1267,66522131365896),(1268,210015244607582),(1269,130857387614409),(1270,1148550411634532553),(1271,14094897809210108289103),(1272,208915397386285),(1273,21475876923),(1274,21475319839),(1275,465523892125557326400555437718122614956036),(1276,208928684867629),(1277,9408956497308086419646),(1278,30831113605845255811284996),(1279,1148550411634393254),(1280,117106042126360),(1281,2271899778577775274351287710793772),(1282,175936893870176),(1283,34086538362900),(1284,53332622934064),(1286,140203907670214),(1288,140203907670182),(1289,136894969708568),(1290,117655865049129),(1291,981902380337037398),(1293,6174498847),(1294,1116962534630105180),(1295,50583239688254),(1296,176481749901320),(1298,1148554810352263390),(1299,109957941108766),(1300,14610298722576773791788),(1301,193520556818461),(1302,131948173664286),(1303,1783634381123584046),(1304,11437792003872908427289),(1305,17614238573113873849913672600012554271),(1306,1585320400450560031),(1307,7822243730107432730708),(1308,83021248274440),(1309,178283314408939000453610389508),(1310,833265443577184296),(1311,175925014814737),(1313,66526963810396),(1314,66526963794000),(1315,1396146124410314777),(1316,277331515718200808123054522372),(1317,1396172513025081391),(1318,6247229765881803170348101124898822),(1319,828755251309903921),(1320,140204444623079),(1321,21475205137),(1322,1585320400517718047),(1323,12986944727637142265879),(1324,3407993),(1325,2793593),(1326,1008926177124515936),(1327,208914457788467),(1328,16107503737),(1330,436900847076171798),(1331,262474421489161483201370275844),(1333,136900472635432),(1334,11363649242107862130708),(1335,9445881505702342918306),(1336,9445818463006959935664),(1337,53332421566486),(1338,62128917160009),(1339,69827109437502),(1340,12617964804669589348377),(1341,2809977),(1342,119687567288493311217205314),(1343,544969643463712790),(1344,9187518980837935972488),(1345,169328482099220),(1346,544986138151632964),(1347,10330568523584068886553),(1349,14094433995623429316702),(1350,1148554810352263265),(1351,66526963736643),(1352,76771438561935274629808183),(1354,10330721647072387473413),(1355,11437373172956055117849),(1356,8120721449),(1357,1121520016099434630),(1358,66526292500535),(1359,12617996332616565121049),(1360,3539065),(1361,188022327369750),(1362,262471398990104467996261335084),(1363,981901280825409620),(1364,3210102802479491235860),(1365,3210116313280386867225),(1366,34088551858198),(1367,30239925461014),(1368,30240126787606),(1369,1148550411634614494),(1370,572016532814282837),(1371,1720444884832075831),(1372,572017632325910613),(1373,12618144951404268347417),(1374,229254684647492),(1375,11843233081519421972505),(1376,1261048029516054545),(1377,14647012049144898576388),(1378,127007083274375),(1379,1950088878576885785),(1380,1878101112252096594),(1381,968373436022988947),(1382,101167352037399),(1383,11437553330685045284889),(1384,1878051625705553965),(1385,13909236889828251287559),(1386,277331515939669825596911108140),(1387,968375087236694169),(1388,1751958533391613983),(1389,8523538463),(1390,1819630178432139305),(1391,1387164214124421140),(1392,1040435979876753577),(1393,1153061708312748153),(1394,15237433991081509568537),(1396,66522131382292),(1397,846844681832268992830538719254),(1398,1720498211481452631),(1399,9445818464107209957521),(1400,1387137825644027909),(1401,152458630924802334858062705820768063848457),(1402,15089936610131060293671),(1403,116555145445449),(1405,15089828501747556081668),(1406,25502253115),(1407,6937351691901245574964989965533191),(1408,1819524075560099884),(1410,1819512527802261548),(1411,13909236889828251312135),(1412,6715425574331791884309),(1413,169333045501988),(1414,77077913344508114605678737),(1415,12617964804669790674951),(1416,684602124646391829),(1419,1261055726500126740),(1420,72844643581776435227148424),(1421,14315123785353289572356),(1422,391843407708020761),(1423,66528037232687),(1424,27808503967456348474646548),(1425,1062268010808539364670174339093),(1427,15089819494548301324294),(1428,8701416189552167964401422949335060),(1429,1720550988039798831),(1430,9150287705672744869909),(1431,1116958684795887703),(1432,9408961000904760098868),(1433,1711543788449021997),(1434,572004986935042073),(1435,1116962534630088791),(1436,9408924972110761762992),(1438,132506654728358),(1439,9150598491985956544632),(1440,9150125545847375175735),(1441,900773258164101192),(1443,15348591842584309719112),(1444,83567782993944),(1445,130881457555906122228359190),(1449,9187564016281567674422),(1450,1013431426018943123),(1451,1950106469487812616),(1452,841883854657747412419073966085),(1453,175929444196399),(1454,98960274808884),(1455,1116958684124225559),(1456,77380661411839072690700390),(1457,9408956494009484279928),(1458,1153061708514517087),(1459,1720458629062778904),(1460,3468379728163712974868),(1461,5608490311776264142872),(1462,8523359642337515217047),(1465,8523301086746266435753),(1466,21475762221),(1467,1121523313090568342),(1468,1035883995898568791),(1469,1121496369216421942),(1470,1391626030229389320),(1472,1121495269704794164),(1473,136355548954697),(1474,123153423269929),(1475,1261054628464893974),(1476,131956428709984),(1478,92369178271768),(1479,810740300024422452),(1480,98967321780276),(1482,154484940767252),(1483,77077544224957611994587298),(1484,15385971721690038050836),(1485,11401204796236627124244),(1486,136347965653089),(1487,9150157083689619988500),(1488,1117019159478968361),(1489,136354877866025),(1490,5608355181795062751256),(1491,10330933333846187515924),(1492,10331185540376276705300),(1493,1035920280856076328),(1495,83569796522008),(1496,7584145438),(1497,15385039467768931581957),(1498,126450682896425),(1499,1000345016164209719624771862536),(1502,12987327536356194443318),(1504,74958086838606862133903385),(1506,139653412798585),(1507,98962959310900),(1508,123152215310409),(1509,131948912369737),(1510,1842034377115516977),(1511,13423149177),(1512,8120508446),(1513,15436415097),(1514,126455917781044),(1515,126454038732824),(1516,15436374137),(1517,126457259958373),(1518,15436677241),(1520,8781690599669909995652),(1522,762601289780520574314646487046),(1523,1121476580557750356),(1525,123151745359913),(1526,109962438311960),(1527,3137584),(1528,136901412159542),(1529,136899398893592),(1530,136347495505961),(1532,423386198627786759),(1533,1117024662405972009),(1534,8191345273908451582099),(1535,25388475337673277540712452),(1537,1387164214258737193),(1540,238710573137821704),(1541,3726481016211514793992),(1543,10330568534579856269337),(1544,391843407707971604),(1545,109961364316184),(1547,436896997979906079),(1548,436899747228737567),(1549,12987264485961411256360),(1550,1819630178902294583),(1551,1261037035473543173),(1553,14499618258134516482092),(1554,15089733919008555704326),(1555,1144040762612105337),(1556,1035937875659530264),(1557,11437990184798850048038),(1558,12618036868861837647879),(1559,175937296318519),(1560,1071983719270170824),(1561,13423108217),(1562,25388475337674377253666820),(1563,277330607474187983474303238160),(1564,6912811038),(1565,136347495751753),(1566,954816453692547156),(1567,16710983764),(1568,117654657089609),(1569,25301041260),(1570,67078330261589),(1571,117655865270358),(1572,117661166936150),(1574,1589821251701121029),(1575,6247261965319256779952525995556870),(1576,153933305790469),(1579,1121512867729973332),(1580,454897650916302889)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751072,get4 s2751072 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751072 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12455b820715e9 0x21343188b33044e 0x22942c6861d0b0a 0xec446b85cf0b8e) (w 0xfbc14482c506e2 0x1c1426a866504de 0x131438583550856 0xe8c32780e10e2a)) (q (w 0x10ac59840498e06 0x2d62144c0490e3a 0x15842b285110c96 0x824103821f1666) (w 0x5a40b384270b0e 0x89a104c7ef1062 0x28c410484bd16ba 0x161429f82890e26))) (q (q (w 0x29e42e785c70b2a 0x131438583550e0a 0xe8c32780e10e2a 0xb0c5c042098e06) (w 0x2944389421f880e 0x8242158719043e 0x4aa024c0490e3a 0xe7c5c087110082)) (q (w 0x1261b484070092 0x1c2c26a83550801 0x193c52884c50e3a 0x4ae21587190746) (w 0x1a2406d893d128d 0x16c262870b06aa 0x12437283a30c9e 0x4ae09582d90d72)))) (q (q (q (w 0x12437282850c9d 0x1c32024c12b0746 0x1592024c0490712 0x12f4563412b8c96) (w 0xf0449687f30bce 0x14428b8c1c8413 0x14fc084810d0142 0x28647b85e70b2a)) (q (w 0x7ee02481fb0e1d 0x87e26a880d0d11 0x26ba142c0410dc9 0xa2613582651196) (w 0xf1c1e085550179 0x31440288289078a 0x14ec2c08109021a 0x207c38287150b92))) (q (q (w 0x12438780e114e6 0x23dc1e28562817b 0xa262c885e1183a 0xb161398851030d) (w 0x1c3c38583c1043d 0xf0427e421f8092 0x87e1ce821e8803 0x239a020c0410e05)) (q (w 0x20c43f3836105b6 0xd5420485df0bba 0x87c340871c85b7 0x2f4144421f8e12) (w 0xfc069881f14e6 0x1c1438a821d01c2 0x250a01fc0490e1e 0x294438c803f0082))))) (q (q (q (q (w 0x1c34212864f0e12 0x9c0b68bb6807f 0xb8c02782c513e6 0x217414280010ab2) (w 0xbac2b185af13ee 0x210440384110662 0x165429f855b0b92 0x18bc31883b9078a)) (q (w 0x121c35388270c66 0xb8c1ef870302f2 0x1c3401f871d09aa 0x193c38487050e2a) (w 0x621280490e1e 0x24b42ee88091515 0x244438580490e1e 0x1c74024870f0706))) (q (q (w 0xde441d403f8002 0x2d6c2b0404196ee 0x97462680a101ba 0x1fbc4ef85e70b2a) (w 0x10438188f70bbe 0xfc52887191286 0x41c181fb0e16 0x193c38487050e2a)) (q (w 0x610f80490e1e 0x43898bc70e11 0xe94156864e8003 0xb6440980490e1e) (w 0x41c6870d099a 0xfe0ac86388003 0x70a020c887117d 0x253c53b40498002)))) (q (q (q (w 0x1c6c38e89ab090e 0x438d8b910002 0x44d2871a8143 0x265c0258a4e817b) (w 0x193c57082630fda 0x2f45cb803f1352 0x1c6c3568893019e 0xfe0ba80a10002)) (q (w 0x20e428880370b65 0x1c4414787bd13a6 0x6c40be87050e2a 0x1f9c30787ef0fda) (w 0x31442ca89f50c1a 0x1c3426786170a7e 0x144205ec0010e36 0x2f434440d3809a))) (q (q (w 0x21ac32780cf01fe 0x23c01f817d043a 0x435a871a807f 0xb3c21c408f84c6) (w 0xfc0478238817b 0x2c64390403f82ea 0x2b1400d815900d6 0x5d435681a3007e)) (q (w 0x1c3200dc0010e36 0xf541bd82bd06e6 0x8e406781a510fe 0x1ab400d854302ea) (w 0x1c6c24b8a7b0142 0x1c6a00dc0a10002 0x6e00d80010e42 0x438d8a111085)))))) (q (q (q (q (q (w 0x2e3c05081750036 0x104a00dc0010e36 0x6c388403f878e 0x23e0f085608037) (w 0x438d801b17a9 0x6e2f1892c8003 0x43c08680d7164d 0x26fc17585af10ba)) (q (w 0x5b619884108143 0x26f40d08a350141 0x68615e88b28143 0x299a0d1c8710825) (w 0xc0426e41a598a2 0x16da0e1c3c50812 0x201c0d241fb8d8e 0x6961f087e101b6))) (q (q (w 0x145210fc0db06e5 0xf7c427423984d6 0xa261dc85fa850b 0x438187cd0d11) (w 0x602486170b2a 0x161430684e915c9 0x112024c0e10c2e 0xf8412f4045865a)) (q (w 0x38c0748bfe855b 0x23844788aad004e 0x28a2071c26d0402 0x14c405d89b704d6) (w 0x9c0a9854f0a9a 0xb8e4d38698858b 0x280a180c8630fc9 0x2196c85b03ca)))) (q (q (q (w 0x5fc464437b921a 0xf041b1417f8a0e 0xd4623a8350884f 0x21ca214c3c104a9) (w 0xc1c524442b89b2 0x1af42728421085b 0x2dc54287ef15a2 0x133c42c84bb0c1e)) (q (w 0x10e610083c1188a 0xc5c01b81a51215 0x29cc3f0841105fe 0x210430687e707c2) (w 0x14fc628810d0c2a 0x3fc26544678c2e 0xffc53740ff8202 0x285c0018aa687ff))) (q (q (w 0x1e2c001877a88e7 0x12160dd82168907 0x19d226dcb230da5 0x85a274c3c1078e) (w 0x1a2a27ec4df1052 0x1fbc34f452392f2 0xf5c1ee84791062 0x26d450486a90b1e)) (q (w 0x14c61e0835503de 0x15061d2890d0ca1 0x10322a7cc570cb1 0x24343c045558d92) (w 0x2c436945598cce 0x2c426a84fc8ab7 0x137a27ec7610ee6 0x2b6c349455d897a))))) (q (q (q (q (w 0x160656d86968adf 0x2bb22cdc4d51079 0x16043c3459f9012 0x76c48f8a808bb3) (w 0x10dc5b9832b05ca 0x5d412085db1076 0x224c1bc8b6c83b7 0x195a195c2411076)) (q (w 0xd5459a437988aa 0x176e3c487af0d32 0xcaa2f0c91b0ec1 0x150439141db83b6) (w 0x1c8a195c00108aa 0xcac39283990d66 0xe644b5432b8e56 0x131c19583c10e4a))) (q (q (w 0x76c39987290e56 0x101c22a8b7a8657 0x76c399872b0656 0x2c2448a836483b7) (w 0x15064ca868a8657 0x76c37384570e55 0xf5c3f945f18e66 0x115437645f389ae)) (q (w 0x18e626380008c63 0x101c26688cd1031 0xe7c318464b8746 0x15762ae82108c9f) (w 0x170c44285070c4a 0x193e22b864e8ca7 0x1e2402d81c90d31 0x1bd41cf83890ece)))) (q (q (q (w 0x72632581db0c9e 0x76c0e4839f125d 0x41426285588393 0x72426380010f3e) (w 0x24b417085de8c97 0x182a170c3e10782 0x27d414a81e703c2 0xb842628c568c9f)) (q (w 0x1eac32586670d42 0x131c00086fd0f3e 0x17c60ed85f10392 0x1562325c3e10c9d) (w 0x43cf84c50722 0x17c43c881c9098e 0x146628c81188be3 0x76c37a838d0c61))) (q (q (w 0x147c00046318be2 0x18c41c689208a3f 0xab606d82ac8c63 0x13143bc82d90a61) (w 0x18c449084570f12 0x1fc438f45318be2 0x1bbc1e0868709ca 0x1bd43788477098a)) (q (w 0x18c42f881db0a62 0x1e5c22b86f28a63 0x76c0e485f10a62 0x11741c687648393) (w 0x14c62c78a0483b7 0x25fa0edc1db0f2d 0x20622f8c0b110aa 0x14f45d44631899a))))))) (q (q (q (q (q (q (w 0x18c405882170af2 0x52c0ed87870eee 0x76e5f584c50f2e 0x14c632e89e50a61) (w 0x2074298883f0ec9 0x1e8c0ba84c50eee 0x1e8c3cb85d914a2 0x1ca40ed86f314a2)) (q (w 0x240a0edc6390392 0x10d454d82ed068a 0x1dd2298c1c90a0a 0xe2408145d98bc2) (w 0x36005800d0746 0x40e1e983cf0021 0x261a1e7ca270d31 0x1c041208175073e))) (q (q (w 0x2e5458b43d394a2 0x19ac35280b10bc3 0x208444c814b0f2a 0xf4c52887af0f0a) (w 0x131c000800d098a 0x7242128b530392 0x194c20e8572801b 0x1cac0008b090656)) (q (w 0x281a195c91506aa 0x131c584868b0dd6 0x3427380cf0ca2 0xe8c0ed84c50e4a) (w 0xd545b543d383b6 0x22e451386868ae7 0x17641aa84e70bb6 0x33c2b98631873e)))) (q (q (q (w 0x15ce1c4839f0bb2 0x2db42b989050de1 0xf4c1d1839f0712 0x360ed84c5001a) (w 0x241431880db079d 0xe245288b771252 0x76c1cf84c5001a 0x117440c43cf8392)) (q (w 0x13341e7865f07a7 0xc521e7c1db0746 0x1bd437680b1096e 0x121c1e786f10c9a) (w 0x24a4298826309aa 0x17645bb817b046a 0xe8c528839f0712 0x131c00084c5001a))) (q (q (w 0x2e9a006c1c903b6 0x1bd437689e50a72 0x24a20bdc0b10de2 0x176a18ac1c914a2) (w 0x9042ec831509ce 0x2bba1e7c4c5001a 0x11fc44e863b090e 0x13f410b85f108ea)) (q (w 0x11740a5876b0e72 0x241418a84e7079e 0x13142ec80b102f6 0x76c28284c70002) (w 0xe7c00682410392 0x5ee0ed838903b6 0xe8c1208b490c99 0x5ec40c800d03b6))))) (q (q (q (q (w 0xe7c0ed400d899a 0x1c94195872682f7 0x76c26281050712 0x5ee263800d02f6) (w 0x340bd83a30ca1 0x148c5a9400d83b6 0x5ee00681c9084a 0x1b7420687f50511)) (q (w 0x13541ef86a7030e 0x1894420861d1012 0x7dc0af8a8083b7 0x261c44982cf05ca) (w 0x5d4248843b07f2 0x7240bd84c70482 0x1dd45f786a682bf 0x18b2144c90d0f0a))) (q (q (w 0xf04172c6a70d7a 0x2054335865b0296 0x137a18ac64d0cbe 0x7b40ed863d06a2) (w 0x1e143ba86ef09aa 0x24343bc877d0e7a 0xb6418a828903be 0x129421284cd074e)) (q (w 0x57c2638001080e 0x340bc848714a2 0xb920edc1c9098a 0x1d9c3b988770296) (w 0xef438b42898dda 0x212c35386f10f12 0x187431185071012 0x249c1e088e30c4e)))) (q (q (q (w 0x315c1d283c10512 0x131c00084cd03b6 0x121c528815f02f6 0x13140e4800d02f2) (w 0x257c4868bec82f3 0x4006838d0722 0x5e4262815f098e 0x57e486851e801b)) (q (w 0x220a0bcc4c50a9d 0xec078417b92f2 0x36268800c8077 0x1e8c31c890d0cd5) (w 0x23d2078c39f074a 0x3840e4c0b11652 0x87429083a30cd6 0x107410741db8f86))) (q (q (w 0x2214283862509ca 0x2a42144c8f30b86 0x76c3d183c106aa 0x3c43b984c70002) (w 0xa6a078c795001a 0x1fa43f3853d15fe 0x15c42bc83c90776 0x38405887e50a26)) (q (w 0xe4433541db86aa 0x1e8a172c0f1121a 0x18e407882e50712 0xb96263837a81e3) (w 0xa6a078c0f10865 0x4644e94315806e 0x276414a81b30ace 0x14f4420858d041e)))))) (q (q (q (q (q (w 0x160c3f4886d0fde 0xcae056809f0afe 0x159c26f86ab09c1 0x1fbc3f389d90b66) (w 0x14e429b81b307ba 0x4343fc89650fbe 0x8a40628035007a 0x1f3c13582650656)) (q (w 0x804070821d0a42 0x10940be80ad013e 0x340708811001a 0xc4e1328312818b) (w 0x2052062c0c50c71 0x1dba195c77908aa 0xe9452887ab0512 0x410083c106aa))) (q (q (w 0x191a144c00d098e 0xd461e0800d1832 0x13143c042898512 0xa261448a5106f7) (w 0x23a21d3c1f11089 0x135c32243bd88f2 0x20241df43cf8772 0x238c451861d02c2)) (q (w 0x9245f943bf89aa 0x10760b087d487f3 0xfe45f9800d0922 0xdec266832a87f3) (w 0x13141fc80f114a2 0xe8c32d432b8c72 0xfe60768aae86f7 0x131c00082010d2e)))) (q (q (q (w 0x3c2219c787001a 0xfe432343bf877e 0x34100800d0746 0x131c219837b0002) (w 0x153453e82da86f7 0x148435e81530ece 0xf0442c80b7043a 0x9ac1ee88ca8867)) (q (w 0x163c2ef828d0812 0x11e425684ab0866 0x139426b847b08ee 0x14844ee84e113be) (w 0x5f61e0817d043a 0x2c3c16d824314f9 0x107c3b3833d054e 0x180c425820f06c2))) (q (q (w 0x187431185070fce 0x3c4144817d0c4e 0x14841008859130a 0xd5400683c1043a) (w 0xdec1d286390656 0xa540f8879082fb 0x179c078859514a2 0xa26006813b12d2)) (q (w 0x2944336841d01e1 0xa2431f8867001a 0x21dc26383c10002 0xdec19584cd02fa) (w 0x2601c800882fb 0x196c1bd83510655 0xf04195417d82fa 0xa241c4865c8513))))) (q (q (q (q (w 0xde432f428982fa 0x5f45288667070e 0x131c0008201077e 0x278a146c289001a) (w 0x238c31385850012 0x2613787d512f2 0x197c23b8a510ccd 0x2407888ab09ca)) (q (w 0xa2442c828d0cba 0x5f41b484c70002 0x3445a800d0656 0x278c067837c8513) (w 0x5f41c88288851b 0xe244b7865a82fb 0x294407842898cba 0x131432c800d0512))) (q (q (w 0x5f4326865f1162 0x3413780f08513 0x1a64516868685b7 0xb6c0068a5104da) (w 0x294429342db82fa 0x1e5a195c17d0de6 0x5f437981ef0efe 0x7be19580f1001a)) (q (w 0x6640f088490901 0xc842b185fb0bee 0x173427683ab0612 0x18cc471819989be) (w 0x4100817f0c4e 0x8742908425098e 0x5f4379879b05b6 0xcac07884d5001a)))) (q (q (q (w 0x27640cc41ef83de 0x5fc313863311c6 0x80410e852109aa 0x17ec1d7825082ff) (w 0x7ba0ccc3211396 0x58a0f7c2890746 0x136446982270122 0x58e100821d0a42)) (q (w 0x1a1a128c4c90001 0x17a431c417f82fe 0x3434c826d01da 0x316400042898f12) (w 0xa2413682db898e 0xcae006817d0de2 0x341378a8d01e1 0xcac34a435183de))) (q (q (w 0x1a844c78ab08657 0xfe43434361843a 0xd86100836108ae 0x18e21bcc33d182d) (w 0x340be832b06c2 0x195407842898512 0xa24006832b14a2 0x23541e0869286c3)) (q (w 0x294407884d507be 0xd4419581ef098a 0x2582144c3610512 0x5f43438289071a) (w 0x58c62742898d42 0x148412e84e509c2 0x23c44708027043a 0x21b42c687e90402)))))))) (q (q (q (q (q (q (q (w 0xa3c2c787ef13b2 0x58c1e3862882c7 0x2384013809101d2 0x17a4100826d11e2) (w 0xa24006826d0002 0x1eaa0b1c4c703de 0x9b40b186fd05b6 0x58e006817d0512)) (q (w 0x25e40bf425d94a2 0x131c000825d01e2 0x7bc006817d084a 0x58e0b18351094a) (w 0x40e0818b550545 0x1e7a0bec0d90219 0x232a0bfc76508aa 0xe0c3b141ef8916))) (q (q (w 0xe343ba425d8732 0x29b212ec25d0ec2 0x24343ba428996fa 0x1e1c555877685b7) (w 0xb6e16d87868657 0xd4626a868313c5 0x21d41b183050535 0xd5407783ad0f36)) (q (w 0x2c41008181121a 0x22142b887e70fd2 0x1e1a0c0c2f90af2 0x34212818102be) (w 0xb641c6839f02c6 0x8a20afc6390296 0xa242b887e90306 0x138a0c0c20114da)))) (q (q (q (w 0x11fc5824183878a 0x16640c182b10846 0x2a5c07785170a16 0x141c3f485ed0c4e) (w 0x87429085710aee 0xe7c3bb814b0402 0x2b425d83990efa 0x38425f835d0302)) (q (w 0x3416c815f04ba 0x80410781630c72 0x3be00686390296 0xf7c0788a2512d9) (w 0x18e4100880507aa 0x3841cf83990eee 0x58c16c815f04ba 0xdba0c0c0ef001a))) (q (q (w 0x15c43f3837113fa 0xa220b2c1651806 0x592029c0ad00a6 0x3bc0c0805301aa) (w 0x10940af825d01c2 0xb640b1800d0402 0x143c41640538c72 0xc742ab82cb0b42)) (q (w 0x1484212837106de 0x38431c82d9043a 0x2a0a06ac00d02c6 0x141c0b585530a1e) (w 0x109406a85cf0b0a 0x18e4100821d0a42 0x340b180e100a6 0x3be06286ee81ab))))) (q (q (q (q (w 0xe7c0b1832b121a 0x14c31c838d0732 0xf406a415f801a 0xb6c0b1403d82be) (w 0x18e41c68399073e 0x42c1e4831481ab 0x2c41b183ad1592 0x20c4070820d043a)) (q (w 0x3be077877682cb 0x160c29e88a502ca 0xf411488050afe 0x109406a80e102be) (w 0x58c00686390402 0x14c16c8399073e 0x3541aa80ee807b 0xe7c0b18053007a))) (q (q (w 0x24343cb403d8732 0xf41cf81630c72 0xf601e83990ef2 0x14e31c890d02c5) (w 0x356086809f10b9 0x1a4a077c8af0019 0x18e41008163148e 0xa3c2c687e9001a)) (q (w 0x14e02984c501de 0x2cac4f88199156d 0x5fa077c5cd0792 0x189c077415f807a) (w 0x141c42c858f0c5a 0x2c43f289e50ae2 0x57c25284c50eee 0x109407884d504de)))) (q (q (q (w 0x34100821d0a42 0x1e6c01e876502c6 0x1e7a077c6390f2e 0xf43b2845514a2) (w 0x14c1c480ef0f2e 0x254c558869480a7 0x14c0b1800d0c72 0x3be42e810c80a7)) (q (w 0x2c43fb87eb05a1 0x3431c84c50ec2 0x57e029803d02c6 0xf43b280c500a5) (w 0x24ac22a815f02c6 0x1de2062c03d08aa 0x18e440880b1098a 0x340b1805301c2))) (q (q (w 0x26441b840c5818a 0x14fc2e388850216 0xd542d585870986 0x11b4262877d0162) (w 0x18e400680e10402 0x238a0afc16300a6 0x1fbc2fd84df0612 0x15fc1f483ef039e)) (q (w 0x2234567866506a2 0x1354070821d0a42 0x3140068639084a 0x3c426a815f02c6) (w 0x76c3b040f180a6 0x1094078876b098a 0xf431c8163001a 0x57e52880f180a6)))))) (q (q (q (q (q (w 0x1eec26281c90f01 0x38410e852102be 0x314006816300a6 0x29443b7400d8c72) (w 0xf406280f1001a 0x14e44368b98801b 0x1d9c0588691162e 0xe7c40c87610ec6)) (q (w 0x131420384cd0712 0x201ec4c70002 0x202c4ed4053848e 0x13143bd40c59152) (w 0x57e21f877881e3 0x10fc33c41638f02 0x5fe132823882cb 0x1444526847d0b5d))) (q (q (w 0x135c05180b315a6 0x21cc54184e50976 0x185c283820115a2 0x290a051c60f0fde) (w 0xc5c4c040b387c2 0x18343f380a310e6 0x16dc06985ae8303 0x2844de89bf07ca)) (q (w 0x62c628892d13ae 0x185c29f80d9021a 0x210430787ef1062 0x1a7a069c4cf0c2a) (w 0x20c442684dd0836 0x8a20c1c3550fde 0xa40c184bd05ba 0x100436980e70942)))) (q (q (q (w 0x20c430b85850782 0x133c30687e70c1e 0x133c06d84668053 0x133c30687e7100e) (w 0x154056810a81cf 0x59c0b4812a8307 0x66600186ee8257 0xb5a0e4c3e70035)) (q (w 0x1e404580890086 0x1045804043808a 0x11606488708083 0x1bfa044c3e101cd) (w 0x1bfa045c6f7001a 0x39e1cf83930332 0x9bc30b8b4b0c19 0x230c1c8864c8333))) (q (q (w 0x131437783c1098e 0x8a642e895c83b7 0x24ca0b6c3dd02d9 0xa542608203039a) (w 0x84448b83b9051e 0x21b428d87e70b26 0x8e629c85370a7a 0x146a063c0c70001)) (q (w 0x8e629c8239078a 0x23ea123c3390779 0x1ef212ec4d70772 0x23b450485550366) (w 0xd5429580eb0486 0x18e453583c110b2 0x1ba437c868707c2 0x11f419d88e88487))))) (q (q (q (q (w 0x76c12186f08513 0x23bc25e88f083b7 0xa6e05489168487 0xa5426f81b31615) (w 0x189c31b42b1910e 0x151c09242d18b86 0x216bc3cb05a2 0x86c000415782ae)) (q (w 0x33606680008437 0x2061c0c30001 0x32c00040c18182 0x91612280008197) (w 0x20adc15b0001 0x8f4000423b8476 0x836106824a847b 0x2125c25b0001))) (q (q (w 0x28f4000402d805a 0xb76565800084b7 0x24c2000c76d0001 0x8c01083650982) (w 0x1e0c006877a8047 0xc160768ab085f3 0xc563c9880f0f95 0x13b43eb832107ed)) (q (w 0x524432431d89aa 0xac10b432b816e 0x185c283860f016e 0xf1c05184ce8057) (w 0xf740c084088147 0x185423788410146 0x14841e384cf10e6 0x115c22540a3843a)))) (q (q (q (w 0xcee16c803c8303 0x91a1a8c90f0ee1 0x8f411a4247878a 0x21b43f7855c86c3) (w 0xd96281882e86c7 0x1eb21b7cb9f0f95 0x10943af837b887e 0x1eac22087c68707)) (q (w 0x11143bc43838706 0xeae25484ce8733 0x272a1d6c9a70d25 0xc2424043af87ea) (w 0xefe27084df077b 0x158a1f7c9ef10b5 0x104c206833707b6 0xf04004885887ef))) (q (q (w 0xfe60bf8b1a8013 0x2dc28385891192 0x1e2c62088768813 0x1e2a20ec793001a) (w 0xef220fc00d1882 0x66c4aa8afd0296 0x183c3f786170a0e 0xef61e3851a8337)) (q (w 0x1a8a211c9a70d2d 0x139431288410e3e 0x112e59787928867 0x3092233cb5f16d1) (w 0x692027c04f063e 0x13c08c41a591d6 0x2104628851888db 0x11be4528c2d0a7a))))))) (q (q (q (q (q (q (w 0xa3c30787ef0081 0x10626786170b2a 0x137c25d8a9f0d0d 0x27d43434475836e) (w 0x27423a856508fb 0xa541478bf9039a 0x14fc2ca86e90df2 0x201c30787ef0c2e)) (q (w 0x276267860d0fce 0x2743268a2b1045 0xd7c26786151082 0x2f3a04ec6710dda) (w 0x140c24e4475870e 0x11d44e686f08903 0x12461c9899e8917 0x140c27d849717a5))) (q (q (w 0x2741ea84710e02 0x193414782630922 0x185c2ca8393072e 0x27623a86f1099e) (w 0x2c3409388fd03b1 0x125c19483250902 0x1c042818a0d118a 0xe4c23a8bd30916)) (q (w 0xe4c4cf809d07a2 0xcd419981f2813b 0x2b640e6856910b6 0xa3c17f825d13ea) (w 0xf8424482b11116 0x165437486f90d0e 0x183c3f786170a0e 0x1bcc26786151082)))) (q (q (q (w 0x1bc20ecc251013a 0x2b02192c1d9070a 0x12b454a81f301ba 0x21cc3558a35033e) (w 0x15842b3860b09be 0xca60e685150ad2 0x2b437b844102a5 0x12f4324821113f6)) (q (w 0x15841ea854d0652 0x133437486f90c16 0xa540e682630e02 0xca637982b1051e) (w 0x1bb40ec83810de1 0xc94326847d0652 0x18542ca853f1082 0x296443684cf0c2e))) (q (q (w 0x27cc1f741d9813a 0x222c1e283b9036e 0x135447184df1656 0x183440486170b2a) (w 0xc9626786151082 0xca61ec83b90819 0x1bcc37486f90649 0x20d412881d9013a)) (q (w 0x27426286fe813b 0x76619e8684813b 0x1fb402684470b6d 0x23040578b271586) (w 0x185c29f82eb0b5e 0xf66267860f1062 0xe646980391005 0x185c3078ad10811))))) (q (q (q (q (w 0xfbe42c84cf0402 0xbf61b382fd1181 0x1121b3c1db0dfd 0x210460d40458632) (w 0x1af2204c4cf0c2a 0xf042728abd0842 0x345d544718fde 0x1c044f68bd288eb)) (q (w 0xd9e34383670d6e 0xd9e1b383870de5 0x1bd453084750dfd 0x22a1b3c3670dfa) (w 0x1bb437a8bcf0886 0x21e04382948117 0x1bc21b3c3670115 0x22e045836701ce))) (q (q (w 0x2e43ec83dd0051 0x20c4369860d0fce 0x1bfa014c4cf0c1e 0x1bcc0ed83c10812) (w 0x1bbc1b386f10116 0x2ac590408b813a 0x308a04ec3cb06aa 0x5ac401855304d6)) (q (w 0x1610080050122 0x22a055c4490f6d 0x191a05cc45d05a6 0x10945eb40e78d6e) (w 0x98c09c83ab02d7 0xb4e26b835883b7 0x19ac5eb89ad1719 0x76e43d866703b6)))) (q (q (q (w 0x28ca1acca3507ed 0x12a21b3c60b146a 0xfde26783ab84de 0xbe2204c3c10e49) (w 0x1d8223ac4250782 0x127c21d447d88be 0xc3934481886e 0x1472245c7290e4a)) (q (w 0x77c4cc44918162 0x185c2ca81a2893b 0x1854420860f0fde 0xca42b180408347) (w 0x133c30a88410f52 0x65e0cb808a8083 0x3de07b80fb0eb5 0x1eb422180b90f6d))) (q (q (w 0x1dda05cc41d10ee 0x29c39540fb987a 0x29e3cb87af0ece 0xc561b480030629) (w 0x22a030c0610115 0x11643b241938326 0x99444d43298f2e 0x584575449f84d6)) (q (w 0x38421a8437057a 0x185c2c28497086b 0x30aa250c60d0fce 0x21a418644ab82c2) (w 0xc844e5430d89ee 0x12b625e8937156e 0xa3c14d81cd026d 0x185c01985950a0e)))))) (q (q (q (q (q (w 0x133c4f38ae91116 0x9c61a40338152 0xe653f8039026f 0x1eda14dc00d0f15) (w 0x6a225bc44908be 0x18f203ec07d0692 0x6a631f86430006 0x158225fc4410b69)) (q (w 0x1adc34944c393a2 0x132626282b8898f 0x1d6a268c6c517b1 0x16e426484dd88b2) (w 0x12c2264c3870b6a 0x132c00685050946 0xbb426e82a1034e 0xad42dc830f0616))) (q (q (w 0x16b20d3c4e70b6a 0xbb416a814313fe 0x16d426482b50b72 0x132c15081a70dc6) (w 0x50c1c982b68287 0x1b7c1cf82b88287 0x17940a185d10006 0x18120a1c2a10992)) (q (w 0xa840d6814305ca 0x134415041a78ba2 0xad60d3875b0572 0x18141528a5b0801) (w 0x69c3ad85d10286 0x134461941a7856a 0xad6064825c854b 0x1b7a15bc2a50541)))) (q (q (q (w 0xa8415b82d5898a 0x6b415042b7834e 0x5045ec82d485cb 0xbb626281a685ab) (w 0x18342c586010d61 0x2f6422d808b099e 0xb9416a82ed0eb6 0xa842da81a7056e)) (q (w 0x16d20a1c1430c0a 0xbec08141a788b2 0xa8628183fe8207 0x27ea15bc46915a9) (w 0x11ac2fd42d5801a 0xbb62348a0285cb 0x24e20f7c48d03dd 0xee42f942fb8162))) (q (q (w 0xc3e26a8b2a8617 0xcb21d3c341074d 0x2bc01141b7836e 0x87444b85be8047) (w 0x926124808a865b 0x22a0fbc1f70115 0x55c045415982b2 0x906120808a82af)) (q (w 0x22a0fcc1f90115 0x1b404541f583ea 0x1be037808a80db 0x22a038c0710115) (w 0x194045406980d2 0x18e031808a80cb 0x22a0adc15b0115 0x8ec045423f847e))))) (q (q (q (q (w 0x5be0b7808a8477 0x22a0b8c1710115 0x5d4045417782ee 0x1ae035808a82eb) (w 0x22a0b9c1730115 0x14c0454245848a 0x63e0c7808a80a7 0x22a0c6c18d0115)) (q (w 0x6440454195832a 0x6461dc89b28117 0xdf21ffc1750875 0x16e41c785fd1472) (w 0x178c49683d50546 0xb9c02583810ba2 0xe1c52e8a45065e 0x16e417782f305ee))) (q (q (w 0x17420a1c1430546 0x29740a183c10702 0xbdc17785b9070e 0x12f4621414385e6) (w 0x16e2197c649099e 0x12fc2f541a7834e 0xa8e26582a3141a 0x1a3a1bec39b034d)) (q (w 0xa8c2ea84d5101a 0xa8e3028105035a 0x11ce23984590285 0xbdc177837d0546) (w 0x16d408281ad05e6 0xf0423986048547 0xdf42e885b50546 0x6b417982f705de)))) (q (q (q (w 0x11c430741ad820a 0x16e422185b48547 0x342f583a505df 0x50a0d6c1ad0eb6) (w 0x16d41b48459054a 0x125c0a08be08287 0x1a720a0c5d50996 0xe2430242a5835a)) (q (w 0x2f9c0a1875b054a 0x133c3088324854b 0xa940a1875a85e7 0x1d6c1c981a6854b) (w 0x66c51741a7872a 0x27c28b8511139e 0xc7c60f85f90c32 0x141c29f8595009e))) (q (q (w 0x66e30787ef0c2e 0x16d422081410bd5 0xa5c262875b05e6 0x69e0d386050b62) (w 0x2434302839f05dd 0x69c2e8800d0bd6 0x156a14bc1ad0bfa 0x17f4001860514b6)) (q (w 0x174415285e5035a 0xa5c3ad42a5834e 0x18e43ad4297854a 0x50e0a182a5852e) (w 0x27c4177c9e1186d 0x81c0e984ac85ef 0x68a103c2270456 0xc6430787ef0192))))))))) (q (q (q (q (q (q (q (q (w 0x32630a88410826 0x68e23188dd07f5 0x20c440484db0281 0x133c307860d0c2a) (w 0x18142da84410bd6 0xa940d685fd0006 0x17420a1c1430bca 0x81a0d3c143034e)) (q (w 0x13541378ab713e2 0x7e409a8612835b 0x84a03bc077040f 0x42e056810b0042) (w 0x64a109c1750115 0x64a115c23f00e2 0x2f436d822f02b2 0x8fc56b40bd80d6))) (q (q (w 0x185c01084b882b3 0x2a4267803313ce 0x19fc59681168043 0x45e1f389d48067) (w 0x8be0fb81f5035d 0xaca152c3c109c9 0x65218fc47908ee 0x21bc32b437d82ea)) (q (w 0x5d4566843c872b 0x118e0138152887b 0x149410189550422 0x3d40d344738a96) (w 0x46c04c40f981f2 0x46e0ba81588133 0x6b20acc1f9032d 0x18342c287ef1012)))) (q (q (q (w 0x86a0d6c6170c1e 0x1e62065c0cb02b6 0x11e63b2800d1792 0x11e2246c1f7032d) (w 0x167c3064479874a 0x69c07a82368947 0x133a256c06100d2 0x128e23c87a10946)) (q (w 0x442258c1751421 0x5d421b44b980da 0x12fe0ba8236886f 0x652264c17510a5) (w 0x1e8411f84c9095a 0x1c419444ad88f2 0x132623c87a1032a 0x1d942268a110f31))) (q (q (w 0x24640a2808b00e2 0x11e43d084c9048a 0x12b439484a30f46 0x133c30b85850956) (w 0x11e43d084ad0e52 0x128c0ef888a8947 0x1e82251c4790f42 0x128c3cb847908b6)) (q (w 0x11e43d08b890947 0x12ae0b9823688f3 0x12b6119827f031d 0x15f41e482710965) (w 0xfc41f58203140e 0x1f6c24880b110b2 0x1940ac44b381b6 0xb2449e81fc82b3))))) (q (q (q (q (w 0x55c0c744c981be 0x13460b88b3c8997 0x6400a8011034d 0x256a00ac3450023) (w 0x1a414b401982c2 0x71c0cb429780c2 0x1abc14741c18382 0x5cc0808236868b)) (q (w 0x11e43c341018476 0x13765e682ea89b7 0xfbe23883c107dd 0x2be05782b306ad) (w 0x17d2271c7cd0d2d 0x1d8a276c1530a9a 0x32420644f7889a 0x1854420873d09d2))) (q (q (w 0x18343ce869289d3 0x103e198840e89f7 0x13f60f580550d5d 0x1caa1dfc4ed077d) (w 0xccc52a44ed88e2 0x28ec51f85608a0b 0x8c4df80d71586 0x2c448b87e30832)) (q (w 0xacc2ce81528a1f 0x22441e481bb0842 0x144c1b1802b042e 0x2c430b85070c1e) (w 0x1f7415b83628567 0x15340a9832e8843 0xac44fa87bd056e 0x165430787ef0a0e)))) (q (q (q (w 0x2552197c4cf0c2e 0xcbc0cf84d9077e 0x7cc3d48421015a 0xa3c0e684730ad6) (w 0xac430a88411116 0x165430787ef0a0e 0x1de2197c4cf0c2e 0x3221dfc77b0882)) (q (w 0x210449684738782 0xacc32e45158c2a 0x11043c442b389b6 0x1a4a28fc4830006) (w 0x148e30b85850e0e 0x185c28385950561 0x7ca292c60f0fde 0x149416241f38ad2))) (q (q (w 0x141c54189190b0a 0x133a162c4cf0c2e 0x55c24645238a46 0x14964de83d8891b) (w 0x2f5a293c4a50ebd 0x1a2a298cbdd071e 0x275c49683190a4a 0x20c43f788410316)) (q (w 0x1024267860f0c2a 0xb6427987290e5a 0x1496290836917ba 0x214c2d187a701a5) (w 0x68c20d83568a97 0x34c4eb831907f6 0x214c3d883c11486 0x21042a584410d7e)))))) (q (q (q (q (q (w 0x183c30a88310fde 0x139c2908525099e 0xf941ec41a386d2 0x62c4de892d13ae) (w 0x185441887ef1082 0xf042678a8f0c1e 0x24b423984ce86af 0xd5c3a683d98bc6)) (q (w 0x87427985a310a6 0x149c1b482d90346 0x50a0d1c53117ba 0x50e00b800f0026) (w 0x20c43f78923084d 0xe1c5ee43578782 0x32449641a38346 0x133c54786151082))) (q (q (w 0x68c28f88530782 0x9fc0c641a3877e 0x1bc0cb418d8462 0x50e0a186c080df) (w 0x21f2118c4db0cb9 0xc0439f43bf871e 0x1d2c16783ff077e 0x2dc11043018346)) (q (w 0x10041528b07014a 0x20c43c483550da6 0x1cfc238860f0fde 0x133c15984cf0c1e) (w 0x886180874b05b2 0x6540de86db0465 0x5d4038823f0456 0x1d2c110887d037b)))) (q (q (q (w 0x24345c442218346 0x311c3c842218442 0xc06001874b070e 0xfbc19442218442) (w 0x133c30787ef13b2 0xfee21b874e877f 0x68c1108497077e 0x68c11089ed077f)) (q (w 0xa5c117837c8837 0x8dc11980f50502 0x2962213c175047e 0xa8c267447389da) (w 0x216423981bd1622 0xacc26742a38782 0xacc21c82a28567 0x12940d183bf05b2))) (q (q (w 0x3122151c41b0442 0x2ce2159c6d70006 0x140c24b82b315c6 0x8860d182210546) (w 0x40411980bd0281 0x1cfc11d81751276 0x8840d184e70e96 0x10dc4f6874e817b)) (q (w 0x2f60d180bd092e 0x216c2cb81d5015d 0xccc517856705fa 0x275c58f818b13f2) (w 0x165410e852110fa 0x210441886170a7e 0x1fbc4ee89df0c2a 0x2be1e084cf0c1e))))) (q (q (q (q (w 0x2bc33380d30d41 0x27743a582d9071e 0x1484267860f0fde 0x108c05e83c1043a) (w 0x297c0e540af817a 0x62c4fc81b70aca 0x26f44538359146a 0x14843b3869904da)) (q (w 0x185c2c28595043a 0x277c30a88411062 0xf04267860f0fde 0xf940ce841281a7) (w 0x1a4449689bd114e 0x148406986bf08b2 0x210430b8595043a 0x183c3f789df0c2a))) (q (q (w 0x277425283c1099e 0xf04267860f0fde 0x68c05780bd13da 0x7d40b88194817b) (w 0x27b405e832881a7 0x252057c1a3015e 0x12b40c9821b00c6 0x8dc119854302ae)) (q (w 0x2f611d8175037a 0x1d2c05e852107b1 0x2bc11081a30286 0x125c1fd41419712) (w 0xf045de41718346 0x5c405e87270bc6 0x2bc11081a30286 0x148428a41718282)))) (q (q (q (w 0x5c60b884cf043a 0x1d9405e84a10e51 0x8c4267879708b2 0x2bc0a081710f0e) (w 0x2be11081a30286 0x165418640bd8602 0x4426785030c2e 0x2f424b83fd0d86)) (q (w 0x1d82057c0af0346 0x68c0ba845f107e 0x14b205ec0af0f02 0x161405d803902fe) (w 0x2ee01384cf0c2e 0x18f20a0c0af119d 0x222c45681df00de 0x5043b0838f041a))) (q (q (w 0x246430b81450b2a 0x133405e8725099e 0x118a037c0af0f02 0x2bf44aa87dd08ee) (w 0xac40f285510ace 0x141c2ca888b0232 0x210430787ef0c2e 0x2ea05ec4cf0c2a)) (q (w 0x2ee0a78005800a 0x1df403780bd0ee9 0x2bc3c087770e7a 0xe20a0c1a30962) (w 0x24642c28105115e 0x13a409085071506 0x50439284cf0c2e 0x6201cc0af0eee))))))) (q (q (q (q (q (q (w 0x77c2b0818f01ba 0x222c158826b04ca 0xe432c820d051e 0x24645418145004e) (w 0x16542c285070fde 0x1c9426786170c1e 0x1cf43be84cd0282 0x11c11b4019815e)) (q (w 0xe60ba843b0902 0x2bc3c081bd08f9 0xe1c23e40478346 0x514260864881bb) (w 0x77c01b808b06e2 0x27c14a804b1476 0x2c5c22f894718a2 0x1f9c29f873d01b6))) (q (q (w 0x185c2ca88ad0c1a 0x5d43c08693099e 0x196403787750346 0x372023c0af008e) (w 0x1dd2037c019015e 0x1c943c0806f0a46 0x1c92023c0af008e 0x125c2c28707086e)) (q (w 0x11c34986d70eea 0x2a8405781a30032 0x11e05787568033 0x11c4f680af0ea5) (w 0x8bc265406f8346 0x5d411982810a86 0x13ec26740dd8476 0x374392806f0eea)))) (q (q (q (w 0x50c0d18019008e 0x20020a0c0af0eee 0x16143f3822716ca 0x185c30680ed04da) (w 0x50428184cf0d26 0x374392806f0eea 0x50c0d18019008e 0x2941304019815e)) (q (w 0x14442158560808f 0x62023c419008e 0x10b4152406f931a 0x27b430440af95a2) (w 0x37600c806f0d96 0x2f441e080b31429 0x645c2801901ba 0x3b607e836081bb))) (q (q (w 0x19ba0a0c307056d 0x120a0a1c06f0a06 0x64227814306ca 0x265c13180dd00de) (w 0x2af44ef81408287 0x5063f783c1054a 0x119436b83870ed1 0x6406e806f089e)) (q (w 0x113c0938482829f 0x7b40a781a906a6 0x77c0378019099a 0x66a037c0dd0286) (w 0x99c1b340dd83c2 0x222c15880dc824f 0x6422d877881bb 0x164579401980de))))) (q (q (q (q (w 0x229c4fa84dc80b3 0x50e271872880df 0x49c42d82650d15 0xad43e481cd0df6) (w 0x148444582b1051e 0x1fbc30b85070b2a 0x133c30a88410c1e 0x28ac1e380c8829f)) (q (w 0x1a6a064c6151082 0x53c3e48a35089a 0x210430b8595051e 0x183c3f789d90c2a) (w 0x185c2ca8143099e 0x4c0d34171899e 0x19ca007c017001e 0x2f92009c5210042))) (q (q (w 0xe043a540179072 0x16540a1417f8032 0x3240028a828287 0x185c28385851232) (w 0x641c08170800b 0x620b8c01904a2 0xe1400c418f8702 0x222c0d980048337)) (q (w 0x194433184cf1232 0x116419741a98a42 0x139c1b484f30e46 0x641c0817f094a) (w 0x1a4422c83f8836f 0x1f341478a9513b2 0x6cc2ca853f0fde 0x246444586170c1e)))) (q (q (q (w 0x66c0d481b7099e 0x641c0842506be 0x641c0832902e2 0x30a20b8c01904a2) (w 0x214c0c78bdb065e 0xe140bf84a509ce 0x5c410e84f30032 0x5c40bf84b106d2)) (q (w 0x641bf801904a2 0x5c4303846502e3 0x27fa0b8c0190702 0x46c335417f82ea) (w 0x63e0b88c270e6e 0x1134345811b0d35 0x191c0c786b70d22 0x63e486818f0d6e))) (q (q (w 0x183c0b887c307dd 0xda4004818f099e 0x185c28387e5031e 0x1e12004c18f099e) (w 0x260048171098e 0x2820c7c20311e1 0x16442c9853b1082 0x14ec011810e8143)) (q (w 0x1644561886d1062 0x1374147894b0b1e 0x8e058818f0b5e 0x544112814d0429) (w 0x163c06b8ac310da 0x137442d82950afa 0x53605883330b5e 0x5462ca8507122d)))))) (q (q (q (q (q (w 0x1e0a0cdcb9d0f95 0x28020d4c3691402 0x36455741b786d2 0x72e61d8770837b) (w 0x35450341d58f6e 0x3441148ac281ab 0x210451a85af01aa 0xa3c2c885930a76)) (q (w 0x9b421b873481a3 0x1dc43ac87bf01a2 0xe040ea86a3092e 0xee41e287cb0352) (w 0x3565ce83c10f06 0xe040d4cb830ee1 0x3561e0878301aa 0x9940f580270ffd))) (q (q (w 0xa5452588c91506 0x16542c28507051e 0x8040de40278402 0xf040b182f8837b) (w 0xdda0b1c0d5098a 0x90434980d104c6 0x75627f873d0efa 0x10240dec1bd0d25)) (q (w 0x1d841dc83c503aa 0x284c1e084c50f0a 0xf0406a816306d2 0xe341e080d502f6) (w 0x307c35740d581aa 0xcc41f2853f04be 0x9c4093885b0bce 0x1dc2093c0d104ce)))) (q (q (q (w 0x1e0c1c0816397ea 0x13141e0839882f7 0xf040bd84c505f2 0x38c34940d581aa) (w 0x9c4133814c81c7 0x1dda011c3330046 0x110c3b2414d8712 0x343cc8797071a)) (q (w 0xf20bdc38901aa 0xdfc3c141d58892 0x7d60bd80d50f42 0x1edc4f289eb0ee1) (w 0x121c0dd848f05da 0x202443685c1042e 0x63c1fa858d0b1e 0xdbc13a859b0d76))) (q (q (w 0x2c43ac84a50d46 0xf241dd84e70cd2 0x17020ddc17b03ea 0x63c2c681ef1012) (w 0x1a8c13a859b0d76 0x1d641dd81bb0f8e 0x5ec33481f50162 0x6ee61d87b6831f)) (q (w 0x7be1c387710dae 0x164429d838706a1 0x8563e380b1136a 0xa5408484fd021d) (w 0x8862c78539051e 0x142c56c80d7140d 0xaac10281530a92 0x1404108821708f6))))) (q (q (q (q (w 0x1154110886d06c6 0x2c43ac87bf0ee2 0x1f1c10a83870cd2 0x63c3e586a303de) (w 0x3543d0866903ea 0x12dc3b8415382f6 0x1e841c58152831f 0x6a206ac0d502f6)) (q (w 0xf043c04153870e 0x7be1e0877a82f7 0x1a8a0fac3c10f09 0x5440878055068a) (w 0x179c2ca853f0fa6 0x1dc43e3833d11ee 0x3543df87590f42 0x43406b86a280ab))) (q (q (w 0x2dd43de415180a2 0x544288828f0d46 0x14fc02a80ad013e 0x1f1c47b85e70b2a) (w 0x1efc3ac87a10ee2 0x26f4011405581aa 0x43a011c13f0826 0x141c4188b870a1e)) (q (w 0x179c2ef85950a7e 0x1e0c05886a30046 0x1f1c02a82d90702 0x19a43ac87bf01aa) (w 0x24343c140238f42 0x45e08b86a280ab 0x179c20680450825 0x14f429f87ef0b26)))) (q (q (q (w 0x4bc35140458a72 0x163c2ef828f081a 0x1d64022851b0212 0x4bc077415181aa) (w 0x103c0c880d10b5e 0x346022840d0df6 0x9c402c86af0219 0x1fbc147829513f2)) (q (w 0x3442f385df0b2a 0x544056809f0d46 0x1d643df80d5008a 0x8c3b884a50f42) (w 0xe0402a40238cd2 0x8e3d086690046 0x16c02cc045021d 0xe043ac80d50ee2))) (q (q (w 0x3be01187a10cd2 0x165428b89f515b9 0x34448485e701ae 0x3543b886a3008a) (w 0x27c1c087590f7e 0x1e8433480ef015a 0x1e8433480550046 0x11600781ae8047)) (q (w 0x150a02ac00f0495 0x3c13f40d1801e 0x3be0078a6e81af 0x109a097c00f0541) (w 0x3c0c64151801e 0x3e00784ac831b 0x8a0d7c5130f05 0x19a406a81af06fe)))))))) (q (q (q (q (q (q (w 0x6be4f68ba28047 0x12fa0c7c18f0f8d 0x4140db4211847e 0x15ec3c141b78046) (w 0x5020dbc67f036e 0x163c0b38ad108e2 0x804136828f0b8a 0xb041f28322842b)) (q (w 0x504176807f0926 0x135c41882a711e6 0x23a42ef85dd0976 0x1fe19f813b118e) (w 0xd2c20183270c35 0x1b4098804300f2 0x6c40fb807f0c86 0x1cd407e823f065a))) (q (q (w 0x1d6406a86a3042a 0x12943b887b7036e 0x8c1c287830336 0x63c3b887b708a2) (w 0x10e011838f0f42 0x10a03fc37b0f8d 0x1eb2021c0230716 0x17a4074813708e2)) (q (w 0x23c414788e10b1e 0x48408286a304da 0x1cd43d08201036e 0x58c02180230236) (w 0x8c1c780230716 0x10e22a87a48047 0x1dea074cc570e49 0x340c040fd82be)))) (q (q (q (w 0x4de486877a8263 0x1654502415f801a 0x57c4868af682c7 0x606486876082bf) (w 0x5320afc4c502be 0x5360af84c50a26 0x195c00684430cc1 0x354011814d0cbe)) (q (w 0x8c1c88023071a 0x35656d86a28047 0x53601187930f96 0x2da20afc3050d45) (w 0x2fe440f82eb184a 0xee45978b5f031f 0x8c3c987bf0eb2 0x1eb20d8c7c714ea))) (q (q (w 0x1f1c3b881b10d66 0xdc5ab41b18cd2 0x6de208861f0bce 0x163425d87e70929) (w 0x6dc2578295080a 0x2da418582eb184a 0x179c51d8b56842b 0x8541998505036e)) (q (w 0x2da4056809f0d46 0x115c16c87bf0eb2 0x1e4c1d387ad08ee 0x112c5af87c70046) (w 0x8c3c98669078a 0x1eb423b84330362 0x6c601187930f8e 0x112a084c2390211))))) (q (q (q (q (w 0x1fc0d841b78046 0x1e841c981a880ff 0x130417a407f80fe 0x36c58b851d0a6e) (w 0x1a8a0d8c0230f26 0x1f1c03f87830966 0x8c3c987bf0eb2 0xbfc0c7407f8cd2)) (q (w 0x1f843f385dd14e6 0xb0c35180db07c2 0x1e4c3df87590f6e 0x19a43d080230ee2) (w 0x29941e2818e842b 0x1efc3ac873501c2 0x8c12e87710f26 0x6844ff42178cd2))) (q (q (w 0x1f2c0c78175078a 0xf8456d825d042e 0x1d6410a86a301b6 0x1dc403f87930f7e) (w 0x63e33487a10046 0x16605483c700b1 0x97419b81e7024d 0x36c1f082ad12ce)) (q (w 0x1d643d0818f0d46 0x8c3b887930f7e 0x2acc3db41278cd2 0x1a8c56d81b10f96) (w 0x1fc3c9867f0152 0x49c33480230ee2 0x6ac1d4418f87aa 0xff447c89fe8343)))) (q (q (q (w 0x30ec3db8175092e 0x1c1c39a80ef03ee 0x1dc44a385370fd2 0x19a456d87cb0a06) (w 0x49c03f80230f26 0xd4c09a81a08357 0x1f2c28181ab1202 0x1e4c0c786a315b6)) (q (w 0x49c334807f0046 0x174c26f418f87aa 0x1eb20d5c4d511c6 0x1dc40c7805b1816) (w 0x6c45b042158cd2 0x49c03f85030ee2 0x1a8c56d87cb07aa 0x6c601187930cd2))) (q (q (w 0x190c0f6899b0515 0x2c43c183d1161a 0x164c10a867f0362 0x303c3e5853d0a06) (w 0xf540c786a315b6 0x8c3b8807f0f26 0x1e4a0c7c1270cd2 0x1eda06ac02301aa)) (q (w 0x1f7c15e82c3141a 0x3543e586a301b6 0x8c3b8807f0f26 0x1a8a0d8c18f0cd2) (w 0x8c3c9867f0ff6 0x6820c7c669031e 0x63c09a834b16c6 0x7e406a87cb0a06)))))) (q (q (q (q (q (w 0x12c480805b06a6 0x8c3b881270362 0x1e4a02dc07f0cd2 0x16da06ac023166e) (w 0x225401f80870606 0x146c2a288410b1e 0xf741e3805909a6 0x1e0a01fc0a907ae)) (q (w 0x14e441888570726 0x16c0118793021e 0x13e202cc6690152 0x71c0e0808b045a) (w 0x140c07781f714e2 0x1eb45cd8ade810f 0x1cd402c804b010e 0x16c01187931822))) (q (q (w 0x1e8403f86690152 0x19fc06a87cb007e 0x8c3c987bf0eb2 0xb64334807f094a) (w 0xa2201fc3d500b6 0x13461282eb078a 0x186c1d986d8809b 0x1b0c10c806b167e)) (q (w 0x140c077808703ee 0x1640a587ac80b3 0x1e4c6088c090e6a 0x16c01f83d50cd2) (w 0x3543e5802300fe 0xa7a045c1b70f42 0x190c17d8135076a 0x164351805701b6)))) (q (q (q (w 0x2c4608808b0e6a 0xe4c3c183550cd2 0x3543e581b70f42 0x1fc02d83d5007e) (w 0x1e4a01fc0230f26 0xfc334802308ce 0x187c19a804c80af 0x2992026c25d0fbe)) (q (w 0x5fc3db8a67078a 0x16612e87bf057a 0x12c43db84170861 0x16dc18d80350bde) (w 0x13451d85cb078a 0x1f7c1b988b30c3e 0x12943df875900b2 0x53404f80ad05b2))) (q (q (w 0x15c3d6803f04ba 0x1cd406d807f00b6 0x1e4c33486a3163a 0x200438b40598046) (w 0x14e429b886d0fce 0x22e2ca818480ff 0x22c2e740d58bce 0x22c18b87e08117)) (q (w 0x13c17580d50822 0x15541e2807f128e 0x1a8c06d80590296 0x1e4c3df875904ba) (w 0x19a43d6803f0046 0xfc1c987a0807f 0x16c02b80b10f06 0x110c3b8403f8cd2))))) (q (q (q (w 0x1f9c4c584e0809f 0x14d42ef85dd0fde 0x61c45e827880af 0x16e1bc86a280b3) (w 0x12da03fc23f0879 0xe63e387710072 0x1e4c3b8805b0e69 0xe202dc7c70046)) (q (w 0x66c01f805b047e 0x1e4a02dcbfb0046 0x22e39a802302be 0x16c06ac1510375) (w 0xfc04587710336 0x1ef40a486d480b7 0x1f9c147820f028e 0x179c2ee85950a0e))) (w 0x21b457886d481df 0x16342c785af0fce 0x3bc32586fb02da 0x77c3e104ba))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,824250001542791220),(1,123703179010133),(2,4203855184202952186511264452856524680313765912),(4,64987585124560023427915816),(6,2040039),(7,6973698022810102038568),(8,14631420108),(9,55011880721610457481650201),(10,1085491219885859020),(11,63144577084032952852694270713702531078),(12,17114497145),(13,66526963810389),(16,4464589483685653487641),(17,14429388853),(19,1072090230086717082012446269465),(20,11053788203854989386998679155318668750030037549060),(21,207263646523397),(22,846777894210412596),(23,1035945576267300947),(24,139649050722388),(25,5760818392850275264668853775015967),(28,5172628539734106790885290039771176),(29,25692293347692855668432917),(30,16711950408),(31,136349643374645),(32,38387859362265206058663953),(33,126451421331529),(34,12483674284),(35,56494644254892063209070061031547518980),(36,113945944471620913027399705),(38,1182076985717155296458205960478623339982790673),(39,1117002666804568165),(41,136901613223976),(42,103915527053364),(43,34155733495852522185236502),(44,38386973832958183658086441),(45,9150485846462619361320),(47,8523332621290379026567),(48,84121834545192),(49,110510113611816),(50,79723788017704),(51,8301940153461960220805),(52,84121834528808),(53,110510113595432),(54,84122371432488),(55,6490650879657268016648745268994079),(56,110511187370024),(58,15089778950056423038980),(59,72846082373759442292351016),(62,72846082657519208192385181),(63,1022608294668004303447496777768),(67,631422266118210464406104506408),(68,36573917189983156402642969),(69,136351656640565),(71,14610298719827592052777),(73,572023676820955181),(74,963853893275656326),(76,842259452048605331),(78,391859900516638745),(80,794789545334485120562950823961),(81,36573585103536239895969821),(83,76775054587693962216792149),(85,1117019159479066697),(87,4650222621702575173612025028431872672682885124),(89,544988887400505375),(92,1116976829288087638),(93,28317943562667428423051983250788047264940837502997),(94,299615645572612780423238819880),(95,9150292209824074612856),(96,84122639949876),(97,86321663205428),(98,572019281996062814),(99,86321931657268),(100,207264451936285),(101,6936804518167793008680),(102,86321663090740),(104,140200551833772),(105,8892371076208741384232),(106,5172628540035194335952003100221480),(107,12819341489),(110,4237654786705502285264592212466883181135863833),(113,7821797819861675769880),(115,83571407527960),(116,1121512865716142134),(118,968378385771470900),(119,2150175604651528527231401031180319),(120,136904633532500),(121,435579043897361968613270922093486078681105),(123,9150553418602596302968),(124,100615582834820),(125,1008922871139590228),(126,126458065199188),(127,1080982120351064196),(128,968374534258720808),(129,8302030241950000717958),(132,2150190462954831009665334947004436),(133,93097618525725993520513029),(139,74958086829587018830766105),(140,123323420617485105863778370),(141,1040449723704746024),(142,986374640124461203),(149,17614360242809067532637432951517421589),(150,31133049971391630768594973),(151,9408924968811555643564),(152,16711032873),(155,8486457093108999299097),(156,548888),(157,1585320401322975249),(158,100061396803607),(159,1585329197751640141),(160,126034649215910897158307884),(161,238059301290080),(163,1387137825644060713),(167,60453006140568124550398005),(168,77077913371508267396014120),(169,1117024664084471928),(170,1941645),(171,95118829191208),(172,8892159396029125402664),(173,90718635196456),(174,262472607915901564626158215193),(177,238059300839520),(178,85769491111964),(181,83571004727320),(182,1585320400987480137),(183,100617059360808),(184,17114521721),(185,100616522227752),(186,127005875298344),(187,127004801294376),(188,136901479268376),(189,1080980466318450781),(190,1261038134314082312),(192,7822320260509470203929),(193,10330505473188882989061),(195,1720444883154165807),(196,436896998315253785),(197,14021056786419528933453),(198,472950223541218124266982146088),(200,193520556793887),(201,828753601908244520),(202,828759099600601128),(203,828759099466383400),(204,1697926885889466390),(205,139654620708961),(206,18611342099260499994968271632409772081),(207,311992928758686608703401328670),(209,140203169316985),(210,6937277362911205783907758458003481),(211,9798992004),(212,136355549610104),(213,7707630118197689647709756416606236),(214,113945944476132762079125526),(215,77078171670978891011260457),(219,1116958684795887669),(222,954809304182333465),(225,14021110830164813267021),(226,991299),(228,572023679639789599),(229,136352864600167),(232,5679337158002905140103077129609241),(234,136904298078311),(235,945896811412547764048678862926),(236,12987016787982040080457),(237,860288144343244824),(238,101167352111254),(247,1035944469373657181),(249,117269936793993214347771920),(250,1144030862041161821),(252,132503030603816),(253,517285692181539669490210655852863011962896),(254,10330568516986596392967),(255,551314261484843848226273820464185927213077),(259,72846082373759442560811048),(260,32644576221330385278328857),(261,1711437684973281372),(262,1116994424628510773),(264,1040432129505411112),(265,8523220017553651859496),(269,846777896022474804),(271,12617996332615759814681),(273,136903559659604),(274,8458012418422933938065183636357126),(277,7416415367633520762920),(280,123159664394264),(285,101717106917416),(286,101717107744820),(287,101717107744808),(289,436883252272406548),(290,101715093651496),(291,7584096333),(292,136901614051368),(294,210015244378183),(296,1744948),(298,69825498677335),(301,833220910269235240),(302,6510329947),(308,1819630179841818665),(313,175930383654953),(322,572023679639806007),(326,93699942342885268139728949),(331,689131016530862120),(332,465523892287816603229916375061740881362950),(333,136903559790678),(334,1540300898059345987),(338,208914457829461),(344,14020966817232929071149),(346,25502163035),(348,116561655931012),(349,116561454145668),(354,20106723619279144747688424862204002328),(357,12027736546106405347334),(360,237500686311444),(361,25502113877),(362,1148544913606688958),(363,46731190501388),(365,8265105231896140750873),(366,968358592548855860),(368,30528956005479586696863775),(369,8120991799),(370,277332120254960645426268094510),(373,15053020595190753755202),(375,63473212966840620112853604467378290704),(376,8188166206),(377,572023680243867714),(379,520014597561161866563181221468176250109968),(380,116556286443604),(383,193520556818509),(390,11807069268882627608781),(391,210028196782127),(392,8523579423),(393,3959873558),(394,9372063005859312754773),(398,63473212927221702562273282429651763230),(399,11953999126449898430468),(402,14020097519699503095874),(405,4464494902046164852741),(406,1148519072331563158),(407,20937795382505075874286921663490883609),(413,16711950537),(417,871611341558262914637089013776),(418,792313664112031556765942472708),(419,59377789100054),(421,72845344589573134576918664),(427,229254684647444),(434,1148550411634614462),(437,1445703312832929799),(442,69827176357919),(446,8523224525002375233576),(449,16644964455),(458,900803494196871191),(460,116555145445417),(469,1697926885352685623),(470,116556353404983),(471,2576143351784017126993728188547103),(472,15237402456538739040278),(475,436899197473169428),(478,1878054374484451348),(481,3579060210201847570461),(487,53332622925904),(489,540487487064449048),(507,572023679975178295),(510,1148550411634614491),(511,127006882062376),(512,1531277205459083332),(517,29319919527918515348176916),(522,8120918101),(526,117658012811350),(527,136903559659593),(528,8458527409640559001362412274548756),(532,69825498636373),(538,103374595630360205105487897),(539,130857387352104),(566,58491711169031809867262145437702103065),(567,583943319131961328194944951292746591813650),(568,1878056576460955701),(570,1040448070208987229),(572,123155570753623),(577,8486515701484524347494),(578,1387168612170965012),(580,1585320400987488287),(581,7896161326732369723446),(582,8892159400976323084328),(584,382835108740276246),(590,97315302875167),(591,262463237929061735117839589380),(593,1085490665767043159),(596,1697926885352685630),(597,828762946817548328),(600,1148550411634270248),(601,279806488622832040881561002009),(604,55616491349509745386070056),(607,1040432681274490920),(609,46525129998359798723265975957856706585),(611,116556756361300),(612,31133049957863237821300743),(616,132506654728232),(617,235301662793748),(621,123159664861280),(622,279806488733480985624857493553),(629,122115527878597795904266303),(632,115460939060763134205345854),(633,7181353014),(635,963880279541080150),(643,3547445),(645,1751936540138848260),(646,11437553313091718209561),(651,1823994134176776196),(652,7139687986974379765158985110437892),(654,238718269719232532),(656,1491011),(661,3579082729299630088214),(663,436900846740611092),(665,279253416688271382),(669,3449113),(670,3514649),(671,3547417),(672,1720475121737195574),(674,3514653),(675,3547421),(679,1121512867729408024),(682,436900847075893284),(684,8855392002071988019253),(686,1711537190439657492),(687,12618036865013211799574),(688,1783483730447679532),(690,1819512527466643500),(691,1842030525603495980),(694,18610368442077862137924355328336510980),(695,116556756082772),(698,136904230830164),(701,5704687645),(704,123153825923159),(706,3547447),(714,3547457),(717,8523710495),(721,15436029982),(722,3318097),(724,72543445338190188596600882),(729,1540298698364862486),(731,2271892346101135253292025345753104),(734,29058646064),(740,3449175),(748,9187442435589269807188),(752,3209972179399002497044),(759,3481959),(772,13422764073),(780,6247244621162274576897001472032774),(781,1117012568181407864),(783,3579091736498750930966),(784,9150409303414520447096),(789,3468379737511575330847),(794,725163654659670032),(796,2039860),(805,7140200494150643912596644860076063),(810,69824827285535),(851,1720444884026662999),(859,8523816991),(861,21475876895),(863,229254953082957),(865,140203907621071),(867,1711554781082427469),(870,414377898519330836),(871,9150490359409638965264),(873,1531277205459083284),(875,1148550411634614487),(911,1585320401323089951),(920,14906410421716353761321),(925,139654083887225),(927,131953610137654),(929,139651399532665),(931,13422764062),(933,16107765881),(935,109963377582134),(936,8523817015),(937,116561655308372),(967,262470492369558262365773406226),(980,193520556679185),(992,1387164214124494893),(998,21475287071),(1003,210015244501054),(1004,1540282755446382614),(1005,3468379745757778141209),(1006,169328750534676),(1007,3468379737509561810952),(1011,3383639),(1012,3383607),(1014,66522131382280),(1015,3416445),(1022,1860056471401062422),(1024,1540282755446104086),(1027,1540282755445891091),(1028,3383679),(1034,65976335400984),(1035,84120693375048),(1037,572023678968258585),(1042,436900846740611094),(1045,84119082680392),(1048,3416405),(1051,3456759802610970293228846919682433648594984981),(1056,3514721),(1067,1531271707766267929),(1068,50583239565332),(1069,262470492037476332793191841836),(1071,136902620020788),(1084,69825498619935),(1086,131951596871704),(1088,4686022481711024300057),(1090,3514709),(1093,991280),(1098,1279075622433488908),(1103,208914793406556),(1104,2621617),(1106,3514711),(1107,175925551824927),(1110,21475762193),(1115,1585336894333091927),(1116,572004986935042070),(1117,4685689184548448026632),(1119,25502408812),(1124,169328482099236),(1125,34156176199688194714189870),(1128,1387137824704405529),(1131,26297272838396777641328665),(1132,3579091739247999860806),(1133,572010484829167686),(1135,1396185707164639270),(1137,25502408796),(1138,208915732897877),(1141,1540281106178498585),(1142,53332622934078),(1145,12544240884268099321929),(1149,67076719624284),(1150,1153054011731607725),(1151,127004734316679),(1152,9150485859658302169097),(1153,1153054011731607756),(1155,208915397484589),(1158,53332018634777),(1161,1261030437330010129),(1164,66524144902180),(1166,8523817052),(1170,229254349103172),(1174,193520556818517),(1178,27808430166937916458303496),(1180,3394583760612538630164),(1181,968375087236694163),(1183,3210116313280386637844),(1184,1540300897656692758),(1186,66524144902164),(1187,1261055726500126728),(1188,9150553435095270719608),(1190,117656267702335),(1192,1396146123605008409),(1195,1080925489730412631),(1204,8523579447),(1208,3468402264857574031380),(1210,954810955395702807),(1211,1711434936194211932),(1212,8523620383),(1213,572004986935361567),(1214,3579082729299630407711),(1225,382851051994652701),(1226,210015244443679),(1227,8120680496),(1228,69827108929567),(1230,93701196901639459355156502),(1232,1720444882482872351),(1233,1396163716931960863),(1235,8120623135),(1240,123314603042287727034376258),(1242,21475762217),(1244,16643924009),(1245,1585336894333083733),(1246,1585320401255964703),(1247,1261054626988498963),(1248,13909236883231651323929),(1249,27808430076882417189330964),(1250,136347495424055),(1251,136347965653055),(1252,69827176415294),(1255,1819512527466668073),(1256,119996218156275477900419097),(1257,3568500366627193245553119452602600813567819780),(1259,193520556744784),(1260,3113067),(1263,25502122043),(1266,15385039467770274029593),(1267,66522131365896),(1268,210015244607582),(1270,1148550411634532553),(1271,14094897809210108289103),(1273,21475876923),(1274,21475319839),(1283,34086538362900),(1284,53332622934064),(1290,117655865049129),(1293,6174498847),(1294,1116962534630105180),(1295,50583239688254),(1296,176481749901320),(1306,1585320400450560031),(1307,7822243730107432730708),(1309,178283314408939000453610389508),(1317,1396172513025081391),(1321,21475205137),(1323,12986944727637142265879),(1330,436900847076171798),(1331,262474421489161483201370275844),(1339,69827109437502),(1345,169328482099220),(1346,544986138151632964),(1347,10330568523584068886553),(1354,10330721647072387473413),(1355,11437373172956055117849),(1356,8120721449),(1358,66526292500535),(1361,188022327369750),(1362,262471398990104467996261335084),(1364,3210102802479491235860),(1370,572016532814282837),(1372,572017632325910613),(1373,12618144951404268347417),(1374,229254684647492),(1375,11843233081519421972505),(1376,1261048029516054545),(1383,11437553330685045284889),(1388,1751958533391613983),(1389,8523538463),(1396,66522131382292),(1405,15089828501747556081668),(1411,13909236889828251312135),(1419,1261055726500126740),(1427,15089819494548301324294),(1430,9150287705672744869909),(1431,1116958684795887703),(1433,1711543788449021997),(1436,9408924972110761762992),(1439,9150598491985956544632),(1440,9150125545847375175735),(1441,900773258164101192),(1443,15348591842584309719112),(1457,9408956494009484279928),(1459,1720458629062778904),(1460,3468379728163712974868),(1468,1035883995898568791),(1473,136355548954697),(1488,1117019159478968361),(1490,5608355181795062751256),(1492,10331185540376276705300),(1495,83569796522008),(1496,7584145438),(1497,15385039467768931581957),(1498,126450682896425),(1504,74958086838606862133903385),(1506,139653412798585),(1509,131948912369737),(1518,15436677241),(1528,136901412159542),(1530,136347495505961),(1534,8191345273908451582099),(1544,391843407707971604),(1545,109961364316184),(1558,12618036868861837647879),(1559,175937296318519),(1560,1071983719270170824),(1564,6912811038),(1567,16710983764),(1570,67078330261589),(1572,117661166936150),(1576,153933305790469)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751072 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16343f382df06d9 0x43e1f0864b0912 0x7840f382bf10b5 0x16543f3829506da) (w 0xf1408785e70bba 0x12f4260820311f6 0x1a8c1f0825d01de 0x1dc43df875900b6)) (q (w 0x50202dc0230f26 0x177c0e681e70296 0x24b44768a090aaa 0x2ba077cb2f0782) (w 0x2dc3f7892508e2 0xfa057c3c110b2 0xc7a087c05b0736 0x249428582a50b32))) (q (q (w 0x29405b80eb0fde 0x24b42978a650bbe 0x1e0c35180a58782 0x1d643e381b7021e) (w 0x16c16c80230f26 0x249418382a480b7 0x39405b8a670fde 0x14bc12e88d90bbe)) (q (w 0x1a8c1f0892d0a56 0xfc3df81510f6e 0xd5402d808b0336 0x1e4c08787830782) (w 0x43c3c180ef0046 0x8c3c9805b094a 0x1e841cb878280b7 0xffa05bc03f00b6)))) (q (q (q (w 0x1a8c4bd80ab057a 0x1e4c1aa808b0f96 0x1dc405b80390046 0xfc045823f0046) (w 0x16c3d083a10f8e 0xe5c3d04039807e 0x1a8a055c03f00b6 0x2ac3c1835512f6)) (q (w 0x2de10887b70586 0x4cc08884ab017d 0x1edc351812d0cfe 0x8fc02d87a10422) (w 0x2ac3c1803f0116 0x3be01187930ee2 0x1a8c45c80d50f95 0xfc04580ef019e))) (q (q (w 0x2ac3c183550072 0x35601187930ee2 0x35414b80f5016d 0x8c3c9803f0116) (w 0x1f430d40b78ee2 0x47415c86c3167e 0x1a8c096867f017e 0x1edc05b87cb065a)) (q (w 0x18403480f50422 0x2ac3c180d5052e 0x1e8401187930ee2 0xfc045823f00b6) (w 0x1e8401f83a10072 0xe843b88bf500b6 0xe602d87a1007e 0x107432d890d0445))))) (q (q (q (q (w 0x1d201fc0390046 0xce44d880250372 0xedc16b86cd0682 0x961e380b50786) (w 0xe400684c501f9 0x944c9872e80b7 0x16e290805b06aa 0x1ccc10084c50b51)) (q (w 0xfc01c802300b6 0x93c61f819e80b7 0x225409181cd036a 0x14e42a28295150e) (w 0xef426982430b1e 0xf1c0548255121a 0x18944ec4061843a 0x2d43698025110a))) (q (q (w 0x14ba012c13902f2 0x13143c080b512ae 0xfc01c8061004a 0x2104236402580b6) (w 0x26d42c885930a76 0x340b2867a807f 0x9402dc67d0072 0x19dc2bd8574804b)) (q (w 0x196a012c039004a 0x340784061883a 0xe4006804280eb 0x9401c803d0892) (w 0x13142bd8780804b 0xe2012c039004a 0x9402d403d898a 0x27c6168518804b)))) (q (q (q (w 0x30442e785e7015a 0x136400b4027804e 0x201c0e681eb033e 0xa3c14a8c2d034a) (w 0x14fc28387ef0fce 0x179c2ef85dd0b2a 0x2de200bc027048e 0x4dc3cc4027801a)) (q (w 0x1f6006844900b7 0xe2045c1810ec9 0x1f601e808b00fa 0x2af43f3878f06d9) (w 0x102c2ef85dd0122 0x9c0ec8057079e 0x1dec0178769067a 0xe400687b103de))) (q (q (w 0x1f40308231007a 0x29434840278046 0xf422487611686 0x1f403082310272) (w 0x422013c0270046 0x243439e877d12ea 0x3ec16d402f807a 0x15e486803d0046)) (q (w 0xa5203ec0c50ef1 0x2bec2378593095e 0x1f400b81190822 0xbc04f80ad00ae) (w 0x3402d877d0e7a 0x243401e802305b6 0x1df439e803f0072 0x8c01e82db121a)))))) (q (q (q (q (q (w 0x1ddc2598696802f 0xb6c00b87450f36 0x1c9200bc03d0046 0x48401c854f01c6) (w 0x1a6a017c03d004a 0x1894420803f8e3e 0x343d2847709ca 0xbc01c8bb10782)) (q (w 0x5c011823100c2 0x15c1f080a480af 0x8c1188061005e 0x9c16c80170272) (w 0x190431a84b8802f 0x157c38f813b019e 0x9e1aa85c70bbe 0x9c41888f30f55))) (q (q (w 0x4843b788590136 0x5ec00687b5004a 0x8c3c8878106aa 0x1e7c2ac80390492) (w 0xe41d28017007a 0x5c01e879f0ab2 0x1eac17086a0804b 0x1e443cf8781004a)) (q (w 0x5e01e8023002e 0x75400680430ed1 0xe419d8039002e 0x3a432c4025802e) (w 0x1ed45e5876e804f 0xcec01c8025001a 0x88a00bc0170072 0x107a012c0390046)))) (q (q (q (w 0x1d8a017c0390046 0xb6c0178043873e 0x941af80230072 0xbe01e81bc804b) (w 0xbe0178bf10071 0x17bc01a831b0861 0x1342e58a3b0b6e 0x299c1b987df0c3e)) (q (w 0x2da41e280ad013e 0x3ec06d825d14ca 0xb641cf87770d26 0x1df439e85d9082e) (w 0xbc26287790ef6 0x94252800d0046 0x299a017c039002e 0xfac10283c91766))) (q (q (w 0x147449c8aa90a72 0x36c01acb170fb6 0x16c3cd87970d2e 0x2c41aa835f001a) (w 0xe4012802f121a 0x2c5c4f28538809b 0x15e058869b0f4a 0xb0c55480db1871)) (q (w 0x2c41aa800d00ae 0x1a441ca803480af 0x15c3b4876b0ece 0x414006804d073e) (w 0x9401780b106aa 0x345da402f8072 0xbc228802f0072 0x1361878618806b))))) (q (q (q (q (w 0xe6202bc8fd01a1 0xe40178075007a 0x1244112853880b7 0x52c3d24075962e) (w 0x1f6006869b0bc2 0x1d2434c80db00e9 0x1f426484450162 0xd402d83550162)) (q (w 0x9601c802f004a 0x34330839d0ef5 0x3ec3158692805f 0xbc161803d004e) (w 0x8c01280610072 0x9e0128815080e 0x8c401e83a30cb1 0x8c0128039004e))) (q (q (w 0x2af42ef803e804f 0xf0400687a50552 0x9403080270072 0x25f434c402f8046) (w 0xd541e0802f0586 0x8c0128061004e 0x1982017c02f0886 0x8c400683a3175e)) (q (w 0xe40118025005e 0xbe012865e801b 0x11c42ef871f0c8d 0x184013802f0782) (w 0x941188023004a 0x3432b839f0046 0x1d9a017c0250072 0xbc0068039074a)))) (q (q (q (w 0xf042388b46806b 0xe9401380350946 0xe4006802f002e 0xe8c011802500c2) (w 0x117c006c039005e 0x8e0b78232802f 0x32009c0130019 0x11643d540218042)) (q (w 0x1cda00bc00d002e 0x1a52012c72702e2 0x5c43c540278d6e 0xb643a3402f8f72) (w 0x133c30b85950d76 0x1a9c3cd4035801a 0xa743a2403988d6 0x1a540b886a4807b))) (q (q (w 0x1e1c0b887a2807f 0x125c21b802480b7 0x1d60068795134e 0xfc03a81710e85) (w 0x1194006802f05b2 0x1d601a800d002e 0x10d201ac0350d49 0x18343f386170b0a)) (q (w 0x1f624b800d099e 0x125c03e84370d15 0x1d400b869b006a 0x27c138856c806b) (w 0x27d414782950562 0x2c5c0c18ac100a2 0x129401a80db128e 0x141c29f8595002e))))))) (q (q (q (q (q (q (w 0x133c30787ef0c2e 0x34232800d00ea 0x1461008836806b 0x1f0a00ac3490029) (w 0x1d7203ac78d02e2 0x157203ec74102e2 0x113401a408b890a 0x9d42544035801a)) (q (w 0x5c433584cf0c8e 0xd409c800d0cb6 0x202401a8b668123 0x3404884cf0c1a) (w 0xd45d28090814b 0x19ac2588651001a 0xd400b8661014a 0x34232800d089a))) (q (q (w 0x16543e6803e802f 0x5c43c440358c2e 0x714006403f8f5e 0x5841ea84f08123) (w 0x161413788df051a 0x29630688090c2e 0x29201ac035099d 0x32052c4cf059e)) (q (w 0x9cc26140ab88c2 0x2de22d803e816b 0x23240d9826500a1 0x1654541888b051e) (w 0x292c10e85210a0e 0x133c30b85850402 0x2441794051801a 0x133c30787ef13b2)))) (q (q (q (w 0x5c43b940bf801a 0x127c08640c58ec6 0x14fc025828f152a 0x77c0d981970b2a) (w 0x83444581450c2e 0x133410e8919099e 0xe043c240d5801a 0x114c01f40e382e2)) (q (w 0x38c3ca84b10f22 0x31448680d5004a 0x5c048802f00ea 0x1e12017c0bf001a) (w 0x2f44e940d58032 0x2a7454a8265013e 0x2764147853f128a 0x141c30787ef0562))) (q (q (w 0x3426786170b2a 0x3a625886a081c7 0x1a94346868b017a 0x276404480e30d36) (w 0xbc267860f0fde 0xbe0068017017e 0x27644bc868d0649 0x111c0064089801a)) (q (w 0x2f4220832e817b 0x1fbc4ec80510112 0x3401784cf0c1e 0xa7401c82f2805f) (w 0x183440487e7080e 0x22a028c00d099e 0x183c3f786170a0e 0x2fe400810a8117))))) (q (q (q (q (w 0x16cc1f888cb09bd 0x174003803706e6 0xa3c0f28ad90a52 0x23ac00f888b0562) (w 0x251c4fa8b1701b6 0x18343f385070a7e 0x22b430787ef13b2 0x3426786170b2a)) (q (w 0xdb406f82ca800f 0xba41f4835b1282 0x342298698803f 0x7fc2754007800e) (w 0x1f9c34686990952 0x2b6c26a89d90c1a 0x183c3f788bf0612 0xde006891d099e))) (q (q (w 0x169c2eb801f0799 0xdc3ee808b0ace 0x27643f385070006 0x16543068809061e) (w 0x1fbc45f83090c2e 0x3448e84cf0c1e 0x279c0258212803f 0x4c0ef874d028a)) (q (w 0x2a414a802111a2 0x2b3c2c0801f0242 0x185c28385850b2a 0x133c30787ef13b2) (w 0x2ce43aa4013801a 0x77c3a687390eba 0x27d444582b113a6 0x185c283853f0b2a)))) (q (q (q (w 0x133c30787ef13b2 0x7e04f80ad001a 0x1a2c34d80e90d49 0x2a5c13183648043) (w 0x8461786a50d42 0x185c2c28595003e 0x8200fc00d099e 0x14fc00f8945162e)) (q (w 0x7e00684cf0c2e 0x1e8c3cf84b10285 0x185c009801f0f32 0xbc003800d099e) (w 0x168c0064013802e 0x8656d801f884a 0x36c1588aa313a5 0x141c29f859513ea))) (q (q (w 0x276430687e70c2e 0x34267860f0fde 0x1a4202ec09f015a 0x35402e809f8726) (w 0x27a056c00d0006 0xc06a80ad162e 0x3426786170a7e 0x27c02e8696813f)) (q (w 0xbc00380130042 0x8404f8ba9002e 0x185c29f80070026 0xbc0068017099e) (w 0x1a441c38694800f 0xfb41fa81aa8027 0x163c23489c90fde 0x2c435d859b04ea)))))) (q (q (q (q (q (w 0x4a010c4d50152 0xe4c06a405d802e 0x24402e8021018a 0x1c0178017001a) (w 0x8434b405d8162 0x3402e874500b6 0x32010c007005e 0x1c009805d8d6e)) (q (w 0x58c30b4013802e 0x340098091899e 0x16541a24013805e 0x2ba430b808b0056) (w 0x1e14352800d099e 0x31402d83930032 0x84009807500fa 0x3400b802f000e))) (q (q (w 0xe1c50a800c800f 0x1743484013800e 0x1a5a009c0170026 0x185c2ca86bb0112) (w 0x34267860f0fde 0x116c00640138026 0x183c04584208043 0xda015c6170a0e)) (q (w 0xc3c184802b003e 0x135401088e309be 0x183c3f786170b2a 0x101c267860d1012) (w 0x7f4026401f801a 0x185c283853f0b2a 0x1fbc483860d1012 0x135400684cf0c1e)))) (q (q (q (w 0x101c05e80368057 0x3200fc01f0056 0x276400f802b9532 0x34267860f0fde) (w 0xb2423081d6803f 0x159c12685170bfe 0x27a410f81470aca 0x20041ae827704fa)) (q (w 0x2aec4d083f3017e 0x1354015801f01b6 0x1f9c30b85070a7e 0x34267860d1012) (w 0x7f4045804c803f 0x185c283853f0b2a 0x34267860d1012 0xc240ff82688057))) (q (q (w 0x165426a88e309be 0x1f9c30787ef0c2e 0xbe00684cf0c1a 0x7e003801f0025) (w 0x183440480390055 0xba015c00d099e 0x202401c802b00a2 0xf400684cf0c1a)) (q (w 0x34267860d0fce 0x4e0038013003e 0x4c00380b70019 0x16543a480dc8027) (w 0x183c3f786170a0e 0x1c010800d099e 0x183c3f789d90026 0x1c055800d099e))))) (q (q (q (q (w 0x5c4073866a800f 0x1c32d8007001a 0x13541ba86468027 0x12009c0070026) (w 0x1c33181390f82 0x3426786170a0e 0x197425886510402 0x641af865f0726)) (q (w 0x3421280130cd6 0x1600b80070cae 0x1984006800702d5 0x3443e8007000a) (w 0x8432f4005800e 0x3122002c007000a 0x1e002800d0236 0x1c009c2d91055))) (q (q (w 0xe845ee4017800a 0x1400680170f32 0x4e0098004802f 0x14082813907ed) (w 0x5c43a1874f003f 0x4c6248017001a 0x7c0064013801a 0x7e0818bfc802f)) (q (w 0x41409c894d0951 0xe5c0024021800a 0x4c00284790057 0x1a4c24e837c805f) (w 0x8fc1088a3700d2 0xc1b4802f0916 0x34009800508f2 0xa5c0c94017802e)))) (q (q (q (w 0x544108803101ea 0xbe002823f02ea 0x5c006802b01a9 0x4c00284790006) (w 0x1cfc0064017801a 0x5dc47f402b894a 0x11e41cb84828063 0x340098369002e)) (q (w 0xe6c0024017800a 0xe14013800c806f 0x1c012404d800a 0x1e0068037009a) (w 0x1c8c3458a35029d 0x1fbc4ec86151082 0x109400b84cf0c1e 0x1d2c006404d801a))) (q (q (w 0xbe1af804d005e 0xbc1ef807f0e9d 0x5c267860d000a 0xbe0068007084a) (w 0x3cc0e68ad903e5 0x222c15a82b1051e 0xf8424489f505fe 0x41409c802b0d16)) (q (w 0x210430b85070b2a 0x183c3f789d90c2a 0x1c2128017099e 0x652003c005001a) (w 0x1c11f81751142 0x3426786170b2a 0x1e017800500e2 0x1408280a30589)))))))) (q (q (q (q (q (q (q (w 0x28c54180bb001a 0x161400281051232 0x5c26786170a0e 0x183c3f789d9001a) (w 0x341af8425099e 0x340038035000e 0x1c3a8800c8057 0x74c17240078056)) (q (w 0xd5447980a68057 0xa143c281f50ee6 0x20c410e8019080e 0xbe00684cf0c1e) (w 0x6401780210f29 0x1c2128017099e 0x2bc3c2402f801a 0x133c30782010032))) (q (q (w 0x41409c83ab001a 0x13600684cf000a 0xeac00680190e75 0x41409c804d094a) (w 0xb6400684cf000a 0x1c2128017005e 0xbc1b48034805f 0x294004404d801a)) (q (w 0x109400b8007005e 0x1c92017c04d001a 0x18343f7807f11ca 0x1c01780050c1e) (w 0x133c212801707be 0x84267402f801a 0xf0405986a48043 0x5c00c87850f2a)))) (q (q (q (w 0x1360068007084a 0x342128021005e 0xec3ec4021809a 0x183441887e70da6) (w 0x3426781c90c1e 0x22017c8db07be 0x5c0038021071e 0x1e002800d084a)) (q (w 0x5e01b800d17ba 0x5c010c1a31789 0x1a4a01bc00d000e 0x5c0068979188a) (w 0x15ba01dc03709aa 0x3401d84db0006 0xde01b8005002e 0x31143c383a109ed))) (q (q (w 0x68c3ca84d50eea 0xdc3c58005002e 0x22003c00d000e 0x1c002800d070a) (w 0x8d40b782868013 0x20aa00bc93b0132 0xe3c0048013089a 0x1c1b48005001a)) (q (w 0x2635b8698800f 0x3422d8369007e 0xe6c3044013800e 0xde0028007001a) (w 0x1641e08831008d 0x24c58384db0c1e 0xd54001832b099e 0x1e9c3c487af0e56))))) (q (q (q (q (w 0x1c22d80050ef2 0x4c00680370032 0xc01784da8077 0x8743bc87890f5e) (w 0x116c01b80190076 0x3400280070026 0x18e2003c251000b 0x1134172400d800a)) (q (w 0x10340b681870772 0x1fbc1ef86a70386 0x210430688090c1e 0x4e22f84d50c2a) (w 0x67459381690a65 0x26f418989c305d6 0x275c18c80d904da 0x2843e6402f881a))) (q (q (w 0xee002821a806f 0x15201fc0050181 0x140164047800a 0x136002825a805b) (w 0x2028c00505b9 0x1442f4001800a 0x16600280c280ab 0x31a02ec0050479)) (q (w 0x140664075800a 0x14e002805280fb 0xa203fc0050489 0x140ad4029800a) (w 0x22e002823a8113 0x32a049c00502ad 0x14246409f800a 0x28e00281008143)))) (q (q (q (w 0x69a002c00501d9 0xfd43fe407d80fa 0x7c0d340a5954a 0x4ac5528938803f) (w 0x11ac18e40a782ce 0xac28640a994ee 0x13bc53b80a90642 0x19403b402b89aa)) (q (w 0x2ccc4fa80b480cb 0x185c29f859504ea 0x1354267860f0fde 0x15602a877080ef) (w 0x1e4a054c0d91175 0x3543c140ab8536 0x16e02d87a0815b 0x2be3c980190f29))) (q (q (w 0x2c600c80030f45 0x4ac05382c7127d 0x16a053c0e106aa 0xa4a059c65d08f2) (w 0x7444e889f5011e 0x275c3638342811f 0x14fc41887ef0bce 0x15842d289d10a72)) (q (w 0x79c0f083c1139e 0xf0450d815d03da 0x6443d480f2816b 0x23c29f85e713ae) (w 0x295c489408f94a6 0x16442c9853b1082 0x23e13383c1011e 0x10340c8831903f5)))))) (q (q (q (q (q (w 0x20c43f7884113ae 0x23c14a858f0b26 0x1e0a047c3c102ba 0x1e0a05bc007098e) (w 0x1d4434540bb800e 0xe3c33440bd8d6e 0x1edc23a8a1c817f 0x1dc41af87ad0886)) (q (w 0x2f43d080b7017e 0x1e841e081168183 0x2dc05e80c10e6a 0x95c0498044817b) (w 0x69c01f80510076 0x11642db4051813e 0x275c0c580410416 0xf8c34686990782))) (q (q (w 0x1fbc418801b07ce 0x185442089bb0c1e 0x2dc10e84f3099e 0x1a8a00dc091017a) (w 0x2dc00d87a110f2 0x6c01387928037 0x9e02c807c8037 0x28da00dc00d0035)) (q (w 0x1c3bc40598112 0x1041dc85b680fb 0x27bc45b84110026 0x21040e1803d0072) (w 0x18543f787e71012 0xf7c267860f0c1a 0x1e0a009c4d50036 0x6c00980070852)))) (q (q (q (w 0x2ad43c14013801a 0x2ae42538ab48073 0xe201ec3df0ef2 0x1c01e847708a6) (w 0x34009801b07be 0x4c2c0801a8027 0x6e00687ac8027 0xe2c32f403985c6)) (q (w 0x4a01ec7890026 0x2463c48041870e 0x2f7203bc0770d31 0xbba05bc4250122) (w 0x98c56089971666 0x8dc1198767019e 0x1e9c02681750122 0x14fc05b87a509aa))) (q (q (w 0x1834404860f0fde 0x133c30b859513e6 0x1dc01c872b007a 0x1e9c3a480070ef2) (w 0x1f200dc01b007a 0xe600d80130006 0xf600983a30cbd 0x1de41aa88810d31)) (q (w 0x1eb401e84d5098a 0x4a00dc01b0072 0xe8462440398716 0x304a01ec0390026) (w 0xf432d8013070e 0x13600687c6807b 0x18401c800d0cd1 0xb4c0154039807a))))) (q (q (q (q (w 0x16143f786bf1012 0x133c30b860f0c1a 0x6c01c8013080e 0xae10e852104de) (w 0x110401580070759 0xebc3eb402b8036 0x29dc0e789f51666 0x165426a82751332)) (q (w 0x202430787ef0c2e 0x1043a384cf0c1a 0xdf201ec01b0882 0x1fb44cb804b03be) (w 0x8cc1318237019e 0x1e2c030c08b02ea 0x6c01c844108b6 0xae01e802b0e4e))) (q (q (w 0x114008811f0251 0x12d424d8499008e 0x81c1a5815500f2 0x4609a81f906a6) (w 0x14dc3f7880905ed 0x6c0be88bb0a72 0x69a01ec0d909aa 0x9c0458949002e)) (q (w 0x28840ee40178146 0xec4808047051e 0x9c00b808900ca 0x22c0518041138e) (w 0x2ea00bc01309ce 0x292032c3110796 0x2a429b81e903c6 0x1efc32189011582)))) (q (q (q (w 0x1de3b880d90eb2 0x281c025809b0021 0x1edc03b8081007a 0x6c02087710886) (w 0x4c00387830f7e 0x1cd406c831304f6 0xe1c3b84011876a 0x6c008803d88ba)) (q (w 0xe401586a30026 0x444b487348023 0xf400b40118056 0x4c00d80390022) (w 0x19435140118056 0x3401580110cfe 0x2ac22180428023 0x6c00980110f26))) (q (q (w 0x46015804d0056 0x1fc00bc0070cb1 0xae00880130006 0xc00386550d25) (w 0x16411540398026 0x120c2458175046e 0x101c01c80070ea6 0xe6009800306d2)) (q (w 0x110401c8003002d 0x4400d80130056 0x1edc06784be8007 0xc5402a84430fb2) (w 0x265431783a10b92 0x4c27386a307e6 0x44334807f0036 0xe00180070f06))))))) (q (q (q (q (q (q (w 0x1240d6842f1381 0x20242a0819904de 0x4f400d84cf0c1a 0x110434d40178022) (w 0x4440d801700c2 0x2f0200bc0030036 0x1354003878306aa 0x4400180170057)) (q (w 0x5e00d845b0007 0x6c009840707a5 0x42001c0170006 0x3400180170056) (w 0x13544e382f08007 0x4600187ad08ee 0x22009c0890319 0x19a2001c00308a6))) (q (q (w 0x42004c05300fe 0x62001c00d0006 0xc3d78011800e 0x77c45340178f5a) (w 0xae22080168037 0x13c01580bf0f25 0x9201cc02b002e 0xba012c003006a)) (q (w 0x15fc2c186bf1082 0x11fc1a3402f8782 0xbc4a8812b007b 0x36413689c30626) (w 0x1efc29086a30782 0x1cd400380ad05b2 0xc00b8039004a 0x16a017c017087e)))) (q (q (q (w 0x1e4c0178039870e 0x940278003004a 0x2d040594025802e 0x1c056802b0e6a) (w 0x19a41d08003004a 0xbe01581cb0056 0x31444df88eb14cd 0x160c35f853d114a)) (q (w 0x29c4d188d70afe 0x9b40708313007a 0x2b43df8521007b 0x5c39a8025000e) (w 0x1a8c001802b005e 0x1c01040178056 0x8a010c003084a 0x287a011c08b0506))) (q (q (w 0x2cc3b883c10552 0x141c5838f04c6 0x1c05687ad0cd2 0x160018021002e) (w 0x24c04489490659 0x9600187cb0116 0x9e01380470075 0x21408a84dd0b6d)) (q (w 0x275c09183e50606 0x151c148892d137a 0xb4416b858f0bbe 0xb6401c83cb06ae) (w 0x98c027802b8006 0x1d643df8949046a 0x41459686a30f5a 0x94013867f000a))))) (q (q (q (q (w 0x8c057808b0146 0x843e58007015a 0xaa017c003002e 0x2cb435187590f7e) (w 0x19fc0028105015a 0x2bc0518025004e 0x8d41318023000e 0x5c01087cb0116)) (q (w 0x843d6804f0006 0x41c04189d68057 0xd5c16b85390bbe 0x284321812f00b6) (w 0x2b4596806b02b2 0x9c33f8005020a 0x2bc04580a3004a 0x5c3e58023000e))) (q (q (w 0xac067802f0042 0x1eb402780030706 0x1c40cb40058042 0xfc01d81bf009e) (w 0xcb40b98093034e 0x1eb404586210002 0x65a000c0030f96 0x27c034823501ae)) (q (w 0x205a012c0890116 0xb6401280cf0a56 0x19fc1e586a306aa 0x22c000809f008e) (w 0x2b400280230cd2 0x5c01087cb000e 0x843d6804f0006 0x24c0b980268003)))) (q (q (q (w 0x8c045832d046e 0x3440498192804b 0x22c0b980630466 0x1f2c3d684430ee2) (w 0xae0018021002e 0x24c06882590089 0xac0d38027012e 0x1f2c0118047004a)) (q (w 0xc01080170116 0x21c44f87c6804b 0x22141ea804b0c4a 0xf2c42b8971126a) (w 0x1dc4012867f165a 0x62406d87a10886 0x4141aa87ad0d46 0x1f2c00380ad0002))) (q (q (w 0xc00280170042 0xb240398a3a804b 0x44c49a837114ce 0x1d643df80db0066) (w 0x48c2dd87e706aa 0x215c2e18547024a 0x414596867f0796 0x9c00e82d90d46)) (q (w 0x8c012800b0112 0x1f2c00380ad0116 0x400280170042 0x843d6804f0006) (w 0x1cdc00180348003 0x1c05640058006 0xabc014400b8006 0xf040648415150a)))))) (q (q (q (q (q (w 0xd540588459099e 0xc3d787c306be 0x148439b80050016 0x112002c0110006) (w 0x69c04984d10132 0x2e404f803b01ee 0x19a403a80090f26 0x1b409d86428017)) (q (w 0x11c49280d30bbe 0xbe423a82a90016 0x1dc400487ad000e 0x1b5c059866913da) (w 0x43db87cb0f26 0x94c028400b8006 0x65402282d502ee 0x1b40fc80d30142))) (q (q (w 0x4ec206864307aa 0xbe415489250bbe 0x2c33f83c7000e 0x1b5c4f680b30ee2) (w 0x1f2c00087b70f5a 0xc33480090f26 0x1e4c1c781a88013 0x2600280090cd2)) (q (w 0x27b43b880370d45 0xbe439a87bf0a42 0x1b5c02d80070012 0x1f2c3c980010f6e) (w 0x177a005c003000a 0x25da00bc13f0d7e 0x163c3f487ef133a 0xf6c1f2806f0b1a)))) (q (q (q (w 0x11dc06c820907aa 0x142400b86a30782 0x1cd43d687bf0a42 0x101c00082f90f96) (w 0x1c002800b0f8e 0x16a004c0030012 0x2c3c9800902a6 0xbe2004c003000a)) (q (w 0x1cd400080071682 0x30c2005c009000a 0x1edc24b86c30742 0x400587a10f96) (w 0x14334800906d2 0xe843d040178006 0x7600286690016 0x743b880171705))) (q (q (w 0xf5455f4017800a 0x271448184f5061a 0x125c28183fd002a 0x2c3d087cb0f6e) (w 0x240008735002e 0xa6200ac003000a 0x1f9c1d886bf11d6 0xd542c6858f06d6)) (q (w 0xb3400f401d81c2 0xaec5b182e700be 0x4d4033808d00f6 0x7c432186cf069e) (w 0x1dc400e88a703be 0x1e843db87cb0f7e 0xbe404e867f0016 0x243d68001000e))))) (q (q (q (q (w 0x9b400b80150f8e 0xc00287350d46 0x1600280151706 0x2600180110f71) (w 0x3e40348013013d 0x5d411b823303b6 0xb2005c08b0012 0x22c0448193001e)) (q (w 0x184004401182ea 0x2600280010016 0x3e4034818d013d 0x4407f400b8116) (w 0x5d411b87cb0962 0x46001808b0f6e 0x4401d80310129 0x1f2c06880930016))) (q (q (w 0x1edc0ba82370466 0x400480050116 0x344049800f0006 0x1f2c3db81750466) (w 0x4002808b0012 0x1f2a000c00d0006 0x34056400588b6 0x26e2004c003000e)) (q (w 0x1eba005c0010262 0x160018001000a 0x11143e389ed0f6d 0x1dc43d687930016) (w 0x1c00080050032 0x1cd43d08b41001f 0x1c00480050032 0x4e22e80008023)))) (q (q (q (w 0x4002801917e9 0x2092008c011000e 0x1cc200ac00907c2 0x39411a851704c6) (w 0xabc00a80cf01d6 0x20c43f7840113be 0x1c7c2f385df0b2a 0x1d643df805d0d46)) (q (w 0x41e080190f5a 0x16f200ac0070012 0x1c7c05a85e7011e 0x1a8c00080090782) (w 0x1efc25280150cd2 0x1e8400780110eb2 0x3e00380050032 0x3c005c00b0f8d))) (q (q (w 0x4c00380050032 0x1c00280190f5a 0x400c81ae801f 0x1c00c800b000e) (w 0x1c00280190ee2 0x1c00c800a8023 0x7400d8b388017 0x1eb43df803d0f6e)) (q (w 0x2400c87710eb2 0x19a44e286a3000e 0x1cd405787710742 0x2c00180070032) (w 0xd9424b80568007 0x1dc45d08503069a 0x643d680110006 0x1c000800f000a))))))))) (w 0x1eb422e80050016 0x400380050032 0x1a 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h16 h28 h30 h32 h44 h52 h58 h59 h62 h64 h79 h108 h114 h122
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751072 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u57 Z1239 57),Z2416,Z3830⟩,⟨Z353,Z1592,Z2776,Z3960⟩,⟨Z558,(R u37 Z1908 37),Z3296,Z4033⟩,⟨Z992,(R u108 Z2251 108),Z3575,Z4120⟩⟩,⟨⟨(R u1 Z38 1),Z1353,Z2560,Z3875⟩,⟨Z463,(R u101 (R u65 Z1692 65) 101),Z2856,(R Z3977 u79 79)⟩,⟨Z671,(R u37 Z1972 37),Z3337,Z4052⟩,⟨(R u85 Z1061 85),(R u108 Z2267 108),Z3644,Z4138⟩⟩,⟨⟨(R u65 Z117 65),Z1429,(R u52 Z2649 52),Z3914⟩,⟨Z488,Z1771,(R u57 Z2928 57),Z3996⟩,⟨(R u85 (R u65 Z862 65) 85),Z2031,Z3445,Z4083⟩,⟨(R u85 Z1106 85),(R u62 Z2341 62),Z3713,Z4157⟩⟩,⟨⟨Z175,(R (R Z1550 u96 96) u126 126),(R u52 Z2665 52),Z3933⟩,⟨Z522,(R Z1840 u44 44),(R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64),Z4015⟩,⟨Z936,(R (R Z2138 u44 44) u58 58),Z3521,Z4103⟩,⟨(R u32 Z1187 32),Z2389,Z3760,(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z1251 57),(R (R Z2456 u44 44) u64 64),Z3841⟩,⟨Z400,(R (R Z1604 u79 79) u96 96),Z2811,(R Z3964 u79 79)⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u37 Z1913 37),(R (R Z3316 u96 96) u126 126),Z4038⟩,⟨Z1018,(R u108 Z2255 108),Z3610,(R Z4125 u114 114)⟩⟩,⟨⟨(R u1 Z44 1),(R (R Z1365 u28 28) u59 59),(R u52 Z2600 52),Z3880⟩,⟨Z471,Z1726,Z2863,Z3982⟩,⟨Z720,(R u101 Z1995 101),Z3351,Z4056⟩,⟨(R u85 Z1066 85),(R u108 Z2273 108),Z3654,(R Z4143 u114 114)⟩⟩,⟨⟨(R u65 Z130 65),Z1440,(R u52 Z2653 52),Z3920⟩,⟨Z498,Z1785,(R u122 (R u121 Z2982 121) 122),Z4000⟩,⟨Z897,Z2051,Z3488,(R Z4087 u114 114)⟩,⟨(R u85 Z1112 85),(R u62 Z2346 62),Z3719,Z4164⟩⟩,⟨⟨Z181,(R u32 Z1557 32),(R u37 (R u21 Z2710 21) 37),Z3937⟩,⟨Z529,(R u37 Z1879 37),Z3231,Z4020⟩,⟨Z956,Z2170,Z3545,Z4107⟩,⟨(R u32 Z1196 32),Z2394,Z3769,(R u32 Z1196 32)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3860⟩,⟨(R u1 Z408 1),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),Z2824,(R Z3969 u79 79)⟩,⟨Z612,(R u101 Z1938 101),Z3321,(R Z4042 u114 114)⟩,⟨(R Z1038 u116 116),(R u108 Z2259 108),Z3616,Z4129⟩⟩,⟨⟨(R u65 Z67 65),Z1384,(R Z2620 u59 59),Z3885⟩,⟨Z475,Z1734,(R Z2906 u116 116),Z3986⟩,⟨Z814,Z2016,Z3418,Z4060⟩,⟨Z1076,Z2299,Z3668,Z4148⟩⟩,⟨⟨Z150,(R Z1470 u30 30),(R u52 Z2657 52),Z3924⟩,⟨Z513,Z1801,(R u122 (R u108 Z3090 108) 122),Z4004⟩,⟨Z903,Z2056,Z3496,Z4091⟩,⟨(R u21 Z1140 21),Z2368,Z3735,(R u21 Z1140 21)⟩⟩,⟨⟨Z187,(R u32 Z1561 32),(R u101 (R u85 Z2736 85) 101),Z3943⟩,⟨Z533,(R u101 Z1891 101),(R (R Z3236 u59 59) u64 64),Z4024⟩,⟨Z969,(R (R Z2194 u44 44) u59 59),Z3563,Z4111⟩,⟨(R u32 Z1202 32),Z2400,Z3799,(R u32 Z1202 32)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1325,Z2511,Z3866⟩,⟨(R (R Z455 u89 89) u105 105),(R u37 (R u1 Z1666 1) 37),Z2838,(R (R Z3973 u79 79) u114 114)⟩,⟨(R Z639 u5 5),(R u37 Z1960 37),Z3327,Z4046⟩,⟨(R u21 Z1044 21),(R u108 Z2263 108),Z3632,Z4134⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1393 u89 89) u123 123),(R (R Z2643 u113 113) u116 116),Z3904⟩,⟨Z480,(R Z1762 u114 114),(R Z2911 u116 116),Z3992⟩,⟨(R u21 (R u1 Z836 1) 21),Z2025,Z3433,Z4079⟩,⟨(R u21 Z1082 21),(R u62 Z2332 62),Z3694,Z4153⟩⟩,⟨⟨Z159,(R (R Z1496 u89 89) u125 125),(R u52 Z2661 52),Z3929⟩,⟨Z518,Z1818,(R u62 (R u57 Z3112 57) 62),Z4009⟩,⟨Z921,(R u57 Z2074 57),Z3506,Z4097⟩,⟨(R u85 Z1157 85),Z2385,Z3752,(R u85 Z1157 85)⟩⟩,⟨⟨Z287,Z1571,(R u62 Z2767 62),(R Z3953 u114 114)⟩,⟨Z546,(R u101 Z1901 101),(R (R Z3260 u123 123) u125 125),Z4028⟩,⟨Z980,(R u108 Z2205 108),Z3569,(R Z4116 u114 114)⟩,⟨Z1227,Z2406,Z3817,Z1227⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z1242 57),Z2420,Z3833⟩,⟨Z366,Z1597,Z2795,(R Z3961 u79 79)⟩,⟨(R Z560 u79 79),(R u37 Z1909 37),Z3298,Z4034⟩,⟨(R u52 Z999 52),(R u108 Z2252 108),Z3578,Z4121⟩⟩,⟨⟨(R u1 Z39 1),(R Z1362 u28 28),(R Z2566 u58 58),Z3876⟩,⟨Z465,(R u101 (R u65 Z1698 65) 101),Z2858,(R Z3978 u79 79)⟩,⟨(R (R Z694 u16 16) u30 30),Z1983,Z3339,Z4053⟩,⟨(R u85 Z1062 85),(R u108 Z2268 108),Z3645,Z4140⟩⟩,⟨⟨(R u65 Z118 65),Z1430,(R u52 Z2650 52),Z3915⟩,⟨Z491,Z1773,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3997⟩,⟨(R u85 (R u65 Z868 65) 85),Z2034,Z3454,Z4084⟩,⟨(R u85 Z1107 85),Z2342,Z3715,Z4160⟩⟩,⟨⟨Z177,Z1553,(R u52 Z2666 52),Z3934⟩,⟨Z524,(R u108 Z1849 108),(R u62 (R (R Z3183 u30 30) u58 58) 62),Z4016⟩,⟨Z941,(R (R Z2140 u44 44) u58 58),Z3522,Z4104⟩,⟨(R u32 Z1190 32),Z2390,Z3762,(R u32 Z1190 32)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1256,(R (R Z2457 u16 16) u44 44),Z3854⟩,⟨Z403,(R u32 (R (R (R Z1627 u16 16) u28 28) u30 30) 32),Z2814,(R Z3965 u79 79)⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 Z1932 101),Z3317,Z4039⟩,⟨Z1029,(R u108 Z2256 108),Z3613,Z4126⟩⟩,⟨⟨(R u1 Z45 1),(R (R Z1366 u28 28) u59 59),(R u52 Z2601 52),Z3881⟩,⟨Z472,Z1727,(R u52 Z2871 52),Z3983⟩,⟨Z723,(R u101 Z1996 101),Z3380,(R Z4057 u114 114)⟩,⟨(R u85 Z1068 85),(R u37 Z2278 37),Z3661,(R Z4144 u114 114)⟩⟩,⟨⟨Z141,(R Z1443 u96 96),(R u52 Z2654 52),Z3921⟩,⟨Z499,Z1788,(R (R u122 (R Z2998 u114 114) 122) u126 126),(R Z4001 u114 114)⟩,⟨Z898,Z2053,Z3489,(R Z4088 u114 114)⟩,⟨(R u21 Z1130 21),(R u62 Z2348 62),Z3721,Z4166⟩⟩,⟨⟨Z183,(R u32 Z1558 32),(R u37 (R u21 Z2716 21) 37),Z3939⟩,⟨Z530,(R u37 (R Z1888 u5 5) 37),(R (R Z3232 u59 59) u64 64),Z4021⟩,⟨Z959,Z2188,Z3546,Z4108⟩,⟨(R u32 Z1197 32),Z2395,Z3774,(R u32 Z1197 32)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1312 u28 28) u58 58),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3861⟩,⟨(R u1 Z414 1),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2825,(R Z3970 u79 79)⟩,⟨Z619,(R u101 Z1941 101),Z3322,Z4043⟩,⟨(R Z1039 u116 116),(R u108 Z2260 108),Z3618,Z4130⟩⟩,⟨⟨(R u1 Z90 1),(R (R Z1389 u89 89) u123 123),Z2639,Z3886⟩,⟨Z476,Z1735,(R Z2907 u116 116),Z3989⟩,⟨Z816,Z2019,Z3424,Z4061⟩,⟨(R u21 Z1077 21),(R (R Z2325 u105 105) u125 125),Z3670,Z4149⟩⟩,⟨⟨Z155,(R u85 Z1475 85),(R u52 Z2658 52),Z3926⟩,⟨Z515,Z1811,(R u122 Z3091 122),Z4006⟩,⟨Z906,Z2057,Z3500,Z4093⟩,⟨(R u21 Z1142 21),Z2370,Z3742,(R u21 Z1142 21)⟩⟩,⟨⟨Z262,(R u32 Z1562 32),(R u101 (R u85 Z2742 85) 101),Z3945⟩,⟨Z534,(R u101 Z1894 101),Z3257,Z4025⟩,⟨Z970,(R (R Z2195 u44 44) u59 59),Z3564,Z4113⟩,⟨Z1205,Z2401,Z3810,Z1205⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1335 u89 89),(R u52 Z2553 52),Z3868⟩,⟨Z459,(R u37 (R u1 Z1672 1) 37),Z2839,(R Z3974 u79 79)⟩,⟨Z650,(R u37 Z1961 37),Z3328,Z4047⟩,⟨(R u21 Z1046 21),(R u108 Z2264 108),Z3635,Z4135⟩⟩,⟨⟨(R u1 Z103 1),Z1422,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3906⟩,⟨Z481,(R Z1763 u114 114),(R u57 Z2924 57),Z3993⟩,⟨(R u21 (R u1 Z842 1) 21),Z2026,Z3434,Z4080⟩,⟨(R u21 Z1083 21),(R u62 Z2335 62),Z3707,Z4154⟩⟩,⟨⟨Z161,Z1532,(R u52 Z2662 52),Z3930⟩,⟨Z519,(R u52 Z1821 52),(R u57 Z3117 57),Z4010⟩,⟨Z923,(R u57 Z2076 57),Z3515,Z4098⟩,⟨(R u85 Z1159 85),Z2386,Z3756,(R u85 Z1159 85)⟩⟩,⟨⟨Z288,Z1572,(R u62 Z2768 62),Z3954⟩,⟨Z547,(R u101 (R Z1904 u69 69) 101),(R Z3261 u125 125),Z4029⟩,⟨Z982,Z2214,Z3570,Z4117⟩,⟨(R Z1229 u96 96),Z2408,Z3820,(R Z1229 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z1245 57),(R Z2430 u79 79),Z3835⟩,⟨Z369,(R (R Z1602 u79 79) u96 96),(R (R Z2804 u114 114) u126 126),(R Z3962 u79 79)⟩,⟨Z565,(R u37 Z1910 37),Z3307,Z4036⟩,⟨(R u52 Z1008 52),(R u108 Z2253 108),Z3579,Z4123⟩⟩,⟨⟨(R u1 Z41 1),(R (R Z1363 u28 28) u59 59),Z2594,Z3878⟩,⟨Z469,Z1712,Z2859,(R Z3980 u79 79)⟩,⟨(R (R Z697 u16 16) u30 30),(R u101 Z1985 101),Z3340,Z4054⟩,⟨(R u85 Z1064 85),(R u108 Z2269 108),Z3649,(R Z4141 u114 114)⟩⟩,⟨⟨(R u65 Z127 65),Z1434,(R u52 Z2651 52),Z3917⟩,⟨Z496,Z1774,(R u122 (R u121 Z2975 121) 122),Z3998⟩,⟨Z883,Z2045,Z3456,Z4085⟩,⟨(R u85 Z1108 85),(R u62 Z2343 62),Z3716,Z4161⟩⟩,⟨⟨Z179,(R u32 Z1554 32),(R u52 Z2667 52),Z3935⟩,⟨Z525,(R u108 Z1853 108),(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64),Z4017⟩,⟨Z944,(R (R Z2141 u44 44) u58 58),Z3524,Z4105⟩,⟨(R u32 Z1191 32),Z2391,Z3763,(R u32 Z1191 32)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1288,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3858⟩,⟨Z405,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z2815,(R Z3967 u79 79)⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u101 Z1934 101),Z3318,Z4040⟩,⟨Z1036,(R u108 Z2257 108),Z3614,Z4127⟩⟩,⟨⟨(R u65 Z63 65),Z1372,(R u52 Z2604 52),Z3882⟩,⟨Z473,Z1729,(R u52 Z2872 52),Z3984⟩,⟨Z737,(R u101 Z1997 101),Z3412,Z4058⟩,⟨(R u85 Z1069 85),(R u37 Z2287 37),Z3663,(R Z4145 u114 114)⟩⟩,⟨⟨Z146,(R u21 Z1458 21),(R u52 Z2655 52),Z3922⟩,⟨Z502,Z1797,Z3052,(R Z4002 u114 114)⟩,⟨Z900,Z2054,Z3491,Z4089⟩,⟨(R u21 Z1131 21),Z2351,Z3722,(R u21 Z1131 21)⟩⟩,⟨⟨Z184,(R u32 Z1559 32),(R u37 (R u21 Z2719 21) 37),(R Z3940 u79 79)⟩,⟨Z531,(R u101 Z1889 101),(R (R Z3233 u59 59) u64 64),Z4022⟩,⟨Z962,(R (R Z2191 u44 44) u59 59),Z3547,Z4109⟩,⟨(R u32 Z1199 32),Z2398,Z3780,(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1313 u30 30) u58 58),Z2485,Z3863⟩,⟨(R u65 Z434 65),(R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64),Z2829,(R Z3971 u79 79)⟩,⟨Z621,Z1957,Z3323,Z4044⟩,⟨(R Z1040 u116 116),(R u108 Z2261 108),Z3619,Z4132⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1390 u89 89) u123 123),(R (R (R Z2641 u113 113) u116 116) u123 123),(R Z3897 u79 79)⟩,⟨Z478,Z1749,(R Z2908 u116 116),Z3990⟩,⟨Z818,Z2020,Z3427,Z4062⟩,⟨(R u21 Z1079 21),Z2329,Z3680,Z4150⟩⟩,⟨⟨Z156,(R u85 Z1481 85),(R u52 Z2659 52),Z3927⟩,⟨Z516,Z1813,(R u62 (R u57 Z3106 57) 62),Z4007⟩,⟨Z908,(R u57 Z2067 57),Z3501,Z4095⟩,⟨(R u21 Z1143 21),Z2382,Z3747,(R u21 Z1143 21)⟩⟩,⟨⟨(R Z270 u5 5),(R u32 Z1563 32),Z2753,Z3950⟩,⟨Z541,(R u101 Z1896 101),(R (R Z3258 u123 123) u125 125),(R Z4026 u114 114)⟩,⟨Z971,(R u108 Z2201 108),Z3566,Z4114⟩,⟨Z1215,Z2402,Z3813,Z1215⟩⟩⟩,⟨⟨⟨Z35,Z1341,(R u52 Z2554 52),Z3873⟩,⟨Z460,(R u37 (R u1 Z1677 1) 37),Z2840,(R Z3975 u79 79)⟩,⟨Z651,(R u37 Z1969 37),Z3331,Z4049⟩,⟨(R u21 Z1052 21),(R u108 Z2265 108),Z3639,Z4136⟩⟩,⟨⟨(R u1 Z104 1),Z1423,(R (R Z2645 u116 116) u123 123),Z3907⟩,⟨Z484,Z1765,(R u57 Z2925 57),Z3994⟩,⟨(R u21 (R u1 Z847 1) 21),Z2028,Z3437,Z4081⟩,⟨(R u85 Z1103 85),(R u62 Z2339 62),Z3708,Z4155⟩⟩,⟨⟨Z164,Z1543,(R u52 Z2663 52),Z3931⟩,⟨Z520,Z1822,(R (R u62 (R Z3179 u58 58) 62) u64 64),Z4011⟩,⟨Z930,(R u57 Z2080 57),Z3517,Z4101⟩,⟨(R u85 Z1166 85),Z2387,Z3758,(R u85 Z1166 85)⟩⟩,⟨⟨Z293,Z1573,(R u62 Z2770 62),Z3957⟩,⟨Z548,(R u37 Z1906 37),(R (R Z3263 u123 123) u125 125),Z4030⟩,⟨Z989,(R (R Z2222 u105 105) u123 123),Z3572,Z4118⟩,⟨(R Z1230 u96 96),Z2411,Z3823,(R Z1230 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u57 Z1248 57),Z2435,Z3840⟩,⟨Z372,(R (R Z1603 u79 79) u96 96),Z2806,(R Z3963 u79 79)⟩,⟨(R (R Z587 u16 16) u44 44),(R u37 Z1911 37),(R (R Z3314 u96 96) u126 126),Z4037⟩,⟨(R Z1010 u28 28),(R u108 Z2254 108),Z3589,Z4124⟩⟩,⟨⟨(R u1 Z43 1),(R (R Z1364 u28 28) u59 59),(R u52 Z2598 52),Z3879⟩,⟨Z470,Z1723,(R u52 Z2860 52),Z3981⟩,⟨Z719,(R u101 Z1988 101),Z3341,Z4055⟩,⟨(R u85 Z1065 85),(R u108 Z2271 108),Z3651,(R Z4142 u114 114)⟩⟩,⟨⟨(R u65 Z129 65),Z1435,(R u52 Z2652 52),(R Z3919 u79 79)⟩,⟨Z497,Z1782,(R u122 (R u121 Z2976 121) 122),Z3999⟩,⟨Z894,Z2049,Z3458,Z4086⟩,⟨(R u85 Z1109 85),(R u62 Z2345 62),Z3718,Z4162⟩⟩,⟨⟨Z180,(R u32 Z1556 32),(R u52 Z2672 52),Z3936⟩,⟨Z528,(R Z1867 u116 116),Z3211,Z4018⟩,⟨Z954,(R (R Z2143 u44 44) u58 58),Z3525,(R Z4106 u114 114)⟩,⟨(R u32 Z1193 32),Z2392,Z3764,(R u32 Z1193 32)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z2459 u16 16) u64 64),Z3859⟩,⟨Z406,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64),Z2823,(R Z3968 u79 79)⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u101 Z1937 101),Z3319,Z4041⟩,⟨(R Z1037 u116 116),(R u108 Z2258 108),Z3615,Z4128⟩⟩,⟨⟨(R u65 Z64 65),Z1373,Z2613,Z3883⟩,⟨Z474,Z1732,(R u52 Z2878 52),Z3985⟩,⟨Z743,Z2011,Z3417,Z4059⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z2291 37),Z3665,(R Z4147 u114 114)⟩⟩,⟨⟨Z149,(R u21 Z1461 21),(R u52 Z2656 52),Z3923⟩,⟨Z512,Z1799,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4003⟩,⟨Z901,Z2055,Z3495,Z4090⟩,⟨(R u21 Z1133 21),Z2359,Z3724,(R u21 Z1133 21)⟩⟩,⟨⟨Z186,(R u32 Z1560 32),(R u37 (R u21 Z2720 21) 37),Z3941⟩,⟨Z532,(R u101 Z1890 101),(R (R Z3234 u59 59) u64 64),Z4023⟩,⟨Z967,(R (R Z2193 u44 44) u59 59),Z3560,Z4110⟩,⟨(R u32 Z1200 32),Z2399,Z3789,(R u32 Z1200 32)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1314 u28 28) u30 30) u58 58),(R u57 Z2490 57),Z3864⟩,⟨(R u65 Z443 65),Z1659,Z2837,(R Z3972 u79 79)⟩,⟨Z622,(R u37 Z1959 37),Z3325,Z4045⟩,⟨(R Z1041 u116 116),(R u108 Z2262 108),Z3620,(R Z4133 u114 114)⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1391 u89 89) u123 123),(R (R (R Z2642 u113 113) u116 116) u123 123),Z3901⟩,⟨Z479,(R Z1761 u114 114),(R Z2910 u116 116),Z3991⟩,⟨Z830,Z2022,Z3432,Z4064⟩,⟨(R u21 Z1080 21),Z2330,Z3689,Z4151⟩⟩,⟨⟨Z158,(R u85 Z1487 85),(R u52 Z2660 52),Z3928⟩,⟨Z517,Z1814,(R u62 (R u57 Z3111 57) 62),Z4008⟩,⟨Z920,(R u57 Z2070 57),Z3505,Z4096⟩,⟨(R u21 Z1144 21),Z2383,Z3749,(R u21 Z1144 21)⟩⟩,⟨⟨Z284,Z1569,(R u62 Z2764 62),Z3952⟩,⟨Z542,(R u101 Z1898 101),(R (R Z3259 u123 123) u125 125),Z4027⟩,⟨Z972,(R u108 Z2203 108),Z3568,Z4115⟩,⟨Z1221,Z2404,Z3816,Z1221⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1352,(R u52 Z2557 52),Z3874⟩,⟨Z462,(R u37 (R u1 Z1678 1) 37),Z2849,(R Z3976 u79 79)⟩,⟨Z654,(R u37 Z1970 37),Z3333,Z4051⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u108 Z2266 108),Z3641,Z4137⟩⟩,⟨⟨Z113,Z1428,(R u52 Z2648 52),Z3908⟩,⟨Z486,Z1770,(R u57 Z2926 57),Z3995⟩,⟨(R u21 (R u1 Z849 1) 21),Z2029,Z3439,Z4082⟩,⟨(R u85 Z1104 85),Z2340,Z3710,Z4156⟩⟩,⟨⟨Z174,(R (R Z1548 u96 96) u126 126),(R u52 Z2664 52),(R Z3932 u114 114)⟩,⟨Z521,(R u52 Z1824 52),(R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64),Z4012⟩,⟨(R Z934 u114 114),Z2117,Z3519,Z4102⟩,⟨Z1182,Z2388,Z3759,Z1182⟩⟩,⟨⟨Z308,Z1579,(R u62 Z2771 62),Z3958⟩,⟨Z554,(R u37 Z1907 37),Z3295,Z4031⟩,⟨Z990,(R u108 Z2250 108),Z3574,Z4119⟩,⟨(R Z1232 u96 96),Z2414,Z3825,(R Z1232 u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
