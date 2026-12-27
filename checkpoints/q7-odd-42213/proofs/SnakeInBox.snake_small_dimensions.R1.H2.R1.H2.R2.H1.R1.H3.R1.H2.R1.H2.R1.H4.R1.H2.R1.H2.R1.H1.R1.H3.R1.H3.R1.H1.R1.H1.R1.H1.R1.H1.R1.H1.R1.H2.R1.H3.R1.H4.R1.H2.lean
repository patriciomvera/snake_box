import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (lf 57349) (lf 7449485359) (lf 50583239688212) (lf 3326259)) (node (lf 918828891648401540) (lf 12819292327) (lf 122610177982670) (lf 117657408552976)) (node (lf 10404369013426366930962) (lf 55531042021381) (lf 15638257865) (lf 11275165736)) (node (lf 56628540203047) (lf 1925339) (lf 135805122822326) (lf 14228111444))) (node (node (lf 4630585349) (lf 11879702697) (lf 119311441764553) (lf 3342661)) (node (lf 10403094675) (lf 4094124085) (lf 1876069) (lf 117658213859356)) (node (lf 34636831121435) (lf 47834058006599) (lf 1941613) (lf 12080627764)) (node (lf 22542605918217) (lf 1695823) (lf 67077457805372) (lf 15772450916))) (node (node (lf 4765048839) (lf 3959873587) (lf 6241869909) (lf 3227987)) (node (lf 14295408787) (lf 34638307647519) (lf 9003056068993060733092) (lf 10603986974)) (node (lf 1351717) (lf 127007083520135) (lf 1958097) (lf 14228676692)) (node (lf 8560081976655523119240) (lf 16040845519) (lf 3178761) (lf 8560081976655523119240))) (node (node (lf 110512261111943) (lf 270245118056103956) (lf 69825498701915) (lf 3244399)) (node (lf 1302663) (lf 565315) (lf 9076843046387410583718) (lf 15301640227)) (node (lf 125906229469349) (lf 8560226109437932765320) (lf 2007267) (lf 116561655005256)) (node (lf 1417261) (lf 5839167571) (lf 3227941) (lf 1417261)))) (node (node (node (lf 286727) (lf 4228243471) (lf 9003002018649834406036) (lf 3309885)) (node (lf 927837190414786694) (lf 66524279136297) (lf 53332689952801) (lf 15771762704)) (node (lf 981886983818403986) (lf 117111747322053) (lf 15638241449) (lf 100067638165556)) (node (lf 100617059377319) (lf 7315529805) (lf 1007675) (lf 14362173526))) (node (node (lf 9463472261) (lf 11879702673) (lf 119311374647496) (lf 3260743)) (node (lf 1220629) (lf 4094009373) (lf 59930430971973) (lf 10469859356)) (node (lf 12819095695) (lf 56629748359175) (lf 13429720636300764741676) (lf 116560447045686)) (node (lf 3837174991453258285064) (lf 6375989319) (lf 69827176546398) (lf 15772467302))) (node (node (lf 1368199) (lf 12550840499) (lf 53332555767837) (lf 3293535)) (node (lf 12147990677) (lf 11732412989545260630046) (lf 61029942616135) (lf 15771877406)) (node (lf 29139809902597) (lf 8486430125394151096454) (lf 1908913) (lf 1597536)) (node (lf 385069) (lf 53331750395977) (lf 3178773) (lf 385069))) (node (node (lf 11342520453) (lf 846776247694688404) (lf 53332690001951) (lf 3252619)) (node (lf 1761415) (lf 1614019) (lf 66527500755045) (lf 983075)) (node (lf 125906229436549) (lf 647245) (lf 2023635) (lf 126457259802696)) (node (lf 4094009381) (lf 5839151123) (lf 3211559) (lf 4094009381)))) (node (node (node (lf 1204357) (lf 11745419407) (lf 1761367) (lf 3309887)) (node (lf 2951695242168969052172) (lf 4094124059) (lf 53332622934048) (lf 10469269532)) (node (lf 33537319477269) (lf 125908377247941) (lf 893035) (lf 116560312827956)) (node (lf 127005875314855) (lf 7315628109) (lf 138004414546106) (lf 15301640288))) (node (node (lf 11074117765) (lf 11879686289) (lf 8255168603) (lf 3195211)) (node (lf 29139004465157) (lf 12685058221) (lf 486445941139456036) (lf 10603487262)) (node (lf 53328528777233) (lf 98530627489893313900199942) (lf 69826438291535) (lf 126456051843126)) (node (lf 92919941079177) (lf 6375989263) (lf 3162371) (lf 1925240))) (node (node (lf 22541129293831) (lf 33538661834789) (lf 6241820701) (lf 3195235)) (node (lf 14295670933) (lf 12819292335) (lf 495453140528414790) (lf 12080021539)) (node (lf 55528894275589) (lf 44535120437257) (lf 1007699) (lf 15436636262)) (node (lf 10994736881380318609442) (lf 12396644407632502292496) (lf 3326235) (lf 10994736881380318609442))) (node (node (lf 13490069641) (lf 9002857884217955877012) (lf 69825364451415) (lf 86871082516496)) (node (lf 12282224775) (lf 1613893) (lf 66527500754985) (lf 11274838056)) (node (lf 1026919682631049348) (lf 12175328519692063703106) (lf 1728691) (lf 13422805064)) (node (lf 12684992677) (lf 14698586323) (lf 3162411) (lf 12684992677)))) (node (node (node (lf 106662426886276) (lf 1450033) (lf 5839142982) (lf 3195205)) (node (lf 936845489248239752) (lf 16845873339) (lf 6913040483) (lf 10469531676)) (node (lf 990878240020267148) (lf 8412634141899923931268) (lf 1941739) (lf 126455917625396)) (node (lf 819750800968704134) (lf 14832738501) (lf 7315628093) (lf 983136))) (node (node (lf 13221798021) (lf 1466419) (lf 14832853147) (lf 3342667)) (node (lf 10182836931262867980292) (lf 1564735) (lf 128108474179749) (lf 13087522846)) (node (lf 303139) (lf 127007486189767) (lf 16040911055) (lf 12214845494)) (node (lf 128104984289445) (lf 14966989007) (lf 3252619) (lf 128104984289445))) (node (node (lf 9740205138888510980100) (lf 33538661720085) (lf 121510666338508) (lf 3178861)) (node (lf 117110136283269) (lf 1564849) (lf 135805189808295) (lf 13422362659)) (node (lf 99517413531813) (lf 468418346611146760) (lf 679987) (lf 983107)) (node (lf 1532079) (lf 14027432081) (lf 3293473) (lf 1532079))) (node (node (lf 95118293082253) (lf 279253966913945638) (lf 69825364418591) (lf 9664225296)) (node (lf 963870386419810438) (lf 55531042054213) (lf 66527500509225) (lf 117659019165736)) (node (lf 56628003282983) (lf 1695939) (lf 16443416757) (lf 126458065109076)) (node (lf 8707709976289488437388) (lf 51132995510293) (lf 3309867) (lf 8707709976289488437388))))) (node (node (node (node (lf 155653) (lf 4228243495) (lf 121510330785941) (lf 3178813)) (node (lf 87420906365063) (lf 1107989974220161190) (lf 122610177917086) (lf 125353990062096)) (node (lf 87421711769747) (lf 97926090784102505085681668) (lf 15638257833) (lf 15771959336)) (node (lf 56628540137479) (lf 1053962173398220994) (lf 2056315) (lf 14362083414))) (node (node (lf 2483200005) (lf 11879702697) (lf 14564384981) (lf 3162439)) (node (lf 1269907) (lf 4094124061) (lf 59930162520133) (lf 10469769244)) (node (lf 52231030448159) (lf 56630151028807) (lf 7315693645) (lf 12214362166)) (node (lf 2066251531580122365960) (lf 5436465223) (lf 7248511036) (lf 15301804132))) (node (node (lf 1122439) (lf 3691405331) (lf 6241869853) (lf 3277139)) (node (lf 117108525670547) (lf 69823216672815) (lf 9003074083391570215076) (lf 125354929586206)) (node (lf 29140078370853) (lf 127008023109831) (lf 1958065) (lf 14362001475)) (node (lf 1044928033423917192) (lf 1712209) (lf 3326217) (lf 1044928033423917192))) (node (node (lf 9731907717) (lf 270246767524872212) (lf 53332690034719) (lf 3285391)) (node (lf 1499295) (lf 581699) (lf 9076870068535266164902) (lf 15435874339)) (node (lf 125905424130181) (lf 8560262138234951729288) (lf 2007251) (lf 117661166649416)) (node (lf 3288703013) (lf 6107603027) (lf 3260709) (lf 3288703013)))) (node (node (node (lf 286739) (lf 7449600047) (lf 9002984002601856041108) (lf 3211583)) (node (lf 927837191354310790) (lf 66524279119913) (lf 53332555735073) (lf 9664659472)) (node (lf 981886983952621714) (lf 125908377215173) (lf 128108474212521) (lf 12080144436)) (node (lf 96218610196615) (lf 6241755205) (lf 8523833435) (lf 15772336214))) (node (node (lf 10000343173) (lf 11879686313) (lf 1794139) (lf 3293511)) (node (lf 29139004465171) (lf 11658617006051033448476) (lf 59930430971941) (lf 15771861020)) (node (lf 999903581552459918) (lf 56630687948871) (lf 15906676941) (lf 117659958689846)) (node (lf 3837174995301750325256) (lf 7449731143) (lf 69827176546366) (lf 15436021862))) (node (node (lf 1630343) (lf 12148170899) (lf 6510321741) (lf 3318163)) (node (lf 14295474325) (lf 11732696719070832476190) (lf 61029808365607) (lf 10604183582)) (node (lf 55528894308389) (lf 8486466157489704943750) (lf 1712305) (lf 15301640259)) (node (lf 368675) (lf 53331750395921) (lf 3227925) (lf 368675))) (node (node (lf 13490004101) (lf 1098981675319574692) (lf 69825498701903) (lf 3187075)) (node (lf 1761463) (lf 1630403) (lf 57731273498697) (lf 1032227)) (node (lf 810742502202318980) (lf 745549) (lf 2023603) (lf 13422649416)) (node (lf 7315234853) (lf 6107586579) (lf 3227943) (lf 7315234853)))) (node (node (node (lf 1597573) (lf 16040452263) (lf 52232641470535) (lf 3326271)) (node (lf 792713258540826760) (lf 4228341787) (lf 53332622835744) (lf 92369446043676)) (node (lf 33537050976269) (lf 125907840311429) (lf 909419) (lf 117659824472116)) (node (lf 127004935774343) (lf 14027432133) (lf 8255283293) (lf 15435874400))) (node (node (lf 13221601413) (lf 11879653521) (lf 4501428942933745877018) (lf 3244363)) (node (lf 46731190509573) (lf 12685058205) (lf 468429893160960036) (lf 92369580261406)) (node (lf 1297054836638056464) (lf 98531217785703672605851654) (lf 69826438291503) (lf 12214689846)) (node (lf 128104447402149) (lf 7449731087) (lf 3187075) (lf 1032299))) (node (node (lf 40134925950983) (lf 33538661834773) (lf 6241755165) (lf 3228003)) (node (lf 99516339626117) (lf 12819292319) (lf 495453140528414758) (lf 12214255651)) (node (lf 88253503491431971867082756) (lf 468418346611163204) (lf 1007667) (lf 1925187)) (node (lf 1433773) (lf 14027448521) (lf 3178785) (lf 1433773))) (node (node (lf 13490266249) (lf 1098981675319459988) (lf 52232909938719) (lf 92368640737296)) (node (lf 14429708423) (lf 46734412161093) (lf 66527500738633) (lf 13087604776)) (node (lf 1368103) (lf 1679555) (lf 9224480056518695862450) (lf 117661971955796)) (node (lf 11611185293) (lf 14295916691) (lf 3195179) (lf 11611185293)))) (node (node (node (lf 1089541) (lf 26941189333009) (lf 6308945990) (lf 3227973)) (node (lf 3422724115) (lf 12819325083) (lf 106993846205060452603936802) (lf 13087506460)) (node (lf 990895282651873428) (lf 8412670170696942895236) (lf 1958123) (lf 12080472116)) (node (lf 1035923583082487942) (lf 15906480325) (lf 8188166236) (lf 1032288))) (node (node (lf 1105927) (lf 3691421747) (lf 1810525) (lf 3178833)) (node (lf 10182981046450943836164) (lf 34638576148511) (lf 9003074085041039229124) (lf 109961766567966)) (node (lf 319523) (lf 113812943986823) (lf 16040911023) (lf 13422362691)) (node (lf 128104447385737) (lf 14027448463) (lf 3293443) (lf 128104447385737))) (node (node (lf 9731907719) (lf 270246767524986916) (lf 121510666272924) (lf 3309933)) (node (lf 1302675) (lf 1548465) (lf 9076870068535266394310) (lf 14227767331)) (node (lf 95119098552453) (lf 128107668906183) (lf 67076786634802) (lf 1597560)) (node (lf 1925295) (lf 14027399313) (lf 3326241) (lf 1925295))) (node (node (lf 112710479126669) (lf 34088619008050) (lf 69825364353055) (lf 13087408144)) (node (lf 1220745) (lf 46734143692805) (lf 15638257893) (lf 11275075624)) (node (lf 30239321546759) (lf 1794255) (lf 16577781975) (lf 14227955796)) (node (lf 1433647) (lf 50583239802948) (lf 3326251) (lf 1433647))))) (node (node (node (node (lf 286725) (lf 3154436111) (lf 9003002018649834406084) (lf 3195197)) (node (lf 96217938927759) (lf 31339772813353) (lf 53332690051153) (lf 126453501706256)) (node (lf 102815008792731) (lf 97926681079912863791333380) (lf 128108608430249) (lf 11275272232)) (node (lf 88859811084653856798556166) (lf 5436448837) (lf 1040507) (lf 125358687682646))) (node (node (lf 4630683653) (lf 11879702673) (lf 14564384969) (lf 3211591)) (node (lf 1466515) (lf 4094074925) (lf 59930162520101) (lf 125354795368476)) (node (lf 52231030431759) (lf 56630687899719) (lf 7315693613) (lf 13087719478)) (node (lf 3837174995301750325284) (lf 6376005711) (lf 69827243532351) (lf 15301853284))) (node (node (lf 13355786375) (lf 92484965266054652776169490) (lf 53332555767885) (lf 3211615)) (node (lf 117110136283283) (lf 69823216672799) (lf 9003074085041038983332) (lf 126454441230366)) (node (lf 24741763391493) (lf 127008023044231) (lf 1941681) (lf 14362894422)) (node (lf 1044931881915957384) (lf 53331750412361) (lf 3178765) (lf 1044931881915957384))) (node (node (lf 92918464454789) (lf 103915996995749) (lf 53332690001999) (lf 3309935)) (node (lf 1761439) (lf 680003) (lf 9076870067985174806694) (lf 876579)) (node (lf 99517413499013) (lf 8560262142083443769480) (lf 2007219) (lf 13422559304)) (node (lf 4094042157) (lf 5704933395) (lf 3309861) (lf 4094042157)))) (node (node (node (lf 9518817198302440767492) (lf 4058562945784431820814) (lf 9003002017000365523092) (lf 3244351)) (node (lf 1187857) (lf 4228358203) (lf 53332622934096) (lf 9664708624)) (node (lf 1286173) (lf 117111478853765) (lf 15638012073) (lf 13087703092)) (node (lf 127005338443943) (lf 7315497029) (lf 8523833403) (lf 14362280022))) (node (node (lf 11074084997) (lf 11879686289) (lf 6376104027) (lf 3342663)) (node (lf 46731190509587) (lf 12685107381) (lf 59930162274341) (lf 10469965852)) (node (lf 53328528793629) (lf 47834057990151) (lf 15906676909) (lf 12214599734)) (node (lf 3837174995301750308872) (lf 5302181903) (lf 69827176415294) (lf 15436071014))) (node (node (lf 13356032135) (lf 12550856883) (lf 6510321693) (lf 3342687)) (node (lf 12147925125) (lf 12819325111) (lf 56631493189671) (lf 10604232734)) (node (lf 55528088969221) (lf 1646665) (lf 1071986469257216176) (lf 15302418532)) (node (lf 483373) (lf 53331750363153) (lf 3277077) (lf 483373))) (node (node (lf 110512261111941) (lf 1098981675319574676) (lf 53332689936415) (lf 3219847)) (node (lf 12282224787) (lf 1728707) (lf 57731273498665) (lf 98967321215016)) (node (lf 1026919682631073957) (lf 745551) (lf 1859795) (lf 15772221512)) (node (lf 7315365933) (lf 102157552558725185994768402) (lf 3309863) (lf 7315365933)))) (node (node (node (lf 1597575) (lf 16040583343) (lf 51682885648454) (lf 3350935)) (node (lf 936845489248256140) (lf 8254906427) (lf 53332488618016) (lf 98966515908636)) (node (lf 3394471143134332141580) (lf 125908377182341) (lf 876643) (lf 12080382004)) (node (lf 127005875364007) (lf 14832771277) (lf 8255283261) (lf 876640))) (node (node (lf 11074183301) (lf 1450153) (lf 14967087323) (lf 3260747)) (node (lf 46732801187861) (lf 12684992669) (lf 486445941139210276) (lf 98966650126366)) (node (lf 1297089471455674396) (lf 98531217821735768159698950) (lf 13503516619794991923246) (lf 15772074038)) (node (lf 128104984289447) (lf 4058707078566841466894) (lf 3195139) (lf 1925246))) (node (node (lf 40134925950981) (lf 29140480991253) (lf 121510733455517) (lf 3309923)) (node (lf 117108525670533) (lf 12819226783) (lf 468430992672604198) (lf 548899)) (node (lf 88255274378863047984037892) (lf 468414498119122952) (lf 811091) (lf 1597547)) (node (lf 1532077) (lf 14027448465) (lf 3211553) (lf 1532077))) (node (node (lf 9887797121271134789636) (lf 1499191) (lf 69825364418639) (lf 98965710602256)) (node (lf 14429905055) (lf 55530505183301) (lf 66527500738601) (lf 109962437656616)) (node (lf 30239724216359) (lf 1794253) (lf 16443547861) (lf 14227865684)) (node (lf 15906218149) (lf 14698602707) (lf 3244331) (lf 15906218149)))) (node (node (node (lf 1409359877) (lf 26941055115281) (lf 14564384967) (lf 3260741)) (node (lf 5570207763) (lf 9224227824150620029082) (lf 15504023779) (lf 109961632350236)) (node (lf 990895282651824268) (lf 8412670172895966150788) (lf 1925347) (lf 15772057652)) (node (lf 1035927981531652230) (lf 13758931085) (lf 8188166204) (lf 126459138850916))) (node (node (lf 4764803079) (lf 3959857203) (lf 53332555817045) (lf 3211601)) (node (lf 10537312403) (lf 69823216705591) (lf 9003074085041039229092) (lf 116558836432926)) (node (lf 417827) (lf 127008023060679) (lf 1076488969238724782) (lf 13423370312)) (node (lf 792726454291169416) (lf 16040714439) (lf 3326211) (lf 792726454291169416))) (node (node (lf 11342520455) (lf 270246767524986900) (lf 1826911) (lf 3342701)) (node (lf 1499283) (lf 12752224432) (lf 9076870068535266394278) (lf 14362001443)) (node (lf 125905692598437) (lf 8560262142083443769540) (lf 2023669) (lf 1032259)) (node (lf 1925307) (lf 941365585509941392) (lf 3178789) (lf 1925307))) (node (node (lf 95118293049477) (lf 30790016974886) (lf 105785658228184424664121374) (lf 109960827043856)) (node (lf 1777801) (lf 55530236715013) (lf 128108608659657) (lf 125355600674856)) (node (lf 56628540153895) (lf 1925327) (lf 16577781943) (lf 15772319828)) (node (lf 3288719399) (lf 50583239802900) (lf 3178801) (lf 3288719399))))) (node (node (node (node (lf 155655) (lf 7449468967) (lf 8117540287063797563540) (lf 3244349)) (node (lf 113810124972175) (lf 66524279136309) (lf 53332690051105) (lf 9664552976)) (node (lf 120407194837147) (lf 97926681115943859833552900) (lf 15638241481) (lf 11275321384)) (node (lf 88859811120685952352403462) (lf 6241787981) (lf 1007707) (lf 126458199326806))) (node (node (lf 4630814725) (lf 1450159) (lf 14564368585) (lf 3227975)) (node (lf 1728659) (lf 4094074909) (lf 55531981545509) (lf 126454307012636)) (node (lf 279240771163602958) (lf 47833655336967) (lf 7315497005) (lf 109963377180726)) (node (lf 3837138962656239321096) (lf 7449747535) (lf 69826438225983) (lf 15435915366))) (node (node (lf 11208351879) (lf 12282405043) (lf 6510321749) (lf 3277151)) (node (lf 10537312389) (lf 69823216607263) (lf 1892455) (lf 10604077086)) (node (lf 55528357437477) (lf 7896134315035445444742) (lf 1908945) (lf 786499)) (node (lf 1044931881915941000) (lf 53331750412305) (lf 3244301) (lf 1044931881915941000))) (node (node (lf 110510650499205) (lf 99517816152213) (lf 69825498701911) (lf 3342703)) (node (lf 1499271) (lf 811075) (lf 1908841) (lf 1925155)) (node (lf 125906229502117) (lf 8560262142083443753096) (lf 2023651) (lf 125357748158536)) (node (lf 7315267629) (lf 6107619411) (lf 3326245) (lf 7315267629)))) (node (node (node (lf 1106053) (lf 11879702695) (lf 9003002018649834291348) (lf 3277119)) (node (lf 26940249612297) (lf 4094124083) (lf 436900847076114464) (lf 86871887822876)) (node (lf 33537319477275) (lf 125907571875973) (lf 1925227) (lf 109963242962996)) (node (lf 100616656707719) (lf 5167947789) (lf 16846119099) (lf 14362329174))) (node (node (lf 13221568645) (lf 1450157) (lf 6376087635) (lf 3162443)) (node (lf 46732801122323) (lf 12685107357) (lf 486445941139456068) (lf 10470015004)) (node (lf 53328528793617) (lf 56630687883271) (lf 1957999) (lf 125356540198966)) (node (lf 97318121824421) (lf 7449862223) (lf 69826371108926) (lf 983147))) (node (node (lf 1122313) (lf 1482805) (lf 6241820749) (lf 3162467)) (node (lf 14295408773) (lf 12819325087) (lf 61029808136231) (lf 11274616867)) (node (lf 55528894341157) (lf 40136939708425) (lf 1007715) (lf 15435874371)) (node (lf 385059) (lf 12396576851988690042896) (lf 3326229) (lf 385059))) (node (node (lf 11342585993) (lf 1098977826827436180) (lf 69825498701855) (lf 85771570872336)) (node (lf 14429905043) (lf 1859779) (lf 66527500755017) (lf 100066832859176)) (node (lf 1026915284316102788) (lf 876635) (lf 1859763) (lf 13422755912)) (node (lf 11879686309) (lf 14430150867) (lf 3326247) (lf 11879686309)))) (node (node (node (lf 1597587) (lf 8781505959783715618958) (lf 6308946002) (lf 3178821)) (node (lf 936845489248256136) (lf 12685107355) (lf 1859683) (lf 100066027552796)) (node (lf 846763051944411276) (lf 7822338331541218279556) (lf 1007723) (lf 125356405981236)) (node (lf 127005875298439) (lf 15906513101) (lf 8255152189) (lf 1925216))) (node (node (lf 13221666949) (lf 1450129) (lf 16846135515) (lf 3293515)) (node (lf 46732801122309) (lf 851282596235411612) (lf 125909316706469) (lf 100066161770526)) (node (lf 1297089471455658000) (lf 118211393167559) (lf 13503584176538449985582) (lf 12214796342)) (node (lf 97318121808009) (lf 14027448519) (lf 3227907) (lf 1032312))) (node (node (lf 40134926016521) (lf 33538930286613) (lf 121510330736797) (lf 3342691)) (node (lf 117110136348821) (lf 1564861) (lf 495453140528185382) (lf 1597475)) (node (lf 88255274414894044026257412) (lf 468418346611163144) (lf 811059) (lf 1925315)) (node (lf 1925293) (lf 14027432137) (lf 3244321) (lf 1925293))) (node (node (lf 86321394720901) (lf 34638307680295) (lf 52232641437727) (lf 100065222246416)) (node (lf 14429905031) (lf 42336097181701) (lf 57731139051561) (lf 116559507521576)) (node (lf 25841275035655) (lf 1925325) (lf 16443547829) (lf 125358553464916)) (node (lf 15906349229) (lf 1744981) (lf 3260715) (lf 15906349229)))) (node (node (node (lf 2483101701) (lf 1369121227842879504) (lf 9076798002144061571270) (lf 3293509)) (node (lf 1220755) (lf 1548349) (lf 1053968771944571074) (lf 116558702215196)) (node (lf 1302559) (lf 1630279) (lf 2056427) (lf 12080578612)) (node (lf 1384489) (lf 14832738445) (lf 8188035132) (lf 15301697636))) (node (node (lf 4764852231) (lf 3557187603) (lf 6510321755) (lf 3293521)) (node (lf 12147925139) (lf 69823216705567) (lf 8707908163813707907236) (lf 117658348077086)) (node (lf 811043) (lf 118210990497927) (lf 16040960209) (lf 14227767363)) (node (lf 1044931881915957412) (lf 13893165199) (lf 3350935) (lf 1044931881915957412))) (node (node (lf 13490004103) (lf 252230719546621972) (lf 53332690034775) (lf 3211631)) (node (lf 1761427) (lf 1597507) (lf 8781695141208057757862) (lf 786467)) (node (lf 99517145063557) (lf 7969930299079227113608) (lf 2056437) (lf 1597566)) (node (lf 128655344124076) (lf 1728595) (lf 3195173) (lf 128655344124076))) (node (node (lf 112710479093893) (lf 34088619008038) (lf 105785658223678075989245982) (lf 116557896908816)) (node (lf 14496727176) (lf 55531042086981) (lf 128108608659625) (lf 126455112319016)) (node (lf 56627600613383) (lf 1794243) (lf 16577650871) (lf 14228062292)) (node (lf 4228259887) (lf 46734747664404) (lf 3260721) (lf 4228259887))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10523dcc3250829 0x9ca3ddc32b08ca 0x57c134c2690aca 0x16142d640d381a6) (w 0x105a3dec2c504e7 0x7cc08b47bf87c2 0x15441fd47c183e2 0x15442d647c38b36)) (q (w 0x15dc2bc831c8f8b 0x1f26159826c8f8f 0x1ef23e5c3250835 0x158426247cd88de) (w 0x5d413c44bf897e 0x17d40aa81d10586 0x16dc2d985b90bba 0x1372262c00d0b62))) (q (q (w 0x42a3e7c56b0ade 0x1f4608c811d052e 0x1f4e2d6855304f5 0x101a3eac559082d) (w 0x9ea203c40f0ac6 0xf841fe440f8476 0x1f662c2859e8faf 0x1f6e06d80e10031)) (q (w 0x105a3eec3e10831 0x1f861f087df88f2 0x102a3f1c55d04d9 0x77a3f2c0d9061a) (w 0x1342167c2cf05aa 0x109c3bf42d58932 0x109c38847e78ede 0x34420447e98e1e)))) (q (q (q (w 0x1fb61f084148fd7 0x1dd23f7c66d0c61 0x1e0a3f8c765084e 0x12ca3f9c765084a) (w 0x142c25d47f58aaa 0x1fe6143825e8fef 0x16a23fdc33d09c1 0x1ffe20a87fd8aa2)) (q (w 0x77a3f5c5790fd5 0x20060ac81610f42 0x200e39384270e51 0x1a7a402c4e90f21) (w 0x77a403c69501a2 0x81413c48098456 0xc2420342058412 0x1fe611d87f88413))) (q (q (w 0x202e37b80d10dd9 0x20363b080d10e1d 0x203e39080d10f01 0xdc42fc864b0c6d) (w 0xecc3ff481183a2 0xcfc00c43ad875a 0x1ffe0ac82688767 0x17ee0e885bf0bf5)) (q (w 0x12ca409c3ef0811 0x32c38848158aae 0x9b2403c8070192 0x20662bc8817848e) (w 0x206e1b1839306c9 0x1e323adc75b0031 0x103240ec76f084a 0xbac1d9481f8ae2))))) (q (q (q (q (w 0x208611a81c68767 0x742411c58b0b59 0x5640e345f98bf2 0x32407f48258456) (w 0x1ae635c8018904f 0x394074882981be 0x1d143ed86be9057 0x37400c47db9056)) (q (w 0x8d40e2482d81ce 0x20b439c482f8a1a 0x11342cf48318ebe 0x82622b82089067) (w 0x167a41ac04f01fd 0x31c07f48378876 0x163e2c785729073 0x197a41dc2a704b5))) (q (q (w 0x14d441ec3710fde 0x210633485b6907f 0x18ca421c00d0bea 0x21061b8800d1082) (w 0x18ca422c23b04b5 0x153c25848478cd2 0x212e23384149093 0x9b2426c24903bd)) (q (w 0x8ec13c484f853e 0x214e0a584b290a3 0x12ba2dec5bf0b79 0x6922dfc3fb0aaa) (w 0x16142cd48558296 0x112405a83fc90af 0x216e17c83fa90b3 0x16de2dc85b70019)))) (q (q (q (w 0x16e612f855907f9 0x163a42ec29f0b3d 0xe342cd458f87ea 0xc6e01c831a90bf) (w 0x77a430c24704d5 0xbec3b34863831a 0x210c0e848658602 0x219e0b388609087)) (q (w 0x166a2fac5f503a1 0xdc2434c3fd0aa2 0xab40ef46338c66 0x21b62a8859e90d7) (w 0x7c4136486f87f6 0x21ce2a985ac90e3 0x16c62d985b10019 0x12422d9c29f05b9))) (q (q (w 0xf8442548758892 0x21e6224869690ef 0x130243dc23b04f9 0x40c08d487d862a) (w 0x21fe2a9859e8207 0x2a4206488184ba 0x1be423387069107 0x221e083811a910b)) (q (w 0xa9c444c0b504b9 0x223609684909117 0x11fc1b887ef0c89 0x22610880888fdf) (w 0x1052447c07301fd 0xac443548918aa2 0x1134098849090d7 0x225617884069127)))))) (q (q (q (q (q (w 0x167a44bc3ef0815 0x155c258489988a2 0x11443eb489b84be 0x227e108808a913b) (w 0x13420f7c1ef02dd 0x25a450c4190aaa 0x11441fe48a3810a 0xabc15a81de914b)) (q (w 0x229e17884c2855f 0x226230cc66d0c31 0x5bc13548998b0a 0x2042454c1d50492) (w 0x1352455c5310a66 0xb413748ad8aaa 0x1ef2457c0cd01fe 0x126426a48b188f2))) (q (q (w 0x22d619284189167 0xa0c10780e70335 0x22e60358838916f 0x22ee297831f09c9) (w 0xa0a45ec2b904e5 0x22b420c48bf832a 0xa76082829c9183 0xae015802d04d1)) (q (w 0x1da2461c52f09b5 0x1cd2462c4f909e2 0x1b2a463c7b10512 0x1d1441648c98fc2) (w 0x344205482d81d6 0x228e16d88a29197 0x1f62466c8af02dd 0x15bc13548cf8876)))) (q (q (q (w 0x15bc13748d18ac2 0xfbc46548d38ac2 0x16f400648d58af2 0x13ec2bd84e08b7b) (w 0x15c1ac48d7893a 0x236e3ec87b691b3 0x9ba46ec2f90801 0xa0a46fc57702d2)) (q (w 0x126426948e18426 0x22fe2be88be91c7 0x3e2438c87104dd 0x47207cc011001e) (w 0xc9445948e58062 0x102c185816e91cf 0xc7c46148e984de 0x23ae05a88a49187))) (q (q (w 0x2262476c49d09b5 0xbc20548ef853e 0x33c479c0ff11e3 0x1c2247ac5690aba) (w 0x1cda47bc71f0512 0x23dc47cc28b050a 0x23ee2c285aa91ef 0xc141b888470c35)) (q (w 0xc40f9816e908f 0x227e023889e91fb 0x1642023c0470111 0x146c29e40898a3e) (w 0xd2e175834a8a3f 0x127a1a4c2eb0691 0xbac1a3449f85de 0xc76174831c868f))))) (q (q (q (q (w 0xc5a29ec2e90f8d 0xba418c431785d2 0xc6e174831a8633 0x1f222c8c42311a9) (w 0x144429447c78192 0x1f262b587e28a53 0x6120c3c13b030d 0x4f412241858276)) (q (w 0xfb617283ec848b 0xc12183c2e1060d 0xb8c198430585c2 0xcd617183348663) (w 0x54a199c2e30665 0x144c29b41538272 0xc0e17083028a6f 0x126a29ac5130a69))) (q (q (w 0x4e40aa449b8a2a 0x55e09c815682ab 0x232a3f1c57510f9 0x13ac473487d8af2) (w 0xeb623a83ac9197 0x22aa46ac44d1119 0x4e426248ab8a26 0x16ee2dd800c898b)) (q (w 0x742006c5b50019 0x17cc0e845b58be2 0x7462fb81d08be3 0xdc2122c6010489) (w 0x18c41b845f38c5e 0x180631a83708bef 0xdc2317c63706e1 0x19041f643718c72)))) (q (q (q (w 0xfb632183ec8c63 0x126a31ac6530935 0x194424d46378cae 0x190632a849a8c73) (w 0x188a24dc64f0935 0x19ac2da46238cd6 0x17ce33585f28b6b 0x177a24dc66b0935)) (q (w 0x19b430245df8cda 0x36336800c8c0b 0x17da2f8c66d0be1 0x19b431c45f78cda) (w 0x172e33485ca8c73 0x17aa2f0c6690bc1 0x19a430d45eb8cd2 0x189e33486268c37))) (q (q (w 0x18d2318c6690c61 0x198c2f146358cd2 0x1876331861c8bc7 0x18a22ffc6630bfd) (w 0x198c0e846298cc6 0x1806331860083a3 0x187a2ecc64b0bb1 0x192c315461f8c96)) (q (w 0x18fe325863e8c57 0x16ea321c64b0c91 0x192c31745bb8c96 0x184e30a86128c5f) (w 0x17422f3c6150bcd 0x18542f745d18c2a 0x170e30a85c28bdf 0x176a2e7c6150b9d))))))) (q (q (q (q (q (q (w 0x185412245db8c2a 0x18563ab8018848b 0x621bcc3790031 0xba400c42ed85da) (w 0x192636b801885d3 0x62325c7550031 0xbac00c42df85be 0xbbe177801885d7)) (q (w 0x621b9c3730031 0x1bcc00c437f86fe 0x19463a680188c9f 0x62329c73d0031) (w 0x1d7c00c46558e82 0x198e3a280188caf 0x62334c7250031 0x1d2400c466b8ea2))) (q (q (w 0x1b5e38680188cdb 0x6233dc67b0031 0x5c1c140198d36 0x4e0098382802f) (w 0x18da00ac0150705 0x4fc3204383827e 0x126e09f849a8c6f 0x18d231cc13f0c71)) (q (w 0x52c44d4635827e 0x168c29084c28c83 0x101c205843b0ada 0x52c25a469b8aea) (w 0x52c40a825a8de7 0x13e427a87668e1b 0x21c4016816e8e4b 0x5c3ad473d84de)))) (q (q (q (w 0x1d063d88013002a 0x1d1607380dd05d1 0x1d2607380dd0eb5 0x6443a6c57d09c1) (w 0x1d56143840e8ea3 0x8ec12e4757858a 0x9ba40ac2870ebf 0x193a44dc1610496)) (q (w 0x2042473c0c1019e 0x12cc28881e7071a 0xc9c2db48ff8962 0x240620b841b07d2) (w 0x240e3d282f90ee1 0x39c3a282eb06c5 0x57c137474581ba 0x1dc427987a4920b))) (q (q (w 0x1b0c27986ba920f 0x1cbc27987269213 0x1ddc27987609217 0x1c3c2798716921b) (w 0x39c06e864e921f 0x39c06e86d69223 0x24560c884dc9227 0x9aa48bc2f10819)) (q (w 0x22a41248919806a 0x9a447e811c9153 0x12c42a7859a9237 0xf941f18840923b) (w 0x9a40a084b29083 0x10041fd80a90aaa 0x5e40bf8842923f 0x924454826c9087))))) (q (q (q (q (w 0x8b411281de9153 0x8b615c82dc844b 0x1242411c4611045 0x4e40d2492188c6) (w 0xe3420049238276 0x249e121827a924b 0xfea494c0a907fd 0x1184248492b887a)) (q (w 0x61c0d2492d887a 0x1ce416986cc925f 0x10f621e89209263 0x156a499c55904f5) (w 0x5f426a49358946 0xb1423785ae926f 0x24e603b80988b5f 0x9f249dc55304f1))) (q (q (w 0x5432b493d82f6 0x26249fc7b50026 0x16b2033c07700ce 0x12c43704941857e) (w 0x16724a1c139027e 0xaaa4a2c5110a2e 0x74430746038c06 0x166a307c28d0596)) (q (w 0x16242cf49478a2e 0x1f924a5c2a31293 0x8042d547e58af2 0xb841fd494d83fe) (w 0x240c1fd494f85ca 0x7f449d894c92a3 0x16d42fe493b83fe 0x9425a45fd843e)))) (q (q (q (w 0x25562f9863a92a7 0xcf420f4957879e 0x16f431049598af6 0x256e17080250606) (w 0x9e24aec5150961 0x14444a3495f83fe 0x4ec09c81a8928f 0x258e0f285a292c3)) (q (w 0x16fe29182ff0b7d 0x259610081fd11c5 0xb2a4b3c4990961 0x12642574295852a) (w 0x254e0a6895292d3 0x25ae1b6836b079d 0x25b61c583910969 0x25be28b85130b51))) (q (q (w 0x12d24b8c33d09b5 0xe9c2d449738a4a 0x25724bac46b0926 0x7942ce495d8a22) (w 0x12942ad49778a4a 0xba22c9c593094b 0x21244bb49798072 0x8c0d448498a4a)) (q (w 0x5c00a865092ef 0x79c4b1497b8026 0x25f6237827292c7 0x25fe1f780d70819) (w 0x1a324c0c2b90b59 0x125c2594983846e 0x102c1cc845a892f 0xe141c487c2930b)))))) (q (q (q (q (q (w 0x18bc32d8528930f 0x14d24c5c1ed1313 0x65426e498d8cce 0x54331498f8a76) (w 0x26463c580170026 0x23a24c9c3990239 0x15e412580c510e2 0xf8c1fd48e98fca)) (q (w 0xacc06b8816932b 0xfbc4ac49978af2 0xcf41b249998842 0xe6418c499b8a02) (w 0x3144cec4090816 0x12a42cd40c58022 0x11bc248499f87f6 0xe6400983189343))) (q (q (w 0x18ba4d1c4090816 0x24aa4d2c46b08c2 0x5c49f492b87c6 0x89c0ef493f8f6a) (w 0xa7c43749a7845e 0x1a2248fc91f1353 0x161c2cd49ab846e 0x206c18e8362935b)) (q (w 0x136c1098198863b 0x147424f481b89c2 0xd94017835c893f 0x246648c826c86cb) (w 0x16a24d7c17d0349 0x1ec08e49b18b0a 0x8a404280949367 0x54e2f381528453)))) (q (q (q (w 0x26d617a8523095d 0xcc24dbc94f0e7d 0x187c32d49b98082 0x944ddc529060a) (w 0x9f24dec3fd03da 0xe8c26849bf8306 0xa404a49c1874e 0x11b42494029812e)) (q (w 0x270e29085a2812b 0x1aca4e2c0a30215 0x34413649c788d2 0x16d432c85289393) (w 0x1f1c22686929397 0x3fa4e6c55d0ad6 0x33407f49cf80e2 0x38432749d180d6))) (q (q (w 0xa1c37749d381b6 0xbe41aa49d58e0a 0x276622687d893af 0xa1c38249db854e) (w 0x277448886ee93bb 0x10ec24749df819e 0x101c23483cd025e 0xbc35986f50ce6)) (q (w 0x38c37c806b00c6 0xa1c37780eb1222 0x1c144ef80ff0df6 0x277e06f864e891f) (w 0x12424f0c46f11a9 0x38c35949e3888e 0x279607586f908d2 0x278a4e3c9c70df1))))) (q (q (q (q (w 0x123c37b86fb13ca 0x279e03180fe891f 0x4bc3498673018e 0x244407186b3025a) (w 0x1242247c6fb091e 0x17c17649e9910a 0x123e24789d493d7 0x1f1c3e0857702dd)) (q (w 0x9a4327824b0146 0x209c15980430056 0x123c37687c18192 0x27b6031864e93ab) (w 0x27be07f80db01c2 0x27bc06680bf0c9d 0x4c4359867301c2 0x11a43df49ef825a))) (q (q (w 0x27ce14f89c293e3 0x5a42b78269097a 0x1bfa4fac57711be 0x27d24fbc6f509de) (w 0x37c4e349f5819a 0x11bc43a49c781b6 0x1c1c4f480e50d66 0x1a4c4f786f70892)) (q (w 0x1bec24786ed13aa 0xe425c816e93ab 0x3fc021864e8973 0x15c41f988af13d3) (w 0x5ba4fcc57901a2 0x9bc4388573096e 0x27ee3e586fe896f 0x1be435984e108d2)))) (q (q (q (w 0x3a4070804b0092 0x27fe02180fe93fb 0x34425b824b13d1 0xe6422d84370af2) (w 0x27e43f587c110fa 0x12de24786ed13aa 0x21f425b802f01fd 0x1bb44ea80d113f2)) (q (w 0x271c24844b7891e 0x3fc4f780430c9e 0x10ec01c87c10d26 0x15ac43e87eb04de) (w 0x34437d84b70ad2 0x123c37689d50af2 0x109444286fa891f 0x16144cf44b7891e))) (q (q (w 0x267e46984c08f83 0x109c37b84b70f7d 0x12de24784250df2 0x271e2d886170609) (w 0x1242438c87102dd 0x1f6438349d5825e 0x16342d649e9853e 0x1a4c226848c93df)) (q (w 0x28062bc826c93f3 0x276c376880b1031 0xb7240cc3f705ae 0x1614226881910ba) (w 0xf3433982370e0e 0x3f449c89109033 0x8dc40c869310bb 0x20661e183cd0ce6)))))))) (q (q (q (q (q (q (q (w 0xa0a501c8bd0e0d 0x151c2a082110f9e 0xb7442e8093055e 0x4bc339823700ee) (w 0x244407186b30926 0x280c4fd870301fa 0x1be440c89f91032 0x123c25b86f50852)) (q (w 0x22b43dc448f8df6 0x123c2be89fa9033 0x3ac25b86f50df2 0x217614f87d8891f) (w 0x123e37d89e5091d 0x11bc456c0e50d65 0x27e622387d893cb 0x1bec38389e51109))) (q (q (w 0x1a4c22689e893cb 0x21724f4c6fb0566 0x277437649fb889a 0x123c37789e913bb) (w 0x280e45e82dc93d3 0xf343398a05846e 0x1bd438386fb091a 0x27964f489e5096e)) (q (w 0x103432784b913f9 0x9b42b785710496 0x15e413481f30062 0x1a4c37b880b023a) (w 0x10ec127844d088e 0x1bec4f286f5139a 0x1bbc4ee89e9096e 0x127425e448f891e)))) (q (q (q (w 0x202e10a88e0896f 0xed2470c0490335 0xfbc20243ad875a 0x273617c84b2876b) (w 0x2776216842f07f9 0x253a4f2c0691071 0x92c4bc494f888e 0xb7a4f4c26904da)) (q (w 0x1d72050c0cf0142 0x16143ae49fd9096 0x8ec17382e50ab6 0x108c20c8742940f) (w 0x282e234888c9413 0x283617282e30831 0x9a219cc33909b5 0x15ec4b84a0f82c2))) (q (q (w 0xd5427c86f092e3 0xb84171804f00d2 0x284e0d784dc9423 0x226a50aca0d0e85) (w 0xacc0844a178aee 0x10ec4db4109852e 0x26de508873a852f 0x1d1c508c3cd06b1)) (q (w 0x19e439d86f109f2 0x13c031806b00d2 0x28343a1842301fe 0x28417080a305be) (w 0x7d40b54297852e 0x1a6e185869a8cf3 0x282250cc9fd0e85 0x1d1a504c2e505c6))))) (q (q (q (q (w 0x282439f8a1b929e 0x13cc41a8354943b 0xfbc20485750e96 0xb841718a0d0e86) (w 0x28c16f4a0d8142 0x101c506873b061a 0x3fa050ca1d0142 0xb7c4db82df00d6)) (q (w 0x24a450e80ff0146 0xb8417280a10e7e 0xc2c20540a1852e 0x10241cc840a852f) (w 0x24a64c284088733 0x1d624c2c06901fd 0xfec39f40a18142 0x283611d855a936f))) (q (q (w 0x71250fc30b0975 0xb8c4fe4a2180ba 0x15d414b49fd85ca 0x288e16782dc852f) (w 0x972512c0e90e85 0x27f45124a27854e 0x109c44740a18142 0x27f61a08362911f)) (q (w 0x289611d8287144d 0x1d1a513c2b3141d 0xc2c20340a18142 0xfcc14b4a2981a2) (w 0xf6403d80989457 0xf662e5860680f7 0xf4c283830b06b9 0xb143ed4a2d866e)))) (q (q (q (w 0x3a406f82de945f 0x28ce50387229463 0x28c62c883151461 0xbc18c805f05bd) (w 0x164406f8a3101fe 0x3442bc83ef0732 0x1d1c17282e31432 0x2826519870b1412)) (q (w 0x28ce02e806905bd 0xdec21a8349083d 0x3fa1a4c39908b6 0x28244db437b8846) (w 0x282617082e50876 0x285251ac0c90235 0x1cec03980ff084a 0x1d64507874b09e6))) (q (q (w 0xb9406889b6946f 0x113451b89b785c2 0x1d1c0508a350d32 0x226c51940a19412) (w 0x28ce0b08577038e 0x1d3c039818d105d 0x1d2c27984e90e76 0x1a6422689b71466)) (q (w 0x28443582b30442 0x139c3ac87470ea6 0x1a662138a288143 0x253c39d874b0e7e) (w 0x28437884f909ea 0x28650487590e8e 0xb8c1728a311431 0x111c1fd474f8e8e)))))) (q (q (q (q (q (w 0x15c450e87ea929f 0x15e40688a0904de 0xb8417384b30282 0x286c39f874f0e96) (w 0x8dc04c40a18142 0x284503870a8e97 0x108c40940a18e46 0xc2c1da472381a2)) (q (w 0x1d3e07580a0876b 0x15b426086790975 0x1d3c50a46798ac6 0x1fae0608a2a8e9f) (w 0x9ba409c073105d 0x9ba417c0d10af2 0x9ba4dbc2470aee 0x281e2bb8161017e))) (q (q (w 0x1342504c1f302d5 0x5844db4a1589de 0x28663ea827c936f 0x286e05f80cd0ca9) (w 0x2f605e80c70ca9 0x28760b0824904d5 0x712404c2211011 0xa0a111c18d0446)) (q (w 0x15ec1a34a298afa 0xdc2515c4dd09be 0x2042518c391085a 0x5aa519c2bd0586) (w 0x12743a84a358072 0x2bc05b85bc946f 0x21be223886e9473 0x167401185bd1461)))) (q (q (q (w 0x28ee12d859f04ba 0x20ca1dac5750769 0xa942cf4833854e 0x28fe21380fe947b) (w 0xf34520c12f0925 0x28de27f8a369487 0xe442c981eb1395 0x5522c9c59f0b3a)) (q (w 0x17d42dd85e1127a 0x7ac2d149cb8bf2 0x1062522c2a504b6 0xcca523c27d0082) (w 0x92c3244a498746 0x1a444d86489497 0x27c324489b80ba 0x33446f4a4d84da))) (q (q (w 0x39c06e8649149f 0x21f436d4a51848e 0x4e425982f105f2 0x233c2064a53827e) (w 0x15e4068826d053e 0x15e406c890494ab 0x4fc09c89cc81b3 0x273648c8a4c920b)) (q (w 0x293607380dd0c91 0x295e05f80cd0c91 0x1a443ec844d0dbd 0x9b414f86eb0566) (w 0x1f9252cc2470aba 0x1f8436d8a5b884e 0x297609d88cb0db2 0x1baa52fc7bf0db5))))) (q (q (q (q (w 0xa0c0ca86e314ba 0x3ac36e824705a2 0x294437080e30d62 0x1baa528ca59149a) (w 0x1ac452883df0fbe 0x1f7e07586dd01c6 0x15f40ca82d10505 0x1f7c0668a4c94a3)) (q (w 0x29662c286ea8fbf 0x1b742bc846914bd 0x39c07589cd0d62 0x21ac36f824701c6) (w 0x22323efc7df0dce 0x25f435849cd8892 0x223252ec2b905a6 0x297e224888d88de))) (q (q (w 0x9ba3fec7fd082d 0x4ec13e4a618ae2 0x108414b4a63827a 0x170c02c4a6587de) (w 0x9b40ac884c8b87 0xd4a426c6e704d2 0x10ec2464a67871a 0x180630083ec94d3)) (q (w 0xc5a535c159037d 0xf842ad439b8736 0x29be09f813d14db 0x29c62c284670b51) (w 0x1922539c4470fad 0x192253ac0df00d2 0x295c06f841d130a 0x13cc48f4a77868a)))) (q (q (q (w 0xa245314a7985f2 0x1ba453dc7df0da6 0x29de53b86cf14fb 0x12f4260852b062d) (w 0x13fc24e816113ea 0x241422386e10aee 0x1b8253fc34d0db6 0x294c21a845b144e)) (q (w 0x34421187230732 0x29f43678a7f0af2 0x1b8427f89f4944f 0x192436d8905088e) (w 0x107c07480df0846 0x29dc53e86cf144e 0x226a4fac6df0af6 0x71c0c9889b94ae))) (q (q (w 0x8d446b857702c2 0x27d427384f30dc2 0x29dc3748a7d0d9e 0x37c4e8864893eb) (w 0x27d436c842501d2 0x9b40748a5693eb 0x136c270821310d6 0x15c42b1857b0dce)) (q (w 0x140419e89f50ada 0x29f40b086ce944f 0x1b8445280a904de 0x1f1c348845114f2) (w 0x1b6c51386d90dd2 0x158c2b883df07de 0x28740ef49f593ea 0x6342968a2790d6))))))) (q (q (q (q (q (q (w 0x12740b081bf097a 0x1b8436782350aee 0x1b9c27384f309f2 0x6345134a538dd2) (w 0x1b9c11a852d037e 0x12742bb8161097a 0xac5254a2789fe 0x64c0c6886b04d6)) (q (w 0x292e37381bf038e 0x1b4a52bc0d1111d 0x29f63ef8a7794c6 0x32436d889d0d21) (w 0x29ba53fc0a901a2 0xfcc4744a8194b2 0x1b9c435884c91d3 0x1f7c36982890d9e))) (q (q (w 0xedc515484d8dd2 0x29543754a2b89be 0x28843e7864907e6 0x57c426818d0a76) (w 0x1b6c17885791496 0x4fc09c89050966 0x1b84281823514a6 0x29f414486cf144e)) (q (w 0x29fc37487df0da6 0x1ac2324c9f50dba 0x21ac37588b11446 0x1b7437382350446) (w 0x1414039882513ea 0xa2436786490db2 0x1ba43ef86d314fa 0x15dc1568a1c8c93)))) (q (q (q (w 0x15dc02e889a8fbf 0x1f7c4048509038e 0x1b3a373c6e702c2 0x1b9e37486e714f6) (w 0x17dc2c383e30ab5 0x1b6c17c83310c4a 0x2409e84110b22 0x250c29186e50daa)) (q (w 0xeac09c84b305e2 0x13a409f84d509a6 0x192437186e70dc2 0x14da004c13b0dd2) (w 0x73c2c28587107a 0x250c29186e50daa 0x4fc26a84d30756 0x1b8c37386e109d2))) (q (q (w 0xcc609d86e90c92 0xf7c36d842710f9 0x1b64198855b14de 0xbc400486dd064a) (w 0x1b8427484b309aa 0x1ba432486e30dce 0x4fc09c813d0276 0x98415386908013)) (q (w 0x4e409e80a90196 0x1b4a09dc0090da2 0x223c52686cf050a 0x109c00486d11172) (w 0x12c429183028663 0x4fc09c80050966 0x1b9e27a86e88c93 0x1924373888f0d9d))))) (q (q (q (q (w 0x97c05d85cd0c3a 0x4f415386910662 0x1b4409c800b000a 0x1b6436d813b0012) (w 0x1ba414386d28663 0x1b44203830d149a 0x4ec41b84270012 0x4e400486d104b6)) (q (w 0xa5c3708331027a 0x1b6c09d86d9084e 0xcc6190841a8277 0x2ec2e485f308ca) (w 0x167c1c886df089a 0x2c00282610b3a 0xf9c37286d50272 0x1b442ad83df0276))) (q (q (w 0x187609e813f0012 0x64411a85030389 0x1ac423487cb0dc6 0x1b7c52680e300d2) (w 0xa2c36986498d9e 0x2436881390ff2 0x4ec30e82570dd2 0x24368855b07be)) (q (w 0x87a12bc13d027e 0x13e44b0892300ae 0x1ba432481cf0396 0x17342ff8a630da6) (w 0x97c12d82a70176 0x2c002813b04ae 0x1b442ad83df0272 0x296409e813f0012)))) (q (q (q (w 0x2e11a82dc800b 0x2252002ca810009 0x119c248413b8152 0xe8c2a8884a827b) (w 0x22ec3fe413f92ea 0x15f4141856f0836 0x3ac53b41cb88ce 0xb720e7c0050dba)) (q (w 0x1f6414f823514ba 0xa1c369828b0d9e 0x108c36d86df088e 0x1ba40e780050dba) (w 0x87e37580090da2 0x95e00280eb0db9 0x1b7407f80e914e9 0x1fe2002c21f000a))) (q (q (w 0x1ba412b86d30272 0x1209cc0090da2 0x73a002c1390152 0x1ba400286cf0516) (w 0x18da002c0090da2 0xb9c31a400985ce 0x73e17383828273 0x18e210fc2e70935)) (q (w 0x34450d425785ce 0xe0e21083b485cf 0x1c8a1dac4270fd5 0x15e44bf449b8af2) (w 0x187627488b28bff 0x88a31ac4e911c5 0x108451642238a06 0x18e62888a308c6f)))))) (q (q (q (q (q (w 0x312324c4e912cd 0x78c42440c58af2 0x137c2b384e28d23 0x138e1258a0689bf) (w 0x16fa062c3f30189 0x113c4c345bf889e 0xd8c01b831c8d63 0x13c427a879c8d9f)) (q (w 0x1b4e0a587f88da3 0x27da36ac49910a5 0x13a436a46d9918a 0x1b760be887a8db7) (w 0x216a36fc1cf0ab5 0x144e346e187c2 0x1b960be827c8dc7 0x1b9e146828f04f1))) (q (q (w 0xb439e805d05d9 0xc9426846e98ae2 0x245a391c4990dd7 0x1cf620a835307be) (w 0xff23f5c7a112f5 0x63c0e148378aaa 0x37c32b483d80ba 0x1c1a426c0e91093)) (q (w 0x1efc3c0485389ea 0x1dc43cd888f08d2 0x226e234879a912b 0x13943d688950f96) (w 0x1b34074804b0f1e 0x77c167818b042a 0x57c0ac82670cae 0x92c2b7856b0f6a)))) (q (q (q (w 0x1240de42158492 0x9a4066865700ba 0x85616e824b042a 0x17dc133c64508f9) (w 0x22ee121827c912b 0x2416227885f07f5 0x142d885c90171 0x78e0f18156922f)) (q (w 0x279a491c21d07a1 0x21c44174943819a 0xd22438c0d10af2 0x3442bc849b0846) (w 0xd2446587828693 0x6f40b9818d0f26 0x1e443b2886b1012 0x9242b580690f2e))) (q (q (w 0x3440af82690566 0xd2606c857114b6 0x26824b0c0d11309 0x1dc435d897b889a) (w 0x232c353497f8d3a 0x1f2a4c3c69d0d42 0x27644c349a188ce 0x1e144d0879c930f)) (q (w 0x12524c3c9870ece 0x11341e689c78262 0x1abc346877113eb 0x674114898713ef) (w 0x71c0b985030a8e 0x57c00782db037a 0x8a607c82b3053e 0xb3c35589d90f69))))) (q (q (q (q (w 0x91c1144987853e 0x8a60af826901b2 0x10e443582110255 0xe7c22d8381086a) (w 0x6f41148033081a 0x261c2b8857905b6 0xacc06c824701f2 0x8460af82690562)) (q (w 0xd22114c5090fc5 0x258421182290422 0x364469857114b6 0x344007806902be) (w 0xba422d840c81b3 0x6f2108c37306fe 0x92c1088049046a 0xacc2bc826f0ae2))) (q (q (w 0x10dc18c840c8453 0xab42bc808906ea 0x2242c085728113 0x1e3a044c5790a06) (w 0x1b321a4c46f08d2 0x16061a486bf08ce 0x21aa044c2650111 0x22428e849f0446)) (q (w 0x39c02482351442 0x109c07e82290846 0x25fa044c0d101b2 0xacc34e86bb025a) (w 0x1f2c11186a68453 0xacc35586a110d6 0x1b32132c34911aa 0x994347844d0fb2)))) (q (q (q (w 0x8a611482b3053e 0x15e4044821101b6 0x109c07e82b30846 0x8a2044c0d101b2) (w 0x2241f982ed01c2 0x3f4211842701b2 0x12416d81bc8113 0x58413785710422)) (q (w 0x15e407e808909c6 0x22615980d901a2 0x3442bc86e90421 0x9964c082dc8453) (w 0x1ed41a4c58508ce 0x8d421180890f16 0x9b4139821487e7 0x108c2c0857901a2))) (q (q (w 0x288c11a82dd0572 0x9a40ac823507e6 0x1242044c08901a2 0x22c43cd42158b02) (w 0x62e0c581bc87e7 0x127e07380dd0cd9 0x1b0424f83f30e59 0x224211878301b2)) (q (w 0x38406d866c87e7 0x36404483f30dd3 0x102c44783188113 0x283c13685710732) (w 0x3fa18cc0d10af2 0x22406881bb8376 0x714510822887e7 0x8a60b082b301b2))))))))) (q (q (q (q (q (q (q (q (w 0x3120dbc1b701fd 0x5840e2822900e6 0x3160688089036e 0xfcc06281b101fd) (w 0x364044831901a2 0x20240c581de818b 0x24a4108838100ba 0x31413785710496)) (q (w 0xc6415882ad0566 0x22406c80d10af2 0x19c4098868e8113 0x4b4097866e818b) (w 0x5c33d40c5818a 0x36634480150026 0x9fa0c5c42f07d9 0x11c42d441b7858a))) (q (q (w 0x18b419942118b16 0x11c423a88108453 0x15b42064319800a 0xe1c24843ed8ac2) (w 0x1445543f38926 0x210e00288428cdf 0x16c2455c00511fd 0x1400645b1800a)) (q (w 0x21060028840801b 0x16da2dec0050b79 0x142dd45b7800a 0x17e600285f88b77) (w 0x17d22fdc0050bf5 0x142da45f5800a 0x17c600285f08b6b 0x24020e8c00503a1)))) (q (q (q (w 0x1440848ff800a 0x17f600285fc9023 0x183a480c00512b5 0x14519460f800a) (w 0x256e0028a3a9253 0x28e22c9c0050b25 0x144e54961800a 0x25fe1e28810800b)) (q (w 0x12be40882f5095d 0x13724c0c4350905 0x261e24e819109fe 0x17924e5c5b10b81) (w 0x19b2503c1550b76 0x1e5c00b8013002a 0x28762de83709437 0x28861e2832106a5))) (q (q (w 0x289e0c082c310a1 0x281a516c14b04bd 0x281e12d825d0046 0x154c2c2825d0e41) (w 0x96425a4a318b3e 0x28ce17c84f307fe 0x28e623a83210829 0xc941938961039d)) (q (w 0x292e0a7825a9477 0x15ec0c9834509c1 0x119422f8632949b 0x2966100853494a7) (w 0x297622880b51101 0x101a531c2f31439 0x29be18680cf084e 0x1c0a53ac19109c9))))) (q (q (q (q (w 0x29ee27a8a77846a 0x29da53ec17309b9 0x15f44c34a7f89f2 0x2a0622383fc930f) (w 0x14642ba84fd143d 0x16041394a1f8a3a 0x2a1623382729507 0x26aa543c2b90f6a)) (q (w 0x1141a349ab879a 0x12ec11a8a34808b 0x14640eb8575097a 0x29ec3d084e70a3a) (w 0x24562be89149513 0x12f2545c14b0359 0x15c443e4a8d89fe 0x27fc13689e910fb))) (q (q (w 0x284a547c57901a2 0x6e628e851b0372 0x284e26e804d09b5 0x102c4bc81b90972) (w 0x9b42b585710496 0x147428d81d704d2 0x146c50941b98af2 0x32435544b98a3a)) (q (w 0x189c1994a13913a 0x2a45094a918c66 0x2a4e14481a49427 0x24662ae856b1231) (w 0x284e0688a130ef9 0x1efa54ac17d04f1 0x5f40d54a9788ce 0x2a5611d8a949533)))) (q (q (q (w 0x2a5254dc09f01fd 0x39c30a4a9d850a 0x13c453b4a9f81ba 0xd640a088a694ef) (w 0x146414588a7835a 0x14644534aa18a3a 0x11344e348a78a3a 0x229c46389970d56)) (q (w 0x15c1e68aa10e3a 0x229e185876d0f62 0x205c39a88c7135d 0x1df422384010152) (w 0xbc40a08a35114e 0xb6c50d84bb097a 0x14640eb82190a92 0x8dc06c87030a3a))) (q (q (w 0x29dc1bb838106fa 0x15c0d648a78f62 0x5f41418734935f 0xbc420049c782e6) (w 0x6940a08259097e 0x1ed422387d9138e 0x1df414585491436 0x15942bb85750e3a)) (q (w 0x1ec453b88a70aba 0xe041be83770432 0x229e38182d90a32 0x271e54d80e90c29) (w 0x9ba453c8a70f41 0x5f40db4a139426 0x3ac3648735118e 0xa2454c4a7781ca)))))) (q (q (q (q (q (w 0x1ed453b87029533 0xddc1be83811322 0x2a8615085f894ef 0x1df42c6824114d9) (w 0x1db42db84270bea 0x13544658533065e 0x5340a388bb11c6 0x143c144817d1526)) (q (w 0x1d4e27684990ea6 0x1df2471c2471425 0x246414f889914aa 0x1aac471816f0072) (w 0x22dc2ae85690f8e 0x8643a98735048e 0x128426382d903ae 0x29dc3da8703114e))) (q (q (w 0x238414147538f62 0x38430a48e1848e 0x1b240278a9b13a2 0x5f427681b71532) (w 0x229c10c88cb0eda 0x1d4c3d88a770f6a 0x1c0c39a817d118e 0x75c46688e29233)) (q (w 0x246447082470aba 0x131c16c81db0ea6 0x1d4e53b88a70942 0xc9412f83e91201) (w 0x1efc20d87d5082e 0x5fc07186c908f2 0x1b6c324838d034a 0x29dc3da84ed0432)))) (q (q (q (w 0x1c0c14588a70296 0x1b6e3d887530e3a 0x1cd40be82850349 0x1d4c38e814b0db6) (w 0x1c0c45384ed0432 0x33c07f46db846a 0x15ac2ae826e8ea7 0x229e2de822884df)) (q (w 0x2632466c9ab0ed9 0x15c54548e18bf6 0x140427d876d0fd6 0xe041be837709ce) (w 0x1e842ae84bc8fd7 0x5cc0a0814b09ba 0x29fc02b81ab035a 0x8dc06c85190432))) (q (q (w 0x1ec411a87030516 0xe0428e86db0f52 0x238e28d837706fa 0x246625e8a350975) (w 0x263628e851903ae 0xddc50d84670835 0x25c43c5838106fa 0x146c28e88e30eda)) (q (w 0x1ed418f86db0f52 0x1b6c3d4851b09be 0x185406e81989357 0x12fc2ae830f0972) (w 0x5040a587a1097a 0x8644d58173034a 0x1c0c145851903b6 0x1b6c3d487b1046a))))) (q (q (q (q (w 0x26ae471876d0a3a 0x157426d831f0fb9 0x2a243d0877d131a 0x25c43c589ab14f6) (w 0x93c11a88e30eda 0x147436d87a90f62 0xfa42ad48e38a36 0x8dc3f580d892e3)) (q (w 0xe041be83770432 0x1ed206cc6db0f52 0x3623f5c41b08f2 0x238c38187b10516) (w 0xc7c3f540d9846a 0x1e2c364854909b6 0x146c2be80eb01c6 0x1fae36d87a90a3a))) (q (q (w 0x1df2471c8b10f69 0xd1c0cc8a570fba 0x137426d84b9063e 0x104406c871d03b6) (w 0x1fac28d837d0a3a 0x42225cc6db0f52 0x9bc135812b017e 0x66411981af008e)) (q (w 0xe041be81db0092 0x1fac06c871d05b2 0x21c2023c56b0aba 0x287c21388f50112) (w 0xd1c50d88770efa 0x11c26f831f0096 0xe0447186c90822 0x1cd428d837706fa)))) (q (q (q (w 0x36438e87eb0f6a 0x12e42b586db0f52 0x274406d82ea808f 0x1e2c24080468213) (w 0xdf428d84dd0af6 0x1b6c3d4851d0702 0xcf425c878a808f 0x1b6c3d4804709b2)) (q (w 0x11c0728346808f 0xd6c084404786fa 0xdf402380e5068e 0x11c06c871c808f) (w 0x1fac4718734808f 0x11e02386c90f16 0x130c0b480df05d5 0xbc417c87a10aee))) (q (q (w 0x14643cb88cd06a6 0x36438e831f0a3a 0xcf43b687b114fe 0x42636d87a9008e) (w 0xb9c21182db0371 0x36438e81090efa 0x12c36d87a9008e 0x6d40248198808f)) (q (w 0x146c024c4e509b6 0x1b6c3d4851d03b6 0x1e5a084c7eb008e 0x1aac2c2859f089a) (w 0x9b43e387b5053e 0x15e406881090ad6 0x2272084c0d90e3a 0x1aac477826d0152))))))) (q (q (q (q (q (q (w 0x15ec3e387b50f16 0x1c74024855d0ad6 0x76c28d80d90fd6 0x11c36d87a90a3a) (w 0x21c2023c1090efa 0x146c48a4049848e 0x21cc13c40d98a3a 0x146c2be8a748213)) (q (w 0x91c141412b8a3a 0x7a40f684b0836b 0x9be2b282828373 0xd6e11e823f1085) (w 0x1621bbc3251031 0xcbc46044819396 0x13662f085f48973 0x146e2c384410b35))) (q (q (w 0x9ae2ae856b04d5 0x14dc2b5c5fb0ccd 0x1fae2c2859c8db7 0x271a40cc43f0cdd) (w 0x37c4a1861500b6 0x21c615986aa80b7 0x1aaa1bbc17d06ed 0x119c24646ab889a)) (q (w 0x23060a5825a90e7 0x1f62466c44714f1 0x1aae14f82b30d56 0x16a2471c23d04b5) (w 0x2652477c46b0a62 0x196247ac2f90882 0x25541e849158b6a 0x53418084b292ab)))) (q (q (q (w 0x5fc197861c931b 0x17d40bd85b682ff 0x161c216859a8c3b 0x1624150859c9357) (w 0x272e0258346938f 0xdf406c812b0a0a 0x20042bb84c281b3 0x111424a412b8f42)) (q (w 0x4ae178812a86fb 0x11160c285f10bd1 0x9a23d0c3e11209 0xbc2034801853e) (w 0x9ec16286c89427 0x1aac1164a1f81ca 0x119c3cb804704e6 0x134a51ac7970f6a))) (q (q (w 0x5f445d4a578a9e 0x1df45378a9e94db 0xa7c3ec843b088e 0x1ed43cb804705ba) (w 0x4403b87d094eb 0x10ec3be80cb153e 0xa7c15b87d9088e 0x1db4521868905ba)) (q (w 0xe040ee81d714ea 0x1d5c39a8467008e 0x1ed43d887970d92 0x465438a350e3a) (w 0xfa42fa85cb0175 0x111c2ce859303d6 0x8c2c289db0fb2 0xb7414f881504b6))))) (q (q (q (q (w 0x143c15c82bd0586 0x8ec3d88797008e 0x119c071873504e6 0x28d438e87970f6a) (w 0x1df2008c7970022 0x223a1c0c7bf0112 0x111c3b6877d0196 0xa7c15b87d91342)) (q (w 0x11c0ee81d705ba 0x3643d487b50f2e 0x28d438e828b0e06 0x2a1c00884110f62) (w 0xe0438e40d98f2e 0x1cd446382870e06 0x1ed4233801101b2 0x12e2008c7970f62))) (q (q (w 0x82c26940d98306 0x3ac3c541838406 0x21c416e41d78022 0xade3cb80470262) (w 0x10ec24d84470ef9 0xade3cb82b70922 0x11c16e86ab0f69 0x287c3da43818f2e)) (q (w 0xe0438e823b0e6a 0x1e2c15c81d70e6a 0x3ac46343818022 0x443c587030702) (w 0x2334095886e8703 0x1a2402d84250eda 0x76c044877d056e 0x1ec428e851903ba)))) (q (q (q (w 0x443c582b90f2e 0x1a40de405b8702 0x37c13e861502e6 0x96c0a0804701d2) (w 0x1e2c0eb87350476 0x16c38e83810022 0xa1c0eb87348257 0x1ec402d871d0256)) (q (w 0x4ae13987b480b7 0x111c2cf405b80b6 0xb7415c812a83af 0x11e02d829f008e) (w 0x16e364846f0f69 0x11a095c2f90fe9 0x1e2c072879700b6 0xa1c43d40118022))) (q (q (w 0xf402081aa808f 0xea420c405b8666 0xc14216899483b7 0x1f720eec62106e2) (w 0xeac4d842b7865e 0x126e23a84150703 0x167a287ca490829 0x147622085198b0e)) (q (w 0x18b41b888f50665 0x1856292859c8b27 0x6a40d681fd030d 0x1abc15987c88d13) (w 0xea42f946ab8506 0x1c0e02081a88d93 0x185238ec60b0595 0x1cd623889290372)))))) (q (q (q (q (q (w 0x55c0d581c9030d 0x6a23b6c68903c6 0x17940be8a9903c6 0x6aa3bec5bb114e) (w 0xdc23c5c1a903c6 0x11c423a85850f42 0x17a426886888f2f 0x7f440885f1075e)) (q (w 0x246a3d4c1a9035a 0x1a8c3d8c0c90566 0xc8450e47b58e2a 0x5e440847d185f6) (w 0x13f41b047dd8656 0x1a343d6807107b6 0x13823fac7a50ee2 0x1ec43524871832e))) (q (q (w 0x231e00e897690f7 0x23d600e80230359 0x246e28b85150ab5 0x25024bbc21b0be9) (w 0x162c1b849418b1a 0x28d60f381ac943f 0x29261a783250d11 0x27ba048c0910901)) (q (w 0x50c26249ef857a 0x1a22262c14b0476 0x6a42fa87dd0bd6 0x163414685ac8fbb) (w 0x29d631780088b1b 0x87a53bc321064a 0xc1442386170656 0xe2c2cb855b14ee)))) (q (q (q (w 0x113c2208632843f 0x87610e897694ef 0x8740fe84810351 0x25de3a785b70bea) (w 0x1682471c2a111c5 0x6aa53dc5890546 0x25dc0d240918122 0x24253fc74f1086)) (q (w 0x17bc0c340918e9e 0x61e190832506e2 0x1fe2543c1750349 0x168a544c0b70292) (w 0x7fc2fa4a8b871a 0x9e414981149533 0x23c10e82410dce 0x229c3be817d0902))) (q (q (w 0xfe43718369071e 0x23e3a785b70512 0x9e408ac5530b35 0xbcc19387d08527) (w 0x2bc1f084190dcf 0xf4381477d88e6 0xc450447038832 0x18e411f85bc9413)) (q (w 0xffc320825f0602 0xf840ed814b07fa 0x8f453f4a9f8e9e 0x9f40be88a69547) (w 0xf8423b877d0832 0x14da552c0af0476 0x5f454a84d70416 0x7742ad8a3b0012))))) (q (q (q (q (w 0x246c1b6836b0862 0x2a5633383e10476 0x9ec0be85a50dbd 0x1f4420c46df84fa) (w 0xf8411f86e30f2a 0x87c20c47d18e9e 0x2a9e48d821f84ba 0xff422784470fa2)) (q (w 0x1d3c14583ff13ba 0x86c1e847d187c2 0x18f40bb83570356 0x17dc408832700a6) (w 0x14a42ce43d1908e 0x25140ed83d09553 0x50c3a7823d04a2 0x1f44553828b0e06))) (q (q (w 0x27741fe844f088e 0xf843a7828b07fe 0x1e543ee87a884a3 0x155c11e82a503fa) (w 0x97c13181a9035a 0x94400081490042 0xffc4ee8447089e 0xf84145874f07fa)) (q (w 0x1b8c524841884a3 0x154c1fc85a1071a 0x1c0c00685e904a6 0x2bc05b83e104aa) (w 0x76c53b42538e9e 0xf461f087030b6e 0x1b8e3a780af016e 0x94c1fd84470f2a)))) (q (q (q (w 0x9441f0828b04aa 0x28ec218855a84a7 0x2bc3a784190dce 0x168a12ac3e11236) (w 0xccc20c46e784b2 0xa841528a7f0f53 0xe3414586e704b6 0x18b412a830506d2)) (q (w 0x2dc3a789610c42 0xf84129891b015e 0x99a12ac25107f2 0x2dc42385f70efa) (w 0x1b9e29485a284cf 0x246c3a781db04cd 0x1f6428e8a8b07c2 0xfe412a870304b2))) (q (q (w 0xa2c12883e104a6 0xe344c442678f7e 0x99c232845f0b46 0x954381814304b2) (w 0x246c128874f07f2 0xf8414587bf04a6 0x25840ed837084ab 0x49a133c74f07c2)) (q (w 0x40410d81ff026e 0x4e42ad85891022 0x104197803f0356 0x176c2e88419007a) (w 0xfe48d874f06e2 0xfc23e85851551 0x18bc2fb865b0c8a 0xf8448d874f14ee)))))))) (q (q (q (q (q (q (q (w 0xfe227842d088e 0x99c01f84750f35 0x113c371814304b2 0x9541fd8447085a) (w 0x94405782531236 0xf8414588eb0f7e 0x156c2928aa2807f 0x106445384990c92)) (q (w 0x99c42d836d0862 0x2a7c05b80af0dc6 0x52c2df895d0e06 0x1efc3a783e1007e) (w 0x277410f403f8516 0x246c54483fd07fe 0x40614583e10476 0x242093c17d09ad))) (q (q (w 0x140ba885103fe 0x171411d814300ea 0x96a09bc74f0b62 0x156c2c481370b2e) (w 0xd4c09a8127039e 0xe941d883af08ee 0xfe42278a770752 0x258448d88eb088e)) (q (w 0x2bc2d885d30b6e 0xf8411d8a470202 0x4de1458a890e9e 0x2a2405785bb1529) (w 0x291c08089610f2e 0xa2c1f0823b1236 0x87454385f8843f 0x168c09982590542)))) (q (q (q (w 0xe141c68495148a 0xa2c3a7837108fa 0x1b9a10ec64d0476 0x8ec145825b0286) (w 0x7fc0d2425186d2 0xa942fc817510a2 0x156c2c4825104b2 0xea41d78127039e)) (q (w 0xfec552821f043a 0x19743cb85d3026e 0x25842d885bb0b6e 0x1efc3a78101015e) (w 0x291c48d8a8911d6 0xfc14583e10476 0x21540ff88508203 0xa942dd85f902ea))) (q (q (w 0x1fe412d80af0542 0x246c52381010296 0xa2c01f823b1512 0x1db201fc74f07c2) (w 0x40620c88b5069e 0x76c42383270831 0x11dc50e81378002 0x17b4080421d88e6)) (q (w 0xbcc09b862f0bca 0x4063a783e1004a 0x87e012874f108e 0x12ea128c5a50ab5) (w 0x944493425389f6 0xbec3d442518486 0xf8400482510b7a 0x840d4400988ea))))) (q (q (q (q (w 0x95645d85bd004e 0x5ec133c03d0f15 0x5ec1338418869f 0xcca133c5df001a) (w 0xd3c12a862302fa 0x77418285e70c2e 0x94a0eec36b06de 0x440ef4253893a)) (q (w 0xb3e00882ce83bf 0xaba1a7c01110d5 0x4400942af8022 0x89600882248027) (w 0x5a00ac0110029 0x444d140178022 0x135e00889a686df 0x288a2cbc0111011))) (q (q (w 0x4443145c58022 0x1746120855a8023 0x9e214ac2950ab5 0x135429b85570416) (w 0x2e22edc17d024e 0x249a311c8bb118e 0x16f40ba809b052a 0xa56309802504aa)) (q (w 0xdc45298139026e 0x117c233846508d2 0xa5411484188dc7 0x1e842a9854f148e) (w 0x11a43a783e105e6 0x1b8c3df846708ca 0x251c3a787bf07c2 0x7a4497422987f2)))) (q (q (q (w 0x17bc15581c912c6 0xccc312862d0c0a 0x178c0ab46058832 0x1c0c05c81e90b9a) (w 0x16240888605000e 0xe343d085a3092a 0x8a4080821f070a 0x119401f83e1128e)) (q (w 0x941fc87bf08be 0x1ce407185808203 0x1efc23384110453 0x253c08082890bc7) (w 0x293c24f410187c2 0x1cb43c88715048e 0x78c02d8418893f 0x40424f405b8e06))) (q (q (w 0x1f1c35741e3807e 0x1e942bb8739048e 0x106419381dc893f 0xfc3df83e1026e) (w 0x14a2302c2890e9e 0x10c42cd851d03da 0x16f432e83710f7e 0x2b40ed874f0c0a)) (q (w 0xfe40f187bf07c2 0xa342cf462d804a 0x156c0e786130596 0x24a2371c8950862) (w 0x11c43ec885703da 0x22ec49381750dc6 0xea430289170136 0x1efc1f0862d0832)))))) (q (q (q (q (q (w 0xa24080874f007e 0x251c01283f903c6 0x16c14a460587f2 0x19342ef82570c52) (w 0x9423e86450c8e 0xdac179838d10ae 0x1efc1f0860506d2 0xa24080874f007e)) (q (w 0x213a02dc3f903c6 0x1e7c2d082390aee 0x144428b871b1236 0xfe623c879a84af) (w 0x16e080805b0f7e 0x10b43a7844f1129 0x23d452c85aa8bbf 0x9442ad891704ee))) (q (q (w 0x18bc09c817b0cca 0x113c53b85cf0c46 0xf843cb858508a2 0x10b4144874f007e) (w 0x4043df85df0f7e 0xf840f1805b07f6 0x11d4080879a83c7 0x17420f1c7bf03c6)) (q (w 0xfe40f142518b12 0x1aa2080c7bf0202 0x8e42bb84510f8e 0x1c6c48d879f03c7) (w 0xf8402d83fb0202 0x22d4423405b807e 0x125408885a28203 0x1d3c0808385071a)))) (q (q (q (w 0x111c3df845f08ca 0xfe61f0894f004a 0x406012874f0201 0x95c1fc849f0e41) (w 0xfc1f08289088e 0x1efc233805b0152 0xfc15b8916893f 0x8640d242b78e9e)) (q (w 0x174613482dd0282 0x1ce40b982470d55 0x29b439089310ba2 0xe342d1829f056e) (w 0x95c01283f90202 0xfc1f08447129e 0x1194234805b0152 0x127c3df845f08ce))) (q (q (w 0xade44c879a8203 0x1f1c14f83f98d46 0x1cb42bb8247102e 0xfc14487910e2a) (w 0x1e6a24fc1010152 0x1e8410f45d18202 0x174423884750b0a 0x1efc1f0845107f6)) (q (w 0x205a2e8c49f007e 0x1ce435785df8566 0x1cb42ef86a28c0b 0x1e942bb86048bbf) (w 0x15dc2ef46238e2a 0x10ec38a85df90f6 0x16143d0821f07f6 0x1744311847108ea))))) (q (q (q (q (w 0x67c3df803f07c2 0x87e24f81010152 0x174609383af0bb5 0xea419281dd08f9) (w 0x197c32281010ba2 0x1efc2de879704ce 0x231c48b845107f6 0x22ec25c803f0e9e)) (q (w 0x127c10f805b02fa 0x23c048410187c2 0xe141c78123024a 0x87413f88b50832) (w 0x231c48b87bf07c2 0x22ec25c803f0e9e 0x11441fd810102fa 0x22ec25c88c7122e))) (q (q (w 0xfc1f0821f02fa 0x16e24f805b0e9e 0x246c3cf81e304ad 0xfc1f0805b0e36) (w 0x5f4004405b8152 0x1e6a004c2550c4e 0x1b5a047c05b14e6 0x38c34741018026)) (q (w 0x3242ef41258d2e 0x4960cf843b024a 0x1c240eec0e30d69 0x22092c12503c7) (w 0x1e5c53b862f026e 0x11d4238874f07c2 0x26144844f0f7e 0x1c6c09bc5770f8d)))) (q (q (q (w 0x246c3cf86a90472 0x22741ff81250012 0x16c01f83e10fae 0x1efc047847908ce) (w 0x16e10d89568013 0x69c0a0826903c5 0x5dc02d8419007a 0xaa40888811092a)) (q (w 0x16e054874f053e 0x24c4047c34f05b9 0xf40d382190e42 0x20440fd81770832) (w 0x16c2d184ad0a4a 0x294c2db894b0e9e 0x1d3c234846508be 0x2b43df803f0f36))) (q (q (w 0x2442d85bf0166 0x24d202dc3e107f6 0x16143cb8857048a 0xf841fd894b00b6) (w 0x243a7803f0f7e 0x6e4155405b815a 0x5de2f1879a824b 0x128c05c809b0ab5)) (q (w 0x16143cb88570b9e 0xf841fd830102ee 0x243a7803f0f7e 0x23ea02dc7d700b6) (w 0x180a04dc2070406 0x11443da41778b6a 0xfc02d843b088e 0x16e00484a1033e))))))) (q (q (q (q (q (q (w 0xacc134814112b9 0x11444a341e38192 0x16c38d81e30d52 0x168202dc009007e) (w 0xa5416584a3051a 0x11cc21884710c26 0x5d40be8a910b26 0x1d3c00388bb124e)) (q (w 0x216c1fe85bf0512 0xf84004805b07f6 0x6aa10dc7bf0752 0x90413f81471532) (w 0x291c0bd8703007a 0x86c05c89170b96 0xff41fd83010832 0xa243a7803f07c2))) (q (q (w 0x225210dc00900b6 0x87649488110576 0xbe410e814712e5 0x5d40be83a91522) (w 0x1c45d89270832 0x16fc144874f07c2 0x10b4223800900b6 0x1d3c1e8421f8f7e)) (q (w 0x87c02d82890f7e 0x91600483010436 0x7fc13c85530b39 0x11dc0ba81350122) (w 0x1d409283a50762 0x175c3038a770bea 0x1efc3a785b70b8e 0xfc22385bf0512)))) (q (q (q (w 0xbe4180821b043e 0x129c12884ad028e 0xf8402d8009048a 0x874160889480eb) (w 0x154c13f83a90e6a 0x1d4523817b0832 0xf841228147094e 0x16c2df82890e9e)) (q (w 0x86c21684470012 0x87413d40758f7e 0x16fc144874f0f7e 0x5d40ed800900b6) (w 0x14942ab8917118e 0xfc25a84b30e06 0x10b422382890e9e 0xffc10d821f0f7e))) (q (q (w 0x2402d83e100ea 0x106436485c8824b 0xffc09280230172 0x86c216821f00ea) (w 0x1d3c01f87bf07c2 0x2a4a03ac0090b7e 0x4964bb85f502ea 0xa24251852504a2)) (q (w 0x49209ac74f0b6e 0x4963a785b70512 0x4942a782a90b41 0x1c0c09a8a7b0962) (w 0x26ac31941258512 0x16dc3df85bf095a 0x2b405981250e9e 0x114442d83fb114a))))) (q (q (q (q (w 0x16c00483e100ea 0x76e22885a2826b 0x44c04881ff0525 0xe941d881db0222) (w 0x16dc2fa8175026a 0x51c14487bf0e9e 0x49425684a704a2 0x216c45280ad0166)) (q (w 0x1d422883e107f6 0x291a048c00900b6 0x4942568091022a 0x216c1fd80ad0166) (w 0xf8403a8451114a 0x16e004805b0512 0x22942d080a91001 0x5040f186a908a2))) (q (q (w 0x144428b871b12ba 0x2401f83e100b6 0x8ec1438a468013 0x57c3908961007f) (w 0x195c11a850d038e 0x1cc11480db01c2 0x29cc17f890306e2 0x1044232845f129e)) (q (w 0x1c1c3a784a107c2 0x216c3b8405b8012 0x1b3402d879a80eb 0x15dc4cf405b9136) (w 0xd3a048c1610a12 0x5408041138312 0x243834101802e 0x57429684be824b)))) (q (q (q (w 0xa1c41841358a12 0x204425f8a4502c6 0x154c2c48521071a 0xabc2cf85a303f6) (w 0x1abc09a85c5053e 0xbc40488721016a 0x119422f8581129e 0x2a43a783e10822)) (q (w 0x1e6c3d28509046a 0x16e3eb812500b6 0x246167859705b9 0x49600980170c9d) (w 0x73a09ac55304b5 0x13340c241db8bf6 0x4d609a859e83c7 0x2042051c0a30235))) (q (q (w 0x78c2ad421b92ca 0x15dc0b0886083c7 0x16c223879a843b 0x87e2b2829c80b7) (w 0x492122c5870865 0xb340ef4125802a 0x95e22486ae84ab 0x1bea02dc05b0f7d)) (q (w 0x612133c009152e 0x22ec49381858406 0x99e133805a8527 0x46c048c1050121) (w 0xa7604f86d6852b 0xb741cf82330101 0x2441678295022e 0x169416181e28123)))))) (q (q (q (q (w 0x7120f1c27b04fa 0x1ba436042958b2e 0x1a8a17fc26902be 0xa7c159838f9132) (w 0x16c233847905fe 0x1a8a1cfc0a905ff 0x119c44e82ff0192 0x71a17fc39f00b6)) (q (w 0x5843ef850b0b2e 0x1c5417f8266873f 0x952133c05b08ce 0x99c3df425585a2) (w 0xbfe17d8a6284cf 0x96a1d8c0690ca5 0x38c36043d183d6 0x119c239c4790863))) (q (q (w 0x16c233872d00b6 0x28cc525447d8f7e 0x17c431c855b039e 0x17bc10185a5057a) (w 0x78c13e827b0bd2 0x8ec14383e1064a 0x127e23a82750142 0x10621c3c38706a5)) (q (w 0xf8401f8009093e 0x127e02d826708fa 0x18ac2ad84cd0665 0x9f413d85ed0b4a) (w 0x78e20c847503c6 0x8ec1438009093e 0x99c02d83e1007e 0x78a199c7bf08fa)))) (q (q (w 0x24238847505fe 0xfec02d823b050e 0x2bc13a80a1007e 0x11f41f0833307fa) (w 0x1e52004c7bf04ce 0x144c28b85a908ce 0x243d9800900b7 0x82c0f681768013)) (w 0x36c070875a83c7 0x34c3ff809084cf 0x2a5c3cc40918566 0xd38012)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1182075619436198885535255141498222140396290052),(4,66527433515093),(5,12752224425),(6,1769950938648330244),(8,1040433780048076967),(9,119860593524869),(10,119860593524871),(11,119860593524883),(12,702641815212294172),(20,936845489248256133),(21,103366240837765),(31,4464503924088960884743),(34,963883583378350217),(35,66524144902182),(36,8412674664949647474820),(45,8523702359),(51,7674750854955835465861),(58,7379265138568381243474),(61,923334691171475592),(68,14295670953),(71,104465752785070),(72,815244451958202516),(74,436893149621911583),(77,8523210791),(80,1491011),(81,990895282651824275),(94,954849442665644116),(98,711654512695975969),(105,69825968398421),(108,468430991934283783),(124,117659959279749),(128,981897982156111924),(129,8117414156583860076691),(132,4685896367175817945126),(137,851280947035054247),(138,7248511027),(146,981897982156013608),(147,4058752127206894788649),(149,3837377677628765970468),(154,414364154825449508),(155,125906229543069),(156,218259904036963),(157,990910679572062229),(158,572010485164728352),(159,4685909891720273322016),(169,15089670863666976956420),(170,10773348923201055662084),(171,10773348927599370608644),(187,32038784983802034472189980),(191,4464575992130506661895),(193,468430992672546863),(194,10847144917140509089798),(195,144294679154188313281223648958407906746374),(197,14757823148216879308818),(218,1107989974220185766),(219,571987942692929567),(220,468429893160902701),(221,1049457471775875220),(229,69822476669742844266422359),(231,224307217989731),(232,1806001728584532012),(235,67076719550524),(237,32040297805993102333558828),(238,100617393963038),(239,12483674284),(241,274855635860932423614562992156),(247,1026918033095172228),(258,252231819058339855),(260,7969952819276588228756),(264,69826371084375),(266,963857188186193952),(269,144297005627761392682585259239464449220652),(270,1031427681043259561),(271,75566903486297736943493277),(273,127005338443912),(274,12483698833),(276,963839596000174134),(278,12617908287),(290,423388948615282714),(296,53881573171255),(297,1099008066954502340),(298,12819292332),(299,702630817612669013),(306,846773495492722782),(307,10671390840),(308,103366241058964),(309,135802303979684),(311,1108020211259728038),(313,8523595838),(329,88859811129698099476455430),(330,1044937379474096264),(331,8449581680390569533588),(334,810729855536627764),(343,12685000861),(347,52782262878237),(359,12819202207),(362,495453140528439366),(367,80273342496835),(371,99515802632276),(372,108311694327940),(373,109411205955716),(374,116008275722372),(375,124804368744580),(383,2150158272886700121074969509773318),(385,11953868503918762827780),(386,11953940561512800755716),(387,11953940565911115702276),(395,954875284611965060),(396,2576128491667288936085707345477676),(397,1026937276696404133),(398,574473094970082794893887996036),(408,51682885623881),(410,12027736550504854511622),(412,74357719601440902302261449),(419,963883583378350214),(420,846773495492517975),(421,1035945575865442438),(423,12685058222),(429,2150190453584401461496005454520324),(434,8560262142083443769477),(439,4949472509843348838667799039115412),(440,15053020595190753755202),(441,112709740839044),(443,31435871762645741338026025),(444,113809252466820),(445,118211795386504),(446,436895898468458528),(447,120406322233476),(448,69825297244231),(449,1031445275377049801),(451,3837341644433029382212),(455,702631367301308476),(460,9002984002601856114836),(461,1067469673342738564),(463,1031434827734524040),(470,38387453479846891496267846),(472,7379458818094390100040),(473,968384434159108228),(474,125908377215123),(488,4021660454836207239213),(492,2597141),(502,1022438075987951764),(505,53332622811168),(508,85768350113852),(515,990910679573102740),(519,34088619008053),(536,12281708574),(542,436899197338517535),(546,262474118076930293647676858374),(569,824228557240393815),(576,21763099804354644795244548),(583,11274756136),(587,1022374296796299300),(589,69824827506767),(594,4501496501875354517541),(599,1204384537726240838788763832915610642992709676),(603,9003074085041173471396),(607,1062977070777794724),(610,1416241610797576531044503415009550893200752644),(619,1523889),(620,1319612968828518444),(623,1071984270166769830),(625,125906229469331),(647,807167736690847856388574085126),(652,6174761020),(653,7248502869),(654,6107603004),(655,131407076245678),(660,1639370194458083372),(666,1648378493358686254),(667,1648386740299874350),(670,1103494072113733764),(693,1652879341253935148),(704,117658348167263),(710,69825297096763),(711,74357940935341591244529842),(712,118211795779765),(715,12483698857),(727,572017632325591071),(728,1751936540138848260),(729,12752126013),(730,1751958533056086060),(731,1787965337157812228),(732,3394583746320766631956),(733,1823994134176776196),(734,1842008532686258180),(735,57181383336013),(737,15089760920264280948740),(738,103365905580191),(741,3252501),(748,3318049),(752,3252517),(755,3350821),(757,3252519),(760,1769972931565568044),(761,14352044320389790793794),(762,1783483730447679532),(763,14499618272979467206722),(764,1819512527466643500),(765,1842030525603495980),(766,3910970979345934680080),(767,8117535783463230546077),(768,2150158273189152981948456065581074),(770,9002826340875131863068),(775,38085074311364760144543774),(778,67076987781165),(780,3219781),(781,3252549),(782,17613609726801645310645872814238875652),(783,3318085),(789,3318087),(791,14942340130748496445506),(792,14647120165776485146642),(793,14610298737421724516418),(794,544996034964398118),(795,1031442526463713481),(799,3318097),(800,32644834507256671550906388),(801,3318111),(804,544994935452770340),(805,80273342496875),(808,1026900988382969956),(809,900800198816596040),(810,954843394345042004),(811,80273342496894),(817,963850593599782998),(820,819735405523927094),(821,1035908187637710950),(822,80273342496864),(823,314470321470415540720478142508),(828,70126147096801536703266948),(829,657604719426961424),(836,5963285945831437142463892603076614),(840,57181383041069),(844,1031445275242733749),(845,69218973125754595333799996),(856,5704917069),(860,711649014467035166),(871,574473094970082794893888102536),(872,1035953266741813289),(873,4464566959640202780692),(874,3837386693623106936873),(875,810728206269186100),(876,1035937876733272169),(877,38085258972469627871150124),(878,463901551636160553),(879,8275537585286510760625996546064425),(880,454914145738465353),(882,463901551636135977),(884,10671390816),(885,4058752127208774099017),(889,3984965149812410720297),(897,31435281412775142526058503),(902,31435797858561011640344617),(910,14462814841979846115358),(913,4058752127208975425609),(914,1026930674324283433),(926,40545916528959928319303275651009159238),(928,119860593524856),(930,8560262138233944604804),(932,12282003576),(933,114358941221000),(934,8560329705973257527462),(935,67),(936,8560329705973257527465),(937,118761551102085),(938,66524614680629),(939,572023676820955167),(941,80273342496888),(943,270246767659229204),(976,67076048461901),(984,1026941673467609245),(986,8412706181894996656156),(988,463922444504809545),(989,463924093772251215),(990,69825297047583),(991,6308946005),(992,4685945928214611927122),(993,59379802611780),(994,69825297276990),(995,134152566751389),(996,135802303979668),(997,56631157776457),(998,69825498374175),(999,1071984270166614182),(1001,572008833883766839),(1002,6308945971),(1003,50583374045204),(1004,8523579452),(1005,8859074590),(1007,125906632220841),(1008,69824827531295),(1009,8560320698775009263749),(1010,7969952822025367494789),(1011,119305065365576),(1012,977380080823631924),(1013,8523710524),(1014,51682885673030),(1015,2555846082063747991168796903096350),(1016,119303454752840),(1017,119303454769224),(1018,59849059762110673145364496),(1019,73753182891143743537709225),(1020,544965795038658580),(1021,74357498236005668642955430),(1022,69826371108951),(1025,977381180335259702),(1026,1026887242541228128),(1027,81919253839900),(1029,1108016912255041711),(1030,900801844728102964),(1031,81922072674356),(1032,262470492037476332793191841836),(1033,13490266278),(1034,544968543952085012),(1035,1098981675453816980),(1036,2576140873485902440565880637571116),(1037,609136625549358428175966994566),(1038,119305065381960),(1039,9003002016999425859732),(1040,127554691563656),(1041,69825498669118),(1042,1044934630963486856),(1043,118759403790472),(1044,968360790296920094),(1045,14429487134),(1046,12282003542),(1047,117110136520868),(1048,8859402294),(1049,67076719288349),(1050,14496727049),(1051,54432000286740),(1052,118757793005701),(1053,252230719546621981),(1054,1044935730206638215),(1055,274854729019115366590001463342),(1056,262468981064678267941168398340),(1057,2150190453584585897409895756611588),(1058,270246767659229220),(1059,2150183033198643116711202311913476),(1060,118206493655166),(1061,572010484829143110),(1062,14429487230),(1064,279253966913970214),(1065,756674014751826021),(1066,31435797804513967284232230),(1067,8523710556),(1068,436895898602479645),(1070,12684615772),(1071,67076383940677),(1072,1098981675453816996),(1074,1026930671908069381),(1075,9003042535651304448173),(1076,59379802611732),(1078,6174695484),(1079,53332018757692),(1080,74357498236005667501957255),(1081,572010485164728400),(1082,436900846605959197),(1083,572010484829167686),(1084,6715317457704702353462),(1086,972894630655205555),(1087,6174507059),(1088,414364154825449492),(1089,9003002017000365522965),(1090,963862685744357416),(1091,8117553784115361456276),(1092,3136216739298148761629),(1093,382836758209249309),(1094,572010485164269597),(1095,117111478624404),(1096,67626274054214),(1097,53332622417937),(1099,9002984003701568995476),(1102,47834460299284),(1103,113260906135695),(1104,495453140528324678),(1105,7674696811210685423752),(1108,9003038032051945513128),(1109,17282012711237326575327518455906025508),(1110,118208774602782),(1111,1098997068482363525),(1112,69824827285535),(1113,468430992873930790),(1114,56630687973449),(1115,74357424264358147099336872),(1116,118760745967749),(1117,30790016876563),(1118,12818833502),(1119,1040435979809603759),(1120,3726512549656854413353),(1121,9076843046387409870919),(1122,1035937873579024425),(1124,711638568166678613),(1125,463926292795432998),(1126,6678266345769616973897),(1127,14832099388),(1128,124807187701924),(1129,124806717800596),(1130,53332622434333),(1131,1040457422433992870),(1132,3837283095438514528273),(1133,8053817404),(1134,454914145604149268),(1135,1031423832416747653),(1136,33551602663459632861003820),(1137,32439351549988),(1138,8117414159882394960005),(1139,959359089606967336),(1140,7969952817076222886035),(1142,9076870068535266418886),(1143,572024229798355023),(1144,73752444949314401467441285),(1145,9002984002601855647877),(1146,3837174995301750185989),(1147,100067638190121),(1148,100059383767081),(1149,8523726910),(1150,125355601207437),(1151,14647138180724012105732),(1152,25390246441303524251942918),(1153,1026930674659663941),(1154,67075914219597),(1155,1026930674659958889),(1156,8412616104406569263134),(1157,8412616117600708796470),(1158,8412670170691841892436),(1159,8412616116501197168692),(1160,100616589312040),(1161,100617394618420),(1162,1643872141999194156),(1163,19949194611137382822494212),(1164,604186074354943536044875022504),(1165,7181320242),(1166,486445941139406884),(1167,6678189784575616131140),(1168,436899747496984607),(1169,831924723608170158329017245737),(1170,490942942623146004),(1171,34088619008019),(1172,2576128490155799620174094440783916),(1173,53332421550148),(1174,572010485097603104),(1177,45633893761079),(1179,3837386691973973729321),(1180,7674638254518985359493),(1181,571987942693019695),(1182,252231819058290695),(1183,119860593524862),(1184,69825297080351),(1185,118759403692165),(1186,876604),(1187,876636),(1188,6174507067),(1189,6174498845),(1190,69827176046639),(1192,8412616086812436897874),(1193,3984965149810598518789),(1194,262472305868950137102397882384),(1196,8523395679932775022793),(1197,166075409255384171247969878629070812626950),(1198,58830852235300),(1199,2066283061726054572070),(1201,6174416941),(1203,486445941273698340),(1204,486445941273698372),(1205,1513259508011958288),(1206,468429892825489444),(1207,8523702366),(1208,549493036447842323),(1210,572024229395554336),(1212,108312969494662),(1213,572010481137737757),(1214,69825498431519),(1215,17614238560735380151456110419145769004),(1216,122610379243678),(1217,11879301136),(1218,118758598410373),(1219,1071983720276615337),(1220,269902968788186869195566759980),(1221,269902968788186869195566759997),(1222,3837377684775725506565),(1223,9076843046387410460847),(1224,981902380337037398),(1225,7564052382712138465420),(1226,50583642480708),(1227,117110270763165),(1228,1040453574143418569),(1229,8523368657784785150088),(1230,604183655912936430039030988932),(1232,572013784035156041),(1234,122408425186410819356295234),(1236,103910023536708),(1237,7248535643),(1238,7248511067),(1239,31434764786843090300469265),(1240,8523726942),(1241,8117490733720443977873),(1242,468429893161033801),(1243,1031424932129874068),(1244,12027664488512367419431),(1245,32946918275626545650696196),(1246,2211030262614319319231187575676989),(1247,463901551636135943),(1248,468430992672694351),(1249,15905554492),(1250,119859250970779),(1251,7248240693),(1252,1098995419684708530),(1253,117661570236615),(1254,436900846605951005),(1255,118760745894033),(1256,118760746164357),(1257,92369648123944),(1258,436900847075713041),(1259,3837377677628094857224),(1260,69825498415133),(1261,69825498357789),(1263,968366287855058984),(1264,69825498177565),(1265,53332622876704),(1266,118758598484101),(1267,118757189099653),(1268,9002898420463094104198),(1269,950370032092782724),(1270,6198763614035793461288),(1271,69825297080375),(1272,53332153114655),(1273,15906349148),(1274,53331213131793),(1275,900805697045774433),(1276,69825498619964),(1277,103912372445213),(1278,70126220906298579530875015),(1279,14496727175),(1280,959370086871089300),(1281,103365905211486),(1282,103363824836702),(1283,16616688734915021052845882554951286790),(1284,98967322140813),(1285,436899747228540957),(1286,549493036112338997),(1287,1031427680908943508),(1288,3837359656632179630088),(1289,8117540287059636330629),(1290,4464607518428148342854),(1291,1031423831812767891),(1292,423386197487181862),(1293,119860593524832),(1294,262470492037476332790507159556),(1295,123315119627687931564097602),(1296,3837359664329499680836),(1298,544965795038601236),(1299,4685936896273862271023),(1300,1040435979809603750),(1301,589329584920792349826102902918),(1302,3726494533608876089364),(1303,594544975573147703),(1304,810698514488557588),(1306,32947065759492297493610504),(1307,1040457421293019305),(1308,572004986935435337),(1310,67076383744045),(1311,117111478452360),(1312,436900846270406673),(1313,436900845800644625),(1314,414361955600842797),(1315,3210102794784923336711),(1318,8560329705974398263431),(1319,125906229543045),(1320,127005875388591),(1321,119687567288493311217205314),(1322,7859258839086304477311),(1323,554003234286264358),(1325,959382182841196677),(1326,382838957433856029),(1327,572010484694507549),(1328,1098994319703179412),(1330,1031442526463664276),(1331,4021858626415561875526),(1332,121502545199184),(1333,8560104498502420471974),(1335,120960574890117),(1336,69826371133527),(1337,53332153114644),(1338,262474119626695511910847709250),(1340,6678266345769281429577),(1342,9076870068535266394151),(1343,1182081070102033059742419758270957438919294980),(1344,53332018872340),(1345,963857190199500862),(1346,69825498636350),(1348,4464494902046164852741),(1349,50582702825532),(1350,73753182900152593737392292),(1351,118761551528117),(1353,36573843213834234657816612),(1355,69825498636373),(1357,14496718984),(1358,463904850171043881),(1360,14905446626656480772140)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eda199c53b09b9 0xd3a069c00901a6 0x282c365447d810a 0x129e02e875a893f) (w 0x71a25cc38906a5 0x111c48f45658a12 0x1686025834a8b27 0x130425e80370735)) (q (w 0x169606d86d68737 0x1b5a2e3c4470dc1 0x16aa2e7c8b91536 0xedc1a545d1840e) (w 0x137a2ebc36306ce 0x36c32b45db8a5e 0x12c17545df81c2 0x178e107819c8097))) (q (q (w 0x17a622784411021 0x183a2f6c29f0459 0x180e13e85ef8406 0x1232307c9150a51) (w 0x38c39b450f8a1e 0x37407386528c27 0x41e08381188c47 0x466197832b1439)) (q (w 0x5522edc31f0bb5 0x2d4357415589b2 0xa1411d8a2c89b3 0x13160a484c48c4f) (w 0xbfa314c3cd11b1 0x17c3ad42ff85c2 0xc3c0b484c08c5b 0x1bec27a87908c73)))) (q (q (q (w 0x123e145848e8c8b 0x1e92323c24d1451 0x13d4376464d90a6 0x16043df464f8e2e) (w 0x14e449f46658822 0x18b6035862c8d57 0x259a19cc5390671 0x5cc2ed46c989da)) (q (w 0x1b864c781de8bb7 0x124a25bc4fb096d 0x50c12d46e3878e 0x1cd602981aa8dcf) (w 0x293a05ec0cb0179 0x13b436a476d848e 0x18e62bb86388dab 0xce23bec57d131d))) (q (q (w 0xb9442043398a02 0x1e5e3a789168f17 0x1b72240c74f0901 0x13d454947a9850a) (w 0xb8617088468fa3 0xa4a08cc2e30231 0xc9c0c34007800e 0xa4e14284c4830f)) (q (w 0x2972262c4eb0e45 0xb8c0c344eb854e 0x28dc1de89ca830f 0x2d434b43bd930e) (w 0x1f7639286f48e47 0x1b4437e84e90dfd 0x1bec27887928fff 0x1f7427986fc9003))))) (q (q (q (q (w 0x13c43d647dd8e4a 0x13a43d648098e0e 0x13a438c48418f4a 0x20143c948478e2e) (w 0x213e2648414900b 0x214e27984e90ed1 0x214c3b384ef0f39 0x169607085a490a7)) (q (w 0x124a42dc035080d 0x524344413f827e 0x1dc06a811c8d13 0x21ae24e8a8c90c7) (w 0x21ee24e81630fc5 0x1d4617782eb0ea1 0x11c41f3858b0865 0x225611e825c8b17))) (q (q (w 0xae4272856f1451 0x1ff43e2831f0a5e 0x13962be84170836 0x1b5a2edc5db0ff9) (w 0x30c08147fd8186 0x9f4020841a8207 0x5400b82e88083 0x1052188c3150622)) (q (w 0x12171c2e305ca 0x28411d814b0286 0xf9c20b400584ea 0x16c42e480ba9133) (w 0x229600e889b8e9e 0x226c453c3e9082d 0xb0c0ba8850918f 0x304067866c91b3)))) (q (q (q (w 0x129e03484a691d7 0x229c36f82030bf5 0xa4c1f488bb124e 0x20540f4823b0da6) (w 0x1b7e11d893d0ff2 0x4ee386813b04c5 0x240248ac23b1181 0x1112480c263047e)) (q (w 0x15c414144458582 0x7f42fe49178ad2 0x24be17886f2923f 0x13dc0a682fd0965) (w 0x12ce2b4840c829b 0xba2498c2bd0bf1 0x109c20380e101b6 0x29bc024493594de))) (q (q (w 0x255e2138404929f 0x21f64e4842710f9 0xa5a4abc30b12ad 0x24043864297884e) (w 0x1eca480c14b1182 0x82c29a496192de 0x15443e289658b52 0x259e06586a68f8b)) (q (w 0x194a4b9c0cb080d 0x4b4366497780c6 0x8c44d49878d5e 0x1cc2858366931f) (w 0xc1a4cfc30b084e 0x268e1ab83530042 0x1abc39080d70121 0x13cc35249a78d9a)))))) (q (q (q (q (q (w 0x1eb427787709393 0x1c64277870e93bb 0xa541668646943b 0x191e2138972852b) (w 0x22d233cc0cf0cf1 0xf5c00949339266 0x153c375497387a6 0x137402683468dd7)) (q (w 0x15f40da4a2389b6 0x207c46f41b58322 0x201c07f481f862a 0x1e7c0a5895c9467) (w 0xcf428284e08f3f 0x28de075873292bb 0x107a476c53911d9 0x28dc3c44a3b8ac6))) (q (q (w 0x14542898a14946f 0x18760ba861c8a2b 0x101620386790809 0x105233cc38d0a51) (w 0x28564e083a50aaa 0x66210fc55f043d 0x13626e84db009a 0x1e12137c55d04dd)) (q (w 0x157e37c878d09ea 0x12fa51dc55d1475 0x1c3a524c30b0a16 0x19ea525c67500e2) (w 0x1c4035867101b6 0x19f406d8976949f 0x3fc4ff8a4f0d76 0x1b9e15286e692ef)))) (q (q (q (w 0x9a4261843b13e5 0x5a418a881f11a6 0x10fc1b8481f8af2 0xbac176841e93e7) (w 0x19542ff8018883f 0x17fe21d8447089a 0x1ee2527c9db0d3d 0x1d4252cc3e708e2)) (q (w 0x6440e1883d00d2 0x79c0d2475181ba 0x105241ec1470d92 0xe1a216c3e7085a) (w 0x10ec2d143878716 0x297617884ad080e 0xc8e4e0832306a5 0xff24e0c3a91021))) (q (q (w 0xb72531c0af07ca 0x48c24a4a6d846e 0xa7c4364a77891a 0x2a1e43683fc94f7) (w 0x9ea546c46d0919 0x115c3234a2f945e 0x134c4dc84d09523 0x26b621f89ac89a3)) (q (w 0xc5c1ce83930131 0x1f6c2378a1a8727 0x26e61b9837906fe 0xb143344a938822) (w 0x2a5620880eb0fb6 0x26ae1f389ab0829 0x106254cc43f1435 0x33c2054a9f8aa2))))) (q (q (q (q (w 0x28060688a009547 0x198a552c45114f1 0x982553c05d00d2 0x21fc460426190fe) (w 0xfc071873890ff 0xe24554ca530b6e 0x15443ae87b3092a 0x2ac05885a30b3e)) (q (w 0x113412782a71462 0x1d743d98aa89557 0xcbc19284809553 0x202442184d50356) (w 0x1eb43ae87b30e0e 0xcbc0378564865f 0x1e944c18575096e 0x153c4a58aa90a46))) (q (q (w 0x7ac0a0859f0aa2 0x2c42d18521026a 0x93c1538a310156 0x2aac098868d089a) (w 0x292445a8770865f 0x148c10d44818f5a 0x1eec24087a51082 0x252c3ae87b30f5a)) (q (w 0x161c2a884eb0f02 0x4d40f581410b3e 0x113415385a30a42 0x15d429084b68437) (w 0x1dc4213869a8acb 0x202442184d5064a 0x52c3d285650f5a 0x153c3ae87b30e0e)))) (q (q (q (w 0x168c0f581410b3e 0x105419785808acb 0x86c3d285230232 0x10443d987ad0902) (w 0x5042cf85870aa2 0x2ac2b285a30a42 0x93c51880a90162 0x252c2758781026a)) (q (w 0x143a10dc44d054e 0x18cc52986251442 0x1ce452385b7001a 0x12b429185030ea2) (w 0x5043ae87b30956 0x15d4435432f898e 0x159410d832f0f4a 0x148405480b10156))) (q (q (w 0x154c2a885870282 0x1e0409a85a31462 0x13ac153894b0b3e 0xfea10dc24f089a) (w 0x112c24a412b8256 0xd0c476432f8792 0x12ae01c885a8903 0xeee04c83bb0125)) (q (w 0x2132287c0351099 0x108c20585658072 0x1e042ba850f07de 0x1a6e46b87ac8a1f) (w 0x115c22a83bb0025 0x11544e281168ea3 0x7c409a82a70d5e 0x1644390816d03aa))))))) (q (q (q (q (q (q (w 0x12ac01c80350876 0x50421180e5109a 0x3ac39c416d91fa 0x1c1c0b682890957) (w 0x5b63c087b70a1e 0x257421a809f07d9 0x10c0d8893f0cae 0xd8c1e983d7005a)) (q (w 0x15ec19e899906ba 0x139c48388410842 0x30c07b86568363 0x1fe415387390d5e) (w 0xd440780a904c6 0x30e3db87810282 0xee41e081bb0a99 0xb5410386da81ef))) (q (q (w 0xd0c3d6849909aa 0x6ee1d087b3063e 0x24fc0dd80f71475 0x1abc22b8455046a) (w 0x149409a82a70542 0x15e448e87210a42 0x30c203840b0876 0x15940d883ef0282)) (q (w 0x1edc28787a502da 0xa9442240c38f02 0x9f42f78141134e 0x108c06140f784f6) (w 0x164439040c38f02 0x159406184ab050e 0x1d32061c7b70f02 0x954005416d893a)))) (q (q (q (w 0x6c621c810a8017 0x2e08e81f30015 0x94a0ddc2a10c39 0x202427c87710616) (w 0x1c1c326819f0aea 0x12441d283ce840f 0x26434643c1892a 0x123452189830786)) (q (w 0x11a4418802d0062 0x88c3d643ed8ee2 0x2c15780fd0f96 0x10ec22686af0196) (w 0x1ce4213877107da 0x2612005c79b08d2 0x2c4188223806a 0xfb607186cc8017))) (q (q (w 0x1c8414387390016 0x1e3c3db87810112 0xa84222450f8186 0x1f2c50c8041054a) (w 0x160411d8845081e 0x1ecc2ef88310d9a 0x2a2b2c78f033e 0x1e3c36680f904ea)) (q (w 0x180e301827a8017 0x1ce411d80f71089 0x1594005811f01c6 0x223c3b881410f66) (w 0x1c8410d86af0196 0x143c3cd878f0112 0x2e3db87810186 0x1244150812f0bf9))))) (q (q (q (q (w 0x6a421d81fd026a 0x7c4103811d035a 0x5ac35781e103ea 0x1ecc127821b1412) (w 0x3de36687070282 0x226a0f0c8d50d5d 0x86c357420780aa 0x1e3c40780cb0516)) (q (w 0x1c1c3db87810186 0x24f4452450f8016 0x1fe411d80f7114e 0x5042ef88310b02) (w 0x86c287800b0e0e 0x1edc3c080c30f1e 0x9f408f85ee81ef 0x211407c86e704f6))) (q (q (w 0x226a2b2c2750476 0x1dc412f832707d2 0x109c3ea841b082e 0xb42b280ff0452) (w 0x1ecc10d80f70036 0x143c00587070282 0x1edc3c080c30f1e 0x113453d841681ef)) (q (w 0x1ce43028229102e 0x11f42e2421b8f1e 0x27d434689830126 0xb7445484d68453) (w 0xb3c11486af0566 0x1dc410d827501f2 0x59440f80ff084e 0x15e43cd802d0062)))) (q (q (q (w 0xb7412484d68063 0xae40f082b30f8e 0x1b342c087d504f6 0x15e401885df1062) (w 0x1e0400580f70e42 0x1e6c28780c30f1e 0x1b342268a0a8063 0x15e4071860501ef)) (q (w 0x123c14487210e72 0x1e0400587070062 0x143c061878f0f6e 0xe14183400b8f36) (w 0x30e1868aa28063 0x78622386b10929 0x40210dc9a50bf1 0x8a621a83b9072a))) (q (q (w 0x97e07480df0dad 0x1ad2193c0e50d69 0x90430e44358f9a 0xaf416181768483) (w 0x26c4461841488fb 0x15961e3848c8a1f 0x102421b80a50ae5 0x15ec2ba83ef013e)) (q (w 0x15ec24040a5893a 0xc4429582528813 0x1b5c05284090202 0x12743768a4d10f6) (w 0x139c3878a1d09f2 0x8a41ae44378aea 0xa72240c999067a 0x1861b1806d00c2)))))) (q (q (q (q (q (w 0x4041da80cf06fd 0x18419f863707ae 0x1bb44cf830b14ca 0xe0c240871909e2) (w 0x18627384370616 0x97a036c0731335 0x2664036822914de 0x18448788470c9e)) (q (w 0xd420640618846 0x14b442b816b0876 0x15d412984c10a42 0x1c8201ac4fb093a) (w 0x187413e406d90e6 0x1c82080c55907ca 0x39438486b50f9a 0x11bc193422981d6))) (q (q (w 0xf0c21d8715091a 0x8a438a42538e42 0xa7623387208453 0xf0c129806d0e25) (w 0x97a036c7150876 0x4bc24a42538ea6 0x10de23787208707 0x27aa240c02505c1)) (q (w 0x5cc459460580d6 0xbec01183fe8c6f 0x13ec20443ff82ae 0x1b5e4b285ac8813) (w 0xf142d483ab06a5 0xf419a46db88d6 0x123201ec35306b2 0x26c219ac46b078a)))) (q (q (q (w 0x1f64146859b03c6 0x24e20f1c58504e6 0x274300474d80ca 0x33c478442f885e) (w 0x97c07d8a128c03 0xf341c140fb8846 0x1ad421d86750e1e 0x39407d806300d6)) (q (w 0x108c129871504be 0x94e231881081f7 0xb2206ac0d50ff9 0x16b44d8820b0b1a) (w 0x97e31786110b0a 0xb72083c455020d 0xf1404a4383855e 0xcc1ce8316812b))) (q (q (w 0xc5e1d18a148067 0x195209fc467027d 0x15aa231c0e701ba 0x9cc36b858d0416) (w 0x8462c284710422 0x21c2181c0210605 0x21821a0c57d0682 0x15ae0b384bd03ee)) (q (w 0x15cc14c809f102d 0x91c24e857d014e 0x15ac0ef40a78aee 0x29c2bb849d032a) (w 0x12f40fb82708533 0x77a0fbc57702ce 0x137404f81f71016 0x12742be80a70532))))) (q (q (q (q (w 0xe6c46f409f848e 0x29e2bb81690c72 0x198c32b87e10d71 0x12c27081970caa) (w 0x91c053809f0afa 0xba2025c0e3093a 0x130401b839b0682 0x91c24e816703ee)) (q (w 0x272a01bc09f0aee 0x1f8c17440a78a72 0x25e452a41f78982 0x5a417683f70016) (w 0x29c270819703ee 0x12742bb8247013e 0x7da053c57d0096 0x136c0cb82eb02d2))) (q (q (w 0x27c2bb849d09ba 0xd720cbc57d0096 0xbac25d853f084e 0x29c1a086390616) (w 0x15dc24e804b032e 0x25e42c8404b813e 0x1274025809f03ee 0xd1443840a78aee)) (q (w 0x14e400941978afa 0x16a20fbc2e90626 0x15cc35585831526 0x13040b4837305da) (w 0xdc0ef858f03ee 0x138426d81950a5e 0x27c2bb82470afa 0x12740258197014e)))) (q (q (q (w 0x4c2c786e083ef 0xbac0b484c10626 0x15dc123857d006e 0x12740cb80a7013e) (w 0x13ec02581f70686 0x9541a78866806f 0xc4425d404b8aee 0x1c4c44586a0813f)) (q (w 0x222c34e40a78ee6 0x2438941f78ec2 0x27a138c7110e3e 0x1104122409f8aea) (w 0x33c1bc424587c6 0x14041b142998182 0x25fa189c2eb05d2 0xfcc2488493087e))) (q (q (w 0x9ec0c2827c8687 0x215c17b84b8830b 0x19bc2fc83870b76 0x229c3dc83e70a66) (w 0x36449982bd0b4e 0x9d40508513064a 0x215c1c48a6685ef 0xc6420d4345870e)) (q (w 0xfce10589b08737 0x13fc43d44b984e6 0x35606b80d4897b 0x23b206bc57512ad) (w 0xb44025453f89f6 0xb4614288d88097 0x21f22b5c699129d 0x13cc4eb45738af2)))))))) (q (q (q (q (q (q (q (w 0x163e0748a948b07 0x49a31cc51311c1 0x13b441e412789e2 0x1aae142891489db) (w 0x23fa095c2f90255 0x15d420242e385c6 0x161428004880b 0x97a080c2e50201)) (q (w 0x165c535425f92de 0x6440da82cd04aa 0xb340258840859b 0x13bc39846e189ce) (w 0x251c24047bb8e4e 0x2652240c3fb07fa 0x110428e851b137a 0x1321b5c3e106d6))) (q (q (w 0x83e2a684dd041e 0x1ff614f85210fd5 0x2652405c84f1361 0x110428d836b0952) (w 0x1f04240436b8012 0x1a7427786a68903 0x246c53a855a8953 0x1c9c01b870e8f83)) (q (w 0x1bbc01b86ec903f 0x1b5a40fc81f09f2 0x287c333837108e2 0x79c0f287ea88e3) (w 0x21120a2c145034a 0x79615287eb03d6 0x20c63b889f90ec9 0xdf241ec0eb0cd1)))) (q (q (q (w 0x954141437d8792 0x211e4af81a48507 0x19bc10583a70c71 0x213e13989b1091a) (w 0x216e06f80e90cd9 0xa3e147828d04f5 0x15ec24e84fd0ff5 0x219e06682688ff7)) (q (w 0x26c21c0c3a90701 0x7921d3c3a7074a 0x34451f41e5850e 0x119c4f143a980e2) (w 0xd5c018835490d7 0x21c611d88888063 0x5843ef8597037d 0x1f7e2248a0a8b2f))) (q (q (w 0xd2a1a3c3471035 0x15c4457434b8a02 0x18062bc85718c02 0xbfa2b1c56314c1) (w 0x10041fe83e307ca 0x1f4e16287d285ff 0x1e2a40dc4e912d1 0x113c4aa487b931a)) (q (w 0x26d443d487d8882 0x9ea43dc4f70aaa 0x22262ac83e31252 0xd7a14ac1910529) (w 0x29bc03683670696 0x3842d2830d00d6 0x32c07f406d81f6 0x124409681e28697))))) (q (q (q (q (w 0x14940dc87ea9117 0x1f6408781e2911f 0x119c21f858b0922 0x229623384b8821f) (w 0x292c21280e90b9d 0x173e387812d0d2a 0x1242457c46d1021 0x15d425b48b388be)) (q (w 0x9c607582709187 0x235e38f819f0c9e 0x19d40ee812f10d5 0x22a0eec7130e42) (w 0x8dc038809701c6 0x1df407581dd07b6 0x1c4438a857d0672 0x235c27e849d0682))) (q (q (w 0x22c40f82708117 0x1c7c0cf827511ae 0x29c419686388117 0xfa42fa85b70836) (w 0x9cc20b82bf058e 0x776233870b0e36 0xf7c206843b1115 0xc54233871b082e)) (q (w 0x33c07d87130aea 0xcb62aa84b084e3 0x77420b8525028e 0x1ad413887170c9e) (w 0x131c48980e30036 0x1c543898467033e 0x1c7c04580fb0e42 0x119c45e81ca8117)))) (q (q (q (w 0x77607587128397 0x22c37681910396 0x124a045c7150e42 0xc5c1b841cb878a) (w 0x12341c4859a84e3 0x292c51943418896 0x1244097812d0fd2 0x29bc489477d88d2)) (q (w 0x235e4d08720917b 0x111c38888bd0e1e 0x22f604587190876 0x235e04588d70e31) (w 0x1bb411a874d1225 0x235c3be800909e2 0x4bc09686750d2a 0x22f424684910786))) (q (q (w 0x11a438f808b0e32 0x1c6c44587208117 0x1c4c07d8711088e 0x1c42045c4370116) (w 0x1c4a21bc0fb088e 0x97a21bc437117a 0x16141a0859f021e 0x9d4385871b074e)) (q (w 0xa74390848d0116 0x22e38a81dd086e 0xc9a0eec46f1485 0x26944d8429d8f9a) (w 0x10de2338416864f 0x1c841148a970e25 0x9f2114c7110e2a 0x9c0d646758ab2)))))) (q (q (q (q (q (w 0xe0441f46958042 0x20fc0be84ec8e9b 0xe8403644ed9252 0x1c2c38d87e909da) (w 0x22943e686b507ee 0x119c1a0827314e2 0x23dc38480fb0e26 0x1b61a685850116)) (q (w 0x23bc1ef80350e31 0x3ec38985850936 0x3640a285bc89db 0x24a441f837102fa) (w 0x29c4452870b09da 0x119c1a08273114e 0x1b438b830b0b0a 0x1c2407d8713021e))) (q (q (w 0x1bb438d808b11ee 0x516198883e80db 0xd04036870f06ee 0x119c4528a71021e) (w 0x1c8407d85850e26 0x1c54384870b0e36 0x1b6114808b0dda 0x119c2b483df0a1d)) (q (w 0x12743898721006a 0x18438c870f0616 0x139c27884f90c9e 0x1c54376822900da) (w 0x88c2d240358e3e 0x1fa403981c7086a 0xd340458709046a 0xd4286871507ee)))) (q (q (q (w 0xd454b8710806b 0x4bc2e740618e2a 0x39435a846f0922 0xd43888447069a) (w 0xd603087130e2a 0x22c384829d0e29 0x43c3e5814480c3 0xb0c53885850682)) (q (w 0x1c3c38d870b04e6 0x119c0458709006a 0x1c8438a80610e26 0x1861e18494806b) (w 0x13631c81fb0099 0x2732036c3e70e99 0x25a045c6bf0b02 0xd3a07dc2d90252))) (q (q (w 0x1c453681299146 0x1f6a111c6bf0786 0x3ec11142299286 0x1afc114842900e2) (w 0x4c409683c30d02 0x11241fb8491091a 0x1be2111c7830d42 0x4a416e42298512)) (q (w 0x1c411b83db01f6 0x160404581e281f7 0x1434412885d0b8a 0x1e24466876300e6) (w 0x1e343c78235049e 0x1e0c0448773088e 0x142455381c6853b 0xa743c284e302c2))))) (q (q (q (q (w 0x5d4423429d846a 0xf7e1a7803485b3 0x1a7a1c5c38b10bd 0x221a21ac44d088e) (w 0x3f42b844ed88aa 0x90c120450f8af2 0x90e123882e8483 0x10022b4c4470929)) (q (w 0xf2c29445718cf2 0x16d432e85d30266 0x10d409e45a58bf6 0xd0449445cf8566) (w 0x193e2c281e504e6 0x14cc0c0893b0419 0x25220c0c2c3040a 0xe344dd42058542))) (q (q (w 0x4d42d184ad041b 0x154405b83fb148a 0xa1c22381d71102 0x24bc20346b58476) (w 0x26ea376c43b0b32 0x21a42008027095a 0x23bc40847098ff2 0x27a444b41818302)) (q (w 0xe744c9470b8af2 0x9a401c89e90a7a 0x44e0898596873b 0xd9229ec23f12e1) (w 0x1faa2cbc501067a 0xe0431c470f854e 0x1d8c50586ba8e23 0x1c4e22480eb01c6)))) (q (q (q (w 0x2a1a38ac97d0d75 0x1c4c34e4717854e 0x1b644f286228e27 0xfdc3b184290012) (w 0xae416987148e33 0x213c09082448e2b 0x9cc2c684910682 0x215c0f6858508de)) (q (w 0x3d435d471b888e 0x1cec38c88310e36 0x1c4e3b287130ee2 0x1c6600480eb0ec5) (w 0x123416383a70c71 0x1aec23782731362 0x167c15082a501c6 0x111c13a87dd103e))) (q (q (w 0x131c3b287710b0a 0xa5238fc7190e26 0x1c7c07380dd0762 0xa56389871909ce) (w 0x106c1a0806d082d 0x1d8c2c088a514e2 0x1dac39d80eb01c6 0x1dc42c28765098e)) (q (w 0x1dc44fd869c80db 0xd412389971402 0x4621d8c7610eca 0x160420d841707d2) (w 0x3ac071801b0ec6 0x112c21f876b0c46 0x1dc43b487138fb2 0xa7c38cc76500da))))))) (q (q (q (q (q (q (w 0x14f434a88428e3f 0x1d9c24c86d510aa 0x159c2bf89190ec6 0x22dc2a485450aba) (w 0xa841528219045e 0x1dac39d871905ba 0x1dc42c286f5049e 0x1b641d8848f0e3e)) (q (w 0x1c5414a806d0ed2 0x1c6214ac7650ee2 0x1d943b887150b66 0xa5614a824d09ae) (w 0xb7414f87130ee1 0x16b21d8c2350ed2 0xae416986bb08de 0xa543b885850762))) (q (q (w 0x98a036c76500da 0xa5615287eb03d6 0x213a089c1130439 0xaa4151810f0682) (w 0x87622685850fb2 0x1f62169c16510cd 0x23a1d8c2730bda 0x8d440981890502)) (q (w 0x1ae43ef8018811f 0x39c071882d08c6 0x10d4248428181ba 0x123e2c082471402) (w 0x4f42e7843b0ad5 0x1afc46a86a08acf 0x10d43ec456b8566 0x159c06283a90b5b)))) (q (q (q (w 0x160414f82b30ad6 0x8dc06243a981c6 0x59412a848f05ba 0x2804071828110ce) (w 0x28dc0f14165848e 0x14041b0831f0836 0x5bc0cd83d700d6 0x7540ec84590506)) (q (w 0x23f408b81b10872 0xe742ae82690876 0x4dc3e380c90f62 0xea45008165021a) (w 0x39c06e8581011e 0x1b413a80eb01c6 0x27420b2c035048e 0x1db432280090fe2))) (q (q (w 0x37404787830cda 0x215a047c0eb01ce 0x594047416f8a42 0x17c2036c03500da) (w 0x14dc32f85f70a4e 0x161c26984d50756 0x168c2cf894b0a9e 0x202435787ad089a)) (q (w 0x22fc0c487b30eba 0x5cc1a7825503f6 0xacc14f879b048e 0x282c366408f8562) (w 0x11342bf878f01c6 0xac404786af0506 0x23e3cd82470566 0x12e02586e10c99))))) (q (q (q (q (w 0x21820b2c0eb0f1d 0x66e3c0800b0af2 0x139c42081131011 0x6d401b864c8363) (w 0x59201bc04b0362 0x23c0cd80370012 0x206201bc03500da 0x182c164404b8896)) (q (w 0x2294139806d8be2 0x2a4376408f88ce 0x5960a5891d0c82 0x4ea0cdc8f31339) (w 0x10ec43f413b8296 0xf841fd413b8276 0xf0c24641b1888e 0x75622f8898836b))) (q (q (w 0x9fa0ecc0070175 0x9d4050827b0482 0x131c297804c84f7 0x6e60dc84ae809b) (w 0x6ea13fc70b0069 0x6ee13a80a1054a 0xbe437b428184b6 0x4c17642838dea)) (q (w 0x12f41a342c9802a 0x9f21a3c49d001e 0x1672140c23b0502 0x175a1a7c2a507a2) (w 0x8940144361861a 0xace1598034844b 0x18ca1ceca8f0069 0x291c2db8a070a46)))) (q (q (q (w 0x15442c380ab0162 0x29142cf88150b46 0x22421d4c23b054e 0xa9c1d4859f0746) (w 0xf5e4df878a87a3 0x1d52104c0cb0411 0x29bc488443994ee 0x132441f44598dde)) (q (w 0x22941a0841b03aa 0x1c04378858514e2 0x1c1c37c88850742 0xdac240445f8df6) (w 0xdae22385850f42 0xcdc074836513bd 0x139c1e9845f084a 0x111c38d87d886cb))) (q (q (w 0x1be407286b308bf 0x1c1437d86f10012 0x1c1a1b2c3650e0e 0xb1422c448184e6) (w 0x11bc37b843b0902 0x273a22cc7070df6 0x4bc34986730196 0x109c22c8491025a)) (q (w 0x1c1c37d846f0dee 0x2832240c36508b3 0x23c24c810f07ce 0xd0429286391022) (w 0x2294538858510ae 0x1692047c7d90b1a 0x22942c6808f13b6 0x215c0f688730922)))))) (q (q (q (q (q (w 0x8740f1408f8fb2 0x29bc4e9408f811e 0x2214047810f8876 0x120435980e50df2) (w 0x1c0437883650dee 0x23e1d087070df6 0x4841d382451021 0x12341a081ed058e)) (q (w 0x215c139859f0922 0x11bc4a084470b0a 0x1c04378845903c7 0xb72122c7070df6) (w 0x2694304436589ae 0x116623e82ab04e6 0x22b223ec4ad0801 0xe041b54481848a))) (q (q (w 0x1be4004887707c2 0x1c1437d834d0902 0x1634408436b8e0e 0x1be444288a50682) (w 0x167c0f687010de2 0x120638385850b36 0x97e139892904bd 0x13b42bc83990249)) (q (w 0xa84349803501aa 0x1264268866f0546 0x266407986ff0ffe 0x1284312825f08ba) (w 0x1c0437889890bee 0x23c3838705069a 0x7b414f82450d66 0x1bdc21083ef0822)))) (q (q (q (w 0x239c53240d586d6 0x35429186fd01e6 0x1bdc12286b30902 0x1bec2cd859f06d6) (w 0x1a4a06ac7070b0a 0x18f44b581311522 0x163410583090be2 0x4944d88491091a)) (q (w 0x1c0421584611046 0xdac37b808f069a 0x1bec2cd859f03da 0x1232047c7070b0a) (w 0x354079c3a708d6 0x23e38386fb011e 0x13b408382b50101 0x43c04740d586ea))) (q (q (w 0xdac37b82450d66 0x75c4c58856811f 0x11842c28447068a 0x1f2c41f410788d6) (w 0x109c1858404821f 0x72e23281ca824b 0xd2064c0c90069 0x10fc24842458496)) (q (w 0x97e2ac834e8497 0xd20acc1590069 0x9b401a42a38f8e 0xab6156803484db) (w 0xd2158c2b10069 0x9a401a40d181a2 0x2fe05f803484d3 0xd2066c0cd0069))))) (q (q (q (q (w 0x15dc01a42b58af2 0x57e0af80348613 0xd2123c2470069 0x58401a42498492) (w 0x59e0b3803482c3 0x5aa0b4c1690069 0x93c0b8416b849e 0xdd6413803482e3)) (q (w 0xd21ccc8250069 0x164401a402b8056 0x108646f8034880b 0xd2240c8d10069) (w 0x22a401a448f91a6 0x12f650b8034895f 0xd2264c8170069 0x1f9401a44d191d2))) (q (q (w 0x159e4e880348a4f 0xd22b5c6990069 0xb9c01a4577941e 0x15e652a803485cf) (w 0xd22c6c82f0069 0x26dc01a459194b6 0x138e27180348b3b 0xd2044c0890069)) (q (w 0x29e401a45a59286 0x9ae13580348b67 0xd2024c0490069 0x233401a45cf8eda) (w 0x18263d880348baf 0xd209bc1370069 0x1f2401a439f873e 0x24604880348c4b)))) (q (q (q (w 0xd231eca010069 0x17fc01a45738ae6 0xb3616680348bff 0xd2053c24f014d) (w 0x219c01a45638ac6 0x180630080348c83 0xd2322caa50069 0x88c01a42438486)) (q (w 0x44e08980348447 0xd214ec29d0069 0x4a401a40fb81f6 0xb4e16980348253) (w 0xd2287c50f0069 0x93c09240358b26 0xc240a0883a824b 0x1eda127c4bb097e))) (q (q (w 0x1c5a2c9c78d1192 0xe041ab469988a2 0x3b433146e1874e 0x1f643c740ed81e2) (w 0xa4e15e829281e3 0xea622682870751 0xea423283d10919 0x284226859f0a2e)) (q (w 0xea6153828704ea 0xf4630e87350b75 0x106a28bc5550f71 0x24da2aaca190bb6) (w 0x4d22abc2790aae 0x23ea2edc2a70516 0x7b433786ed9252 0x1bfe3ec885708c2))))))))) (q (q (q (q (q (q (q (q (w 0xa940d281e70fd5 0x1c22385c28b0286 0x161422384010716 0x21a449287088e27) (w 0x155e0be85568e13 0x27fc06e806f13d9 0x2794339471581fe 0x374248812f0cf6)) (q (w 0x19ce23489ff0e2a 0x12a434983bd0d49 0x1f7c20884290ce6 0xfdc2238a730152) (w 0x2427984f9069a 0x1e441de87928ce7 0x10441a686730df6 0x2427784f309f2))) (q (q (w 0x1cb40f18738877b 0xef61de80a10e66 0x8dc2a080290e91 0x5b426d868b113e) (w 0x21ac18f812f0a7e 0x127427d87b710ee 0xa63d5857d023e 0x1ee401485c70f45)) (q (w 0x1cdc3cc83e108d2 0x3ac3c64029877a 0x1a2a014c7370052 0x27843db43bd9486) (w 0x50c51a453f8d5a 0x171e45c882c8287 0xd0a1c8c3910a51 0x111c3c14673934a)))) (q (q (q (w 0x9cc23787828e2b 0x89c2e286bf058a 0x59c124872b03be 0x15d4134826d0992) (w 0x1e0a113c78f01a2 0x1a8414f80f1089a 0x20b2078c2270566 0x139c0e342278b9e)) (q (w 0x32c51286a08b9f 0x9b238bc78d0152 0x10a42d24719848a 0x22c23780fb0fb6) (w 0x1a843c187730446 0xa2423787d28117 0x15dc0b486f90fb6 0x22c06482b304d2))) (q (q (w 0x1e0c113872b0f1e 0x28ba045c78d01e2 0xacc11c826902d2 0x1e3c18480c90546) (w 0x215c4c5859e844f 0x118424a83cb0b0a 0x88c224813108d6 0x1e0c3a187890d42)) (q (w 0x89c2bb82288447 0x128411180c90566 0x1a043c680f10ee6 0x1e3a113c78f0116) (w 0x128412381370446 0x22c34080f10ee6 0x22c113872a8117 0x271c0a583908117))))) (q (q (q (q (w 0xa5a078c1cd11c6 0xa6451f42238196 0x1814213835f0676 0x13f42d0830b076a) (w 0x109c185836706be 0x89e1da860507de 0x28fa092c5070249 0x4941da84030c0a)) (q (w 0xe5c1db82c8824b 0x15d428587f706c6 0xfc42b684270616 0x49411383b50c0a) (w 0xe541e982c8824b 0xfc411381250ad6 0x13f44fe4125876a 0xd7402f82ea844f))) (q (q (w 0xcfc2d0422986ce 0xf4c02f822706c6 0x15d406185070452 0xc2c2138125076a) (w 0x89c1bf845a844f 0x30c2838229072a 0x109c092822301ae 0x30e1858575076a)) (q (w 0x35e2968167097d 0x8ec0f289c70301 0x112c2c282750142 0x872092c857087e) (w 0x30c36c418188ce 0x276c10e42238ffe 0x1bc438087070df6 0x87637d870708ce)))) (q (q (q (w 0xa8c159824906c9 0x9cc15c821d0d26 0xad437d870708ce 0x23c19886f4843b) (w 0x167c1488638844f 0x10fc2c587b9147a 0x1c04113810f07ce 0x2294538821d0de2)) (q (w 0x1bd437d85850682 0x10444428707011e 0x1184125410f8df6 0x26941f98822843b) (w 0x196432d89890b6a 0x89e2cc8529066a 0x22b2125c46f1281 0x1be407586ef0f9a))) (q (q (w 0x43e37d8707021e 0x89a148c4571365 0x215c1a0828d03da 0x161413981d7088e) (w 0x20442f48518844f 0xb1441f88fa852f 0x5a4320429988f6 0x16ec55087968547)) (q (w 0xd641f28111003a 0xbcc1e4890506fa 0xca40f682ff1312 0x111c0eb810710ae) (w 0x1614277846108d6 0x25340fe8a56820f 0x89c072888483fb 0x1c0438381e30d66)))))) (q (q (q (q (q (w 0x1bdc37a84a10de2 0x2912164c6fb021e 0x23c16442ff8aa6 0x8c12c8152811f) (w 0x4ac495840106e2 0xcd43ee85230a4a 0x111c38288570fb2 0x1bf414186f10e02)) (q (w 0x43c37b86f5011e 0xe8c2c1408f8e0e 0xdac047415386b2 0x23e08786f70df6) (w 0x43e3b787cb0f19 0x22d2141c15f04d1 0xaec20742c987d2 0xb0c2e888508617))) (q (q (w 0x255430d89a28653 0x11d41d643318c66 0x94a19dc3a70a62 0x21a2129c343012a) (w 0x794498433f888e 0x111c39443438586 0xd9643c872886bb 0x4ea1b3c8570e71)) (q (w 0xa742af436b89ee 0x11ac2b243918116 0x87449d88aa872b 0x116412081310fa2) (w 0xe5444482510ab6 0x1cac340808f0512 0x128c25680fb053a 0x215c35f803703da)))) (q (q (q (w 0x1d3c2c2845f0fb2 0x1d8c2df87150f12 0xe4401a83010bae 0x3ee04587850f1a) (w 0x23ec13c817d107d 0xec419a82b908c2 0xa2416c876305ba 0x8e421384d70282)) (q (w 0xe7425782690e56 0xa7c29184c90c7a 0x1e243a787d910ae 0xad404587850722) (w 0x1dcc044808f01a2 0x8763c6878f01f6 0x10ec22686090d41 0x3ec3b980890116))) (q (q (w 0x22e3c1821d0f1e 0xfbc211852710b5 0x34415a819a81f7 0x22c07d83ef0846) (w 0x101406f82e881f7 0x108c06889fe8337 0x66c18a80fa843b 0x3ee0458405043a)) (q (w 0x3fa120c1c7011d 0xacc1fc429d819a 0x1dd414e802b053e 0x191421d87b4853b) (w 0xa0c0b487910b66 0xe3a180c0cd04d2 0x1e6c180829f0566 0x1dd414e87f30f32))))) (q (q (q (q (w 0x10844a840fb81f6 0x21ea14ec2390ab2 0x240c3d283fb02a6 0x130a0a9c7b309f2) (w 0xa7449e81530612 0x1f6439c85a30a42 0x5f414c4153891e 0x1a5c35781b70f7a)) (q (w 0x110422886a90d1e 0x9a20a9c153089e 0x37c33641b78566 0x9b207dc08b01f6) (w 0x23a14cc5610ade 0x584047429d846a 0x22c07480fa8603 0x1af43e6878081f7))) (q (q (w 0xe46300819a871f 0xe5632b87cd1055 0x1f643c081530ee1 0xacc1ef843503f6) (w 0xac01780e5053e 0xe441ca80cd005a 0x13c3a780df0086 0x23c07e828904ea)) (q (w 0x20a43e68848805f 0xbc035805f01ca 0x1ae2017c0fb0116 0x6da021c6570f9a) (w 0x5bc32b41538192 0xa7c184826c82df 0x1ce42eb87d90e5e 0xd7439480bf048a)))) (q (q (q (w 0x6de393819b0cd2 0x54c33b89f50d2d 0x1c9c0db802d00c6 0x19a20dbc0e901d6) (w 0x3ac02f806b01be 0x3ec045802f036e 0x17e1a68036805f 0x159a0dbc2b105a5)) (q (w 0xd7a169c08b084a 0xba421a812d00c2 0x66c415801905d6 0xbc212837505a6) (w 0x22c07480df01f6 0x2fc066865680c3 0xb4e074808a8337 0x3d41aec45f0d71))) (q (q (w 0x3343a786690336 0x3ec04582d3017e 0x1d3c07988888337 0xbec147810081e7) (w 0xff420085110ee2 0xe3428880f303da 0x15442cf81ed0802 0x3ec144886907fa)) (q (w 0x34421a80a90336 0x1de2079c0fb0192 0x1ddc02685230dfe 0x7cc06b848104d6) (w 0x25c04985ab0a8e 0xb7404185c50572 0x223414f81ed0d7a 0xe4c2c287d9066a))))))) (q (q (q (q (q (q (w 0x1d3c11b880f0762 0x9d4173877b019a 0x1d844a589f50cfe 0x3240688435100e) (w 0x13442b880e809b 0x13606880c9086a 0x3d435e888d101d 0x3cc403804d0e52)) (q (w 0x22c06480d1086a 0x184017808f01f6 0x20e0758728809b 0x3941c7409386f6) (w 0x1e92049c09306f6 0x1a6a06bc6c303c6 0x9f43ec817302fa 0x10841348239053e))) (q (q (w 0x175c02180d702d2 0x23c14489470e9e 0x78c3b840d7888e 0x3a420e80d70d76) (w 0x1d3c07f80e501be 0x35e0498447128e 0x3ac39c845f0d6d 0x13404980d701ca)) (q (w 0x22c3a7802f00c2 0x297c361402f81f6 0x1a72026c7a50d4a 0x29a2030c6bb111a) (w 0x87413f409388ba 0xc7206bc0d10846 0x20841cf815f0766 0x37c21280730a1a)))) (q (q (q (w 0x1e9403a878081e7 0x10d403ac7d910da 0x20840a9829f0a12 0x224066815f0506) (w 0x252c154866e819b 0x1e741f182f309a6 0x100441b86a50f4a 0xec20b4c5b307fa)) (q (w 0x18d429185330436 0x1de442b894b0552 0x5a43c0869f0eee 0x5a621a89470e9e) (w 0x23bc01d88650f15 0xff420085850b7e 0x1dc43b387690ca6 0x2a405f8169101a))) (q (q (w 0x251c03a829f04d2 0x6f4281850902e6 0x3cc06682351042 0xbc04484350116) (w 0x1843b8416981f6 0x1362d9804c80c3 0x184026838f0105 0x10d403a829f0b8a)) (q (w 0x5a40ac8161009b 0x22c04480f3046a 0x1a72030c0fb005e 0x1714484888d1392) (w 0x214c4838011055a 0xe640e381c502c2 0x8d421a806109ce 0xbc044808b01e6))))) (q (q (q (q (w 0x16cc32a401181f6 0x3a42ff86530ca2 0x54c2bb831b01be 0x33400880c90566) (w 0xbc07d808901e6 0x56402640118116 0x224079823504d2 0x132030c0bf097a)) (q (w 0x3cc11a80610562 0x1952026c4bd0112 0x37c030c65706ba 0x1a402e80890e9e) (w 0x3ec045802f0022 0x20e064809080eb 0x27d433d404d809a 0x132048c0190ca6))) (q (q (w 0x1d40418091017e 0x22c07d808901e6 0x44037806900ba 0x1f340144011805e) (w 0x1dbc3bf80830d96 0x2372014c08901e6 0x17140ac82690152 0x1dfc52f86cb0892)) (q (w 0x112417c89a90112 0x71a017c0890efe 0x138c0b08509094e 0x13401787a2809b) (w 0x1edc3b780290d5a 0x44045823501e6 0x1d6a014c0fb0112 0x1c62017c0e901be)))) (q (q (q (w 0x1f34365404d817e 0x22c151802e80eb 0x1ab2041c0110f46 0x24614f82b313b2) (w 0x20742b340bf8f6e 0x2fc04140cd8ede 0xd2041c01101f6 0x1dfc06684f705f2)) (q (w 0x3ec045809101ae 0x20c017808f0022 0x4404580290f6e 0xa601181a28023) (w 0x99a017ca970f6d 0xf7c04282ad044a 0x4c4226813c806b 0x1edc15980110d5a))) (q (q (w 0x1a2c0da8034810b 0xacc356844d010a 0xd63db801108ce 0x18f412484d704c9) (w 0x1edc2c2801108ce 0x195427a8008810b 0x246070808b8ca2 0x2c54280e10cd9)) (q (w 0x914133809107ee 0xae40b381b70022 0x17140ac808f05ba 0x7bc048863d04d2) (w 0x2461348011011e 0x9a40ac82350b89 0x171412484d6817f 0x244184816704da)))))) (q (q (q (q (q (w 0x24606d80bf04d2 0x1dd43c081810d3d 0x87c3ff80090ef6 0x15242a18545041e) (w 0x443a784d70a96 0x35e25784d6819b 0x35a066c573019a 0x38c0668429056a)) (q (w 0xe416785c501fe 0x2440db82a30056 0xa6431280110822 0x42015c269017e) (w 0x1e64042877f005e 0x22c4360402b8056 0x22c435e40858e5a 0x2fe2c9877e8123))) (q (q (w 0xae404284111505 0x33612484d705ba 0x242a030c0610cd9 0x2448389091162) (w 0x246048872881af 0xc2405f80d70016 0x27fc030804d01ba 0x10443a780fd073a)) (q (w 0x9a4016802b0022 0x2c26480cc809b 0x10a41fb82b50c7a 0x1044015804d01fe) (w 0x1e6a026c2690022 0x280a030c011010a 0x442088581046a 0x7ba05fc02b00c2)))) (q (q (q (w 0x924062813701f2 0x4420884d7046e 0x1614008886b04ca 0x244213839c819b) (w 0x160413480bf019a 0x1044026802b00c2 0x199400540918022 0x4413480610122)) (q (w 0x19c3a440918056 0x1ab4345823707b6 0x1dfc435812d025e 0x18f43cc86cb0f6e) (w 0xd340488247006e 0xae026802b0022 0x13623284770d81 0x1a3a01ac0350f31))) (q (q (w 0x19e3ec88b1089a 0x24634b89e10d6d 0x3dc357406780ce 0xa7c008806100ce) (w 0x16b2030c02b0566 0xac159829f0112 0xddc0a289b080cf 0x24d40fd869d09f2)) (q (w 0x10d4354869707be 0x10ec226844b087e 0x1d3c033808f10ba 0x119c030802b0566) (w 0x18401580350022 0x1a40af85ce80cf 0x2243c085df01a6 0x18401582db0022))))) (q (q (q (q (w 0xbc44e1824e817f 0x75c1fd849d0aa6 0xd432682891012 0xacc14f87390d5e) (w 0x139c00883e1011e 0x19c05f80610056 0x3340048034819b 0xacc21a801100c2)) (q (w 0x33603387810056 0x1eb42a385411455 0x5cc0be89f70252 0x177c13e85910a1e) (w 0x163411c82b301c2 0x18414483f70016 0xac39c80bf011e 0xfdc005848f0ac6))) (q (q (w 0x182033c0cd00ce 0xd6033802b006a 0x155c26a85a70a2d 0x24d43b28325024e) (w 0x1e6c2c2859f0876 0xa7c3c9880102fa 0xa24015801100c2 0x1e643968089011e)) (q (w 0xe9c39e4067806a 0x26bc19840bf88ea 0x24a429281e703d6 0xfdc05f883f11f6) (w 0x692066c28909f2 0x79c0f587c104ee 0x23ec20989290a4a 0x3341c0883f1362)))) (q (q (q (w 0x1fac21d844308a6 0x161414484f90fb2 0x13442b3866c819b 0xfdc3b287f101c2) (w 0x1e54066879a81a7 0x23c03384c701a6 0xa7c3a782b50112 0x1cb415986a300c2)) (q (w 0xac1ef81fb0022 0x1dd2030c0350f32 0xd43518061056e 0xd601582b3053e) (w 0x139c40081131009 0xf7c52887990012 0x91c01580110eea 0x38c24f4061806a))) (q (q (w 0xacc3568011006a 0xacc03084350056 0x17c42940678056 0x1e0202fc4e7059a) (w 0x17c00480cd8fb2 0xac14f80110b3a 0xa7c066405f806a 0x33601582b3086a)) (q (w 0x33400484f9006d 0x10d4033805f011e 0xac159801100c2 0x1f64005405f806a) (w 0x17cc071804c80c3 0x1d3c4d1873d0c2e 0x88c00882b507ee 0x17c1ef8a510112)))))))) (q (q (q (q (q (q (q (w 0x13601a82470056 0x95448b85790f35 0x91c015805f0562 0xe431b8067806a) (w 0x88c12180490f22 0x29443c983250112 0x91c015805f07be 0xe60088035006e)) (q (w 0xbc40d3817300cd 0x15c4c4835503ce 0x2fc02689550fd6 0x1f641a2843b0886) (w 0xc9401c84a10f36 0x1d3c3ca86a30f26 0x23c15a82b3053e 0x22411182430282))) (q (q (w 0xac02f83df14a2 0x4401a8037048e 0x1264d0800a8073 0xe4030844d0d4e) (w 0xacc14f8011006e 0xf7c528824307ee 0xd4123802b00be 0xde22686ac806b)) (q (w 0xd401b829f11b5 0xd43cc802b0566 0x1d3c0c087808057 0x3443ba877b100e) (w 0x1f5a01ac0110056 0x22743514037886a 0x34406480a9006e 0x4600880350056)))) (q (q (q (w 0xae3db89dd0011 0x2a7201ac05d011d 0x30c3934037858a 0x11342d140398e5e) (w 0x70c047404d854e 0x109406f831280bb 0x271c12c86de80bf 0x12dc3cd85210fd6)) (q (w 0x9d405083250f26 0x1e440a082870f2a 0xa4c3cd40618296 0x185c01881a110a2) (w 0x15d403084188063 0x19e3ba814b0f22 0x1e543cd83450735 0x73c29186f28113))) (q (q (w 0x11c4209838b0ab6 0x2242c283210dae 0x17ec33386e50f36 0x9d405082d911c6) (w 0x8ec37384f90f2a 0x1840184089850e 0x1e441f485750b62 0x2240a4814b00ce)) (q (w 0x2840048775127a 0xa1c11d879504ea 0x8bc0fc403189f2 0x19e1d7863880c3) (w 0x226291838b1035 0x3b2064c50d011d 0x37c2c740cd81ea 0x34e288860e81a3))))) (q (q (q (q (w 0x20fa06bc2e5085d 0x14444c440ed8a26 0x3de03b875081e7 0x2a6207dc20103f9) (w 0x111c43e41138856 0x4a621f88b2824f 0x1209bc32b0675 0x13bc17b40058292)) (q (w 0x5161b68210827b 0xa0209dc1650275 0x8ac0474153850a 0x56e0ad808e82bf) (w 0x23a0acc159011d 0x8cc04741618442 0x59e284808e82cb 0x23a0b4c4ff011d))) (q (q (w 0x140c04741818a16 0x686282808e8337 0x23a0d3c1af011d 0x1cc047406f80de) (w 0x1a6034808e80e7 0x23a032c065011d 0x63404741898312 0x64e0c9808e831b)) (q (w 0x23a0c8c191011d 0x58c047415d82ba 0x6be0d9808e82c7 0x23a0c7c18f011d) (w 0x6f404741b3837e 0x6de0e2808e836b 0x662047c1c1011d 0x67c0b54199833e)))) (q (q (q (w 0x67e208882c82d7 0x286a0dec17d008d 0xdcc0cf86690086 0x41a021c37906fe) (w 0x286c32b822705a2 0xdfc1b982df0c96 0x1d6c329819f86f2 0x59c00886690caa)) (q (w 0x141c27d866b0942 0x1faa021c04301ea 0x24820a1c2a50286 0x32c20541bf887e) (w 0x195c4ed80190846 0x19b40e0c2ed05d2 0x10c20280430aea 0x67c041404385d2))) (q (q (w 0x20e07a86690822 0x19542ba81c10809 0xdcc1748a1b0106 0x1ae4250837906fe) (w 0x84c07a81988107 0xbbc2bd84e109b6 0x3320ccc04305d6 0x7b4069419f8822)) (q (w 0x111c0eb83410b36 0x9cc4f7820b1436 0xde41bf83731362 0x19d448241c18b0a) (w 0x11842cd81ed01e6 0x128422381d711de 0x19a40be81c10b0a 0x19ac25082df033e)))))) (q (q (q (q (q (w 0xde41bf8a1b0332 0x195c061865506e6 0x66433580830ca6 0xc0426040838d72) (w 0x5bc25d417d8612 0x17120ccc2ef05d2 0x5040ae8135053e 0x5bc25f419f853a)) (q (w 0xba40be8447033e 0x334334416f85de 0x10ec20680a90ff2 0x50420882ed0332) (w 0xba40be85750982 0x10c177816f0caa 0x20e35c80830cda 0x33621d88830ff1))) (q (q (w 0x5aa041c0830eb5 0x78c32b416b83ea 0x15d432a8a1b02df 0xdfc1b982df0c96) (w 0x12ea0ccc08306f2 0x6640b5c4c102d6 0xbbc17480430022 0x67e14e81b68333)) (q (w 0xde41bf8483083d 0x19520e0c083023e 0x704211816f82de 0x70604182df0c96) (w 0x195c33581250cd1 0x14840e0857b0afe 0xba40be864b0976 0x496021875b05de)))) (q (q (q (w 0x192c092857502dd 0x20f2041c08305be 0xba4177817d050e 0x42021c75b0086) (w 0x10e3ad80430516 0x20c33641258332 0xd8a021c1250086 0x324041c42500e6)) (q (w 0x49617582e90ca6 0x5be17c8a111435 0x13cc1bc837f06e6 0x7060218651024a) (w 0xdbc20380931475 0xf344fa8019017a 0xba40e086551436 0xdfc1b982ed05d6))) (q (q (w 0x10c092834d06f2 0x108c0b786548127 0xde41bf83730126 0x10c328812509e6) (w 0x60c2d54093809e 0x3241b140bd8a66 0x15d4260416f80e6 0x9541c141c182ce)) (q (w 0x194c024866c8387 0xfdc21184270cc6 0x194c46586628093 0x9d4024816f107a) (w 0x194417481d3033a 0x126263817305d6 0x12602481710021 0x148432b80cd10ad))))) (q (q (q (q (w 0x440b88575013e 0xbb40a082ef05d2 0x2142066c37906fe 0x6443348287045a) (w 0x7c40ac80490cd6 0x5660d3817302ba 0x3360ac81af0199 0x6415387eb0015)) (q (w 0x27c0be85210386 0x6440c4866b0092 0xbbc0ac80cd0cd2 0x69c1fb837906fe) (w 0x1263ad82e9035e 0x210c12d85950a79 0x3ac33188cb06b6 0x192447186690a4a))) (q (q (w 0xa2c0a5814d0f52 0x1264329864b05be 0x204452e8322813f 0x94433185870846) (w 0x192c16f88b50ab6 0x3362778499136a 0x21b40a6c44d1135 0x53c0664159813a)) (q (w 0x21140a881590152 0xa1c11d89bf102a 0x27c32840cd87ee 0xba4323840d0aea) (w 0xc0a04fc0cb05da 0x8dc0d6867b00ae 0x187c15c82dd0432 0x2f440885f91046)))) (q (q (q (w 0x1264044814b0daa 0xa2c477864b05be 0x198a044c58509e2 0x30c02186531342) (w 0xa7c15080890ca2 0x27c21d859f147a 0x16141fb89db0032 0xf341ab40898cae)) (q (w 0x45c14d810a813f 0x168c14f85c505ba 0x64065840d0876 0x1bc040866d009a) (w 0xbb41bf829d036e 0x1240ae85210a56 0x15d40b381c10976 0x1f6a024c2ef05d2))) (q (q (w 0xa741d8846708de 0x10ec43940818cae 0x15742bd840d0cc6 0x26e42d4410b85d2) (w 0x42c26d852f14e2 0x161417582ed05de 0x5c404982408217 0x13140e981610cc6)) (q (w 0xde4328852f0a3e 0x6e43f540938cd6 0x153429089ad138e 0x23bc05e8093053a) (w 0x32c085866b0932 0x195c2c289f50032 0x1944279864b05be 0xde41b983dd0092))))))) (q (q (q (w 0x24e33d83cd069a 0xa8404081131021 0xde41b9864b05be 0x13cc4da80bd111e) (w 0x195c2c288ef0932 0x198a040c0490ca2 0x33433489a101d6 0x195c2c280bd0102)) (q (w 0x1944279866b0932 0x5c412040818092 0x42c1e1809900f2 0x1bc4ed80190196) (w 0x66c049865702ca 0x5ba024c0490102 0x1243364081884e 0xba417580810ca6))) (q (q (w 0x2064d286d68093 0x17ec333866d066a 0x1b742cc85230bf2 0xb641b5813b11c6) (w 0x52c32b858503ca 0x124145864b05be 0x198c211883d0476 0x24c0cc86508127)) (q (w 0x24e33180490516 0x15ec19c80e51301 0x2a433584071332 0x30c3288a2d0dba) (w 0xbbc17480930ca6 0x20f411d80490516 0x49c6630846 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,262460819782265594581468094482),(3,10847144913293225033747),(4,66527433515093),(5,11073994836),(6,1769950938648330244),(8,52),(9,119860593524869),(10,119860593524871),(11,119860593524883),(12,702641815212294172),(20,16926732546704361415311365),(21,1035937873914421333),(23,65977207939157),(24,36573548210057988215840809),(25,116561655931021),(26,9195020328),(27,4685936895723972141087),(28,959366782899519542),(30,807168341448901064183173947460),(31,4464503924088960884743),(32,3468379729814993911815),(33,1031442521966821508),(34,963883583378350217),(35,66524144902182),(36,64380686947303452697862184),(37,314470321470447075263718572076),(38,59380137893917),(45,8523702359),(46,1044926384022028328),(47,8523364146483743998084),(48,1062952877763625100),(50,79723788017704),(51,4095636603756207259692),(52,9195003944),(54,32038858770779428822024222),(55,9731907624),(57,13490004008),(58,711638568166760503),(61,923334691171475592),(64,67299590962999948704284397254835011650),(65,8560257634635324358696),(66,819742002123636823),(68,4320514764573162573858758013132841),(69,564564736369625805149405110313),(71,8560081975006121230376),(72,6715326497341831913526),(73,527406587472309884504309940277),(74,436892599463444511),(77,8523210791),(79,3837359656632313847816),(80,1491011),(81,990895282651824275),(82,69823915677937673894011027),(83,64685353471478738324987954),(95,40545916528959929167898539037855129670),(97,15369674953),(98,711654512695975969),(100,15638011944),(104,118206359396415),(105,4021840609816753848364),(106,66196547653035009932132484),(107,262472003489934794403223273493),(108,468430991934283783),(118,33551455035463848864268334),(120,13429648552865250582569),(121,32946918338680239438708780),(123,66801010639403517983391877),(124,117659959279749),(125,572014334193311791),(128,2150145892881106411133065826213892),(129,8117526762517597233299),(131,172883549119463450153866410536890612072494),(132,4685896367175817945126),(135,963880279473971294),(138,7248511027),(140,262474421489161483201370275844),(146,7932757550916841308200),(147,32039965697035886888763408),(148,53332421566496),(149,3837377681477190885412),(154,414364154825449508),(155,69825901289551),(156,218259904036963),(157,534854476256143907571580182569),(158,2576165634704761121306273781309484),(159,572010484829118496),(161,38387231947762527094775816),(162,38387305941925298331689004),(166,29319882598366382242447364),(169,32038563600349103835463684),(170,262473513614020486333089488900),(171,10773348927599370608644),(173,95118829854760),(174,125905692565544),(175,11879686184),(176,11879702568),(177,125905155432488),(178,11879456808),(179,15638241320),(180,128108608659496),(181,604184865318429929678664278057),(182,8560329707622524969126),(184,1026915284114505781),(187,32038784983802034472189980),(191,4464575992130506661895),(192,128108474212392),(193,468430992672546863),(194,88859811129698100147716102),(195,2150158273491089243907087965470759),(196,100617059360808),(197,14757823148216879308818),(198,127005338427432),(199,100616522227752),(200,127005875298344),(201,127004801294376),(203,8560329705974398378119),(205,15638257704),(207,127554490007592),(208,128108608430120),(216,53332153114692),(217,1044931881714614312),(218,792724804889280552),(219,1044931881714384936),(221,262461726476630302804435681284),(222,544992183452082217),(223,53332421115935),(225,824255500510396573),(229,436896997912944672),(232,1806001728584532012),(234,6510305367),(235,67076719550524),(236,48854727042711423712964458425834708996),(237,32040297805993102333558828),(238,572010483889201169),(239,12483674284),(240,53332018831392),(241,4685950429614746124319),(242,572023676820955181),(251,64080447839805958127001650),(258,6174498869),(259,207995991008910979545320988678),(260,972894631259349149),(262,4021840607618468773892),(266,963857188186193952),(275,314468810202492093086023884866),(276,70125667467947571225444484),(288,1044931881580167208),(293,69825498406943),(297,17614238526070640830823786998963372063),(298,12819292332),(299,702630817612669013),(303,549484788030283821),(304,414364154623983636),(307,10671390840),(311,134702926586022),(312,8275485593014081778220100504617026),(313,8523595838),(317,32038821868284631769751556),(328,7859236316688510255249),(330,571987942558769172),(331,2150145891370613264440178894028844),(334,1450024),(343,12685000861),(356,56630687899667),(360,571987392802971689),(362,495453140528439366),(364,31434137593042084462665764),(367,80273342496835),(368,262473514794756239832910438404),(369,1787980734951661572),(372,108311694327940),(375,124804368744580),(383,553993335459979309),(386,11953940561512800755716),(387,11953940565911115702276),(389,265743168031858719),(392,1031444175731146949),(395,468430991934496847),(396,2576128491667288936085707345477676),(398,574473094970082794893887996036),(403,122408425204430165802319938),(404,4686022464666782310447),(406,486445941139333156),(407,53331481927712),(408,1182081069604059418390190195560087866774667280),(409,9076843046387410395302),(410,572010485164662857),(415,59380138156052),(416,67076719624269),(417,122106193799066102127845429),(418,572014332448677958),(419,40878466961411727328514890921005203589),(420,846773495492517975),(421,118761551274120),(423,549469944421957677),(429,2150190453584401461496005454520324),(432,4706088545755149238312969694134405),(434,7822239228153448603702),(435,100062806638646),(440,15053020595190753755202),(446,436895898267099168),(448,8523472967),(451,468425493705203782),(453,8187912261),(467,8523489359),(468,36573585103536239895969821),(472,96765546840156),(477,932341889620869256),(478,5313202778516258103327),(480,101553347930352102320373776),(488,36995442276003597423411863691861632971538744623108),(491,17614360242814206205335140264210481156),(492,2597141),(502,12281954334),(511,722987209224468274106188791845),(516,127008962699471),(519,34088619008053),(534,51133398310982),(536,12281708574),(538,116558702321757),(539,69825498636370),(540,36573585126067982062493727),(542,436899197338517535),(546,17614339905927684190041041413173665798),(559,572010484694794271),(561,116560514547796),(569,824228557240393815),(574,4021845122214286106644),(587,1022374296796299300),(589,69824827506767),(594,4501496501875354517541),(596,8486403079601895841820),(597,14429438006),(601,9113790571682171748500),(604,8523595823),(607,1062977070777794724),(620,702630816807034901),(623,1071984270166769830),(626,8523220012053610348631),(629,46733002711069),(630,8080633274370178130068),(650,544994385696727110),(653,7248502869),(654,6107603004),(660,1639370194458083372),(666,1648378493358686254),(667,1648386740299874350),(670,549493036447866899),(671,85769960824863),(682,70126220505419381507293239),(692,53332018855968),(696,110016271425549869557055508),(704,117658348167263),(715,8523368657784785150085),(727,572017632325591071),(728,1751936540138848260),(730,1751958533056086060),(731,1787965337157812228),(732,3394583746320766631956),(733,1823994134176776196),(734,1842008532686258180),(735,57181383336013),(737,15089760920264280948740),(738,103365905580191),(739,972888032712826966),(741,3252501),(748,3318049),(749,4464526426143239471133),(752,3252517),(753,1035927981732978822),(755,3350821),(756,262471398990104467996261335084),(757,3252519),(758,11811676221),(759,38085074311364760010285086),(760,1769972931565568044),(761,14352044320389790793794),(762,1783483730447679532),(763,14499618272979467206722),(764,1819512527466643500),(765,1842030525603495980),(766,3910970979345934680080),(769,311992928684890625759332630558),(777,10671292470),(778,67076987781165),(780,3219781),(781,3252549),(782,2150098843603716459575852614696964),(783,3318085),(785,109963444781128),(787,454893802491289620),(788,3837359656632179826705),(789,3318087),(790,110510717608056),(791,14942340130748496445506),(792,14647120165776485146642),(793,14610298737421724516418),(796,4095636594410358423596),(799,3318097),(801,3318111),(803,990909029500354717),(805,80273342496875),(807,21103948867120189582488760444699205685),(808,1026900988382969956),(809,900800198816596040),(810,954843394345042004),(811,80273342496894),(817,963850593599782998),(818,86867928866901),(820,819735405523927094),(821,1035908187637710950),(822,80273342496864),(823,314470321470415540720478142508),(825,551278538056528997677131735270465764425760),(828,1639370194458026028),(836,48851238468251133071118254148711137285),(840,57181383041069),(842,3837233546495422439429),(844,46732801187860),(853,454896551404675113),(856,5704917069),(858,36573585094538386959949877),(860,711649014467035166),(868,486445391383175204),(871,574473094970082794893888102536),(872,1035953266741813289),(873,4464566959640202780692),(874,463926291520200745),(875,13503588686185123004494),(877,38387896246746154290192452),(878,463901551636160553),(880,572014332582895624),(881,436900846203306001),(882,463901551636135977),(883,252230719546695721),(884,10671390816),(885,4538394495273078022217),(886,2576138398512259912545276376047660),(897,31435281412775142526058503),(900,299609297937183944940527648788),(901,38387859353233815333314598),(902,31435797858561011640344617),(903,69826236555293),(904,38387490409355038364647468),(905,2576165630472856602304527909355540),(907,7896165812187706089525),(910,14462814841979846115358),(913,6715317451105015078933),(914,1026930674324283433),(928,119860593524856),(930,8560262138233944604804),(932,12282003576),(933,114358941221000),(935,67),(937,118761551102085),(938,66524614680629),(939,572023676820955167),(941,80273342496888),(943,270246767659229204),(975,1026879545892315177),(988,463922444504809545),(989,8486403093895547002934),(990,69825297047583),(991,6308946005),(993,59379802611780),(994,13503588675189469765710),(997,56631157776457),(998,69825498374175),(999,1071984270166614182),(1002,6308945971),(1004,8523579452),(1005,8859074590),(1008,69824827531295),(1009,8560320698775009263749),(1011,119305065365576),(1013,8523710524),(1014,51682885673030),(1015,2555846082063747991168796903096350),(1016,119303454752840),(1018,59849059762110673145364496),(1020,544965795038658580),(1021,1040457422434017446),(1022,15906349183),(1025,977381180335259702),(1026,1035953266741813344),(1029,4685945929314257789010),(1032,262470492037476332793191841836),(1034,544968543952085012),(1041,69825498669118),(1045,14429487134),(1046,12282003542),(1049,67076719288349),(1050,14496727049),(1052,118757793005701),(1054,968354193227153462),(1056,1035953267077488745),(1058,270246767659229220),(1061,572010484829143110),(1062,14429487230),(1064,279253966913970214),(1065,1035953272043544681),(1066,31435797804513967284232230),(1067,8523710556),(1068,436895898602479645),(1073,8117526762517462917253),(1077,572010484829167648),(1078,6174695484),(1079,53332018757692),(1080,3136216739298283003933),(1081,572010485164728400),(1082,436900846605959197),(1087,3726656667044154875945),(1095,572014334059495469),(1097,53332622417937),(1098,270248416993779732),(1099,9002984003701568995476),(1101,3099179116718851145732),(1104,495453140528324678),(1106,69825498636335),(1107,6308945939),(1111,17614238573117500627372516487536672799),(1112,69824827285535),(1116,118760745967749),(1117,30790016876563),(1120,3726512549656854413353),(1121,1062976521022120100),(1122,1035937873579024425),(1123,28412966872730374338822148),(1125,463926292795432998),(1127,14832099388),(1134,454914145604149268),(1137,32439351549988),(1138,8117414159882394960005),(1141,117107988676704),(1143,572024229798355023),(1146,3837174995301750185989),(1148,100059383767081),(1149,8523726910),(1152,17282012676570774013580267975096999942),(1155,1026930674659958889),(1157,8412616117600708796470),(1158,8412670170691841892436),(1166,486445941139406884),(1167,3910970979345800421392),(1169,831924723608170158329017245737),(1171,34088619008019),(1172,2576128490155799620174094440783916),(1173,53332421550148),(1174,572010485097603104),(1182,252231819058290695),(1184,69825297080351),(1186,876604),(1187,876636),(1190,69827176046639),(1193,3984965149810598518789),(1196,8523395679932775022793),(1197,166075409255384171247969878629070812626950),(1200,876638),(1201,6174416941),(1203,1035945022283628572),(1206,468429892825489444),(1209,119860794826885),(1210,572024229395554336),(1211,972858888204566544),(1213,572010481137737757),(1214,69825498431519),(1216,122610379243678),(1217,11879301136),(1219,711654511488016417),(1223,3099219652963989602310),(1224,981902380337037398),(1228,1040453574143418569),(1229,8523368657784785150088),(1232,572013784035156041),(1233,802216581217963559589350285382),(1234,122408425186410819356295234),(1237,59379735519302),(1238,7248552027),(1240,8523726942),(1242,468429893161033801),(1247,463901551636135943),(1248,2150170653798176453410861072367660),(1251,7248240693),(1254,436900846605951005),(1258,436900847075713041),(1261,69825498357789),(1262,1035937873914699881),(1264,69825498177565),(1265,53332622876704),(1267,118757189099653),(1271,69825297080375),(1272,53332153114655),(1273,123314344747336098625716290),(1275,900805697045774433),(1279,14496727175),(1282,103363824836702),(1286,549493036112338997),(1297,609138438975003871660595593416),(1298,544965795038601236),(1299,4685936896273862271023),(1300,1040435979809603750),(1308,572004986935435337),(1310,67076383744045),(1312,436900846270406673),(1313,436900845800644625),(1314,414361955600842797),(1319,7822122118620218294325),(1320,127005875388591),(1321,119687567288493311217205314),(1324,572013783632502857),(1329,50583239565331),(1334,12752224401),(1335,120960574890117),(1336,69826371133527),(1337,53332153114644),(1339,436899746759041055),(1342,9076870068535266394151),(1343,1182081070102033059742419758270957438919294980),(1344,53332018872340),(1346,69825498636350),(1347,50583239622676),(1348,4464494902046164852741),(1349,50582702825532),(1350,436899746759172127),(1355,69825498636373),(1357,14496718984),(1359,8255103046)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13e432880c30ca5 0x12404980bd89ea 0x1c0c0a6866c8127 0x98c2ac823f004a) (w 0x52c460870d10fe 0x22433540cd87ee 0xba42ba816b09f6 0x42e336804905de)) (q (w 0x22602480890cd9 0x8a432b83c310e5 0x109c323843b0a02 0xcd4076411385d2) (w 0x28e208bc91d0a46 0x45c31c8599065a 0x195c4528a71028a 0x22433581130ca6))) (q (q (w 0x238c15382a50032 0x192c16f866d019a 0x52c04980bd0516 0x44024810b0ca2) (w 0x2dc05781528033 0x12fc33487130282 0xa9435c852101c6 0x195c3ec81e310ae)) (q (w 0x192c16f84e709f2 0x111c328801105d2 0x198a024c0190caa 0x195402480090086) (w 0x12633686510032 0x2dc05781531079 0x198c33684470b72 0x124250814b0116)))) (q (q (q (w 0x6432a864b0516 0x96446e40498022 0xbe4223812b10de 0x10c32884f30113) (w 0x2a5c32b4043824a 0x6432a80430cc6 0x1d6c33680490022 0x6a4348891e8033)) (q (w 0x15643814043835a 0x1fba024c25b1202 0x62045c9ad10ae 0xb6016809381de) (w 0x67a049c0690125 0x56c12a40af80e6 0x77a05ec05d1452 0x109c1b040cd82c2))) (q (q (w 0x1fac3c7400f801e 0x42e143801081df 0x44e54d80e70031 0x1a2208bc19109c9) (w 0x17ac171800100aa 0x3ac3ab872c8003 0x46e14f811a824b 0x1f8a095c8eb01fd)) (q (w 0x5160b4849d02c6 0x1b020a6c315112d 0x3840954125824a 0x5660c8819e8257) (w 0x5c40ef824d0179 0x6dc02e815f02c2 0x1d1205ec1a10322 0x44a007c0c9001e))))) (q (q (q (q (w 0x178c02e41138ea6 0x1ba40b1815b8482 0x4aa0afc0e301c2 0x1dd43b287f100e6) (w 0x2282095c7990012 0x7940958325027a 0x1e643968085050e 0x11cc3e540858022)) (q (w 0x1cc007413d810a 0x21409e87650fe2 0x10440048775098e 0x37400c400f8f32) (w 0x238c53f801b01ce 0x5fc0a5888f0a7a 0x1d9406187910932 0x243ba85850f2a))) (q (q (w 0x443cc800f0516 0x10c423c82e2810b 0xc941a28a590c66 0x1e543a38137010a) (w 0x5e44918810827b 0x238c0d48357035a 0x17cc31d814900aa 0xd1409e87470f2a)) (q (w 0x4dc042832514b2 0x443cc800f0516 0x15436e872c80ab 0x1e64008800f0516) (w 0x1f840af86c0801f 0x1dd4278807309ce 0x201427787650186 0x3e2638799001e)))) (q (q (q (w 0x63c06e81630031 0x45a02ac19f0482 0x1e4c07186c108f2 0xeac31c4085801e) (w 0x1f5409ec41b0dce 0x12e44d880110516 0x3c04284791282 0x256a042c4310f32)) (q (w 0x27bc15e82a1124e 0x1cb20afc23b0b0a 0xc63cc80850062 0x1b0401881450dd1) (w 0x1e4c042872d1162 0x1dd40618765001e 0x57c0ed40318022 0x794194803f141a))) (q (q (w 0xc41f0849b0022 0x16143ca87470942 0x214396810b001e 0x13d40c240318f32) (w 0xbf425a403f8216 0x4ac00385bb02a2 0xc43c888b10d82 0x17ac2fc800f0e8e)) (q (w 0x161408583290bea 0x21439681e50f2a 0xc6446340078f32 0x1b4c0a5895312da) (w 0x166c3f582a7000e 0xca42fa85eb007e 0x1d1c0f287950b0a 0x42c01887910476)))))) (q (q (q (q (q (w 0x1e6400780850e5a 0x148c18c86d6800f 0xfe2fd86670b0a 0x41403e80cd05b9) (w 0x46c08e866d0572 0x1d5449e80cb0206 0x1dd400386a30076 0x10ec2f4829f054e)) (q (w 0x1e5401f859b0fd6 0x79401887910d82 0x1d1c2c283290476 0x1e6408588b1001e) (w 0x106a003c0850e5a 0x1c23a800f8702 0xc615e8754800f 0x1e64042872d000e))) (q (q (w 0x66c0db40078022 0x13d442a403b8322 0x1e003879a807f 0x1f601380250ff1) (w 0x12042c5f10e39 0x163fc875f0542 0x5b2066c2a11129 0x2702081c19102d2)) (q (w 0x16ac16a89b10306 0x4162c284990cde 0x42e292814f0961 0x24a003c0070f05) (w 0xcca049c03b006a 0x6208dc19b031a 0x4e0098015002e 0x6200ac173008d)))) (q (q (q (w 0x1caa00bc03500d2 0x90201ac7290012 0xf14546412b80de 0x21e0438012828b) (w 0x1a620a7c1730365 0x29143844151816a 0x2a020afc23b050e 0xb720b6c44710da)) (q (w 0xa940aa416f82ca 0xa1c40a87f9019a 0x20c187805e82ab 0x64c19e81a100e6) (w 0x36c00b41718ff6 0x6da0bec0ff01b7 0x5860cd8161031a 0x75a0bfc90b0069))) (q (q (w 0x17d20c1c2a10b12 0x1d3c53185b7040a 0xaec16085f4830b 0xcbc129418f84f6) (w 0xfa41a081188333 0x105c20d801b0aa2 0x4663bd846303aa 0x10f41be80950c5d)) (q (w 0x21bc33c85a2812b 0x1874023419d888e 0x60c53186e7034f 0x9d40508a890476) (w 0x6a61448447128e 0x16d42f383ff05b1 0x162432c865d041a 0x168c43688f50aa6))))) (q (q (q (q (w 0x2a1c2cf886f033a 0x6761448447128e 0x4b41fd80950609 0x5dc08086b10c2e) (w 0xb0453b85b50bf2 0x111c4a382750142 0xcfa04ac28d0512 0xf020d7c4470ae2)) (q (w 0x16c41e881e100a2 0xaac0d780ad0222 0x178431f865d0c0e 0x55c2ee85e50bce) (w 0x2542f781a50356 0x111c4a382750142 0x1460ce828d0512 0x25634a88f50801))) (q (q (w 0x29dc2e083c700b1 0x2142da829702f6 0x12b416c81a5035a 0x168c2a9858905f2) (w 0x9d4050859f10de 0x16fc2238095128e 0x22bc43a40598512 0xb040bb812d037e)) (q (w 0x55e14682750142 0x676223847d067d 0x2e615583d90171 0x22c3f784ad1255) (w 0x44443a8495074a 0x6940ce88bb0172 0x16414681570bde 0x9d405080510b7e)))) (q (q (q (w 0x111c04a81a9128e 0xf1c2e140518512 0xd4418282e10c42 0x166223894714ee) (w 0xd4402b81330929 0x176418280ad0117 0x182c3088619001a 0x6b40bd80590596)) (q (w 0x168c1c681eb034a 0x284543886f0a3a 0xa24223809504ea 0x162006c1c9039a) (w 0x1662238a770d62 0xda4358847f0919 0x1764321808b060a 0xb2c30586110c32))) (q (q (w 0x146c3e1817b00b2 0xaa40f681a5035a 0x111c04a800d03d2 0x360e481cd0512) (w 0x340a385251239 0x832006c44700a2 0x5b443785a3004a 0x7841824051888e)) (q (w 0x40430d812d07f6 0x251c160818f02ee 0x1661468289088e 0x9f41fd820d0229) (w 0x251c02c85ef0202 0x14414681a9088e 0xa2400684f909ea 0x196405981ae80b3))))))) (q (q (q (q (q (q (w 0x68a04ac5b502ee 0xa2010c0270042 0x5d40108401003a 0x1441468059012a) (w 0x6a41448447128e 0x3600684f509f2 0x21440c18a630c39 0x251c13a80a10512)) (q (w 0x8ec3734021888e 0x60c53181a6804f 0x9d405080299512 0x1462238963128e) (w 0x268a024c14b0091 0x1d4c00c40598c3e 0x73407989c6812b 0x2ce2ba814c815b))) (q (q (w 0x25205cc0cf0031 0x108c062806f01be 0x215c51e80f2812b 0x40612b8780818b) (w 0x59404c80771099 0xf0c1e6868d00de 0x49a08ac5690223 0x124c24883cd078a)) (q (w 0x45608a8780824f 0x19c441580770e95 0x1a4415412d81ca 0x15a41e683c3025a) (w 0x49a096c11508de 0x1d3c096812792c2 0x21e0438096825b 0xcbc0f289290ea9)))) (q (q (q (w 0x11bc35e80f50e52 0x1dec3a7846b08c2 0x1dc0688272812f 0x19fc03781650132) (w 0x25c24983c3079a 0x21a04bc115025a 0xca4408408780f6 0x7943588205050e)) (q (w 0x121407a87270b0a 0x11ac23786bb0ad2 0x1dc4496876b0e76 0x25e04b876113c6) (w 0x125208ac1510d5d 0x224062412d886a 0x316230846b0b0a 0xdf43a7812d090a))) (q (q (w 0x1d3c0938097022a 0x1a7c4ed8780822b 0x45604b8115024f 0x4543b081510d39) (w 0x10e42554097812e 0x45407286cc822b 0x4a08ac4870912 0x59403d808707aa)) (q (w 0x111c088848c80f7 0x39435b4087822a 0x45623780eb0223 0x454096c29d0761) (w 0x18ac01e4115810e 0x2241a1810705e6 0xf61618335018a 0x1d3c20884890eaa))))) (q (q (q (q (w 0x4cc2ec83428113 0x12341e6845f0eaa 0x21c3a7810d0112 0x25c2238947022a) (w 0x22607286ba810f 0x111c096877108de 0x67a043c0870ee2 0x13c0cd80c5802a)) (q (w 0x26c433783570ef2 0x10fc327838103ca 0x122c24389ef0896 0x41e3c0873f0ef6) (w 0x171408ac15d0481 0x1ddc14e804f02ce 0x20441c5852306b2 0x8140f28329053e))) (q (q (w 0x11842c287d910ae 0xa1c39f877b0912 0x51e3e686bd066a 0x1ec2ea842b0bed) (w 0xf2433f813300de 0x1af40a3848d079a 0x1ca408383350f9a 0x1dec086809701d6)) (q (w 0x21c3c087610e7e 0x3ac0a8869680f7 0xae40b7408780f6 0x21c43aa868d053e) (w 0x41e14386af0262 0xf2098c07b0869 0x122413a80a10822 0xa1c3aa81f7128e)))) (q (q (q (w 0x21c08381310476 0x4c4096809700f6 0x25c03d8087020e 0x1ada01ec07b024e) (w 0xcc25f407b81d6 0x1714296815d00c2 0x9cc237807b0067 0x46c15782dd0572)) (q (w 0x1eec14e857b093a 0xf407584e71216 0xb601681b2810f 0x1a5a043c0870955) (w 0x3d403d409793b6 0xa7404984a913c2 0xf404384ab012e 0xb7415c875480f7))) (q (q (w 0xa7424e811b055e 0x21e4ee89070af6 0xb142978a7d0211 0x1d52049c46f0b5e) (w 0xa7422387d90bda 0x21e03d803d010e 0x1ec14384eb0d5d 0xa742f640a1810e)) (q (w 0x1f64083c75501eb 0x1ec04380a1086a 0xa74016819e80f7 0xb624e8191032e) (w 0x46c14e82af0065 0x293c3bc857b093a 0x1ca414380930d7a 0x1de42bd849d005a)))))) (q (q (q (q (q (w 0x1e043b0890d09de 0xb601e84e700f6 0x12ac3a7845f0221 0x34010403381d6) (w 0x2a24208802700a2 0x6ec023400d8516 0x345318a890fb2 0xcc0168447128e)) (q (w 0x1b9c46080d2801b 0x187c18386da8043 0x230432d814901e6 0x271c15080f111c6) (w 0x112c2c281cd047a 0x58c0474033887e 0x1462238778807b 0x67a03dc4470f01))) (q (q (w 0xabc04c81890a8e 0xa74431807700ca 0x21e4ed87b680cb 0x23e22b84550025) (w 0x2ca030c52d00c1 0x60408a4093819e 0x1f3407286ca8143 0x1e643db80eb0e6e)) (q (w 0x5e407d81aa8167 0x4261c6881081f7 0x12740c8816909b9 0x6543e78a508223) (w 0x185208ac2af0a76 0x29c4125866f054a 0x33c133411b8b0a 0x119c08740cf81fe)))) (q (q (q (w 0x2392093c0b30f1a 0x66c0b08241055e 0x1edc21d81270f56 0x21c35680cb04ce) (w 0x1edc2c2859f053a 0x2a5c3bf40db81b6 0x1e343db80db024f 0x43c3d540db8166)) (q (w 0x64c051875a825b 0x5840db80f9055e 0x43c3d5819b0076 0x32c3658469053a) (w 0x290a051c8cf0f1a 0x28c09340f988d2 0x1edc07c868b00de 0x36c36580870d5a))) (q (q (w 0x28e059878d0ede 0x1efc3bf87e7019d 0xd2a06dc7b708ce 0x1efc3bf410f884e) (w 0x11a429f810f024f 0xd3403980db0d96 0x28e059878d0146 0x29c206dc4670f6d)) (q (w 0x9cc16182bd027a 0x36c3c641318476 0x1f2c09840db8166 0x1edc071873711f2) (w 0x36c059878d0ede 0x151c08a812c827b 0x1dc07b874b023a 0x1a2c06582370e92))))) (q (q (q (q (w 0x3e4356877f0e6e 0x1edc043802f1162 0x4f436584690ede 0x4c203bc0b30f1a) (w 0x184c11d82850dca 0x2cc3c680db0f6e 0x1a2c0318748810f 0x1edc45880f90e6e)) (q (w 0x1b2c059878d0ede 0x99a031c077010e 0x22e43a4407780d6 0x27843f387370d5a) (w 0x1e343db802f1162 0x21c365834d0166 0x1dc067402f80c6 0xbe01780a280c7))) (q (q (w 0x15d418a84b3068d 0x5ac06a831080ef 0x1de24e857500ee 0xe843a0807f04cd) (w 0x1edc3d787591252 0x10fc2258273023a 0x13b415284670876 0xa7c15386ad0196)) (q (w 0x22c43658a970efe 0x1fe059878d0f6e 0x1242043c3cd10e5 0x17e42ec80870266) (w 0x1dbc3d782730586 0xa9403f87b708ce 0xbc45882a70542 0x1fe059878d0f6e)))) (q (q (q (w 0x8dc03c825505b9 0x38c36583bd010f 0x111c3bf80cb023a 0x28e233876f0876) (w 0x1a2a067c46713a9 0x38c36580cf140a 0x1cdc15386ad0146 0xa7c3db846700fe)) (q (w 0x1fe059878d005e 0x1fc093842700c5 0x2cc3c687b708ce 0x44a031c7b700ea) (w 0x1d621380dd0c5a 0xf6c11b80870131 0x21ac097868b00e2 0x38c36580750efe))) (q (q (w 0x1e343db80630e6e 0x1ab403f829f0166 0x2e2017c02f054e 0x59c01e40638182) (w 0x1c603180fe807b 0x5a03ac0691071 0xbc3cc407f81ba 0x266054817c805f)) (q (w 0x28e3b880c30f49 0x8ec12e898f1089 0x2ce1a289a48153 0x1e0205cc57d0221) (w 0x23ea060c02f001a 0x19e036827300ce 0x1b5c29a84610dd9 0x33e2c2832f12ea)))))))) (q (q (q (q (q (q (q (w 0x18c40c5836d0f89 0xa9429287ea81ab 0x3de006872881b7 0x16144a6809b0355) (w 0x4460a5804281f3 0x23ea093c3eb0209 0x202096c533058e 0x27c1ac838105ea)) (q (w 0xc9a040c3cd0b0a 0xd6402384cf0792 0x1f400f809f86aa 0x7e01784ef0e9e) (w 0x26d42ad81270b75 0x7c0aa8499137e 0x1d3c3fc80cd0bf2 0xa1c2c28a270476))) (q (q (w 0x27a00fc02f09de 0x13bc3a7807d003a 0x2cc4d8401d805e 0x2742ad84cb099a) (w 0xa1c11d85851176 0x2ea04fc02f09de 0x17e42e6809f003a 0x276c513874f03a2)) (q (w 0xba00ec02f050e 0x7c00e80318062 0x7e0f2802e803b 0xd4a04fc4990215) (w 0x2ce1e4844b1516 0x3362c2825f1095 0xc9411d8a9f069d 0x172407c85b4824f)))) (q (q (q (w 0x9444d80bb00a6 0x96c131870d047e 0x13e4145814b11c6 0x15c0404025805e) (w 0x175432f80cf0266 0xb443e685f10bf2 0x52c47189db0e9e 0x20601784f90516)) (q (w 0xa2c4a6809b007d 0x81201fc585005e 0xbc27c828b0066 0xcc00786388067) (w 0x1d3c452846714e2 0x3e01784f90012 0x2445280330bf1 0x204204dc02f09f2))) (q (q (w 0xcc4056805701f6 0xbc27c83450516 0x52c47181048177 0xd14317809b0176) (w 0x241458a59026e 0x26e192802f09f2 0x34c4d189ab04e1 0x1884192802f0012)) (q (w 0x11a404540bb8bf6 0xd4c1ab848d054e 0x2ec1e4844b0166 0x13e43a785f90bb2) (w 0x162045c325005e 0x3c4079865b062e 0x8144e38387085a 0xbc27c80090516))))) (q (q (q (q (w 0x15c1984059864a 0x26c04f8143019a 0xa2c52c8137068a 0xc9401784f90012) (w 0x167c29b86ea8137 0x17ec1b483870cce 0xbc27c80590176 0xd6a02cc09b064a)) (q (w 0x1b5446588c105fa 0x166017828b00b2 0x96a04fc755005d 0x343b040b3894a) (w 0x112c4f940bb805e 0x3ce17f8a3c81e3 0x1b5436488230211 0x238c033806d11de))) (q (q (w 0x16140a5803f01b6 0x21fc4b68048807f 0x12601784f50296 0x3a400b88390031) (w 0x394092406781be 0x1c3cd806d805e 0x1d603a882c81f7 0x172082c0670d2d)) (q (w 0x64400580dd002e 0xc3402f40178336 0x1cc19e80e90106 0x4ac4fb405d8342) (w 0x4d40a0819b053a 0xa1c086844d054e 0x19a02fc02f01f6 0x1e3a084c78f0846)))) (q (q (q (w 0x424357805f00ba 0x59400a81b480bb 0x76202fc02f00de 0x231a086c5cb0bd6) (w 0x97412d80230082 0x49601782870476 0x294c165844b0409 0x11c101812508d2)) (q (w 0x8c086860d0eaa 0x1d3c12d825d128a 0xbc1d4823b050e 0x1114023402381f6) (w 0x4360178287081e 0xae4005814f04f1 0x4ae0cd829d05ba 0xa1c23480410219))) (q (q (w 0x10601780fb0476 0xa7c11d82870255 0xfdc02e802f0046 0x104301405d898e) (w 0x106017823b050e 0xa84020810f0d51 0x3ec1d48023054a 0x8e039802f07ee)) (q (w 0x1741fb80170e71 0x9cc07a8124802f 0x10601784670752 0x10202ec0e100e1) (w 0x1c607d801707ee 0xa7407d8349002d 0xefc16b821681eb 0x14ec0c684df008a)))))) (q (q (q (q (q (w 0x1a5c07a82af02c2 0xa740cd80710822 0x3d403f803a81eb 0x3ec00b89db053a) (w 0x38403189768077 0x1a5c4f088930d6e 0x30c03980bd021e 0x119c01d834d084e)) (q (w 0xee03880fb002e 0x18e01d80690fb5 0xbc0318015036d 0x3ec3e6829d0336) (w 0x109c02e4015802e 0x66c07e819e80bb 0x278435080750322 0x3ec39580e30d7e))) (q (q (w 0xee01d8015002e 0x3ac35b89e10209 0x3ec01d842301ca 0x1b3200ac015002e) (w 0x1e3c4f88a730132 0x5407d84290f02 0x27bc38887ec802f 0x3ec2338a710082)) (q (w 0xa1c2c2832903ca 0x31c3ed403b805e 0xec05386bf02fa 0x10a411d82870f9a) (w 0x5426380fb005e 0x3140174017802e 0x5e00b80730342 0x68419e86cf01fd)))) (q (q (q (w 0xb4212817100e6 0xbc00a80fb002e 0x67c29c8044802f 0x64448381030172) (w 0x64427380af09ce 0x1e043c787390012 0x11600b802f002a 0x5fc39384a1044d)) (q (w 0x1d3c08b805b0e52 0x114233802f002e 0x562031c01501f6 0x1ca2034c1a100e6) (w 0x18c0348071952e 0x11400b801501f6 0x1d44e686a0808b 0x1a435f85810852))) (q (q (w 0x1143b9872b01c6 0x11600b801501f6 0x20e41b287230801 0xc74394808305e2) (w 0x1cc0d080eb067a 0x114016842502e2 0xbc07d8015002e 0x2a200bc7ad002b)) (q (w 0x13bc06c82870592 0x11a420d4045805e 0x49c022860300c7 0x8ec14383250a2a) (w 0xbc1d483f7002e 0x5e3c780070ee2 0x42c2a883411021 0x105c0ea82bb0656))))) (q (q (q (q (w 0x11a43aa80630582 0x1a3c35484e90932 0xbc3a783a90d4a 0x1740878023000e) (w 0x1e3c00b80730186 0x8e03f8112802f 0x1f2a022c0170e71 0x1eb400380e30b02)) (q (w 0x1160228771002a 0x1ce4031c4270045 0x5e3c78017008a 0x10439887cb0e4d) (w 0x1c022c01508ce 0x242034c01707ee 0x17408780070082 0x1a4039801707ee))) (q (q (w 0xc8413780be80d3 0x10fc15780ed0312 0xa741d882dd0876 0x276c1a089670d4e) (w 0x2a144d882b90416 0x1da423385850e9e 0x290c3424075802a 0x154233801500de)) (q (w 0x214c14e80e30d8a 0x543b4807509ce 0xf43114055805e 0x62408d876701fa) (w 0xec435d82af087e 0x1a7407182dd0046 0x2a1415c89db0682 0x119c14e85850e9e)))) (q (q (q (w 0x1c03180551342 0x72011c069002e 0x5c00f878907ee 0x5401187870ec6) (w 0x2ca00ec0230f06 0x11ec40a852301ae 0x1afc153870f0f7a 0x43c3c2805d0d42)) (q (w 0x8ec00e80c300e6 0x1e241fb802f050e 0x7601180170b0a 0xec4416843b00c9) (w 0x1604521868102ca 0x276c35080e30d7e 0x1cac3c180170ec6 0x1cac0318023003a))) (q (q (w 0x1e0200bc023003a 0x202c01d401d8056 0x1141f080090f76 0x1c00a802f08ce) (w 0x7e00a8017003a 0xa7c05085c50cc9 0x1c42086b5053a 0x5c3c087390012)) (q (w 0x1cc1a6802f002a 0xec398401f803e 0x22011c01f002a 0x104015c3e11016) (w 0x202a01dc467005e 0xec394803507c2 0x5c01784670046 0x98200fc007003e))))))) (q (q (q (q (q (q (w 0x50426c86af054e 0x62405082410386 0x210403d819f053a 0x24003807309ce) (w 0x5400b8781003a 0x1de200ec01f005e 0x5c00a80fb152e 0x5c08c4023803a)) (q (w 0x8c00e801f08ce 0x7401784670056 0x75a00ec0070046 0x16143b98007020e) (w 0xbc00b801d0f1e 0x8e07186be803f 0x1c3c7874f08be 0x1dcc00f872b0057))) (q (q (w 0x1a3a00bc01d002e 0x5c21280e500ce 0x7e0338016803b 0xb421180e50d1e) (w 0xbc4ed87cd003a 0xe141eb401d802e 0x1254236840100fa 0x4044e680b510b2)) (q (w 0x1ecc3d6823b0f02 0xbc3578015050e 0x2c064815a8077 0x1b3401d83f701d2) (w 0x1cc00f80e5130e 0x5400b801d084a 0x2c02f89f6802b 0x5401683f70212)))) (q (q (q (w 0x7401780170822 0x7c04b401581f6 0x5400b8739084a 0x1adc4bd8696803b) (w 0x3a4072801f012a 0x1ce400e802d0846 0x1cb40178017002a 0x3ac00b4015802a)) (q (w 0xee44c04015802a 0x26641868a6f06be 0x37c00c4017867a 0x2904346401d80d6) (w 0x1f34398401f8d9a 0x1cb401b86c0805b 0xde00a879b0f26 0x1adc01dc45f0e51))) (q (q (w 0xa2c36e80c30e9e 0x5201ec02f002a 0x342020c02f037a 0xcdc1e9835f00d6) (w 0x1094323808f04e6 0x1adc237874f0076 0x1cbc36a82f1012e 0xf600a803d0082)) (q (w 0x5401e81bd0e71 0xb43d6403d805e 0xb601b803d0d8a 0x1b0c270814b092d) (w 0x1d5402382c502e6 0x14041b182f1061e 0x6419e857b002a 0x1094074801d01be))))) (q (q (q (q (w 0xec396403d805e 0x5c3a7803d0d6e 0x3a400e80df0032 0x256200bc425005a) (w 0x25cc00f83f508ba 0x1e6c4cd83c307b6 0x3a400e8019002e 0x3ac212802d01be)) (q (w 0x4bc2378492802f 0x1a0c3d287910d86 0xd8c1e183db061e 0x3a400c801d0b2e) (w 0x109401680df067a 0x5400b84f509ce 0x5e07280eb005e 0xa2c3e686dd0d89))) (q (q (w 0x39401b802f002a 0x7436e87ac803b 0x7601780150516 0x7e00b80f7005d) (w 0x44402580d306cd 0x92c399874f0286 0x290c4d88731025a 0xa2c35b846f0682)) (q (w 0xbc39c8585002a 0x20d400b801d0e4e 0x1ce44ed86970196 0xb600e872d003a) (w 0xb201bc01f0e59 0x39400e80370846 0x24c04086c2803b 0x1f3436386bb1056)))) (q (q (q (w 0x108c2638017002a 0x10cc0a28810805b 0x2742ca85990a46 0x189c09d81230242) (w 0x18743d281990d56 0x6c04982c10576 0x1b344268755008e 0x1d3c01687b30ee2)) (q (w 0x9c211801d002e 0x39401780150516 0x6c3cd806d0037 0x18a41c583068037) (w 0x33c06a81330006 0x4e42ec865f0ab6 0x17e42f881d10c36 0x1d3c01980810bea))) (q (q (w 0x8ec00e84c70822 0x1dec3e682d10176 0x276c2c28027001a 0xa2c00b801b0182) (w 0x1b02001c02f002a 0xc017879b0eae 0x279c068400381ca 0x108c34b86770196)) (q (w 0x276c4be846f1486 0x5c3938739003e 0xc39680030d6e 0xc42001c0eb01ca) (w 0x15d400c816b014a 0x139c21180e90126 0x23143928409093a 0x5c00a802f0006)))))) (q (q (q (q (q (w 0x1d940f18088801b 0x1d843b8876b0e9e 0xc27c8017001a 0x226a001c02f002a) (w 0x156411f82fd0e06 0x52c460870d04c6 0x3601780150516 0x5e00187cd0f1d)) (q (w 0x14a433c838906b1 0x1d3c37080f110ae 0x4cc19786728037 0x176432c801b00ae) (w 0xcc2fc85b50bf6 0x6e4ed80150e9e 0x26944c883a10dad 0x4ec14f852309da))) (q (q (w 0x8243c286dd0d56 0x1c5c3a784270186 0x197c2fc86a10b0a 0xb444ed80310be2) (w 0xa2c01380030f12 0x20200ec02f002a 0xa2c013801b0dba 0x1d8c00a82d1005e)) (q (w 0x1afc3c483f7003a 0xc3c78003002e 0x106c1c0864e802f 0x1d3c233805b03aa) (w 0x4bc371401d805e 0x23d41a085fd1022 0x229c30e8551000a 0xb0402381d5082e)))) (q (q (q (w 0x1d3c207830b08d2 0xbc00a828b004e 0x28c30186aa800b 0x5414580270476) (w 0x5c002801d005e 0xb611d8602803f 0xbc00a828b004e 0x81422580ac806f)) (q (w 0x4940ea808508ca 0x9c3a78037013e 0x7401780150516 0x4a41b8403b800a) (w 0x15c099832f0396 0x16c40ff85d30356 0x22ec42881490b7a 0x1d3c01d817505b2))) (q (q (w 0x54145823b127a 0x1aaa01dc005005e 0x69a01bc015006e 0x113405580b1040a) (w 0x7c01b803b144a 0x5414580270e9e 0x5c002801d005e 0x30c361400587ee)) (q (w 0x1ecc002401f8d76 0xc0038017003a 0x28f421f8186800b 0x26c00780cd0e16) (w 0x161400a828b0e9e 0xf3a007c02f114a 0x85431f83a7025e 0x166408f85f914ee))))) (q (q (q (q (w 0x36c09d803f11c6 0xe4401814b0092 0x2a142338341001e 0xa2c3a78007114a) (w 0x1ccc1fb802f002a 0x161400180050e56 0x1b9c2ac8a38802f 0x433085f50a6a)) (q (w 0x26c425c874f0136 0x541458273057e 0x5c39c4001805e 0x111c0144005800a) (w 0x9c3a787890ee6 0xc0028035000e 0x5e01780150516 0x5c004801d0f01))) (q (q (w 0xc0028035000e 0x77400d4005805e 0x1e2402b814301f2 0x5414580030f1e) (w 0x14c1034017805e 0x8414a8143047e 0xb7414f80ef01a6 0x25f41a082b9058e)) (q (w 0xbc145858508de 0x1d3c00a878f0066 0xc00b8681046e 0x128406187630046) (w 0x5e00183f7000a 0x1a0200dc4270b8d 0xa7c52182b914da 0xfc012846f12fa)))) (q (q (q (w 0x1e1406d801b0ec6 0x9d43a783f7002e 0x1a84002878f0f12 0xbc00a828b0006) (w 0x5c0158772802f 0x5e0018007000a 0x1e0c00b89db0f1d 0xa4400940178006)) (q (w 0x133c385401389da 0x4fc40880ed019a 0x1d3c097824b037e 0x119c1a08a71114a) (w 0x5c2c280150516 0x38c00f401b805e 0x19f43b8801b003b 0x30c25080050ed6))) (q (q (w 0x1a1c000868c804b 0x1413a84691486 0xd040074001802e 0x1413a858508ce) (w 0xfb4002400f802e 0xa402d800e8053 0x1c00b80250002 0x156421b40258006)) (q (w 0x16141a088a50042 0xa2c3f5801708ce 0x72010c02f002a 0xb7414f8021057e) (w 0x8dc3b88a850572 0x5c0018007000a 0x95200ec0c30942 0x8616e808700c2))))))))) (q (q (q (q (q (q (w 0x1643dc85590dcd 0x5414580170e9e 0x13ec08a402b805e 0xabc0fd802b0f5a) (w 0x2c4c18021053e 0xbc00b8009000a 0x2e4b0800f011a 0x2c233846907d9)) (q (w 0x5c0028025003a 0x62005c003000e 0x109c06e89ff1172 0x6c3b8401d8196) (w 0x86002801d0cfa 0x743b3803f0ee1 0x1413a874f0042 0x54017828b0f3e))) (q (q (w 0x400780288043 0x600a879f0042 0x1dc402485ed1509 0xa2c11b801d0ece) (w 0x5c0048005002a 0xeec0474021805e 0x95403c8231023a 0xa7c02182dd009e)) (q (w 0x1e940a5800d11c6 0x1e7c0658009046e 0x54017828b002e 0x840078005011a) (w 0x1e7c00180070002 0x62000c0150016 0x37408980e700d6 0x4002869d084e)))) (q (q (q (w 0x1aa400786ae8017 0x400180070016 0x276c02480a28003 0x541458009054e) (w 0x1c01780170002 0x5e426a400b8006 0x5400b83250116 0x1e9446187ac801b)) (q (w 0x504026852113b6 0x20cc2a7800d0bb6 0x113443f80f3040a 0xa2c00082a7128a) (w 0x1c005802f002a 0x1ff42a640018006 0x1e0411b83db05ba 0xbc00080170012))) (q (q (w 0x6c07186bc8017 0xae4297800b0cfe 0x141c0038a8514e2 0xc3bd87810ec2) (w 0x5c0048001000a 0x3c003400b805e 0x4001877b0f02 0x3601780170012)) (q (w 0x6c14f8a6d0cfd 0x2a1401f80490572 0x3400580070eee 0x5414582750e9e) (w 0x5c004877b0f02 0x1401780030002 0x1d8c06187848003 0x427a84f90006))))) (q (q (q (q (w 0x18e2002c015005e 0x288c18f83a1019a 0x250401c857d09b6 0x13c427380030f9a) (w 0x119c06188c5093a 0x14538852f114a 0x427a84f90516 0x1da004c015005e)) (q (w 0x215c1d0843b0026 0x4940698639053e 0xc39380270062 0x23141fb84f109ce) (w 0x119c1a088a514e2 0x2400f80cb0b0a 0xa2c00289db0d3a 0x427c80c309ea))) (q (q (w 0x7c071802f002a 0xbc27a84f90012 0x13e40518001002a 0x54017800109ea) (w 0x1b4427385548013 0x24145800508ce 0x1600a802f0002 0x1a94002801d0071)) (q (w 0x1c9427a84f913b6 0x400a802f0012 0x427a84f90146 0xc0038015005e) (w 0x229449e8184800b 0x14411d81e51512 0x1de43c387ad0f4e 0xa2c00084f10e62)))) (q (q (q (w 0xc0178005002a 0x298c12c81528013 0x1ad4544844702be 0x13e43c487730e56) (w 0xbc00280150002 0x119c2aa400b8006 0xa2c00084e700e2 0x240178005002a)) (q (w 0x3cc01640098016 0x1ce43d989f10d6a 0x2c004878100f6 0x5400084f90516) (w 0xc003802f000a 0xf8421b80068013 0x1e3c0f180228017 0x243a787890ee6))) (q (q (w 0x106a006c003000a 0x15f429784db063e 0x1de42338a71093a 0x427884e70f02) (w 0xbc00280150012 0xc7c3fa400f801a 0x160410a812f082a 0x83442b80e30d9a)) (q (w 0x6c407980b705e2 0x3c1f0844714e6 0x13d427c828b001a 0xbc00a800109e2) (w 0xc00380090006 0x1e1400587a4800f 0x13d400280070eee 0xbc00a80030002)))))) (w 0x22 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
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
  intro h44 h58 h59 h62 h64 h75 h76 h80 h81 h92 h96 h120 h128 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u127 := (R u128 (R u120 (R u96 Z3299 96) 120) 128)
  have u124 := (R u128 (R u120 (R u96 Z3308 96) 120) 128)
  have u112 := (R u128 (R u120 (R u96 Z3310 96) 120) 128)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1133 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3561⟩,⟨(R Z296 u69 69),(R u75 Z1384 75),(R (R Z2429 u112 112) u127 127),Z3908⟩,⟨(R Z643 u5 5),Z1732,(R u120 Z2679 120),Z4028⟩,⟨Z954,(R u101 Z1901 101),(R (R Z3050 u124 124) u127 127),(R Z4123 u127 127)⟩⟩,⟨⟨(R u1 Z39 1),(R u96 Z1213 96),Z2251,Z3641⟩,⟨(R u65 Z437 65),(R u62 Z1507 62),Z2541,Z3951⟩,⟨Z727,Z1770,Z2753,(R Z4049 u127 127)⟩,⟨Z992,Z1958,(R (R u62 (R Z3183 u58 58) 62) u190 190),Z4143⟩⟩,⟨⟨(R u1 Z104 1),(R u57 Z1248 57),(R u62 Z2335 62),Z3701⟩,⟨(R u76 Z489 76),Z1570,Z2591,(R Z3972 u112 112)⟩,⟨Z883,Z1801,(R u128 (R u120 Z2893 120) 128),Z4082⟩,⟨Z1038,(R u101 Z1998 101),Z3351,Z1038⟩⟩,⟨⟨Z177,(R (R Z1313 u58 58) u154 154),Z2385,Z3821⟩,⟨(R u76 (R u75 Z543 75) 76),(R u37 (R u1 Z1666 1) 37),Z2644,Z4001⟩,⟨Z924,Z1867,(R u121 Z2932 121),Z4103⟩,⟨Z1076,(R u57 Z2067 57),Z3491,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),(R u21 Z1143 21),Z2166,Z3603⟩,⟨(R Z349 u69 69),Z1403,Z2444,Z3913⟩,⟨(R Z669 u69 69),Z1749,(R u120 Z2686 120),Z4034⟩,⟨Z967,(R u37 Z1908 37),(R u62 (R u57 Z3112 57) 62),Z4127⟩⟩,⟨⟨(R u65 Z62 65),(R u120 Z1218 120),(R (R Z2270 u112 112) u124 124),Z3647⟩,⟨Z459,(R u62 Z1520 62),Z2553,Z3955⟩,⟨(R u75 Z767 75),Z1775,(R Z2776 u56 56),Z4054⟩,⟨(R Z1013 u148 148),(R u37 Z1969 37),(R (R (R Z3232 u59 59) u64 64) u191 191),Z4149⟩⟩,⟨⟨(R u75 (R u65 Z128 65) 75),(R u121 Z1268 121),Z2342,Z3755⟩,⟨(R u76 Z497 76),(R Z1574 u32 32),Z2600,Z3976⟩,⟨Z897,Z1814,(R u128 (R u120 Z2903 120) 128),(R Z4086 u112 112)⟩,⟨(R u21 Z1044 21),Z2022,Z3412,(R u21 Z1044 21)⟩⟩,⟨⟨(R u76 Z181 76),(R Z1335 u92 92),Z2389,Z3854⟩,⟨(R u76 (R u75 Z547 75) 76),(R u101 (R u65 Z1692 65) 101),Z2649,(R Z4011 u124 124)⟩,⟨Z929,(R u37 Z1873 37),(R u121 Z2937 121),Z4107⟩,⟨(R u21 Z1081 21),(R u57 Z2080 57),Z3500,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1167 85),Z2170,Z3611⟩,⟨(R Z377 u136 136),(R u21 Z1455 21),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3941⟩,⟨Z683,Z1755,(R u37 (R u21 Z2710 21) 37),Z4039⟩,⟨Z971,(R u37 Z1913 37),(R (R Z3155 u126 126) u127 127),(R Z4133 u112 112)⟩⟩,⟨⟨(R u65 Z67 65),(R u120 Z1224 120),(R u37 Z2290 37),Z3663⟩,⟨Z476,(R u96 Z1537 96),(R (R Z2563 u58 58) u178 178),Z3961⟩,⟨Z792,Z1787,Z2823,Z4058⟩,⟨Z1018,(R u37 Z1973 37),Z3317,(R Z4157 u124 124)⟩⟩,⟨⟨Z147,Z1293,(R u62 Z2348 62),Z3767⟩,⟨(R u76 Z501 76),(R u96 Z1584 96),(R (R Z2615 u59 59) u179 179),Z3983⟩,⟨Z903,Z1831,(R u57 Z2924 57),Z4090⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2035 u56 56),Z3449,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u76 Z185 76),Z1339,Z2394,Z3897⟩,⟨(R u75 Z555 75),Z1712,Z2656,Z4020⟩,⟨(R Z934 u81 81),(R u37 (R Z1888 u5 5) 37),(R u121 Z2944 121),(R Z4113 u127 127)⟩,⟨(R u85 Z1107 85),(R u121 Z2096 121),Z3517,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1182,(R (R (R (R Z2194 u11 11) u44 44) u59 59) u171 171),Z3633⟩,⟨(R Z405 u80 80),(R u85 Z1482 85),(R u57 Z2490 57),Z3947⟩,⟨(R Z719 u80 80),Z1761,(R u101 (R u85 Z2736 85) 101),Z4043⟩,⟨(R Z983 u81 81),(R u101 Z1936 101),(R u62 Z3178 62),(R (R Z4138 u112 112) u124 124)⟩⟩,⟨⟨(R u65 Z71 65),Z1235,(R u101 Z2311 101),Z3670⟩,⟨(R Z480 u12 12),Z1553,Z2583,Z3968⟩,⟨(R u21 (R u1 Z836 1) 21),Z1797,(R u120 Z2838 120),(R Z4064 u127 127)⟩,⟨Z1028,(R u101 Z1986 101),Z3322,Z1028⟩⟩,⟨⟨(R Z163 u12 12),Z1305,(R (R Z2376 u112 112) u126 126),Z3810⟩,⟨Z505,(R u128 (R u96 Z1641 96) 128),Z2640,Z3993⟩,⟨Z920,(R (R Z1844 u44 44) u164 164),(R u57 Z2928 57),(R Z4097 u124 124)⟩,⟨(R u85 Z1066 85),(R u120 Z2053 120),Z3473,(R u85 Z1066 85)⟩⟩,⟨⟨Z287,(R (R Z1363 u59 59) u155 155),Z2401,Z3904⟩,⟨(R u75 Z564 75),Z1726,Z2667,Z4024⟩,⟨Z943,(R u101 Z1894 101),(R u121 Z2982 121),Z4117⟩,⟨Z1128,Z2135,Z3524,Z1128⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1140 21),Z2150,Z3598⟩,⟨Z331,(R Z1389 u92 92),(R (R Z2432 u112 112) u127 127),Z3910⟩,⟨Z645,Z1734,(R u120 Z2680 120),Z4029⟩,⟨Z956,(R u101 (R Z1904 u69 69) 101),Z3105,(R Z4124 u112 112)⟩⟩,⟨⟨(R u1 Z43 1),(R u120 Z1215 120),(R u76 Z2253 76),Z3642⟩,⟨(R u75 (R u65 Z443 65) 75),(R u62 Z1510 62),Z2547,(R Z3952 u112 112)⟩,⟨Z734,Z1771,(R u62 Z2770 62),Z4051⟩,⟨(R Z1010 u148 148),(R u37 Z1959 37),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),(R Z4145 u124 124)⟩⟩,⟨⟨(R u75 (R u65 Z116 65) 75),(R u57 Z1251 57),(R u62 Z2339 62),Z3703⟩,⟨Z492,Z1571,Z2592,Z3973⟩,⟨Z894,Z1808,(R u128 (R u120 Z2894 120) 128),Z4083⟩,⟨(R Z1039 u92 92),Z2011,Z3359,(R Z1039 u92 92)⟩⟩,⟨⟨(R u76 Z178 76),(R (R Z1314 u58 58) u154 154),Z2386,Z3823⟩,⟨(R u76 (R u75 Z544 75) 76),(R u37 (R u1 Z1672 1) 37),Z2645,Z4003⟩,⟨Z925,Z1868,(R u121 Z2933 121),Z4104⟩,⟨(R u21 Z1077 21),(R u57 Z2070 57),Z3493,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u21 Z1144 21),Z2167,Z3608⟩,⟨(R Z352 u69 69),Z1409,Z2450,(R Z3915 u124 124)⟩,⟨(R Z670 u69 69),Z1752,Z2689,Z4036⟩,⟨Z968,(R u37 Z1910 37),(R u57 Z3117 57),Z4128⟩⟩,⟨⟨(R u65 Z63 65),(R u96 Z1219 96),Z2276,Z3649⟩,⟨Z465,(R Z1521 u32 32),Z2554,Z3956⟩,⟨(R Z774 u80 80),Z1782,(R u120 Z2791 120),Z4055⟩,⟨(R Z1014 u148 148),(R u37 Z1970 37),(R (R (R Z3233 u59 59) u64 64) u191 191),(R Z4151 u124 124)⟩⟩,⟨⟨(R u75 (R u65 Z129 65) 75),(R u121 Z1271 121),(R u62 Z2343 62),Z3756⟩,⟨(R u76 Z498 76),(R Z1577 u32 32),Z2607,(R Z3978 u124 124)⟩,⟨Z898,Z1817,(R u128 (R u120 Z2905 120) 128),Z4087⟩,⟨(R u21 Z1045 21),Z2026,Z3415,(R u21 Z1045 21)⟩⟩,⟨⟨(R u76 Z182 76),(R Z1336 u92 92),Z2390,Z3866⟩,⟨(R u76 (R u75 Z548 75) 76),(R u101 (R u65 Z1698 65) 101),Z2650,(R Z4015 u127 127)⟩,⟨(R Z930 u81 81),(R u37 Z1875 37),(R u121 Z2938 121),Z4108⟩,⟨(R u21 Z1083 21),(R u57 Z2083 57),Z3501,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1168 85),Z2181,Z3612⟩,⟨(R Z400 u80 80),(R u21 Z1461 21),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3943⟩,⟨Z688,Z1757,(R u37 (R u21 Z2716 21) 37),Z4040⟩,⟨Z972,(R u101 Z1932 101),(R u62 Z3166 62),(R Z4134 u112 112)⟩⟩,⟨⟨(R u65 Z68 65),(R u96 Z1225 96),(R Z2299 u173 173),Z3665⟩,⟨Z477,(R u96 Z1538 96),(R (R Z2565 u58 58) u178 178),Z3963⟩,⟨(R (R Z798 u12 12) u32 32),Z1788,Z2824,Z4059⟩,⟨Z1019,(R u37 Z1974 37),Z3318,(R Z4160 u127 127)⟩⟩,⟨⟨Z151,Z1294,(R u62 Z2349 62),Z3769⟩,⟨Z502,(R u96 Z1585 96),(R (R Z2616 u59 59) u179 179),Z3985⟩,⟨Z904,(R (R Z1839 u44 44) u164 164),(R u57 Z2925 57),Z4092⟩,⟨(R u85 Z1060 85),(R u120 Z2043 120),Z3469,(R u85 Z1060 85)⟩⟩,⟨⟨(R u76 Z187 76),(R Z1340 u92 92),Z2395,Z3900⟩,⟨(R u75 Z556 75),Z1723,Z2661,Z4021⟩,⟨Z936,(R u101 Z1890 101),(R u121 Z2945 121),Z4114⟩,⟨(R u85 Z1108 85),(R u121 Z2100 121),Z3519,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨Z35,Z1188,(R (R (R (R Z2195 u11 11) u44 44) u59 59) u171 171),Z3635⟩,⟨(R u1 Z414 1),(R u85 Z1487 85),Z2511,Z3948⟩,⟨(R Z720 u80 80),Z1762,(R u101 (R u85 Z2742 85) 101),Z4044⟩,⟨(R Z985 u81 81),(R u101 Z1937 101),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),(R (R Z4140 u112 112) u127 127)⟩⟩,⟨⟨Z88,(R u57 Z1239 57),Z2329,Z3689⟩,⟨(R Z481 u12 12),Z1565,Z2588,Z3969⟩,⟨(R u21 (R u1 Z842 1) 21),Z1798,(R u120 Z2839 120),Z4079⟩,⟨Z1031,(R u101 Z1988 101),Z3325,Z1031⟩⟩,⟨⟨(R u76 Z172 76),(R (R Z1310 u58 58) u154 154),(R (R Z2379 u112 112) u126 126),Z3816⟩,⟨(R u76 (R u75 Z539 75) 76),(R u128 (R u96 Z1647 96) 128),Z2641,Z3995⟩,⟨Z921,Z1852,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4098 u124 124)⟩,⟨(R u85 Z1068 85),(R u120 Z2056 120),Z3475,(R u85 Z1068 85)⟩⟩,⟨⟨Z288,(R (R (R Z1364 u11 11) u59 59) u155 155),Z2402,Z3905⟩,⟨(R u76 (R u75 Z593 75) 76),Z1727,(R u120 Z2674 120),(R Z4025 u112 112)⟩,⟨Z944,(R u101 Z1895 101),(R u121 Z3039 121),Z4118⟩,⟨Z1129,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3525,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u21 Z1141 21),Z2164,Z3599⟩,⟨Z334,Z1396,Z2437,Z3911⟩,⟨Z647,Z1735,Z2683,(R Z4031 u124 124)⟩,⟨Z959,(R u37 Z1906 37),(R u62 (R u57 Z3106 57) 62),Z4125⟩⟩,⟨⟨(R u1 Z44 1),(R u96 Z1216 96),(R u76 Z2258 76),Z3644⟩,⟨(R u75 (R u65 Z446 65) 75),(R u62 Z1518 62),Z2548,Z3953⟩,⟨Z744,Z1773,(R u62 Z2771 62),Z4052⟩,⟨(R Z1011 u148 148),(R u37 Z1960 37),Z3227,(R Z4147 u127 127)⟩⟩,⟨⟨(R u65 Z118 65),Z1256,Z2340,Z3752⟩,⟨Z495,Z1572,Z2593,Z3974⟩,⟨Z895,Z1811,(R u128 (R u120 Z2900 120) 128),Z4084⟩,⟨(R Z1040 u92 92),Z2016,Z3372,(R Z1040 u92 92)⟩⟩,⟨⟨Z179,Z1319,Z2387,Z3824⟩,⟨(R u76 (R u75 Z545 75) 76),(R u37 (R u1 Z1677 1) 37),Z2646,Z4005⟩,⟨Z926,Z1869,(R u121 Z2934 121),(R Z4105 u112 112)⟩,⟨(R u21 Z1078 21),(R u57 Z2074 57),Z3495,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1154 u151 151),Z2168,Z3609⟩,⟨Z353,(R u21 Z1449 21),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3917 u127 127)⟩,⟨Z671,Z1753,(R u120 Z2692 120),Z4037⟩,⟨Z969,(R u37 Z1911 37),(R u57 Z3118 57),(R Z4130 u124 124)⟩⟩,⟨⟨(R u65 Z64 65),(R u96 Z1222 96),(R u37 Z2278 37),Z3651⟩,⟨Z466,(R u96 Z1527 96),Z2560,(R Z3958 u124 124)⟩,⟨Z781,Z1783,(R u120 Z2792 120),(R Z4056 u112 112)⟩,⟨(R Z1015 u148 148),(R u37 Z1971 37),(R (R (R Z3234 u59 59) u64 64) u191 191),(R Z4153 u127 127)⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z1274 121),(R u62 Z2345 62),Z3757⟩,⟨(R u76 Z499 76),(R u96 Z1580 96),Z2610,(R Z3980 u127 127)⟩,⟨Z899,Z1818,(R u120 Z2908 120),Z4088⟩,⟨(R u21 Z1046 21),Z2029,Z3417,(R u21 Z1046 21)⟩⟩,⟨⟨Z183,(R Z1337 u92 92),Z2391,Z3868⟩,⟨(R u75 Z550 75),(R u101 (R u65 Z1703 65) 101),Z2651,Z4017⟩,⟨(R Z931 u81 81),(R u37 Z1879 37),(R u121 Z2942 121),Z4109⟩,⟨(R u21 Z1085 21),Z2086,Z3505,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1170 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3613⟩,⟨(R Z403 u80 80),(R u21 Z1462 21),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3944⟩,⟨(R Z695 u142 142),Z1758,(R u37 (R u21 Z2719 21) 37),(R Z4041 u112 112)⟩,⟨Z980,(R u101 Z1933 101),(R u62 Z3167 62),(R Z4135 u112 112)⟩⟩,⟨⟨(R u65 Z69 65),(R u120 (R u96 Z1226 96) 120),(R u101 Z2304 101),Z3666⟩,⟨Z478,(R u96 Z1540 96),(R (R Z2567 u58 58) u178 178),Z3964⟩,⟨(R (R Z800 u12 12) u32 32),Z1791,(R Z2829 u56 56),Z4060⟩,⟨Z1022,(R Z1983 u167 167),Z3319,(R Z4161 u127 127)⟩⟩,⟨⟨Z157,Z1296,Z2362,Z3773⟩,⟨Z503,(R u96 Z1587 96),(R (R Z2618 u59 59) u179 179),Z3989⟩,⟨Z906,(R (R Z1842 u44 44) u164 164),(R u57 Z2926 57),Z4093⟩,⟨(R u85 Z1062 85),(R u120 Z2047 120),Z3470,(R u85 Z1062 85)⟩⟩,⟨⟨(R Z272 u5 5),Z1341,Z2399,Z3901⟩,⟨(R u75 Z557 75),Z1724,Z2662,Z4022⟩,⟨Z941,(R u101 Z1891 101),(R u121 Z2980 121),(R Z4115 u112 112)⟩,⟨(R u85 Z1109 85),(R u121 Z2102 121),Z3521,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1194,(R u75 Z2205 75),Z3637⟩,⟨(R u1 Z415 1),Z1496,(R u121 Z2516 121),Z3949⟩,⟨(R Z723 u80 80),Z1763,(R u101 (R u85 Z2745 85) 101),Z4045⟩,⟨(R Z988 u81 81),(R u101 Z1938 101),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),Z4141⟩⟩,⟨⟨(R u1 Z92 1),(R u57 Z1242 57),Z2330,Z3690⟩,⟨(R u76 Z486 76),Z1566,Z2589,Z3970⟩,⟨(R u21 (R u1 Z847 1) 21),Z1799,(R Z2858 u127 127),Z4080⟩,⟨(R Z1036 u92 92),(R u101 Z1996 101),Z3327,(R Z1036 u92 92)⟩⟩,⟨⟨(R u76 Z175 76),(R (R Z1311 u58 58) u154 154),Z2382,Z3817⟩,⟨(R u76 (R u75 Z541 75) 76),(R u96 (R (R Z1653 u80 80) u92 92) 96),Z2642,Z3997⟩,⟨Z922,Z1865,(R u121 Z2930 121),(R Z4101 u127 127)⟩,⟨(R u85 Z1073 85),(R Z2059 u112 112),Z3488,(R u85 Z1073 85)⟩⟩,⟨⟨Z290,(R (R (R Z1365 u11 11) u59 59) u155 155),Z2406,Z3906⟩,⟨(R u76 (R u75 Z600 75) 76),Z1728,Z2676,Z4026⟩,⟨Z945,(R u101 Z1896 101),(R u121 Z3040 121),Z4119⟩,⟨(R u21 Z1130 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3545,(R u21 Z1130 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1142 21),Z2165,Z3601⟩,⟨Z335,Z1398,Z2439,Z3912⟩,⟨Z648,Z1737,(R u120 Z2685 120),(R Z4033 u127 127)⟩,⟨Z962,(R u37 Z1907 37),(R u62 (R u57 Z3111 57) 62),Z4126⟩⟩,⟨⟨(R u1 Z45 1),(R u120 (R u96 Z1217 96) 120),(R u76 Z2264 76),Z3645⟩,⟨(R u75 (R u65 Z447 65) 75),(R u62 Z1519 62),Z2551,Z3954⟩,⟨(R (R Z745 u11 11) u143 143),Z1774,(R u62 Z2773 62),Z4053⟩,⟨(R Z1012 u148 148),(R u37 Z1961 37),Z3231,Z4148⟩⟩,⟨⟨(R u65 Z126 65),(R u121 Z1265 121),(R u62 Z2341 62),Z3754⟩,⟨(R u76 Z496 76),Z1573,Z2594,Z3975⟩,⟨Z896,Z1813,(R u128 (R u120 Z2902 120) 128),(R Z4085 u112 112)⟩,⟨(R Z1041 u92 92),Z2020,Z3375,(R Z1041 u92 92)⟩⟩,⟨⟨Z180,Z1322,Z2388,Z3825⟩,⟨(R u76 (R u75 Z546 75) 76),(R u37 (R u1 Z1678 1) 37),Z2647,Z4006⟩,⟨Z927,Z1870,(R u121 Z2936 121),Z4106⟩,⟨(R u21 Z1080 21),(R u57 Z2076 57),Z3496,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1156 85),Z2169,Z3610⟩,⟨Z370,(R u21 Z1452 21),(R (R Z2457 u44 44) u176 176),Z3940⟩,⟨Z674,Z1754,Z2700,Z4038⟩,⟨Z970,(R u37 Z1912 37),(R u121 Z3150 121),(R Z4132 u127 127)⟩⟩,⟨⟨(R u65 Z65 65),(R u120 (R u96 Z1223 96) 120),(R u37 Z2287 37),Z3661⟩,⟨Z469,(R u96 Z1529 96),(R (R Z2562 u58 58) u178 178),(R Z3960 u127 127)⟩,⟨Z786,Z1785,Z2806,Z4057⟩,⟨Z1016,(R u37 Z1972 37),(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z4156 u124 124)⟩⟩,⟨⟨Z141,Z1288,(R u62 Z2346 62),Z3765⟩,⟨(R u76 Z500 76),(R u96 Z1582 96),Z2613,Z3981⟩,⟨Z901,Z1822,(R u57 Z2923 57),Z4089⟩,⟨(R u21 Z1049 21),(R Z2034 u56 56),Z3420,(R u21 Z1049 21)⟩⟩,⟨⟨(R u76 Z184 76),(R Z1338 u92 92),Z2392,Z3896⟩,⟨(R u75 Z554 75),(R u101 (R u65 Z1704 65) 101),Z2655,Z4018⟩,⟨(R Z932 u81 81),(R u37 Z1885 37),(R u121 Z2943 121),(R Z4111 u124 124)⟩,⟨(R u85 Z1103 85),(R u121 Z2093 121),Z3506,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1180,(R (R (R (R Z2193 u11 11) u44 44) u59 59) u171 171),Z3632⟩,⟨(R Z404 u80 80),(R u85 Z1481 85),Z2488,Z3945⟩,⟨(R Z718 u80 80),Z1760,(R u37 (R u21 Z2720 21) 37),Z4042⟩,⟨Z982,(R u101 Z1934 101),(R u62 Z3168 62),(R Z4136 u112 112)⟩⟩,⟨⟨(R u65 Z70 65),(R u120 (R u96 Z1228 96) 120),(R u101 Z2310 101),Z3668⟩,⟨Z479,(R Z1551 u126 126),Z2577,Z3965⟩,⟨(R (R Z803 u12 12) u32 32),Z1796,(R Z2830 u56 56),(R Z4062 u124 124)⟩,⟨Z1027,(R u101 Z1985 101),Z3321,(R (R Z4166 u124 124) u127 127)⟩⟩,⟨⟨Z160,Z1300,Z2373,Z3774⟩,⟨Z504,(R u128 (R u96 Z1636 96) 128),(R (R Z2619 u59 59) u179 179),Z3990⟩,⟨Z908,(R (R Z1843 u44 44) u164 164),(R u57 Z2927 57),Z4094⟩,⟨(R u85 Z1064 85),(R u120 Z2049 120),Z3471,(R u85 Z1064 85)⟩⟩,⟨⟨Z284,Z1352,Z2400,Z3902⟩,⟨(R u75 Z558 75),Z1725,Z2663,Z4023⟩,⟨Z942,(R u101 Z1892 101),(R u121 Z2981 121),Z4116⟩,⟨(R u85 Z1111 85),Z2117,Z3522,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1206 u32 32) u56 56),Z2217,Z3639⟩,⟨(R u75 (R u65 Z434 65) 75),Z1500,(R Z2537 u81 81),Z3950⟩,⟨Z724,Z1765,(R u101 (R u85 Z2746 85) 101),(R Z4047 u124 124)⟩,⟨Z989,(R u101 Z1940 101),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),Z4142⟩⟩,⟨⟨(R u1 Z101 1),(R u57 Z1245 57),(R u62 Z2332 62),Z3694⟩,⟨(R u76 Z488 76),Z1569,Z2590,Z3971⟩,⟨(R u21 (R u1 Z849 1) 21),Z1800,(R u120 Z2888 120),Z4081⟩,⟨(R Z1037 u92 92),(R u101 Z1997 101),Z3328,(R Z1037 u92 92)⟩⟩,⟨⟨(R u76 Z176 76),(R (R Z1312 u58 58) u154 154),Z2383,Z3820⟩,⟨(R u76 (R u75 Z542 75) 76),Z1659,Z2643,(R Z3999 u112 112)⟩,⟨Z923,Z1866,(R u121 Z2931 121),(R Z4102 u127 127)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2064,Z3489,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨Z291,(R (R (R Z1366 u11 11) u59 59) u155 155),Z2408,Z3907⟩,⟨(R (R (R u76 Z617 76) u80 80) u92 92),Z1729,Z2677,Z4027⟩,⟨Z946,(R u101 Z1898 101),(R u121 Z3041 121),(R Z4121 u124 124)⟩,⟨(R u21 Z1131 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3548,(R u21 Z1131 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
