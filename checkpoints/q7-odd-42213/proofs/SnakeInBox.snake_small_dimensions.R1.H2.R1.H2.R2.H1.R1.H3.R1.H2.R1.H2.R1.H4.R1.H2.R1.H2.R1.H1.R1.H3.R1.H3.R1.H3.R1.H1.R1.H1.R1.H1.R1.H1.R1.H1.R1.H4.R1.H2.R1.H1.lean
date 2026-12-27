import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2721029 : Store4 := (node (node (node (node (node (lf 57349) (lf 106115557138589) (lf 1621357445551800420) (lf 3408249)) (node (lf 954862087519248516) (lf 13893165191) (lf 9445818464107210014896) (lf 139652339056726)) (node (lf 96768164659336) (lf 6107619411) (lf 2089087) (lf 96768164659336)) (node (lf 3691421747) (lf 6510338127) (lf 3440961) (lf 3691421747))) (node (node (lf 4765048839) (lf 4228341815) (lf 16712081641) (lf 3408255)) (node (lf 8117414157133615890572) (lf 1794255) (lf 2056439) (lf 8117414157133615890572)) (node (lf 7315365933) (lf 1540282755446358086) (lf 141304358904001) (lf 7315365933)) (node (lf 1387137825643986964) (lf 53332690051105) (lf 3359055) (lf 1387137825643986964))) (node (node (lf 112710479126669) (lf 35738356260897) (lf 130307430383788) (lf 1884262)) (node (lf 123705863938193) (lf 7449731143) (lf 17114800375) (lf 123705863938193)) (node (lf 4228243471) (lf 6376104027) (lf 3514795) (lf 4228243471)) (node (lf 105015642742935) (lf 13134568226422340206660) (lf 3318163) (lf 105015642742935))) (node (node (lf 46732801122323) (lf 55531042086981) (lf 140203773452463) (lf 126456051843126)) (node (lf 1026919682631049348) (lf 53331750395921) (lf 1153058410315284712) (lf 1026919682631049348)) (node (lf 62126769446929) (lf 6241820749) (lf 3326251) (lf 62126769446929)) (node (lf 4362575931) (lf 13208364209916567371846) (lf 3424615) (lf 4362575931)))) (node (node (node (lf 1204357) (lf 864795044787617948) (lf 15638257893) (lf 3506553)) (node (lf 5838659591) (lf 1035945575865442438) (lf 9445818463007429755056) (lf 139653010145376)) (node (lf 127555161342088) (lf 14698602707) (lf 1720444884026638398) (lf 127555161342088)) (node (lf 3691405331) (lf 69825364418639) (lf 3227973) (lf 3691405331))) (node (node (lf 13355786375) (lf 69823216672815) (lf 1941613) (lf 1179664)) (node (lf 6375858209) (lf 7315529805) (lf 2056419) (lf 6375858209)) (node (lf 12684992677) (lf 14967038151) (lf 141303419248833) (lf 12684992677)) (node (lf 1098981675319574676) (lf 1585320401323032608) (lf 3391829) (lf 1098981675319574676))) (node (node (lf 7674638256168252850312) (lf 1441187619047604256) (lf 62129856897071) (lf 100066027552796)) (node (lf 55528894341157) (lf 100949364644900102929432590) (lf 17114783975) (lf 55528894341157)) (node (lf 12819243183) (lf 14967087323) (lf 3326229) (lf 12819243183)) (node (lf 1107986125593821334) (lf 9003074085041039229092) (lf 3473761) (lf 1107986125593821334))) (node (node (lf 46732801122309) (lf 15369609413) (lf 62129856946257) (lf 126456722931776)) (node (lf 1324087980348203014) (lf 14027448465) (lf 1007675) (lf 1324087980348203014)) (node (lf 16174686383) (lf 123709890977949) (lf 3309875) (lf 16174686383)) (node (lf 35738221977645) (lf 127008828350631) (lf 3342701) (lf 35738221977645)))) (node (node (node (lf 4630683653) (lf 4362592315) (lf 16712016103) (lf 3375485)) (node (lf 118209782145159) (lf 1630345) (lf 811091) (lf 131956831289446)) (node (lf 1532077) (lf 1531274456545771540) (lf 9445881521099733975230) (lf 1532077)) (node (lf 12148170899) (lf 140202833862871) (lf 3227975) (lf 12148170899))) (node (node (lf 13356032135) (lf 140200686117051) (lf 7584194605) (lf 1277980)) (node (lf 6509830173) (lf 15906513101) (lf 1728691) (lf 6509830173)) (node (lf 15906218125) (lf 16711868629) (lf 3187075) (lf 15906218125)) (node (lf 1499191) (lf 194620404039779) (lf 3359063) (lf 1499191))) (node (node (lf 10134659219) (lf 141300197744801) (lf 69826438291503) (lf 125354795368476)) (node (lf 12148121765) (lf 16040714439) (lf 16577781943) (lf 12148121765)) (node (lf 16040583343) (lf 6510321755) (lf 3326245) (lf 16040583343)) (node (lf 4094124083) (lf 9003074085041038983332) (lf 3195235) (lf 4094124083))) (node (node (lf 117108525670547) (lf 1026937276964839556) (lf 13577312605488510992432) (lf 125358553464916)) (node (lf 15503581351) (lf 132505178579089) (lf 17114816699) (lf 15503581351)) (node (lf 16174686381) (lf 1826911) (lf 3522869) (lf 16174686381)) (node (lf 4094074925) (lf 8781695141208057757862) (lf 3408241) (lf 4094074925)))) (node (node (node (lf 11074183301) (lf 69823350956087) (lf 16175145189) (lf 3473789)) (node (lf 33537319477275) (lf 1044949476048404616) (lf 2023669) (lf 33537319477275)) (node (lf 4094042157) (lf 14295916693) (lf 141304358969585) (lf 4094042157)) (node (lf 33538661834773) (lf 1144037465621479638) (lf 3195211) (lf 33538661834773))) (node (node (lf 1122437) (lf 140200551866551) (lf 132507057823949) (lf 1736788)) (node (lf 35736342732817) (lf 5436465223) (lf 16712114357) (lf 35736342732817)) (node (lf 7449485359) (lf 16711950549) (lf 3326211) (lf 7449485359)) (node (lf 1396149973036711958) (lf 59930162520133) (lf 3391835) (lf 1396149973036711958))) (node (node (lf 14161207443) (lf 9445602264933595480224) (lf 132507192058031) (lf 100067638165556)) (node (lf 15369412773) (lf 1712209) (lf 25233924200) (lf 15369412773)) (node (lf 35737416622097) (lf 6510321749) (lf 3162411) (lf 35737416622097)) (node (lf 16845889723) (lf 57731273252903) (lf 3457381) (lf 16845889723))) (node (node (lf 117110136348821) (lf 56630687883271) (lf 141303419363505) (lf 123159664394326)) (node (lf 127005875364007) (lf 132506252353681) (lf 208915397443644) (lf 127005875364007)) (node (lf 16174686353) (lf 53332690001999) (lf 3178813) (lf 16174686353)) (node (lf 106115557187765) (lf 62129454243941) (lf 3391859) (lf 106115557187765))))) (node (node (node (node (lf 155655) (lf 106115557073053) (lf 132506789404901) (lf 3424633)) (node (lf 1237015) (lf 15503909063) (lf 8892402629997261095088) (lf 125359358771296)) (node (lf 127555161342116) (lf 5839151123) (lf 1720444884832075870) (lf 127555161342116)) (node (lf 3959857203) (lf 8523620447) (lf 3522881) (lf 3959857203))) (node (node (lf 9597689991) (lf 69823216705591) (lf 16712081641) (lf 3441023)) (node (lf 4228128795) (lf 14631420108) (lf 2023651) (lf 4228128795)) (node (lf 11879686309) (lf 1540282755446358038) (lf 141304358772929) (lf 11879686309)) (node (lf 1387141674136010772) (lf 1585320401457348688) (lf 3178833) (lf 1387141674136010772))) (node (node (lf 113811198713999) (lf 1441187619047702576) (lf 1957999) (lf 1966192)) (node (lf 123708011454621) (lf 5302181903) (lf 16712130791) (lf 123708011454621)) (node (lf 7449600047) (lf 6376087635) (lf 3547567) (lf 7449600047)) (node (lf 855784546461073558) (lf 13134568226422340206628) (lf 3375457) (lf 855784546461073558))) (node (node (lf 29139004465157) (lf 55531042021381) (lf 1080995317645164718) (lf 116561118134336)) (node (lf 1368103) (lf 62128917192721) (lf 2056315) (lf 1368103)) (node (lf 11216124826914795126800) (lf 6241820701) (lf 3440943) (lf 11216124826914795126800)) (node (lf 33539064504349) (lf 13208364209916567371814) (lf 3211625) (lf 33539064504349)))) (node (node (node (lf 9798992004) (lf 864795044384964764) (lf 136905372803303) (lf 3539321)) (node (lf 5838921751) (lf 1630405) (lf 1007715) (lf 126459138850916)) (node (lf 127555161325704) (lf 1744981) (lf 141304358887615) (lf 127555161325704)) (node (lf 11289668611578937106450) (lf 6376054863) (lf 3293509) (lf 11289668611578937106450))) (node (node (lf 13355835527) (lf 8523341879) (lf 7584194661) (lf 85771570872336)) (node (lf 6375858199) (lf 6241755205) (lf 2056371) (lf 6375858199)) (node (lf 11611185293) (lf 9076798001593970114710) (lf 1157564758318907584) (lf 11611185293)) (node (lf 1098977826827436180) (lf 9445746397716005126304) (lf 3424597) (lf 1098977826827436180))) (node (node (lf 7674638256168252833928) (lf 1441187618913386528) (lf 69826572574799) (lf 116558702215196)) (node (lf 55528894275589) (lf 14027448519) (lf 17114783959) (lf 55528894275589)) (node (lf 16040468655) (lf 14832853147) (lf 3178789) (lf 16040468655)) (node (lf 1107989974220062870) (lf 8707908163813707907236) (lf 3490145) (lf 1107989974220062870))) (node (node (lf 10182836931262867980292) (lf 15369674949) (lf 62129856946225) (lf 136352327729216)) (node (lf 1324114368627269638) (lf 132506252353743) (lf 8523833435) (lf 1324114368627269638)) (node (lf 132504104607919) (lf 121510733455517) (lf 3391797) (lf 132504104607919)) (node (lf 4362575925) (lf 131407143297191) (lf 3211631) (lf 4362575925)))) (node (node (node (lf 4630814725) (lf 69823350956091) (lf 1908967) (lf 3391869)) (node (lf 117657878806662) (lf 15637995657) (lf 811059) (lf 136354877866086)) (node (lf 12483674284) (lf 1531270608053633044) (lf 9445881521099197104318) (lf 12483674284)) (node (lf 12550856883) (lf 140202833862863) (lf 3293511) (lf 12550856883))) (node (node (lf 9731907719) (lf 106115691372719) (lf 7315693645) (lf 1474612)) (node (lf 4362346513) (lf 15906480325) (lf 9224480056518695862450) (lf 4362346513)) (node (lf 1433647) (lf 1843415) (lf 3227907) (lf 1433647)) (node (lf 34638307680279) (lf 15504023779) (lf 3408215) (lf 34638307680279))) (node (node (lf 14161191059) (lf 869299194305052832) (lf 13503521126143398363182) (lf 126454307012636)) (node (lf 11611185285) (lf 16040845519) (lf 16577650871) (lf 11611185285)) (node (lf 16040452239) (lf 6241869909) (lf 3211559) (lf 16040452239)) (node (lf 4228341811) (lf 1892455) (lf 3342691) (lf 4228341811))) (node (node (lf 117110136283283) (lf 1630279) (lf 13577312605488242360368) (lf 126458065109076)) (node (lf 12282290311) (lf 16175079633) (lf 8255152189) (lf 12282290311)) (node (lf 132504104607917) (lf 53332690034775) (lf 3359031) (lf 132504104607917)) (node (lf 4094074909) (lf 9076843046387410583718) (lf 3457393) (lf 4094074909)))) (node (node (node (lf 7231862348606289805445) (lf 4362592303) (lf 16712016101) (lf 3506557)) (node (lf 33537319477269) (lf 745549) (lf 2056437) (lf 33537319477269)) (node (lf 7315267629) (lf 14832803989) (lf 141304358969569) (lf 7315267629)) (node (lf 33538661720085) (lf 1144037465621446862) (lf 3244363) (lf 33538661720085))) (node (node (lf 1187977) (lf 140200551833775) (lf 132507057823917) (lf 1753174)) (node (lf 53330676293661) (lf 6376005711) (lf 16443547861) (lf 53330676293661)) (node (lf 4228243495) (lf 2040021) (lf 3350935) (lf 4228243495)) (node (lf 1396146124410372118) (lf 55531981545509) (lf 3440987) (lf 1396146124410372118))) (node (node (lf 1220629) (lf 1153027620231053472) (lf 140203907735759) (lf 105565330604086)) (node (lf 15369281669) (lf 62128917192783) (lf 3080313) (lf 15369281669)) (node (lf 62126769446959) (lf 53332555767837) (lf 3195179) (lf 62126769446959)) (node (lf 9224227824150620029082) (lf 61029808365639) (lf 3539301) (lf 9224227824150620029082))) (node (node (lf 117110136283269) (lf 1468220762757849094) (lf 141303419347153) (lf 125358687682646)) (node (lf 127005875298439) (lf 5839167571) (lf 208915397312572) (lf 127005875298439)) (node (lf 132504104607889) (lf 69825498701911) (lf 3350935) (lf 132504104607889)) (node (lf 106115557187741) (lf 66527500755045) (lf 3424627) (lf 106115557187741))))) (node (node (node (node (lf 141838207991812) (lf 103915996946589) (lf 136904835916005) (lf 3449251)) (node (lf 5838659603) (lf 15503777927) (lf 9445818464107209818288) (lf 126458870415456)) (node (lf 1044931881714614408) (lf 14698586323) (lf 1720444884832075838) (lf 1044931881714614408)) (node (lf 3557187603) (lf 69825364451415) (lf 3547567) (lf 3557187603))) (node (node (lf 10134560903) (lf 8523341883) (lf 1974505) (lf 3506559)) (node (lf 4228128791) (lf 5436448837) (lf 2023635) (lf 4228128791)) (node (lf 12685025453) (lf 1540278906820018198) (lf 141303956250817) (lf 12685025453)) (node (lf 846776247694688404) (lf 1585320401457348640) (lf 3293521) (lf 846776247694688404))) (node (node (lf 113261375774854) (lf 1441187619047702560) (lf 69826572574823) (lf 2031736)) (node (lf 123156108116112) (lf 7449862223) (lf 16712130775) (lf 123156108116112)) (node (lf 91277957943850287122137102) (lf 8255168603) (lf 3383707) (lf 91277957943850287122137102)) (node (lf 1107989974220161190) (lf 13134550210374361710628) (lf 3408225) (lf 1107989974220161190))) (node (node (lf 46731190509573) (lf 1459212463857246212) (lf 1144046262788145326) (lf 117660629778496)) (node (lf 56628540203047) (lf 12396716465226540220432) (lf 1040507) (lf 56628540203047)) (node (lf 12953460911) (lf 6241755165) (lf 3178801) (lf 12953460911)) (node (lf 4094124085) (lf 13208337187768711561254) (lf 3178861) (lf 4094124085)))) (node (node (node (lf 1089541) (lf 1564735) (lf 16175145191) (lf 3187075)) (node (lf 47832446984199) (lf 13356277897) (lf 1007699) (lf 131956697071716)) (node (lf 163831125229612) (lf 51132995510293) (lf 9445881521099734106334) (lf 163831125229612)) (node (lf 12282405043) (lf 8523604055) (lf 3342661) (lf 12282405043))) (node (node (lf 11208417415) (lf 8523341871) (lf 62129722662989) (lf 116557896908816)) (node (lf 1318945) (lf 7315497029) (lf 1859795) (lf 1318945)) (node (lf 15906218149) (lf 15101255893) (lf 1157561459784024256) (lf 15906218149)) (node (lf 9002857884217955877012) (lf 1859683) (lf 3473749) (lf 9002857884217955877012))) (node (node (lf 1543675923) (lf 141300197744829) (lf 69826572574767) (lf 117658213859356)) (node (lf 1315079681447600132) (lf 16040730831) (lf 17114783927) (lf 1315079681447600132)) (node (lf 12819226791) (lf 1810525) (lf 3227941) (lf 12819226791)) (node (lf 9076653868811560468630) (lf 9003056068993060733092) (lf 3514795) (lf 9076653868811560468630))) (node (node (lf 10182981046450943836164) (lf 15369543813) (lf 62129454063665) (lf 117661971955796)) (node (lf 12282355879) (lf 16174948557) (lf 8523833403) (lf 12282355879)) (node (lf 12953460909) (lf 123709890863261) (lf 3424565) (lf 12953460909)) (node (lf 4362575917) (lf 9076870068535266394310) (lf 3342703) (lf 4362575917)))) (node (node (node (lf 10000343173) (lf 35738356211759) (lf 136905372803301) (lf 3416479)) (node (lf 119859250946194) (lf 1613961) (lf 679987) (lf 139653412798566)) (node (lf 1417261) (lf 1531274456545656852) (lf 9445881518900173848766) (lf 1417261)) (node (lf 12282388627) (lf 140202699612375) (lf 3342663) (lf 12282388627))) (node (node (lf 1122439) (lf 140200686117047) (lf 7315693613) (lf 1490998)) (node (lf 6509830161) (lf 15906611405) (lf 16712114405) (lf 6509830161)) (node (lf 3288719399) (lf 2040023) (lf 3252619) (lf 3288719399)) (node (lf 30239992635415) (lf 15436906723) (lf 3424599) (lf 30239992635415))) (node (node (lf 10403111059) (lf 1153027620231151792) (lf 140203907735783) (lf 131951865233436)) (node (lf 15369347237) (lf 16040714383) (lf 2039929) (lf 15369347237)) (node (lf 8781505959783715618958) (lf 6241869853) (lf 3227943) (lf 8781505959783715618958)) (node (lf 12819341499) (lf 61029942616135) (lf 3391845) (lf 12819341499))) (node (node (lf 99516339626117) (lf 56630687948871) (lf 13577312604388730732592) (lf 136353669906516)) (node (lf 15503646887) (lf 15101206673) (lf 7315628093) (lf 15503646887)) (node (lf 12953460881) (lf 69825498701915) (lf 3506487) (lf 12953460881)) (node (lf 4094009373) (lf 9076870068535266164902) (lf 3482023) (lf 4094009373)))) (node (node (node (lf 2617434119) (lf 69823350956079) (lf 16712016101) (lf 3359103)) (node (lf 6936696433977169445004) (lf 181425459019852) (lf 2007267) (lf 6936696433977169445004)) (node (lf 4094009381) (lf 9003002017000365523092) (lf 141304358969537) (lf 4094009381)) (node (lf 1387141674136125476) (lf 1843297) (lf 3293515) (lf 1387141674136125476))) (node (node (lf 86321394720901) (lf 1144019871287689390) (lf 132507057627309) (lf 1835104)) (node (lf 53330676293649) (lf 7449747535) (lf 16443547829) (lf 53330676293649)) (node (lf 3154436111) (lf 2040033) (lf 3416479) (lf 3154436111)) (node (lf 1396149973036613654) (lf 59930430971973) (lf 3178845) (lf 1396149973036613654))) (node (node (lf 29139004465171) (lf 1153027620096835744) (lf 140203907735727) (lf 117659958689846)) (node (lf 125906229502117) (lf 53331750412305) (lf 25233924200) (lf 125906229502117)) (node (lf 35737416605713) (lf 6510321741) (lf 3244331) (lf 35737416605713)) (node (lf 1548349) (lf 56631493189671) (lf 3359079) (lf 1548349))) (node (node (lf 954848892909928580) (lf 1468229558850871302) (lf 132507057660081) (lf 126458199326806)) (node (lf 1035927981531652230) (lf 6107603027) (lf 1711434935858593852) (lf 1035927981531652230)) (node (lf 8855301943827497320592) (lf 6510338135) (lf 3375425) (lf 8855301943827497320592)) (node (lf 103916399665309) (lf 66528037642343) (lf 3252619) (lf 103916399665309))))) (node (node (node (node (lf 1106053) (lf 864795044787683484) (lf 15638257893) (lf 3473785)) (node (lf 47832446984211) (lf 127008023109831) (lf 9445818464106941382832) (lf 131956428636256)) (node (lf 127554490237064) (lf 14295916691) (lf 1720444884831944766) (lf 127554490237064)) (node (lf 3959873587) (lf 6376087639) (lf 3178821) (lf 3959873587))) (node (node (lf 11208302727) (lf 4228309039) (lf 2040041) (lf 3539327)) (node (lf 6375612439) (lf 6241787981) (lf 2023603) (lf 6375612439)) (node (lf 15906250925) (lf 1540282755446259734) (lf 141303956119745) (lf 15906250925)) (node (lf 1098981675319574692) (lf 1585320401457250336) (lf 3375445) (lf 1098981675319574692))) (node (node (lf 7674638256168252850316) (lf 11806208975238779502624) (lf 62129856897103) (lf 2080894)) (node (lf 1351717) (lf 7449731087) (lf 16712130743) (lf 1351717)) (node (lf 11879702695) (lf 104576584825608357357961242) (lf 3178773) (lf 11879702695)) (node (lf 1107989974220161174) (lf 9003074085041039229124) (lf 3440993) (lf 1107989974220161174))) (node (node (lf 46732801187861) (lf 1459221259950268420) (lf 1974385) (lf 123158187999296)) (node (lf 56628540137479) (lf 16174948559) (lf 1007707) (lf 56628540137479)) (node (lf 11879702673) (lf 105180088500219139439820828) (lf 3326257) (lf 11879702673)) (node (lf 4094124061) (lf 128108608413863) (lf 3309933) (lf 4094124061)))) (node (node (node (lf 2483200005) (lf 35738356244535) (lf 16175145191) (lf 3219847)) (node (lf 118209782145171) (lf 1712327) (lf 1007667) (lf 139653278580836)) (node (lf 1433773) (lf 1531274456545771588) (lf 9445881521099734106302) (lf 1433773)) (node (lf 12550840499) (lf 140202833862875) (lf 3211591) (lf 12550840499))) (node (node (lf 13355901063) (lf 106115691405495) (lf 7584194637) (lf 117657408552976)) (node (lf 4362346525) (lf 7315628109) (lf 1859763) (lf 4362346525)) (node (lf 15906349229) (lf 1761493) (lf 3162371) (lf 15906349229)) (node (lf 1098981675319459988) (lf 6913040483) (lf 3490133) (lf 1098981675319459988))) (node (node (lf 3422724115) (lf 141300197744817) (lf 69826438291535) (lf 123155772080156)) (node (lf 1315106069726666756) (lf 14966972615) (lf 16577781975) (lf 1315106069726666756)) (node (lf 16040452263) (lf 53332555817045) (lf 3309861) (lf 16040452263)) (node (lf 4228358203) (lf 9003074083391570215076) (lf 3539297) (lf 4228358203))) (node (node (lf 99516339626131) (lf 125908377182341) (lf 13577312605488510992464) (lf 123159530176596)) (node (lf 11745419399) (lf 132506252353741) (lf 17114816731) (lf 11745419399)) (node (lf 11879686289) (lf 121510330736797) (lf 3506485) (lf 11879686289)) (node (lf 4362575901) (lf 9076870068535266394278) (lf 3375473) (lf 4362575901)))) (node (node (node (lf 11074084997) (lf 4362592311) (lf 16175145189) (lf 3441021)) (node (lf 1286173) (lf 1712265) (lf 1666398938913718322) (lf 139654620758136)) (node (lf 3288703013) (lf 14832804051) (lf 9408965512754617893054) (lf 3288703013)) (node (lf 1482805) (lf 140202699579599) (lf 3162443) (lf 1482805))) (node (node (lf 9731907717) (lf 140200686117039) (lf 13429734148748914294828) (lf 1572928)) (node (lf 6510092321) (lf 15906480269) (lf 16712114389) (lf 6510092321)) (node (lf 4228259887) (lf 1843413) (lf 3293443) (lf 4228259887)) (node (lf 1396149973036711974) (lf 1876069) (lf 3490135) (lf 1396149973036711974))) (node (node (lf 12013723795) (lf 1153027620231151776) (lf 132507192058063) (lf 139648446742556)) (node (lf 12148056197) (lf 8781650092566125265038) (lf 25233924200) (lf 12148056197)) (node (lf 1450033) (lf 53332555767885) (lf 3309863) (lf 1450033)) (node (lf 16845873339) (lf 61029942616103) (lf 3424613) (lf 16845873339))) (node (node (lf 117108525670533) (lf 56630151012359) (lf 132507192107217) (lf 139652204838996)) (node (lf 15503515783) (lf 16174948497) (lf 208915397443676) (lf 15503515783)) (node (lf 16174817457) (lf 6510338139) (lf 3522871) (lf 16174817457)) (node (lf 95507501207548606221221916) (lf 1908841) (lf 3359091) (lf 95507501207548606221221916)))) (node (node (node (lf 4764917767) (lf 8523358271) (lf 1908965) (lf 3383707)) (node (lf 8117414157133615939732) (lf 1695949) (lf 2007219) (lf 8117414157133615939732)) (node (lf 7315234853) (lf 1761367) (lf 141304358904033) (lf 7315234853)) (node (lf 1387141674136125460) (lf 53332690051153) (lf 3342667) (lf 1387141674136125460))) (node (node (lf 95118293082253) (lf 1581121) (lf 131957301805228) (lf 1867876)) (node (lf 106113677893777) (lf 6375989319) (lf 16443416757) (lf 106113677893777)) (node (lf 7449468967) (lf 1794139) (lf 3449251) (lf 7449468967)) (node (lf 11437260579116744491030) (lf 59930162274341) (lf 3342685) (lf 11437260579116744491030))) (node (node (lf 46731190509587) (lf 1613893) (lf 140203773452495) (lf 125356540198966)) (node (lf 125906229436549) (lf 62128917192781) (lf 25233924200) (lf 125906229436549)) (node (lf 62126769446957) (lf 6510321693) (lf 3309867) (lf 62126769446957)) (node (lf 35738222026805) (lf 61029808136231) (lf 3408231) (lf 35738222026805))) (node (node (lf 954862087519248530) (lf 15503843527) (lf 9445818464107210014928) (lf 136353804124246)) (node (lf 11879637157) (lf 5704933395) (lf 208914457788476) (lf 11879637157)) (node (lf 1466419) (lf 69825498701903) (lf 3408193) (lf 1466419)) (node (lf 106115557138605) (lf 66528037642341) (lf 3375481) (lf 106115557138605))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a6605782170489 0x1a6e13a83790641 0x70e0e184a70395 0x6960d2849f035d) (w 0x6920d7c18d038d 0x141a0e5c07501ae 0x1a7e115869d89ca 0xc3a350c2fb0645)) (q (w 0x44a351c4f7091a 0x141a118c231046e 0x104c14c46a5891a 0x1aa630a85d48d4f) (w 0x15ca355c61f0b61 0xe0c34f45738c3e 0x1abe30a86128d5b 0xe9427b86b18b8a))) (q (q (w 0xf2c24e83d08d67 0x14c42a580ce8797 0xfba1e8c0050a5e 0x141235ac4a7095e) (w 0x123c0dc46b7888a 0x150431185750a0e 0x1ae62da85b70a7e 0x6e235dc4950645)) (q (w 0x1afe04586bd8302 0x1872360c2fb0621 0x1b1630886c38c3e 0x13941c684fb0a0e) (w 0xe3435c83228d8f 0x6a2364c2fb0116 0x1abc2f846cb8932 0x1b3623784f70be3)))) (q (q (q (w 0x18e2367c3af07c1 0x1b4e32286d18676 0x191436ac33d0c79 0x187430f85fe8daf) (w 0x169a36dc4db0db3 0x125a36ec5b10c3e 0x15fa2fbc5450bee 0x183c2cc457f8c2a)) (q (w 0x1b8630f85c28dbf 0xcbc31c46e38c3a 0x1b9e24883208dcb 0x1714374c6150b51) (w 0x14fc30184da8dd7 0x16c2377c5c70ddb 0x16c419046e18dc2 0x1b8419046f18a8a))) (q (q (w 0x133c07a83f28de7 0xa0c1f946f58506 0x190437a863a8def 0x17342e546f58c6a) (w 0x190420986f48b97 0x1be627285028deb 0x140a37dc6050b55 0x1bfe19086fd891a)) (q (w 0x14f4380c60109b5 0xc4c382c5a90e07 0x864283470785f6 0x1602385c4e50e13) (w 0x1c3e124870d8dda 0x922341c3fb0d05 0x1c4630e85450afa 0x44a389c0d10225))))) (q (q (q (q (w 0x1c0c2b5471582da 0x1c5e0c081a10e07 0x4f60a0813d036d 0x17ba0a0c1810341) (w 0x1c662ee85ef8c3e 0xa742af85c10b39 0x1174089471b821a 0x1c7e07981c88e3b)) (q (w 0x1cc390c1910351 0xb0c16386fe8e47 0xb1e0bb82548587 0x158237fc0d10349) (w 0x18022b0c10d0a76 0x71a392c56b0c2a 0x11142844727899a 0x1cae0c681a88e53))) (q (q (w 0x15ba396c6150ad5 0x18fa397c5af0b9a 0x2a398c64307fe 0x13441fa4733832a) (w 0x3b40e1473581ea 0x1ce611c81128e6f 0x16ba39dc42b0c7d 0x5dc085473d8b9a)) (q (w 0x1d0630286028e7f 0x1d0e26c85818b02 0x17723a2c6e90c01 0x13ac28345dd8c3e) (w 0x157e2af810c8e8f 0x17be28285ef0c39 0x187620980f70211 0x134414287330391)))) (q (q (q (w 0x1d1426b473381ea 0x1d2e35283228e93 0x1094085812d0901 0x10940bb81088e9b) (w 0x1d4630286168e9f 0x190a3a9c35f09f5 0x184a3aac6470a32 0x1d5e122857f8afe)) (q (w 0x67a3acc26b0799 0xdf4190475b892a 0xa7436f85ea8ebb 0x18142da45eb88a6) (w 0x1d7e19086230dbf 0x15743b0c5fd0a65 0xf1c39d4763800a 0xf34096843e8e77))) (q (q (w 0x1d842cd4765878e 0x13ea3b0c29d000a 0x13ea3b3c53d0c26 0x1dae1d487698d62) (w 0x166a3b6c1810339 0x10ac3aa476f8bfa 0x1d5627d84ff09ca 0x6a23b8c37b0641)) (q (w 0x124c0db477383ba 0x1dde0c081b68eeb 0x14e23bcc6e30a0d 0x12441e045398a76) (w 0x14f42d485d5061e 0x1d4037800a8a77 0x18c40c681a90bab 0x7740f581ef0c66)))))) (q (q (q (q (q (w 0x1df60c984b28ef7 0x1dfe31285cb0745 0x1842356c6ad0706 0x1d5419087818d56) (w 0x18dc32381eb06f6 0x1d723c1c5250a32 0x1d5430885450b62 0x18fc1ac863703d6)) (q (w 0xbec25c8633096a 0xc843c084f68eab 0x1474323837b09ca 0x1e0c321842b0eaa) (w 0x12d4319863f06b2 0x140a3aac2fb0972 0x188c1d184f708d2 0x151429f85c30c22))) (q (q (w 0xd6419085b10b6a 0x1474323837b09ca 0x10a439d475d85f6 0x1e062e685b68e77) (w 0x18d40db83210aea 0x13fc247877b0482 0xe9412f873b09ee 0x169c2e18611061e)) (q (w 0x1bc41ac82fb04e6 0x1d7431b875505f6 0xc4071837d04e6 0x18ec32183e907ce) (w 0x1bc619d86390506 0x44a390c06f0e41 0x90434e47558326 0x184431183a509f6)))) (q (q (q (w 0x16d42a2853f0b86 0xd64120c3210b62 0x18dc323837b09ca 0xbec37885250a32) (w 0x18e413982830c76 0xbec12045b58676 0x13da120c35909ca 0x19c18846f189ca)) (q (w 0x11fc321475d86b6 0x139427b84290e76 0xf9c145828f06b2 0x18442da83e907d6) (w 0xdec19085b10a8a 0xcec31c82fb04e6 0x6641dc849687d3 0x13ec27b8311061e))) (q (q (w 0x12d431f835909ca 0x151430885a707d2 0x16cc29e85f90b62 0xbec139837b0642) (w 0x13821f4c33b0c72 0xfa431985458972 0xfa62da83e70986 0xf9c2d8c4c309c1)) (q (w 0x139427d473b8b6a 0x1ac635883a88ef7 0x18ea3c1c22f04ad 0xfa632383e90506) (w 0xca624d83290a19 0x1e1617d863b09c2 0x16dc2a085750eed 0x18ea2dbc20d0642))))) (q (q (q (q (w 0x3d431a85b70652 0x18e43c280e304e6 0xdc425c86330676 0x1cec24d850d0a1e) (w 0xfac2da83e90986 0x1bcc1d2432987ce 0xb2c21e82a287cf 0xe92165c4870902)) (q (w 0x49c23f43e98ed2 0x1b841d243eb890e 0x11fc1f584408b6b 0x16de278811288ff) (w 0xe9a370c43109f1 0x12d427046f385c6 0x1da637d86168e77 0x16bc27d848d0621))) (q (q (w 0x15bc29f85410c2e 0x14cc00245418ada 0x16ac18845338a6a 0x67c30b84950a7e) (w 0xc4229ac54109f6 0x110229fc1a1092a 0x15b624084870562 0x13da241c4290905)) (q (w 0x16c3b945ab855a 0x6340d347738972 0x15de2a185768f0b 0x15c23c3c0f10225) (w 0x1d8c08645438a86 0x1d8e21484f68ae3 0x67a3c4c0dd0f09 0x1e2e24785418a82)))) (q (q (q (w 0xc422aec55d0219 0x1e3e27b878d8ed2 0x1e46188848d09ed 0xf023c9c5a70c22) (w 0x166c14e47958916 0x1e5e0fc81128b37 0x7f610281fd0225 0x13ea2bfc57f09fd)) (q (w 0x184c1878799891a 0x17ca2d4c53d0b52 0x17262e485f38bea 0x145a3cdc3a908ea) (w 0x4a40d4479d86e2 0x1e8624785068f3f 0x14be298852f0009 0x143a298c35b0749))) (q (q (w 0xdec12047a3846a 0x1e9604183268483 0x76a3cec4e30f39 0x85c0de47a78326) (w 0xdec2da87708f53 0x1eae17d87708b6b 0xf323d6c37d0d01 0xfc023426f84de)) (q (w 0x1ebe1be83a6808f 0x1ec60cf848f09f5 0x14f629e856b0c26 0x15ae18381950965) (w 0x1ec2309c0f50cb5 0x1b222b7c61b0ade 0x19c2a0465b8456 0x10ac27b454183e6))))))) (q (q (q (q (q (q (w 0x10c40f884f88d93 0x16bc2e6856e8f67 0x16be24683208adf 0x1e5a2e6c0b70749) (w 0x444105479783fe 0xca436a4207840e 0xca61b185408417 0x15061c6821f0a0d)) (q (w 0x1ed624382b10901 0xf822f7c5ef08e1 0xd8c36047b78922 0x1eee22285028f73) (w 0x8f23dec3630621 0x24a087c10f0222 0x175a3dfc009000e 0x23c00547c18ea2))) (q (q (w 0x1a8436e83108f87 0x7ec10181128dbb 0xd8c3c684fa8f8b 0x1f1e061825c8f1b) (w 0x1f2601780310391 0x11923e5c0c70349 0x114438d47cd85a2 0xe3434f47cf889e)) (q (w 0x1f460b5825a8d3f 0x96c12e82330f89 0x44c3e287828fa7 0x1e0e3e9817302d6) (w 0x175a27ec76909f9 0xd8c36345d78c0a 0x10ac27c46c783e6 0x17662fa85d88fab)))) (q (q (q (w 0x8bc11981730225 0x180a2fac25704ba 0x1d4627d86038ea2 0x1f6627287d789ae) (w 0xc9c3edc6ab0bfd 0x1b6426b47dd89ae 0x135c3ed83228db3 0x7123f0c2fb0fbf)) (q (w 0x1a723f1c4cd046a 0x5c0d247e58db2 0x1d1418847e7802a 0xa41f9474589ae) (w 0x127425781a68053 0x127425781aa8fd3 0x105c17984868fd7 0x14e629c80048fdb))) (q (q (w 0x95a3f7c60309ad 0x1e8a3f8c1dd041a 0x7223d1c49b0932 0x75411e47f381f6) (w 0x1ce611d8738847b 0x7223fac14f0389 0x1fde0c681af029a 0x6ba3fcc3af07c5)) (q (w 0x1fdc11e47fb89a2 0x1d243de423d835e 0x1e7e3cf81aa8e93 0x1f2a3fec60109ad) (w 0x16142c147cb83ba 0x63411e81a88b07 0x8d426681ae847b 0x1ffe2db850e8b0b))))) (q (q (q (q (w 0x1782400c02d0389 0x19c3de45e18c0a 0x2016255850e9007 0x150236ec2fb0db9) (w 0x11742db454189ca 0x194a403c5150a22 0x1dbc2c4465383de 0x10bc3b7c267053a)) (q (w 0x87c38848098856 0x5cc12e47118a82 0x128428a480b83fe 0xe3434e44a18a26) (w 0x145625c87848a27 0x1512406c4c7035d 0x129c365480f898e 0x187601a861c8d97))) (q (q (w 0x9ba3acc4bb0eb1 0x22c3d4426f8976 0x1d360b8874c8f53 0x12161c3890585) (w 0x156408640058a6e 0x4362ad810c8a6f 0x62a0a2c5630289 0x165c14e418b8ad2)) (q (w 0x156e2cc829c8ab3 0xa722b1c59d0539 0x1684164429d8b3e 0x15a62dc83468593) (w 0xec21a3c5bb068d 0x17441d845978ba6 0x16662fc84968763 0xb2224bc5fb092d)))) (q (q (q (w 0x18542b442c98c3e 0x166630a85988ad3 0x14da24bc605092d 0x18342ac45378c1a) (w 0x436307810c8ab3 0xec22adc60f0ab5 0x17f42a643b18c1e 0x15562fe85548a9b)) (q (w 0x16422c4c5fd0b11 0x17042c545918bfa 0x164e2e085928b17 0x122cec5c10b49) (w 0x17042b140058b82 0x15462bd85508ac7 0x159a2a4c57b0a91 0x10a41e745678af6))) (q (q (w 0x1d0c125457b89fe 0xd8c2b788028b3f 0x22c0dc456f80ce 0x13441f945a1842e) (w 0x15dc0dc45a581ea 0xe4c15145b98c4e 0x41c09180e08b77 0x170607b84130c3a)) (q (w 0x6a22e8c22b0d7d 0x12ac278879f0412 0x1364392819e8413 0x1ce439345d38302) (w 0x16062c082448bf3 0x160426c45fb89b6 0x17f60c085a08b03 0x822302c0d70355)))))) (q (q (q (q (q (w 0xffc34842098936 0x1c3434c460d87f6 0x3d41f7460f83de 0x17641e1461588aa) (w 0x1a4600c81a68c3f 0x13da132c58704c9 0x1aa435783c30916 0xbfc17e87608d33)) (q (w 0x14d63c585348e4f 0x1d1a3a1c20d04a5 0xb7c14e474786ea 0xddc1d2476185b6) (w 0x204637183a48f17 0x1e2a409c1890371 0x1a94188434f869e 0x17142e186e90d86))) (q (q (w 0xdc0254815874a 0xb7c1d44037807a 0x8961128506807b 0x7da40bc4e50fa9) (w 0xd6434c41f78af2 0x13a427d45798856 0x206e26585169033 0x141240ec0910f85)) (q (w 0x142240fc1370272 0x168a410c1370272 0x6f22d1c2e50ab2 0x13fa411c137026a) (w 0x98429d48258232 0x78440c48278866 0x20a600f83e49033 0x20ae09c81350ff1)))) (q (q (q (w 0x20a2416c5d90c0d 0x11542434829803a 0x20c61d783c0905f 0x141a419c23504a9) (w 0xa6241ac21309da 0x84c122483785ee 0x20ee3ca84f89073 0x20f60f082110489)) (q (w 0x14b2412c11b1049 0x20fe288851708aa 0x6ba420c3830fc9 0x13b4282484389a6) (w 0xa9415486a2908b 0x114e2f68452908f 0x1c6a2f6c1e11071 0xbf41874835906a))) (q (q (w 0x148411888069073 0x5ac11887fe9093 0x1caa0b9c52102e6 0x1ffe25f820100f2) (w 0x5cc20684550f69 0x952425c52108aa 0x1dea426c1dd041a 0xef427b47578eae)) (q (w 0x204434e484f861e 0x214627283e89023 0xdd61bf83750b35 0xe92429c6c30d39) (w 0xb841d4485586b2 0x215e1af83a485c3 0x14ee1ac842b0a75 0xea242cc2010349))))) (q (q (q (q (w 0xa941e0485b8ec2 0x217e27384f690bb 0x7b4218857f0495 0xe9437583108aff) (w 0x1a4634881a88dd7 0x1b8e1d286e30a05 0x6a223fc45b08fd 0x1192430c07903fa)) (q (w 0x154406642cd859a 0x218e37783a48aa3 0x922432c6ef0751 0x8413d48679056) (w 0x99c2c585e684f7 0x484008858b886e 0x98435148698622 0x1a8e35786e90866))) (q (q (w 0xf82073c0e70375 0xe9a435c2bd0572 0x3b40e2486d8702 0x21c621484fe90df) (w 0x1f5a30ac40f0c29 0x1d0426b47d7891a 0xe942e3c5c710e7 0xfb410583ee90eb)) (q (w 0x7ac27c420b8982 0x21e605d853090ef 0x17ba144c2cf0511 0x1d12167c42b09ca) (w 0x13443f945ef85f6 0x1fce215883a8e8b 0x5ca3fec6a90ff9 0xa20b9c4c908aa)))) (q (q (q (w 0x10e42444029804e 0x170c355832290f7 0x1fce0f587f290fb 0xe9a43ec87d0749) (w 0x1d9c310487f8b8e 0xd7c0f9869d09ca 0x220624683e88ecf 0x1e6e0b082e30f35)) (q (w 0x95a441c5c70a61 0x1a82442c80b0462 0x22c350488786fa 0x222e2e383a89113) (w 0x99a3e0c7c109fd 0x13fa2c3c52f0b0e 0xfc02546b18d62 0x223e1018252911b))) (q (q (w 0x224621d80dd0791 0x1382449c0b70f5d 0x1fd244ac519082a 0x200440647f582a2) (w 0x118a400c18d098e 0x1de41d242d385a6 0xb0e16182c88ef3 0x128428887f50b6d)) (q (w 0x180c27b42c98e72 0x225e17984888c07 0xf0a44cc2050f11 0x92a44dc3af07f2) (w 0x1412412c1ed104a 0xc4244ec4e50db6 0x136a1a1c3410686 0x1c1418747db8fb6)))))))) (q (q (q (q (q (q (q (w 0x227e2b985fe8e0b 0x22860c081b909b6 0x67a451c181033d 0x2c443e472f8e5e) (w 0x17fc26d48a586fa 0x136441683c0914f 0x1f6e3ed83248783 0x132422f827f07d9)) (q (w 0x22a606c81a4905b 0x22ae26484550a19 0xf2a456c54d019d 0x150c2ed48af84d6) (w 0x225625a88949163 0x922459c0c30755 0x121a45ac217016e 0x13943dd48b782f2))) (q (q (w 0x166245dc37b1173 0x1b6c38448bd8302 0x1c3412546db89ca 0x4c6098843e8e13) (w 0x1b82386c3b30799 0x10402546e183da 0xb9c24342f185e2 0x230606383ca917f)) (q (w 0x41a461c47d0215 0x1b0c2a048c581ea 0x232607a81c8918f 0x3640c684bd0355) (w 0xa7c175847e9197 0x1aec0dd447f8a3e 0x233e0a58464919b 0x234606c818f034d)))) (q (q (q (w 0x71238ac1650e29 0xbec3ed48d389a2 0xfb626483ec8fb7 0x235615783410539) (w 0xfd23bec4d10ef9 0x1c6a46bc4550992 0x1692111c2230452 0x10ac1e042298766)) (q (w 0xd6427286e28783 0x184034853891b3 0x16a61ac85a891b7 0x1d4e27281f30ea5) (w 0x8a246ec1f109f5 0x22b42ae42298812 0x237e08f84fe915b 0x118e0a982d508c5))) (q (q (w 0x1cb40f888df0339 0x8419248df8d5e 0x17fc2bb86ab0376 0x1a82470c08d0c16) (w 0x21f22bac5750f02 0xdf405b82fb06b2 0xd7c0f783e88f03 0x2396119886e91c7)) (q (w 0x181625f807b0c09 0x160238fc0910e3d 0x1c3a473c1ef015e 0x15404948e9841a) (w 0x23ae0e281db01e6 0x40a37ec6fd0645 0x52c35a48ed81a2 0x108c28c84e091df))))) (q (q (q (q (w 0x130428d84e091e3 0x13941bd85028a37 0x23d628e854491e7 0x13e2360c3590d81) (w 0x7e446848f7886e 0x8c43e848d1897a 0x1f46442880b0f2e 0x202e25d826b0639)) (q (w 0xfca442c45b117d 0x42a45fc0f7050a 0xac41e348f981a6 0x23ee0c981c48563) (w 0x9521abc3570079 0xdf41d148fd83ba 0x1c0e381819c91ff 0x82a480c21f0489))) (q (q (w 0x102c22a84e1093a 0xadc09849038a32 0xade26088f48263 0x185247ac4c91205) (w 0x12f444c46158992 0x1c7e269871e9133 0x1702351c3610d45 0x132442545c1800e)) (q (w 0x218625f88609097 0xf023e8c5210fa1 0x7cc2b743c187fe 0x15fe0af857e8adf) (w 0x20fa164c4cd0591 0x24040483f8992 0xa841cd400980fe 0x128c1fa407f8732)))) (q (q (q (w 0x130444a408187e2 0xe6601a85c08543 0x211a1cdc361104d 0x131c27043f186c2) (w 0x17062ce85e687eb 0x209e2b986ab1199 0x211e0d088b10789 0x1ef244ac2f30755)) (q (w 0x123c24a84fb0ed2 0x4dc3ba83e28ed3 0x133425947758272 0x132c184832a8f7b) (w 0xa741a9830e8613 0x6ea195c5390b0e 0xc3a0c4c0870312 0x1abc37483610b56))) (q (q (w 0x14bc2a3806a9163 0x1eb61c187ac919b 0x240e1e184910645 0x18aa3e0c7c11135) (w 0x2332315c0b1016a 0xeaa482c087011a 0x11ca1b6c2ef06da 0x1f8a483c135027e)) (q (w 0x1d4426d490981ea 0x242e0f684fa8ea3 0x1c6a2cac59504f9 0xc72486c3850712) (w 0xe92487c49d095a 0x1982488c3a7054e 0x1a72489c65f07f6 0x1c6a48ac21f0706)))))) (q (q (q (q (q (w 0x24662d1891782ba 0xecc07a840907dd 0x247646d829c9237 0x189e31385830489) (w 0x245605b821f122a 0x3a22a7c0050a9d 0x215a074c55d0aaa 0x64400545558176)) (q (w 0x1f1a42bc1a70fce 0x2fc12c47c78f8a 0x8d435f8634923f 0xf3c31f4921841a) (w 0x12bc24f84290856 0x248e01c800a879f 0x2496209861d0212 0x5e08480170205))) (q (q (w 0x16f62ac85bd06cd 0x6740cf800f07a1 0x140c15d846e87a3 0x17cc2ff86c30896) (w 0x134466444b8c0e 0x17e40768754924f 0x19c3d847558386 0x1ec6357872d06c6)) (q (w 0x232228bc7390a2d 0xd642e648c989a2 0x150c374853e9253 0x246a29fc60b0c02) (w 0x1eb434e492b89a2 0x24be20183ee925b 0x24c62cd859104f9 0x1ada499c08b0fc1)))) (q (q (q (w 0x111416746b789ca 0x10c6218871a859f 0x165249ac4c90a1d 0x9cc3d245398a72) (w 0x21c1914595839a 0x24de05381bc8f4b 0x71249cc1eb0485 0x5fc2d0493b831a)) (q (w 0x47409083c282ff 0x77c0f48560927b 0xb3e1fc82ce927f 0x15724a0c49f0389) (w 0x13da4a1c0cd0a9a 0x1c3a4a2c4e706a6 0x7ac384494782ae 0x252e224871a9293))) (q (q (w 0x24524a6c4e509f1 0xdf442a491583d6 0x25461a887ce929f 0x14224a9c37b0745) (w 0x1aec2dc4955843e 0x1d7e3af87ba8b73 0x140a0c1c1830339 0x20e21bfc37f089e)) (q (w 0x84c422495786a6 0x139c1a084f6908b 0x13a40f284f892b3 0x25761df819c92b7) (w 0x257e0f6815f0485 0x21d24b0c25f0e0d 0x4342a9496386b2 0x13dc153846e821b))))) (q (q (q (q (w 0x17cc30086af085e 0x43407542a78c0e 0x154e153871a821b 0x259610e82130abd) (w 0x17fa4b3c2fb1161 0xf2a463c4d9118e 0x912146c293051a 0x122c1f14293814e)) (q (w 0x25ae15e871a92d3 0xdf404586bb0b41 0xb861ae82e08d77 0x15dc35dc6ab0d75) (w 0x209a4b6c60b0bfe 0x50c1f1496f8116 0xaec23949718276 0xbd44464973858a))) (q (q (w 0x2b431e80b30c52 0x223600f892685eb 0x1be2493c42f08e9 0x25d61c483210582) (w 0x25de1a984e70ea1 0x62a4bcc43509f1 0x13a447b41d383a6 0x13a427c45e58bca)) (q (w 0x1344266869491ef 0x140c5497b8392 0x62e0f68978800b 0x23da4bec38f0545) (w 0x3ec1f948f783c2 0x8bc119811292ff 0x235e20688d69303 0x260e15c82c108dd)))) (q (q (q (w 0x14c2112c4ed0449 0xb042b145318162 0x123c3d0850303a6 0x13b40e7850683a7) (w 0x11541d983ec89db 0x13340e647a18806 0xd841a9859a930b 0x60e0f28182930f)) (q (w 0x2626108821b0ab9 0xc4418982ab0b0d 0x263624784f69317 0xc3c19080111119) (w 0x18042ff86e90d56 0x223617d84d70fc2 0x135c30485cb0a61 0xab423a4531911a))) (q (q (w 0x1a44b9876f054a 0x115449a42a5870e 0xecc22a892e92e7 0x8d4288492f8992) (w 0x1a43b7498f899a 0x236c1c5829c9323 0x18f444a86429327 0x2656000876e912b)) (q (w 0x204a201c403078d 0xecc2014813810e 0x265e008876e8807 0x13fa4ccc3590bdd) (w 0x7da3e5c6990f96 0x1fd428b41f78a6e 0x190c28f88949337 0x88438d48958c8e))))))) (q (q (q (q (q (q (w 0x148c2908686933b 0x7fc24d87848d0f 0x634164898f01a2 0x17c13c8532933f) (w 0xc442cd832500ca 0x17fc374839b0d56 0x22c26b82fb0c02 0x1ed427782a280bf)) (q (w 0x103c22a847f0a1a 0x18c402f86410992 0xedc0bb87d10186 0x17e291899f0c6a) (w 0x16c032c6af0f95 0x10ac26b85ef0c02 0x18dc31e805f0c86 0xe1c1c5837d06e2))) (q (q (w 0x66c27f405f8c8e 0x116c1b482a288ff 0x18f4321889506da 0x177c374880286db) (w 0x38c3e387f90c62 0x1f8c3fa87150c82 0x12ac27884431212 0x133411a898f0942)) (q (w 0xc422efc5230c6a 0x1804374839b123a 0x177c0c084dd11c2 0xbec31b863d0c66) (w 0x191c1be838b070e 0x180202fc37100be 0x19621584d700ca 0x236c2efc18111c1)))) (q (q (q (w 0x1abc23f86988f8f 0x6ac1e784fe88ff 0x22a406c84bd03ba 0x1abc187825f0c7e) (w 0xbec26b86010dd2 0x129c42443cf80b6 0x12f445481ab03fe 0xf3c321863f01b2)) (q (w 0x17c323805b06e2 0x1a660768796879f 0x10c21e7c3cf0bdd 0x13fc09984e9055a) (w 0x1f2e0ee87c509f6 0x1284240843b0461 0x190c1b681770832 0xdb631e80c30a46))) (q (q (w 0x1f2c0ab892104b1 0xc3c1c58387054a 0x15dc37486af0be6 0x135c30586010c0e) (w 0x19c31880c306da 0x18fc31e86330a46 0xbec323837d06e2 0x8c202fc05f079e)) (q (w 0xa9612b825d02da 0x106406a843b0791 0x17e02f85ee86db 0x106406a843b0795) (w 0x1fac0ee857a879f 0x15ee06c84bd1152 0x96a02fc05f0c6d 0x1c523e5c2310e2a))))) (q (q (q (q (w 0x95e12e8257045e 0x1d54089819311d5 0xbec3e347eb899a 0x1fe61df80ce8f8f) (w 0x1964454c1eb09fd 0x15ee2bd865e91d7 0x13ea48ec48f0339 0x1aa4d0c63303d6)) (q (w 0x18d410b88130c1e 0x441c5829d0a92 0x15dc30086e9061e 0x135c02f81970c16) (w 0x268e1c385ef05f6 0x183c2a4881300d5 0x6f22a4c29d042e 0x151c0108537042a))) (q (q (w 0x165a035c06b119a 0x8541dc83dd0ac2 0x13c40981890b32 0x7bc482832500d6) (w 0xd144ac89771216 0x1682027c38b0a92 0x15ec035c967091e 0x98412f86af00b6)) (q (w 0x268c17d86e9061e 0x1804305857700be 0x1c320dec5ef09ae 0x102433043458812) (w 0xafc16283cb07c2 0x31c1df89910cbe 0x25dc247848b033a 0x23ac0f5842909f6)))) (q (q (q (w 0x1abc30585430cb2 0x97c18885ff0bba 0x135c30086e9061e 0xee617d805f037a) (w 0x237c0ce83bf07a1 0x177c0c088a903d6 0x1abc305854300c2 0x1804374830f0622)) (q (w 0x15dc1dc804f05f6 0x442ff86ab0c16 0xbec3748311061e 0x135c30086af1032) (w 0x1ac475404f80be 0x182c2bb804f055a 0x1804374830f0d5e 0xbec02f81bd09ae))) (q (q (w 0x77c0f4855e809f 0x694097889680d7 0x147c16480d102e2 0x18fc0328643084a) (w 0x232c0c6863d0c8e 0x17bc02d837d06e2 0x7ac4ae404f809e 0x2684319848f1152)) (q (w 0x1abc3058543037b 0x135c30086e9061e 0x77e17d804f00be 0xf841e584090c81) (w 0x67415f82c5018e 0x22a40f589910852 0x18cc31f848f0916 0x182c2a185ef1342)))))) (q (q (q (q (q (w 0x97c2ff85dd0d5e 0x135c30086e9061e 0x77c02782fb00be 0xab4454863283bf) (w 0x1ba418786af03be 0x17c17d84d70c02 0x13ea027c387009e 0x19c319405f923a)) (q (w 0x9fc35341df8c62 0xb8c31442e985d2 0x78438d43879116 0x1c3c2c0815902ba) (w 0x30431b8629042e 0xa920aec0ad0186 0xee631b82010a46 0x4fc12184f508e1))) (q (q (w 0x257c0c3871b1046 0xee410b85a10f52 0x181c2c185770be6 0x57444a84d70c16) (w 0xdc431a808b0c7a 0xd041b0838b069a 0x13c1b18631009e 0x1094084415d86fa)) (q (w 0x3641a2421782f2 0xdf431e43b9897a 0x1ce44cd87ea87bb 0x1cac0d2849b01a2) (w 0x21ba27ac4cd031a 0x13d410281fd0e72 0x18da27ac4cd031a 0x4022a4c3dd0186)))) (q (q (q (w 0x83439c80d1128e 0x24c0798025038a 0x7242afc18d099a 0x1d42a4800b01e6) (w 0x13341b884f500de 0x2b418f815d031a 0x18dc291899e89eb 0xf761b883dd02ba)) (q (w 0x8ec39c81fd0dfd 0x7f402a809e8a93 0x71407980ed0126 0x6342668549035e) (w 0x157c05986288af7 0x1ce4068810102de 0x3cc0e481c5004a 0x15ec03780750016))) (q (q (w 0xc7c31884f507ba 0x5741b184cd031a 0x1f2a037c04f069a 0x148c15281fb0406) (w 0x1be037863282bb 0x7ee02783590c79 0x174c11381f11339 0x182c2bb87c70d7e)) (q (w 0x44a1eec29d09ae 0x57227ac16902e2 0x18c431b815d8186 0x18a410d89168a47) (w 0x30441e85810b3e 0x8a432040c1815a 0x18fc192827304f2 0xc344c987f30112))))) (q (q (q (q (w 0x1aa431a834105f6 0x17fc35586010d5e 0x14ca2afc36109ba 0x61400987d5132a) (w 0xc4c0cf81a3091e 0x7ac06088950abe 0xdc417d8361130e 0xe740278341069a)) (q (w 0x150c2c186310716 0x180435786e90c16 0x1bc0fd852309ba 0xf72060c04f06c6) (w 0x13c1b083410716 0x1e12027c06f0182 0x191a037c4bd01b2 0x14c44cc404f809e))) (q (q (w 0x223a060c04f06b2 0x20c11a875502da 0x1f840ef8635015a 0x18dc0cb899912c6) (w 0x24a2060c04f0182 0x30426f86090b96 0x3060278933009e 0x1bca0fdc7390ea9)) (q (w 0x148c31e438b817a 0x20c2c2863687bb 0x13c3f086350c66 0x17ba291c04f1266) (w 0x20ac1234531911a 0x7bc31f8641015e 0x454298820d0aba 0x7ec46581af1192)))) (q (q (q (w 0x206431a84cd031a 0x182c2c1805b0a46 0x7c29985dd0d5e 0x1342ff86ab0642) (w 0x17bc17d830f0022 0x20c26b86010dd2 0x18c20fdc04f0fc2 0x18c42a482478baa)) (q (w 0x6340d781c901e6 0x20c1b18635099a 0x18cc02781fb0fc2 0x148e273856883f7) (w 0x7ee027893303f5 0x14c61798425090d 0x4c27c83bf1315 0x68c189848f030a))) (q (q (w 0x6720c2c2fb033e 0xf722afc1e90192 0x180437480c11006 0xf760fd82fb09ba) (w 0x55c314803b05e9 0x26242c082430166 0x15bc3188583022a 0x614034853305f6)) (q (w 0x182c2a186af03d6 0xbd626e86010dd2 0x6f445482ad04cd 0x6f60cb82fb061e) (w 0x104c2d284af1309 0x261c13a864101ea 0x163417a8739037a 0x13403488db0a66))))))))) (q (q (q (q (q (q (q (q (w 0x20c0f581850c6a 0x1ba4357860b0a86 0x7c13984dd0c02 0x13742ff86ab0642) (w 0xf7402787e105f6 0x13c49980c103f6 0x634464404f8c8e 0x8540ad870e8183)) (q (w 0x6f625785a4830b 0x67a0fdc4131192 0x3aa17ac18103d6 0xe3402740eb8276) (w 0xf7607a88d28277 0x6bc07687970d95 0x83402d86350386 0x13c3f080830fca))) (q (q (w 0x135c2ff86ab1112 0xf6c49845698276 0x2140e983db8bee 0x1b0c28182c1003e) (w 0x21617d86ab0642 0xb0404281b307b5 0x1b0c1908503003e 0x17fc1b083530d56)) (q (w 0x1f9426b85ef0fc2 0x15a402782fb09ca 0x13d408440858276 0x18cc04286368367) (w 0x107c38a810a810b 0x2120e9c0d911a2 0x246a042c04f118e 0xf6e26882290f9a)))) (q (q (q (w 0x232414881930365 0x6ce21280f503f6 0xeaa2b4c9651139 0x14a43c142eb85d6) (w 0x47c00987f88757 0x15be0f584f90346 0x261a2bdc44d08e1 0xc3c03080690a66)) (q (w 0x14a42fa45978626 0x190c39b80c30f8a 0x18dc31e86350c62 0x164413e856f1172) (w 0xc344c383590a9a 0x13943578083041a 0x1be416085971006 0x1aac190801f0d86))) (q (q (w 0x15c2160c2fb0dd2 0x2374276806100d2 0x50c16087d90622 0x1b0c19086f9003e) (w 0x150c37486af0d56 0x1f8430586010bfe 0xbec27287e509ae 0x4ee09d8085009e)) (q (w 0x17420fdc73303f5 0x13c26e860b0aee 0x1f12027c13b010a 0x21612b87d302ca) (w 0x200c1b181f309f9 0x95e3e483f28277 0x6a160c25f0531 0x1724239401b8262))))) (q (q (q (q (w 0x13f61ce86d688e7 0x7da2a6c0b710f9 0x1e5a0fbc1430242 0x7bc3c6456f91ca) (w 0xa54085459789ca 0x15be0c6856e8b33 0x16940a881b30f99 0x12bc0e184110d6a)) (q (w 0x165a0d9c4c70392 0x10442d845a185f6 0x17262f887d48b63 0xfba10bc03b042d) (w 0x22c443445988b2 0x15361be854c8ba3 0x17be0b480ef0211 0x1e022f8c08b0a99))) (q (q (w 0x2fc12945f58116 0x19663ca86c88c1f 0x82e20884610415 0x197e30886c30d6d) (w 0x14e2330c81f0af5 0x4cc08945398042 0x6940c787128267 0xd642a646a78352)) (q (w 0x112407283e28de7 0x10c621784308893 0x11d623a82bd08e1 0x1fb2042c0c30109) (w 0xf2a37fc45d02d2 0x23c2386c43904d2 0x11742b647138982 0x15ea101c7c50406)))) (q (q (q (w 0x110c040457b82b6 0x36c13683ca8e67 0x36c136801b083e 0x126425183cc8037) (w 0x1e061be89288eab 0x14e23c6c0bd05c9 0xc9435081bb057e 0x142c35a453985f6)) (q (w 0x1e5607a88c90386 0x172c2e6c37d0b99 0x1e6e05e879a8f8f 0x3f23cac4110f29) (w 0x102446247c9828e 0xd841a9871a8f97 0x1d0e0ee874286c3 0x139447984690f1d))) (q (q (w 0x191a3e6c35905f6 0x1f341d147e18cb6 0x169c37486c30b8a 0xdec1ac82fb0622) (w 0x1c5412788fa8b4f 0x10ac2c682668f9b 0x22a403488db085e 0x1ba435785a90622)) (q (w 0x24a42a685c50112 0xd640f582fb06fa 0x153617684888113 0x163620e84b507e9) (w 0x1cea2e6c5c50b99 0x3b416947eb883a 0xb4e3f1898f0f46 0x3d42d282910211)))))) (q (q (q (q (q (w 0x1fe632d86348f47 0x1cca40fc2a10c8d 0x5440e1473384e6 0x208e07a892b07b6) (w 0x6844c580130625 0x2312443c72d0dd2 0x77405048898826 0x584239838a911b)) (q (w 0x83440a438b85c6 0x20563df80e088e7 0x722447c0c70799 0x115c040489580a2) (w 0x9b406f83cc88af 0x236e38a810881bf 0xd1246ec46107dd 0x1a2a136c26d01b6))) (q (q (w 0x115a1a2c68d07fa 0x1e1c46e445784fe 0x1cca345c4c90226 0x56c035468d81c6) (w 0x2376223894a80d7 0x1812184c3950611 0x105c3864605831a 0x115e20684568e1b)) (q (w 0x37a174c03b05d1 0x133428b40df897a 0xeae06183aa8a2f 0x1bfa00dc0390035) (w 0xd8c3b446ff8a3e 0x1e8e20987a28ed3 0x80a3bac0e50ee9 0x1c9c19542038a42)))) (q (q (q (w 0x1c9e0f987b08657 0xf2a032c3ff00c9 0x2ec31847b1852a 0x57c0ad856091cb) (w 0x128c25781c682bf 0x13d4165868a91d7 0x1a3c1fd86948597 0x1a0e34186848d1f)) (q (w 0x110c0e6820d0a11 0x20c1f98081095e 0x1b0c3b8832304e6 0x23c61bd84d10d56) (w 0x1902485c3d50641 0x136a48bc63f07f6 0xfec328491b92da 0xd1630683449267))) (q (q (w 0x183632883ff0ca9 0x234c25781930d15 0xf6a328c0f50e72 0x1ac124465582a2) (w 0x101c3ac406b848a 0x10441fa49478766 0x3d43ca81b29297 0x5c09680e08367)) (q (w 0x52408947958206 0xecc06d826e8293 0x20435a859484df 0x1a94281820d0886) (w 0x13441bd88f1091a 0x24aa281c6c30d56 0x4a408945958caa 0xc0427583468cab))))) (q (q (q (q (w 0x1a3437e4347870a 0x6ec01083268d1b 0x3d4281408d811a 0x10440d983f48a07) (w 0x1a9618083228367 0x14be297854700d9 0x114a181c3030f49 0x89c08644538ac2)) (q (w 0x12c40e2408d811a 0x22c3ee4227894a 0x1e9606881a68dfb 0x1dc22b9c5730d75) (w 0xe3c45546bb892a 0xe9405886308ee3 0x1ae42dc874a8fbb 0x18222dcc22b0116))) (q (q (w 0x234a35cc4db0f8e 0x9d4367474b81f6 0x7c49846cf888e 0x432191c3210646) (w 0x22840dd8215041e 0x155e2c98556821b 0x164e20f826b0531 0x190a3e3c41f0eb1)) (q (w 0x16e2478c64107fa 0x1ec00545b9871a 0x129420988be92bb 0x134449d48bf895a) (w 0x134297493b81ea 0x1ad40a581048a5f 0x2c3c381130052 0xa62538191031e)))) (q (q (q (w 0x416141841307e5 0x185a0a5c3590ea1 0x14a445946ed8dda 0x1d6e3ad83109167) (w 0x258e1af81f307d1 0x1b9a4b6c42910ed 0x200a373c86b0576 0x732397c0670e5e)) (q (w 0x12644a040318062 0x200e44f87768933 0xa1e22f828707d9 0x117e37c87330641) (w 0x1cce0f681e11219 0x21ae41288190ab9 0x168a44fc4d70da5 0x20ea2d1c15902b6))) (q (q (w 0x1ff643986170ffa 0x24a439c04f0cc9 0x1044462409380a2 0x123c4b683ca918b) (w 0x7ac0d1819f018e 0x1c0e0f587029283 0x1cea211c4230e7d 0x1b64282473b882a)) (q (w 0x834149473f89ca 0x25b605283268527 0xc4205cc0b902c5 0x2a444542ff85fe) (w 0x1b6437c40a98746 0xf8c13d83e08db3 0x217e1a8885e84f7 0x180437486af0f21))))))) (q (q (q (q (q (q (w 0x122c30f479189b6 0x13942e484708c3f 0x172621583f9088a 0x1d223fec42b0ff9) (w 0x13fa3a4c3630fae 0x133c08247d7861a 0x4c444684f8820b 0xd4c27d41318852)) (q (w 0x216e1a7885a911b 0xc443c7861f0b59 0x7c4064891c8c3f 0x6343de47b38f66) (w 0x7d4330871a8f7b 0xd561b2835503ce 0xfb21b2c0b30e21 0x12a427784f10596))) (q (q (w 0x147c4558455081e 0xfb607981008597 0x1f8a158c2b10ec9 0x16160c68585005a) (w 0x1bc422583550fa9 0x1804357842b09ca 0x181c2f985ff0d86 0xebc4b8886686ab)) (q (w 0xf8c2f081448cc3 0x1cb4357805e828b 0x1c460f9872e80bf 0x1a9e0d488ef0d4d) (w 0x1cea397c33b0ced 0x1f5239dc4c70a4a 0x18640ce87d5891e 0x226c2ed85d90a86)))) (q (q (q (w 0x46c38445d98856 0x64c1ee45db8242 0x27230cc0f511b6 0x252384c05100aa) (w 0x60438140958696 0x150c35789408e07 0x40a433c60b0c02 0x125409d489b82ee)) (q (w 0x147c417413b891e 0xd641f88864892b 0x10f621e854c91df 0x137a2a6c37b10a1) (w 0x1fc4167485187fe 0x197c27c42cf8b92 0x97412d81dd041a 0x139421582cf02ae))) (q (q (w 0x172615585bc859f 0x1d5a0a9c1530089 0x544089465f843e 0xdd427587ba82a3) (w 0xdd62c785910ab6 0x1224243812f02a1 0xdec36e415183aa 0x10ac1fc883089d7)) (q (w 0xd6417d86ea8b1f 0x9ee1ba827a8b23 0x1be21bac5dd0d86 0xbb443d46eb8886) (w 0x54e16a81528eaf 0x212216ac0db0f8d 0x148445547bb899a 0x20c609186508fe3))))) (q (q (q (q (w 0x39a2f8c2fb0be1 0xe0c4aa40e79052 0x3a601080e89053 0x21ee17b8425116d) (w 0x1be245bc17b123d 0x1abc36184f703ee 0x1f6430085ff039e 0x73e27284d70fca)) (q (w 0x7220fbc4cb1091 0x23e2698195011e 0x247e01a82810b25 0x9ac18380710639) (w 0x1c6423749558976 0x250e49e89428e33 0x258a28bc71d0a2d 0x1abc41d471d89ca))) (q (q (w 0x94005483b8d52 0x1b9a00ac051002a 0x4940a446e78572 0x406080814983aa) (w 0x227a471c0bb11c5 0x1d041ef83d70f56 0x6d400243d78dbe 0x66c007804d03a2)) (q (w 0x9e4188849709f6 0xf8417d86a106b2 0x1ba41bd84e5113e 0x1b7c3a086210d5e) (w 0x258e31183d70bc2 0xfec1ec87ab0da5 0x6d40cc8004930b 0x13ec131804d03a2)))) (q (q (q (w 0x9e41e28311092e 0x258c17d86a106b2 0xf5c4c2889f07c2 0x1aa4374837b09ca) (w 0x1b7c3a086210d5e 0x161d786230bc2 0x664131809b1199 0x125c18784fb009a)) (q (w 0x1a841ac82790622 0x227c1f282fb10aa 0x1d0431086af0dd2 0x172c31185e10dbe) (w 0x213a04dc3af0c4a 0xfec36982fb06b2 0xdec27280050136 0x1631086af0dd2))) (q (q (w 0x26e10d82110a6d 0x666268828512fd 0x1fea0dac1d50e55 0x12f402981b500b2) (w 0x1cac02887fa80a7 0x14c25981d703b2 0x12f40c683b309a2 0x198c0f7864a80a7)) (q (w 0xf24097878480b3 0xecc07c811301ba 0x225207cc053097a 0x6d626880f9031a) (w 0x3741e4812f0359 0x1fd408941ad897a 0x3e41f781b5035a 0x6341d984d100a6)))))) (q (q (q (q (q (w 0x134407d825680a7 0x14c005818d0766 0x2242029c3b301be 0x102402940f9897a) (w 0x26043cb878880a7 0x17e411e40fb897a 0x1da20dac18d0f3e 0x23ea0e8c32900ce)) (q (w 0xd4c29141d78e72 0x3d422f41d985fa 0xc8437c83d50c82 0x136c2ff86ab0d86) (w 0x8f602782fb07ee 0x11ac16283410bd5 0x90c28385050272 0x17fc361860b0b06))) (q (q (w 0x1dec2728877055e 0x95e30086af03d6 0x1c6a194c07312b9 0x91427f81370552) (w 0xf1641288190496 0x3ae13e855701d5 0x9f625484f10d15 0x7b4121811b09f1)) (q (w 0x1a740a186f88237 0x9be204826e87af 0x1e921f2c4bf0e45 0x105c3ab445f83fe) (w 0x3ee11980fa88d7 0x7420a8c14902a1 0x8407541d183e6 0x3ae1be87dc8043)))) (q (q (q (w 0x24621aac3ff06a9 0x14a43f644978b46 0x1e5c3c3814f11e2 0x12ce468871503fe) (w 0x8bc4c0871511d9 0x1252278c0f51276 0xb0438344f985e6 0x16c03e815d059a)) (q (w 0xd402783f70616 0x12741f9407d8016 0x7e403e86a70d96 0x187446d808102ca) (w 0x74c1a2828501ee 0x13c1fb800b006a 0x7e6398804e80fb 0x69c38a84b30205))) (q (q (w 0x7e425e80d911a2 0x13c1fb807d0322 0xe40e9873080fb 0x221a03ec04f00fa) (w 0x18d40c085df010e 0x180417d80831046 0x13c47883b709b6 0x1dbc000893083a7)) (q (w 0x74c3ed86a1057e 0x23c4319835307a6 0xc441558731076e 0x18042ff86e90d56) (w 0x13c0ae84db0e0e 0xc2c004805b05f6 0x4c41e5400180fa 0x1c5c45180c709e6))))) (q (q (q (q (w 0x18c431986350186 0x97c1a687b90e62 0x13c1fb83130622 0x1abc374872d0002) (w 0x14e2004c2fb00fa 0x1a40c081318116 0x190c1fe863300c2 0x1aac3058577009e)) (q (w 0x2431a84db0bfe 0x15c469400980fa 0x3d42ca81990016 0x19040e9c3b31046) (w 0xffc1fe863f0036 0xfdc0ef864302ba 0x2c02b87e282bb 0x7ec07a81d30332))) (q (q (w 0x241fb88f10766 0x93404f41d3809e 0x15c46980c3010a 0x3d4306800b00aa) (w 0xd143dc839903f6 0x574188834d03a6 0x13c03e80010012 0x260202bc2fb0dd2)) (q (w 0x222430c807d81a6 0x15c01c801b068a 0x402783f70012 0x258443340018e02) (w 0x2626d804f07ee 0x22a402f84291181 0x7ac357825f061a 0x26004863680af)))) (q (q (q (w 0x65404182930399 0x9cc00583250642 0x8a407a84d10332 0x17f431a40858766) (w 0x6c31b81eb010a 0xfdc17d800900b6 0x182c2bb8583009e 0x426d85ff0d56)) (q (w 0x13c398804f11e2 0x654136800a8013 0x16c0bf81ac810b 0x9a431a8707087e) (w 0xee402983c904be 0x18cc1d984bd01b2 0x13c1fb863711e2 0x426d860b0aee))) (q (q (w 0x6aa000c1f90012 0x407c802900b6 0x13c1fb83b301be 0x97c38384bd01b2) (w 0x22f430040098772 0x18d431984db09ca 0xe242ad402985f6 0x18044b3833f013f)) (q (w 0x136c27282a3047a 0xec4014822904fe 0xedc23384010bc6 0x1c34027800907a6) (w 0x20b44be40f98002 0x1c3407c86470596 0x13c1fb80010766 0x18044b3809e81f3)))))))) (q (q (q (q (q (q (q (w 0x136c2728029047a 0xe1411e409f8c8e 0xa6323809f0052 0xa424a80ff125d) (w 0xec417983f701f2 0x423384010bc6 0x241e983b7009e 0xa64c083dc8013)) (q (w 0x27e18789970621 0x20e207cc38d0645 0xd4c4bb894510d2 0x1abc37482fb0536) (w 0x1dc20aec4db0c02 0x1c420bfc51f09de 0x25d404f413b8276 0x259c37486ab0d86))) (q (q (w 0x13941b186010bfe 0x6b617d863109b6 0x74e32385b90c69 0x18ca0fcc3691165) (w 0x10ec09d811311a2 0x1bfc0bb84890852 0xbcc1fb81f90c62 0x1f6a09dc38f0a3e)) (q (w 0x13c04587a907b2 0x190426d860b0aee 0x240e9813b0c6e 0x18d402782fb0002) (w 0x10ec0b888968277 0xe3c288873903a7 0xfdc28f84cd09de 0xedc0d6864683f3)))) (q (q (q (w 0x409d81f9067e 0x150431b41ad809e 0x136c2ff86c30756 0x4ec0fc81ad0c8e) (w 0x179209dc04f0002 0x11442ac87cf0e66 0x136c30086af0ad2 0x242c37c41ad8ac6)) (q (w 0x8f639c880683f3 0x18d431987030c6d 0x1c3406c80c702ee 0x9fe28f864684db) (w 0x221415142938002 0xfdc235829b8c8e 0xa4c09d8001009e 0x834059870e857f))) (q (q (w 0x116c1c984a10583 0x191c15186370c52 0x55c0bb817904da 0xa4c09d8001057e) (w 0xe34375853084db 0x6b2149c52902ee 0x18dc38582190236 0x25d431a86410526)) (q (w 0x160c35786ab0d86 0x182c30085ff12ce 0x9b426d84e502ba 0xedc000846705f6) (w 0x133411e40098012 0x13d20d6c3f703a6 0x1c3423580ff11f6 0x1ce40d684cd0b76))))) (q (q (q (q (w 0x41fb864703a6 0x9fc02780090276 0x7e419140098002 0x1aac3618975071a) (w 0x57430085ff12ce 0x13c00484db09ca 0xedc000846705f6 0x5741de88388013)) (q (w 0x1ba40278353128a 0x3fe26d86010d5e 0x4ee0278009122d 0x18dc05988e91269) (w 0x55c0b9862904fa 0x147c24a887b07d6 0x3e20aec2f308aa 0x18fc35180ff07a6))) (q (q (w 0x25d423386010012 0x409d815d0c8e 0x136c2ff86c30d56 0x602783f705f6) (w 0x12a42db814707dd 0x47c3b640098992 0x182c2a181f1129a 0x151207cc6010d5e)) (q (w 0xd0427d413b8a4a 0x26040e2414789ce 0x198c000866482bb 0x139436441738cd6) (w 0x11a415e8452835b 0x1be41d187cf0286 0x101c37b41d38fca 0x14e210cc4cf0766)))) (q (q (q (w 0xaec37c423d87b2 0x3e426d426d857a 0x9f61b6811281f3 0x9f213fc8eb0e6e) (w 0x9fa13ec4af0326 0x21fa0e3c1c70326 0x9fe17180b506fa 0x36446887150205)) (q (w 0xaf601c88f88527 0x204c3ed83d90041 0x8602780870312 0x1f02043c521105d) (w 0x6a40d581dd018e 0x24f44a641898856 0xafe35786a9086a 0xe943ec8099039d))) (q (q (w 0x172c3a08351068e 0xf5a04cc37b0c12 0x2d41d442cb86f6 0x156413242cd85c6) (w 0xc364c1832084cb 0x87c05b83830ef1 0x10dc4a2431389ca 0x9f2191c5e9053a)) (q (w 0x49c146427d893e 0x194406a81030f96 0xa3607a82290812 0xc9608985b70ef9) (w 0x4d409c896909ed 0x86c330870f086e 0x179c41e88250e36 0xf141d441398ac6)))))) (q (q (q (q (q (w 0x182c2c18138867f 0x17fc2ee86010d5e 0xaa427b413989be 0x164a1a3c35d0746) (w 0x14da1a9c2f70076 0x441334369842a 0xdec36d42678686 0xe1600885868687)) (q (w 0x25aa1c7c4431139 0x89448883a70232 0x240441488210e8e 0x18242c186c30b96) (w 0x2dc387860b0bfe 0x1f443194119843e 0xbae1c982ea8733 0x13721d5c7970c65))) (q (q (w 0xaac2d543b19006 0xf5e0088264878b 0xf661af83590c95 0x3d4469828d0b29) (w 0x8261048632851b 0x954200c7c50189 0x1d74246876a880f 0xea42e286e903e6)) (q (w 0xd64188445386b2 0x108c0a6865488d3 0x7540a882970e9e 0x14940bb825b04ba) (w 0x16420a6c6430842 0x1d34220415186f6 0x756176829708ee 0x1c01a80e10845)))) (q (q (q (w 0x3f42008832800f 0x100619e803b006a 0x1c14482b30531 0x108c09688490882) (w 0x1e54243814f0802 0xcd4210817703aa 0x23d415084c10a4a 0xbdc1188406800f)) (q (w 0xdf42ba81be829f 0x18d410681810116 0x53c094883304aa 0x11743a7842301c6) (w 0x1c2448481052e 0x18f40bb8421032e 0xcd431d8639067a 0x1de2003c5250676))) (q (q (w 0xdec272854d109a 0x18ec1ac80070c8e 0xcec19a863d0c72 0x1494056833d02ee) (w 0x50c00f8570800f 0x1a43bc81f103ca 0x153446c887d00c2 0xdec0a885b509ca)) (q (w 0x53200fc35905f6 0x1dcc2a64007800e 0x191c253835902a2 0x151431d86390dae) (w 0x108419a833b056e 0x18cc056852509aa 0x1e321814d000e 0x3e43f283470445))))) (q (q (q (q (w 0x172c30086af09ca 0x162a07cc4db0c12 0x17c27f83bf055a 0x1a438286af11be) (w 0x136c29a848d0c02 0x5360c083590296 0xd120a7c6990525 0x25320dfc3f709e2)) (q (w 0x431d41d58fde 0x18ca144c6390447 0x97c46042938fce 0x940e142ad8852) (w 0xcdc14442b3804e 0x762203c3330803 0xe941a381d30146 0x13941c187e509da))) (q (q (w 0x18242e585ff0d86 0x180435786f10242 0x25b2210c35909ae 0x1ffc31943d587aa) (w 0x253408f81a28847 0x53c037411f83e2 0xb942e08436829f 0x13c448b42a98552)) (q (w 0xe0c0e742e587ee 0x1ffc31c8359047e 0xb920e7c6330c62 0x18c410081cf00de) (w 0xd1c0e941cf8c66 0x1abc36185cb0de2 0x18042ff86090132 0x1f6426b81f503ce)))) (q (q (q (w 0x53a04cc35f09ca 0x1b920a7c633082e 0x26431d80b11106 0x73c1c1814f05ca) (w 0x1f620a7c633047e 0x190a0e7c7e50e86 0xd34405414f829e 0x101c0a7863c83a7)) (q (w 0x1a1c2b782c6829f 0x79e34484cd046a 0x1eb445280b11101 0x70c26980830d02) (w 0x195c4c0815d06be 0x8040ff86990fc6 0x5760f3818d03ba 0x191c11a8521058d))) (q (q (w 0x101c321814f02ba 0x5ec314414f8c66 0x57605680b504b2 0x25420b5c16b04a9) (w 0x11e43d1417b86ba 0x21da0e1c3b30b1a 0x66404241e7891e 0x18d449581c3051a)) (q (w 0x21625a83b3080a 0xa4446788311189 0x16941f787a305a2 0x66607a84110986) (w 0x70e257810f07b9 0x5f43df827105d1 0xa7c07a87cd0386 0x1fd41ee850b08ca))))))) (q (q (q (q (q (q (w 0xa4295417d895e 0x1b0c28486468053 0x18ac1ec83a50b86 0x1b1c32741c38f5a) (w 0x70c33786790d12 0x34412887090c66 0xa4087812b0252 0x42430e803b0016)) (q (w 0x142c0be80170206 0x130c19d80f50886 0xcd40d983f5067a 0x66425783dd041a) (w 0x194401440178822 0xa4446281090246 0x66425780170e6a 0x3d420883f5067a))) (q (q (w 0x5c24e8198802f 0x14742d84017810a 0x5e00b86348053 0x43e27383730d65) (w 0x67a091c1ed0ac1 0x2b43d7412983ce 0x25604a809c82fb 0xa440b888151189)) (q (w 0xfcc3d188c90506 0x3d44a5849d093e 0x18d440780850986 0x18da042c0170816) (w 0x27600b80850a4a 0x6ce36a8199922a 0x146436a87ad11c5 0x5c04284e5013a)))) (q (q (q (w 0x6d43a282468387 0x130c0e1818d0a4a 0x18d400b8085066a 0x2c03a864c836b) (w 0x20c02d805109d6 0x1eb449441e786b2 0x7743bd861b0b96 0x7b61ac818d0352)) (q (w 0x1d2c3d680b708e5 0xd640f6805b03ce 0x70c0da8639031a 0x18d436a83350676) (w 0x27400b80850a32 0x2740d98632813b 0x12e40cc8632813b 0x146432386d5013a))) (q (q (w 0x1a9200bc017010a 0x1abc32c408586e6 0x216204ec42b0d52 0x4c20ccc63300f2) (w 0x1b4c360806100d2 0x170c2bb86e90d56 0xf4c26a85cf0b8a 0x5c15b86330302)) (q (w 0x2b44a741318822 0x74431887c5054a 0x12dc09886390a3a 0x18cc014849d0416) (w 0x18ec3f08411056e 0x135436b86d1002e 0xa42fa86368053 0x18ec36a86d1002e))))) (q (q (q (q (w 0x2c43bc4017866a 0x19e2014c3830456 0x1f5c0cf4131866a 0x1f5439686af1076) (w 0xdd20cfc42b0d5e 0x1b24366861105be 0xebc222842b07f2 0x1c6413d41b389ca)) (q (w 0xdfc0d9835d073e 0x13941fc83af1172 0xc3a0d9c4450856 0xda20dac2fb06b2) (w 0x80431941c3841e 0x79e3bf88b883a3 0x6ce0d986c50359 0x7b613180cb108d))) (q (q (w 0x14cc1e884330b35 0x139c02e806311c2 0x1d4445184ff091a 0x150c0c081f311be) (w 0x17630086af0c16 0xd7c058837d10c5 0x1d4415c85ae80c7 0x17fc35581f300ba)) (q (w 0x121427187628403 0x29c35e420b8a1a 0xef404f420f8152 0x1abc374896709ee) (w 0x8f40dd409f85f6 0x1f6c008809f091e 0x13c0da86c10042 0x1ba4305857706b2)))) (q (q (q (w 0x136c2ff86ab0c02 0x27e34886328043 0x8f61ac84210fb1 0x28c13681d90e35) (w 0xe8c1a38121045a 0x1bc434e8751074a 0x1804357835909ca 0x1b0c11286090b96)) (q (w 0x28e1c184db0bfe 0x462090c4430905 0x103427c41198706 0x1e603c863283b3) (w 0x14d20c4c1890c65 0x2034319422d83d6 0xb7c21786b084c7 0x6460c8863284f7))) (q (q (w 0xa36273835107d1 0x92c43b81171239 0x18ca08bc1e90bb6 0x3443194205840a) (w 0x69e0d3863281a3 0x18ca0d5c1ab0c65 0x6a431941af835e 0x7fe0ff86328353)) (q (w 0x18ca0d2c1a50c65 0x1d431941cb8396 0x1ce039863280eb 0x18ca03dc07b0c65) (w 0x12fc319429f8972 0xae625e8632854b 0x18ca06bc0d70c65 0x63c319418d831a)))))) (q (q (q (q (q (w 0x36606c8632831f 0x38206ec0dd0c65 0x65c10340e1832e 0xb463c28632840f) (w 0x18ca172c5150c65 0x203c31941fd83fa 0xc3e3fb863285d3 0x18ca1b4c7e90c65)) (q (w 0x1cac31943739086 0xe7e430863286eb 0x18ca1dec8010c65 0x232c31943d19132) (w 0xfa6365863287bb 0x18ca15bc2b70c65 0x215c31943f58c0a 0x1960328632880b))) (q (q (w 0x77a205c56f0c65 0x91c31941df832e 0x3060608632848f 0x18ca1dcc3b90c65) (w 0x1524319406f80de 0x10463908632881b 0x18ca06fc0df0c65 0x65c3ca442188be)) (q (w 0x10ce49d8632832f 0x18ca21bc7bd0c65 0x161431943e587ca 0x3ee07d86328883) (w 0x18ca194c3290c65 0x14c319445f8baa 0x4ee09d863280a7 0x2a0dfc1bf0c65)))) (q (q (q (w 0x136a232c307117e 0xe8a02ec35f00ba 0x172c02e83790402 0x1761af84db0c12) (w 0x18fc32187310ff9 0x1c6c130809c8403 0x10ac357894506c2 0x48e0f08122813b)) (q (w 0xd860f880c90bb1 0x238a13dc35d04f5 0x1abc0944473891a 0x1a3419341298e5a) (w 0x11e636186ab104e 0x132c27783950a19 0x121612b84da8907 0x1d6a04ac0950141))) (q (q (w 0xf1a050c72d0dd2 0x10e61348439082e 0xc4a0b5c52102d5 0x6ca247c66d06b2) (w 0x15c2d441b386b2 0x15e1ac822d03d6 0x4fe09f81430761 0x13fc274842b1159)) (q (w 0x8b6357875111be 0x108208cc11909b5 0xd7c29e4421854a 0x18ac43244a183e6) (w 0x12ce37686f0894f 0x247a250c4a10e01 0xc1c151800b05ce 0x16c38b8612896b))))) (q (q (q (q (w 0xd340ee880b04ba 0x1394378894d10ee 0x197225bc947018e 0xe9c02d837b0e2e) (w 0x12dc1a680ad1016 0x182435785cb0de2 0x119404084db0c02 0x10a423e847708f6)) (q (w 0x8a413780c70c8e 0xee44a387a10806 0xcbc20b826b0976 0x18da114c28f05b2) (w 0x1bbc1d380ad04ba 0x11ec23e82d90706 0x25340ee84e510ee 0x97637680d90852))) (q (q (w 0x5ec487805b023d 0x18c44a988f306d6 0x172c0c1863b0c82 0x17fc30485430d86) (w 0x1bb43a984db0c16 0x12ec12e83c70546 0xbb416c832f082e 0x31c114826b05ce)) (q (w 0x16c0e9411f81b2 0x7ac4a0818380be 0x60c0d141d384d6 0x17bc13e81c48307) (w 0x71c028800b005a 0x1c5c31a84cd0e72 0xdac253402d80b6 0xa8c016880b069a)))) (q (q (q (w 0xbdc16c84170976 0xf3c14b82e705da 0x36c06c80c704d6 0xf2a016c11f0c8e) (w 0xa5c20b802d1186 0xc14151402d84d6 0x144016863c80a3 0xb619b82ed05ce)) (q (w 0x47e1b580711015 0x11aa114c3370c79 0x60a12ec1770a42 0x136c30586010a86) (w 0x940e6418383d6 0xc2013c299004e 0x3741e54031805e 0xcbc31d40dd8876))) (q (q (w 0x9f61428298839b 0x362147c5b90399 0x18da14bc0c70e06 0x1484173c8a70ae6) (w 0x128c0e682290a1e 0xb9a176c45b0952 0x9ac1e782e78462 0xbb61768229039a)) (q (w 0x2a1dcc34d121d 0x9cc03b8299006a 0xdac08f8327121e 0x18c2ff86310d56) (w 0xb420b826b09b6 0x8a40e6837d095a 0x1c3417682a30116 0x14840ae4063839a)))))))))) (q (q (q (q (w 0x15cc1be8637074a 0x172c1a6819d03ba 0x17fc304890f0a86 0x1c5c26d805b0c16) (w 0x18c06380d90302 0x9ac1e7822905ce 0x18e1478647039a 0xa6a08fc3050969)) (q (w 0x5dc290880b06d6 0x1c5c31b863100b6 0x36408f829700ba 0x10e416a80c70c8e) (w 0xa3c0e680630eb2 0x18e11484170976 0x1eec28b82070f4d 0x13bc1b583490696))) (q (q (w 0x21c41e5415d8e72 0x7ac30080c70d5e 0x105c13584db0306 0xa6a0c1c317069a) (w 0x14040ae852104ba 0x5dc13583cf082e 0x1b8c09086b282bb 0xf54320412189ca)) (q (w 0x1b0c281869d11e6 0x77427d86110d56 0x4840568253039e 0x2604323837b09ca) (w 0x60c31b817702ba 0xcbc20b863b0c6a 0xd340318229005a 0xf72090c26b079e)))) (w 0x18c31a81210636 0x18e03186348243 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,123703179010133),(2,14130777974245820211287),(3,16711688304),(4,77078282337941882249027756),(10,10134659209),(11,2040039),(13,131956764475525),(15,4685909891720541544480),(16,299610809278993474452854333462),(19,4990047229547987754162475928797319),(20,4686022487209253724189),(22,1085493418573570169),(24,9076694405056833142919),(27,7674638256169058181253),(30,12987016787981905797152),(35,62870636653085369849487502),(39,66527433515093),(40,117112150016204),(41,127008962437172),(43,126039077015452939381645365),(44,954868684588482621),(46,4464548962834013659165),(47,1878051626175340580),(49,1085493418573348985),(50,5460781243502124826676),(53,122113314206227216940310560),(55,125906699345972),(57,117107988783156),(58,86321663090740),(60,117108525670452),(61,117107988668468),(62,869299743725232261),(63,139653010940118),(64,1071984270166769830),(66,1540284404982276118),(67,77077913376038258994585776),(68,4169401057656674197557),(70,465557787601719022104288647835035709571111),(71,118209782268051),(73,117657878831238),(74,56826376431345253139759244),(76,2576165632588919607584682720788509),(77,213859374194732),(78,8458044610607422997860232032796716),(79,1098981675117879348),(80,15384998935372755279892),(81,69827109331029),(84,106389936706580898820784191),(92,752701396206757848011262664733),(96,127005875159092),(104,11611185204),(107,11074052148),(108,15369281588),(110,8892375604548789968948),(111,1044961022799028276),(112,1026915284114505781),(115,886458763716739102561779728391),(116,2619698896935045136423),(117,1585352837251694679),(124,2576165632588919607586332927778869),(125,1031430430359216180),(127,544997133670604885),(128,860291443818004616),(130,127008761372838),(134,51510039260786947015310701385824256006),(135,3984933619668760584224),(139,940931155286197499954991570976),(140,69827109331009),(141,14020966714974589665325),(143,8892362084954821722244),(144,1085493419110473849),(145,224854490456110),(148,15385070981971676930068),(152,136904230830166),(153,12483657775),(156,20106845323645122970578014174225899552),(157,9187586566722411831348),(158,1396146124410445839),(159,4464612022574645682223),(160,1387138925356941332),(162,2231322579063310801896093310566414),(163,208913585365052),(164,12819341489),(165,549505681502937148),(166,36574138550910940600524853),(167,869295341517537332),(168,4685909891720541372436),(169,16040190086),(175,1842034374364053553),(181,9408924951217691918511),(185,9150598488138068787264),(189,38387490413872933992087596),(190,1585355586030723152),(191,1148550411634614491),(194,4464621008333423632416),(196,604168541830983634356594769972),(197,1711434935388610605),(198,12282388532),(199,12550823988),(200,12013690932),(203,8744801651408015507509),(204,959372834509135924),(207,126034686127415642110263349),(210,103365100077108),(211,1098981675118133300),(212,1098981675118002228),(213,1098976176620339252),(214,1711437684973281372),(215,1107989974219931700),(217,38387564200851428122214485),(218,1531277205459083332),(222,1044962120432017587),(223,72543961761470703555387444),(225,1751935993403334700),(227,74357941002901081535471766),(229,103364630192180),(230,1744982),(232,106115556941876),(233,69293717358579317856772108735283109924),(234,572023680378142780),(235,9408947465916823994534),(236,1148550411634614448),(239,85767611654165),(243,38387564200849228897681488),(246,257522057164249040121491521541),(251,9408924967162288283820),(252,945889557857553510131626074194),(253,127005875159172),(254,103915527053364),(255,106115557072948),(256,1080989263015215164),(257,631422266376491898638158921885),(258,103915459944500),(260,9408969986661927780404),(261,63143522728065816656412228051512197212),(263,479169082663947104936486371586224104579105),(267,16174596241),(268,127008962699430),(273,123709420413013),(274,210015244501051),(275,116011228913830),(276,1744992),(278,69288463731653038113427326349013721092),(280,140200686117036),(286,572023680109650005),(288,4685909891720541683777),(291,81922609283100),(299,13909417044809133572149),(305,1121500773102043188),(306,3320792278522472734724),(307,841897153395224078634550132805),(310,210015244394575),(311,127008962683013),(317,508960089374687264),(318,8560329696077518274695),(319,4464621029776719274001),(323,9408884439714182652111),(324,123709421158521),(326,436900847008841760),(327,14295228471),(329,103363288014900),(333,77380144830934769194107006),(334,224306412503116),(335,16712114228),(336,140204444623077),(338,16443416628),(339,13909394532861330915405),(340,33853944789822183766851600),(342,1044961014946766885),(344,73753330478608783041503428),(345,104465886683271),(347,1148554809747972148),(348,16443547700),(350,127555161399429),(351,15385156571807825543213),(352,860254053643714577),(353,68629144009654251201440942259461283910),(355,1153054008711561404),(356,9445881505702342967468),(357,1720444883154165807),(358,1585329197751697425),(359,77378373619194486019907685),(360,1098981675453677620),(361,5192928283521766883971503341625522),(368,1585320400316006417),(370,1121499673590530100),(372,1153058409375260724),(373,77380661380305079072579744),(376,72845344589573134576918664),(378,1387144423049437204),(383,1531274456545263635),(385,1540282755446136851),(388,1148538315932745878),(390,7464773519286825285379859055001679),(391,1107986125392363572),(393,69825498677313),(401,1010273924142254773297438359596),(402,631423173033954123608812273836),(404,117107988676660),(405,841829452995846767744980664324),(415,63145470000274934339295371903032066080),(417,4686017983609290891319),(418,1080990369707925609),(419,14021110830164813267021),(423,1585320401255964704),(425,1085493418573480081),(426,13909417055257715580957),(427,12987016787981436035104),(432,508963389520125997),(434,572004985794330641),(436,124807187562548),(438,1099010815599329453),(441,968378385771446324),(442,1098981675453546548),(447,14093884496543895789647),(450,3689691126248151072774),(451,43525794127156427008737312),(453,34156213156237184156049425),(455,131400163336254),(460,1148550409083945012),(461,1878058225996832845),(463,959364588843016244),(469,106115557081140),(472,4464580474287509905446),(476,1022434226556010589),(478,1121500773101920308),(480,544997684097597508),(482,208915397189701),(485,1062977070777794724),(487,132506520682669),(488,1031424931592904756),(491,3320792278522472734741),(492,116558702321757),(493,9372026980363983577262),(494,125906363514932),(498,117110606028852),(499,29319919527919614859722784),(500,135802303709236),(501,9445818464106941382829),(502,824255499839012999),(504,1711554781082427469),(506,117110270369844),(512,15101247609),(514,9002857874869355331636),(515,1843321),(517,1107991623890296884),(518,9408699765736550334516),(520,1098981673708707892),(528,959372835448791092),(529,959372835784204340),(536,4169455102501000265774),(537,127006345191476),(539,77078245471472032650027060),(540,1099010815599329485),(542,9445818460806594298029),(544,1148524020133584948),(548,108203030288100962167349295),(549,113945944521174806136946767),(553,3579051200252001648669),(555,132506654990502),(556,74357830281905344559308966),(559,86321663098932),(561,131957436235919),(564,1531277205324840980),(565,1153054011127603376),(569,436900846472011805),(570,13577312604388730724400),(572,1022608598670229526448183894038),(575,126034501659974905484451861),(577,1153061708313092311),(578,4686017986356593541173),(583,7896161296494189264961),(586,77077913376038260135559344),(587,277325772619590373231521382449),(588,134702926586022),(592,544988884782784532),(601,69827109421148),(630,1720444882952626235),(634,16174760113),(638,1843320),(641,124830151204892791280509015),(649,210015244443710),(653,1148554810553598177),(663,3099179117818564100100),(665,218254266122244),(667,213858904293420),(669,126034686127415642915774532),(671,13909259409475521249300),(672,210015244443713),(673,3547445),(678,4685909894469454888992),(679,161079661477892),(680,1842000837849948164),(681,62642344035143504190247107892770881580),(682,1585320401457127453),(684,213861052039244),(686,217707194990636),(687,11363649248705133297709),(688,224854020571180),(689,222657145061452),(691,3350833),(693,75566940623001156706558099),(694,77380144857964065150337196),(697,1860039978256965687),(699,3547447),(700,126034686127415642915774500),(701,111225861386506744799698991),(703,508957339790188576),(704,4464580475937247166496),(705,3547457),(707,3689691126247949647876),(708,3252549),(711,1603343596663906372),(712,3579091736499086163988),(714,9372026980363983642807),(715,4685855845774891655188),(716,127556570710180),(718,3318097),(719,4464580475937112850464),(720,4685864854623413837844),(723,4685981954812272091156),(724,1878054376632254524),(731,140204578291884),(734,29017651170518961356374044),(739,23690420328),(740,29017651170518961356316700),(741,3514721),(742,1873550777474801729),(744,1540284404713824311),(745,4464580473187998277652),(747,3449189),(750,3383655),(758,1441221704109482016),(760,3579082729299831693367),(761,3481969),(763,1860053722890649650),(765,544971293200973856),(769,207266130002012),(775,7121298999746992775313),(778,1148550411634622647),(783,267426484283608800526548107284),(787,1724914395572043808),(789,85771571437601),(809,1035913683047817277),(813,69824827531319),(815,572007734573498400),(833,8486529217774857560160),(839,9371981942711529709673),(845,12618036870511105556559),(846,210015244501054),(847,210015244443703),(848,1540282755446382614),(849,229254953082957),(852,3416421),(853,3383639),(854,572010485164671031),(855,3416445),(856,3984933619668022165536),(858,1071984270166614182),(859,1720444884228038718),(860,544988887400505409),(861,12618144956902162350131),(862,1396149973036736534),(863,1396163717401862197),(864,1531277205459083284),(865,3383679),(868,1711434936194211932),(871,108203030288100962368938063),(872,2039892),(873,983124),(874,2039904),(876,572023680512360542),(878,3468402264857574031380),(879,3449175),(880,1711434936193916973),(883,108211478896886720404004943),(884,3416405),(887,2891897),(889,3579060210201981886486),(890,124251659747382),(893,3449173),(894,4464580491881843572791),(896,3407993),(897,544971292731154468),(898,544986138151632964),(900,6936696433976968110220),(905,140204444647665),(906,12953534641),(907,544965795038658580),(909,3320765255823988736044),(910,4685909895566684586013),(911,118209782366343),(914,3088693),(915,229253879078941),(916,14093884491596093440062),(919,139654687866964),(920,131956697145449),(924,140200551833772),(925,1121528813735911607),(926,3514709),(927,572023680512360510),(928,3449209),(932,4464580486932228972564),(935,132504104517768),(937,1711437683899146269),(938,1112516666678870180),(940,1044961022799683748),(943,314473646385412919117069566022),(944,1837530776884428881),(946,73753330478608783041462468),(947,4685909895567288737821),(950,1387141674270367780),(951,3689754181594427990020),(954,108210298305266000844955695),(955,1396149973036736550),(956,38387896215219308503482400),(957,208915732856892),(960,1585320400987529281),(961,9445818439364641030301),(965,1585320401323122720),(966,831929559901757939104627564577),(967,4501491993328126410772),(968,544994934714441748),(969,1855542426279256084),(972,208913383972924),(973,34156139369260889183625233),(974,9408947493954839863391),(981,12618144956902162473030),(984,1062977070777532553),(985,14020912666833674739757),(986,9445818464106941358256),(987,13208364209916567248966),(993,968374535333134468),(994,106115557081245),(995,125909249728676),(996,1035927981732978822),(999,38387490413869084560539692),(1001,9445602261084499345565),(1007,4464580491881843671062),(1010,572023680109625406),(1013,140754200477925),(1014,9445818464106740195504),(1016,9408965510005369061569),(1017,940942028424267301469389594677),(1020,100064081666133),(1026,9445881518900173586611),(1028,4169455102501000355844),(1029,1031445275242807444),(1032,4685909895569302077472),(1035,1711437684973281340),(1036,208913383825467),(1037,9408965508355497582782),(1038,118209782145156),(1039,136905372770430),(1042,14020966698481915109408),(1045,13208337187768912715823),(1050,7748194933777994114737284432904236),(1051,8892375587506359509128),(1054,175926223003680),(1055,631424987049895369756034728126),(1056,572023680109649982),(1058,1720444884026400827),(1060,9408947495606255362220),(1061,1148550411634450625),(1064,206716307120229),(1065,227057674731582),(1066,1585320401457291296),(1069,123323420617480157725892640),(1070,107598382910851810973065293),(1071,208914457829467),(1073,544988887534764064),(1075,113949818819361072117882900),(1077,119697677108546770211029024),(1078,1585320400517718048),(1079,1107989974220161199),(1081,7896071221203576725568),(1082,4464580493531580956704),(1083,1711434935858372661),(1084,12986944728738130567197),(1090,9445881516150992003248),(1093,4464580493531446640672),(1094,1711434934717685820),(1095,9003056068993060732965),(1097,1585320400987488321),(1101,1085495066498482340),(1104,544969643463712790),(1108,1711427238203236405),(1109,9445881521099398504670),(1111,1062977070777933988),(1112,1878068120527716429),(1114,1441205211435032624),(1115,77380144655278989489971345),(1116,1720444884228038750),(1117,14093884491596093464663),(1123,572023680109568065),(1129,1040435979809603750),(1130,1837528577726980174),(1131,1148550411634393254),(1134,34156250045217882449068076),(1138,85768417058849),(1139,544992733879058461),(1143,114860497194348781022847008),(1144,131956831363177),(1145,1720444884026662999),(1147,208914457567291),(1150,1153027620231053373),(1151,1585320401323090000),(1153,7221384602531700378310817012285462),(1154,26296165952668867930267652),(1155,13577312602188096593959),(1156,1148544911525994674),(1158,38386900045993434027507756),(1159,1022438075987951764),(1160,1585320401457225760),(1161,8486529194685113376822),(1163,126459139006569),(1165,544988887064780855),(1168,11438129849720592064565),(1169,9799016582),(1170,127005405528210),(1171,13577312602188096839728),(1172,1585320401457291329),(1174,14094456504275717333054),(1177,8412417925680926089244),(1179,11437409201753073958945),(1180,1441187619047645232),(1182,13134550210374361653293),(1183,1842007985816510510),(1185,59152755433121044986934893002354892804),(1186,208914457780309),(1187,127008962683044),(1188,544971292596895776),(1194,1031445275242373267),(1195,186923084324932),(1196,208914457813083),(1197,208914457518133),(1199,1441214007528112173),(1202,1819524072808636460),(1207,1860038328989442086),(1208,13208337187768711503919),(1209,9445881521099398504638),(1212,1711434935388569645),(1213,6752310062980900307046),(1216,106115691372716),(1222,208914457788467)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2721029,get4 s2721029 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2721029 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9a0aec26b079d 0xac14c40278062 0x5a4076803502aa 0x9c0c9811308ba) (w 0x1334016841704d6 0xae031815d0e72 0x1ce426684bb038d 0xac049806302ba)) (q (w 0x1c74318402b865e 0x1aac35d81a08063 0x136c30585ff0a86 0x57631d827302ab) (w 0x5741a9862b0061 0x16c038863b06f6 0xac32380c7065e 0x2c20b87590452))) (q (q (w 0x6620b87590032 0x1abc0e9874f0cc9 0x55430586010a86 0xd414c827309b6) (w 0x31c323801901e6 0xb420b826b0eb2 0xc6402d80630452 0x9a00cc32f0056)) (q (w 0x1c4283800b041a 0x12842ff86310d86 0x12bc251805b09b6 0x18c016841709ca) (w 0x18ec1bd826b0032 0xac3238229065e 0x1dc25086308033 0x6602d82290032)))) (q (q (q (w 0x1d6421c80db023d 0x12ec00c890f1016 0x66090841704d6 0x1fc011838f05ad) (w 0x83439c82990c8e 0x14400580270502 0x10e406f84a5060e 0xcdc25d890f1016)) (q (w 0x105c06e8121005a 0x18c00c818d04d6 0x24b4323402b865e 0x18c2018c20d0e72) (w 0x191c21484b306be 0x14625184cd078e 0xc402880270651 0x12ec26d85ff0d86))) (q (q (w 0x9ac20b80dd005a 0xac03c832f031a 0x6603180190452 0x64015c30b0da5) (w 0xc603981aa805b 0xc82028c81d06e5 0x9d435585dd0f6e 0x262031c379088e)) (q (w 0xb6c0b1407386f6 0x4dc2b2871b05ba 0x2444146883d0136 0x224c08b8949048a) (w 0x1fe1be81eb016e 0x189a04cc3830449 0x1c0204dc541043e 0x2dc09c405780ae))))) (q (q (q (q (w 0x7435e40db86ee 0x1c9c300401d8eee 0xefc02f40dd89b2 0xd640f588a90b52) (w 0x112c04e40df8d5e 0x139437088f70af6 0x17cc30086af0856 0xde4010409d8c0e)) (q (w 0x17fc35589050d42 0x136c30086e90d82 0x137439281408043 0xc026810c822f) (w 0x88435f40038302 0xc1c1da8436809b 0xca400583dd0412 0x63421981c501e6))) (q (q (w 0x4361fa82a5099a 0x417d86f30c79 0x48638f87c2823f 0x634266840d0389) (w 0x23c40298730826f 0xb4408081c48273 0x72439c802501a2 0xa940c684cd021a)) (q (w 0x874486410d81e6 0x1adc45c82a7108a 0x1b842ff86c3088a 0x55627286010d5e) (w 0x774318807906e9 0x14c31f881706aa 0x1abc15281550c82 0x136402786010c72)))) (q (q (q (w 0x18dc32384670272 0x7741f2892482bb 0x2cc1b2809b02ae 0x85c08f86290c72) (w 0x18dc06080f50106 0x245c463409b8c86 0xb0a00cc6370032 0x1aac136844f0712)) (q (w 0x64321411f8d86 0x7740a540198136 0x448b863d00de 0x26c00c8639009e) (w 0x6632384e502ba 0x48204dc02d122d 0x26c090c0c107ea 0x634090414b831a))) (q (q (w 0x5760c684208243 0xb6407a81970911 0x5f41fb8731122e 0x1a7431285cb0fca) (w 0x58e3b386310fa6 0x245c07a808f1249 0x5740b1863b0fca 0xe0c4c0822f0e2a)) (q (w 0x191c10684070c7a 0x144a0aec645046a 0x190431d863d000a 0x57400b83310672) (w 0x18fc11a8647041a 0x18c40958708800b 0x7ec3b389251136 0xaf40a780f50c7a)))))) (q (q (q (q (q (w 0xffc3988917066e 0x1b4432284d707ee 0x188c3a0863f0616 0x734323838d0a26) (w 0x14126824f04a2 0x1611a8981041a 0x12ec1d9836d07b5 0x57620386448257)) (q (w 0x23c442041638672 0xc2c36986470c7a 0x140958163005a 0x8d44c08233041a) (w 0x4ae0518644800b 0x18e20c1c6390e76 0x191c00281978146 0x9e42c341a1846a))) (q (q (w 0x1eac0da806100d2 0x10bc19a863b0d82 0x1ba435786df09ee 0x190439486210c46) (w 0x190c0d08645002e 0x8341c183590306 0x18e411a864709ca 0x3ee07d83b7000a)) (q (w 0xcf432283330511 0x3ee00280fb0c7a 0x18c435783630359 0xb3c35b80c30c42) (w 0x5c2938641000e 0x30e0ae863f0c72 0x139436488530c21 0x2c43c1863082bb)))) (q (q (q (w 0xe0c2928779015a 0xd640ae812b0c86 0x18fc061863d0706 0x1394002863901f6) (w 0x1610682350c8e 0x4061c3330c75 0x3ec051863c81f7 0xa9403c81a88257)) (q (w 0x7bc0f58631031a 0x1431b84fb03ba 0x576095863909ca 0x18f204dc3d30135) (w 0x640bd863b065a 0x140431b81eb03c2 0x159c05c85bc8307 0x90c15788d50742))) (q (q (w 0xd040c1858103aa 0x114408d844f02ba 0x18042c186af0e7e 0x26c3f284d90c16) (w 0x13940028637041a 0x2e609586390c86 0x95c00c81210c75 0x1904280863709b2)) (q (w 0x640a5863a8237 0x18e405c811b090a 0x18dc10686430256 0x23c205cc501000a) (w 0x18f208dc7310b2a 0x18e4196871b06ba 0x2740d688f712b2 0x257c31d863f0856))))) (q (q (q (q (w 0x160c357801900a6 0x182c30082570c82 0x13641628445089a 0x119c08d87e50e7e) (w 0x18dc10685010172 0x7f41ba409d800a 0xd9a05cc2a500f2 0xaac08dc5610b7e)) (q (w 0x22a447b815b09ce 0x160c357893910ee 0x2dc26c860b0c02 0x2e40f582010b02) (w 0x1ce408a823b0c72 0x10ac473863108ce 0x18dc04e86470c7e 0x67a090c20d000a))) (q (q (w 0x24422f412b83d6 0x1804095840d0182 0x191c31f88e70c62 0x8340028637013a) (w 0x137c090804f0c76 0x6c402786f48123 0x1f1a060c3b307a6 0xecc060863901aa)) (q (w 0x27432387390122 0x160c03f82288123 0x1804357860b0a86 0x18dc26c86090b96) (w 0x3060278639000a 0xf74102810d0651 0x191c39c80c100de 0x13c31c8005013a)))) (q (q (q (w 0x1fc27385c88183 0x18c405c88771152 0x10ac2c786cf11ce 0x13c31c80c10c7e) (w 0x274323823b041a 0x1aa430585430b06 0x17fc2ee86010d5e 0x190426c86090b96)) (q (w 0x1fe00286370122 0x139c15580b70235 0x21dc454858102b6 0xc2c05c81eb1272) (w 0x23dc04b860b0b06 0x1804357863f0856 0x3a205cc63709b2 0x11c41f183e102b6))) (q (q (w 0x18e44a2826111ba 0x10ac2c788f70172 0x1aa40d8863f075e 0x17fc2ee86010d5e) (w 0x18dc26c86070be6 0x306199863c8173 0x302086c4e71119 0xf440f58581016e)) (q (w 0x2e403f863b0c6e 0x1ce408a80910c82 0x1404e86470476 0x239c318407f841a) (w 0x1431b820d00fe 0x24602b863c80ff 0x4144a386390512 0x23c41d980f501aa))))))) (q (q (q (q (q (q (w 0x1fc1fb87310272 0x1ce4002863708ce 0x17ea03fc09d0c8e 0x13d40ec863d016e) (w 0xda2082c1eb0173 0x2e430a80d103ba 0x16641e740b9820a 0x245c27a810581aa)) (q (w 0x18dc10683f70172 0x191c39c8239000a 0x2e603f8643013a 0xbac1c9834d0415) (w 0x12c011804502a6 0xbe428f803f008e 0x2cc0ab863d0c52 0x160412180ad016e))) (q (q (w 0x1804357860b0b06 0x8e473863109b2 0x1c7c022c04f0c75 0x10341cf82470c72) (w 0x7ac0c686310476 0x18dc10688e70046 0x1ce411d84cd000a 0x1fc321809d0c8e)) (q (w 0xd643c840238172 0x136c2468602808f 0x24c131409d8e0a 0x160c19f40b9877a) (w 0x172c30086af0c16 0x12bc0d441158c12 0x63c0ed411b893a 0x126c25581a88243)))) (q (q (q (w 0x4e606882308257 0x13fa0a5c3fd009d 0x1fc20a9c1f306be 0x5761cb82870952) (w 0x228400e800f0a5d 0x60e00b867c803b 0x68602d8749048d 0x7140e3c0ed03f9)) (q (w 0x1c2404a41cd831a 0x2560888205007e 0x44c00580550241 0x3b404a81cb0256) (w 0x103409b81af039a 0x15631884cd048e 0x1ce40b780d107d9 0x1540798033038a))) (q (q (w 0x63405780b30c52 0x18f2019c4cd015a 0x239431e4055816e 0xcc00c80c2812b) (w 0x1c7a00cc055047e 0x2f431e4033831a 0x15400c84fc815f 0x1c6c3b0886c8033)) (q (w 0x2ce05b81e9127e 0x5aa057c0af0c51 0x5c41f40bd846e 0x44603481ec8187) (w 0x43a090c1eb0251 0x9d408f410f86a2 0x4a61a8878a823f 0x4ae15c80d90799))))) (q (q (q (q (w 0x4de212803b106d 0x5ae26688050389 0x4fc09e80e50289 0xf0a0b7c77512e2) (w 0x3b43e241af8922 0x1abc0a381148397 0x172c1d482bb0c02 0x51e43181158c12)) (q (w 0xe439c80d3020d 0x41c03e88d281a7 0x1aa40d7831080fb 0x5c32041af8dd2) (w 0xecc20483c8839b 0x1c400541cf8976 0x3dc040407180ee 0x8d40284077850a))) (q (q (w 0x44c0c9807c80a3 0x41c0b6816501c2 0x1f620980f50212 0x20608587c9020d) (w 0x502070c1710215 0x75a0a0c0130022 0x1ce41de4165899a 0x64e06b80d10016)) (q (w 0x74e0e281490205 0x75621a80c90785 0x5120ebc235058d 0x4fc41580e512e2) (w 0x78c299855d027a 0x1ba405085dd05fe 0x18042ff80c90aee 0x137408b81110c16)))) (q (q (q (w 0x19e03383af0302 0x1de212845500ed 0x28622e80ed02d5 0x32612a81390349) (w 0x106421d81710911 0x12541f580088223 0x4b4085400988aa 0x21cc3314117824e)) (q (w 0x4b60af829c824f 0x172c3058577041d 0x4f644584dd0c12 0x7ac1ac811510e9) (w 0x263209fc05509be 0x56409a81b70552 0xc8c2b082150492 0x23bc41283a90576))) (q (q (w 0x182c2bb858310c6 0x206430485cb0dd2 0x136c30086af06b2 0x4f609e83a2826b) (w 0x51602382ad0629 0xb320acc27707c1 0x2843e2415f86b2 0x18d4318823503ae)) (q (w 0x5c606e816b8a42 0x92a0edc2db10d9 0x86c10880b3025a 0xd5c0ed856300d6) (w 0x172c1a7860b0b06 0x1ae26f86430c12 0x2ce31e813f0c6d 0x18dc1fb8057122d)))))) (q (q (q (q (q (w 0x1aa059c0b30c7a 0xccc059406b816e 0xd6408a40b38c72 0x4b630485cb10aa) (w 0x7ac05b813f89b6 0x76e05982230c7a 0x443b783f111fd 0x172c0da86c10d36)) (q (w 0x182437486af0d56 0x3fc26d86010bfe 0xff41fd835905f6 0x5cc09386650cce) (w 0x2cc26a81db0cd2 0x91c0d240b38c72 0xb240ee81ef01a2 0xd641d28371022a))) (q (q (w 0x640c686090b96 0x14b431a80330c7a 0x135c23380b309aa 0xaec1f880da824f) (w 0x1ba41ac888b074a 0x18242e586010d5e 0x76e00c80db89ae 0x18f2070c0d101c1)) (q (w 0x49c059863503b6 0x255a093c6370c82 0xaec2c4871b04ce 0x218c2bf888b10d6) (w 0x182c2c1818506ae 0x206430485cb0dd2 0x135c30086af06b2 0x11244a1418580aa)))) (q (q (q (w 0x1aa41d783c10026 0x135c2ff85dd0c02 0x10ac27f864103b7 0xd6440c81850af2) (w 0x18f426b86010d5e 0x36a093c1270166 0x49c31e864100aa 0x13fc27481da81b7)) (q (w 0x49e2bc842b0d92 0x11a06dc0db0c6d 0x36c31d418580b6 0x74a06dc333009e) (w 0x107c06c806f038e 0x45c21f41c7831a 0x4ac1e48269052a 0x4ae15c80d9083e))) (q (q (w 0x36e02780db0c75 0x76e06d846711e1 0x78631a80550269 0x190448b83fb038e) (w 0x76c26580db0c7a 0x172c43c41db8166 0x7bc26d81150c12 0x18f404a863106b2)) (q (w 0x11a20edc63703b6 0xd6437486af0f32 0x76e19981da83c7 0x19ea0f4c8f101b5) (w 0x78431e41ed87f6 0x820f0c467076e 0x3fc0da86c10022 0x440f6867c8023))))) (q (q (q (q (w 0x244c26d86010dd2 0x119c0f080218d06 0x71c48b4097812e 0x36c0598097099a) (w 0x18d204bc1e903b6 0xedc04a863d026a 0x2ec0a3409588ce 0x841ec84db03de)) (q (w 0x8623380950d06 0x1bc31e81dd027d 0x24cc32940958032 0x172c42a811503de) (w 0x1a0c1ec84db0c12 0x25c0108019012a 0x76c06d80b303d2 0x860ed82890c6e))) (q (q (w 0x18e204ac1c10201 0x37432440218042 0x2ce0af8628812f 0x10c15140db8076) (w 0x206c021c4ef0b6e 0x118c01f80410462 0xdc416c80490096 0x218c0ba80bf1116)) (q (w 0x18242e580b306b2 0x3fe32183fd09ae 0x10440d83950545 0x406024804b08c6) (w 0x118c08083971035 0x10402182310092 0xb64024804b007e 0x172c0598175027a)))) (q (q (q (w 0xfe1fe84d70c12 0x190c07f80ad06b2 0x172c06d80210c6a 0x190c1fe84d70c12) (w 0x153a020c6410c7a 0x50424880cf01ce 0xf6418a831105fe 0x6042e98717023a)) (q (w 0x150c37485dd012e 0x182c30085ff0aee 0xedc32183fd09ae 0x10e320804103be) (w 0x1a1432783fd01b9 0x10632180410086 0xd6401d80bf007d 0x18242e586430166))) (q (q (w 0x11a01fc34509be 0x67c21585790336 0x10e26f86010c7e 0xfe31e803f0c81) (w 0xd6c1d780e700cd 0x182c2bb86310c7e 0x60426f85ff0bba 0x18f43208345008f)) (q (w 0x840208635007e 0xfe07d88f1008a 0x3a406a81650265 0xf8c1f083cb01c6) (w 0xf1427b88dd0852 0x97c246849105fa 0xc5423481e503e2 0x1ba41ac81b103c6)))))))) (q (q (q (q (q (q (q (w 0x17fc2ee86010d5e 0x111c0ac404189ae 0x10bc404848b0b0e 0x16a408684ff09f6) (w 0x183a024c6af06b2 0x774059804b82ea 0x10403080690092 0x17fc30485dd0b96)) (q (w 0x190c32084d70c02 0x422020c3b7046a 0x5d401d804b0396 0x107c020863c8093) (w 0xf640a2853e8083 0x12e26f86010dd2 0x77c02580dd0c9d 0x8401f841f0082))) (q (q (w 0xd14021403f91e2 0xccc321803f0c7a 0x4aa01fc8f1008a 0x10606c81d106d2) (w 0x12e0ba803b0215 0xf64033c62b070d 0x364020804b0c7a 0x8401f8643083e)) (q (w 0x18fc1ac81268083 0x180435786350c82 0x18f401f864309ae 0x6ba020c8f10082) (w 0x216c0fa86010aa2 0x171c428842b0162 0x16c31f86310342 0x69403a863d07b2)))) (q (q (q (w 0x1bc00680d7037e 0x104220840b00a2 0x132c010803f0c86 0x23c4022400d8666) (w 0x7da006c639001a 0x11ac1518395020a 0x14842128177110a 0x4241488308807f)) (q (w 0x10f407180830546 0x83411883b10d7a 0x2214101891704aa 0x15dc290842502ee) (w 0x10601f84db0c16 0x18f43208917008d 0x3431a803f0082 0x23f40a640418042))) (q (q (w 0x15dc31d863d1242 0x10431a84db0c16 0x34290817708ce 0xd407e40418042) (w 0x109405e810b0206 0x245c0b8404582ee 0x212201fc1b1007e 0x114c1b882d90222)) (q (w 0x245c31e85210b22 0x18ec02781df02d6 0x2843e281b1007e 0x96c05684cd03ae) (w 0x340bb8521046a 0x18e420380210082 0x95409c8044807f 0x119c0a7852102ee))))) (q (q (q (q (w 0x1fb417b80c48083 0xeac22e856d090e 0x7fc0e885210732 0x10940bb8041008b) (w 0x36010800d007e 0x1aa010c4130121 0x18dc010863d0e62 0x15a010c0fb001a)) (q (w 0x37c300403f881e 0x18f401f863f09b6 0xfe31b8021001a 0x2414382ef0545) (w 0x147c1c888ab0952 0xb04317404182fe 0x240ab81790a1e 0x115426482f303b2))) (q (q (w 0xfc02080010a3e 0x5cc0068021081e 0x84207803f0082 0x2422004c00d09aa) (w 0xa0c31a8021837a 0xfe00680090826 0x6dc05280ab10c5 0xd6410c80e30376)) (q (w 0x136c30585770302 0x10439880428083 0x18f40068643007e 0xe40b68108807f) (w 0xa14230800b064a 0x89c25781950d6a 0x3d448480210932 0x342098635046a)))) (q (q (q (w 0x174431d40218012 0x18f426d85ff0d56 0xa8a010c03f0042 0x1154290848302ba) (w 0x138c1b887f08073 0x1abc2e584f70746 0xd6426d86010c12 0x21c24082d90852)) (q (w 0x148422a840f0c7a 0x24006802102ee 0x97c04e400981f6 0xae41e483cd0852) (w 0x2a010c3b301b2 0x23c01988d301a6 0x104c31a818d01ea 0x248a01fc009001a))) (q (q (w 0x10240104041806a 0x14dc0ad84748043 0x24f4066854b0ab2 0xeec009894509fe) (w 0xe6c2bc853b0856 0x2064354863f0e62 0x181c2f983590d5e 0x8432184db0c02)) (q (w 0x18dc1ac8009001a 0x125c1d440438c7a 0x24a41a788b50702 0x18fc351835900aa) (w 0x160c35785cb1032 0x8430586010c12 0x18dc1ac846709b6 0x34021803f0012)))))) (q (q (q (q (q (w 0x5a407881088043 0x8431e403f881e 0x69401a80928043 0x1ce406881d3020e) (w 0x63407a81c911a6 0x192023c4130992 0x1461ac842b030a 0x4405d81ef0259)) (q (w 0x197437787808023 0x84004800d008e 0x18043748010808f 0x24023863b09b6) (w 0x18dc02184670042 0xecc09540118c7a 0x84028863e8043 0x8600680090c86))) (q (q (w 0x115420787b50071 0x18f201cc1770a42 0x4401c80218042 0x16c3604039801a) (w 0x17140ee86e90192 0x10a41ac83a90d62 0x21c24080ad05b2 0x103c31e83990c76)) (q (w 0x840bb852108aa 0x2400680110072 0x2414483330013 0x70c2a340098c72) (w 0x182c2bb806d003a 0xe001800f09b6 0x22d4449846d09bd 0x15cc2be85c30bfe)))) (q (q (q (w 0xe8c0548936801b 0x61c218898c8023 0xe0405389070372 0xe8c00880a906ee) (w 0x1804357860b0aee 0x181c2f986090b96 0xd7401e401189be 0x15541af8114803b)) (q (w 0x8630485cb03de 0x8201cc32f0011 0xc17a40218176 0x15dc31b87030042) (w 0x18c2001c60b0a86 0x18a2010c6370042 0xd6431c403d8076 0xdbc1b582a28087))) (q (q (w 0x14628e87ea808f 0x1d7a02ac3350c89 0x99202bc2750712 0x10403e40138026) (w 0x25e2020c909032a 0x23cc04c87cf03e2 0xa2c487406b89ca 0x115407a88d707de)) (q (w 0xf9a036c425099a 0x1d605d835f08e6 0xcaa028c4c100a1 0x9e437486af035a) (w 0x79c3af862105be 0x15c479806100d2 0x139422285a706f6 0x16ca02bc35905f6))))) (q (q (q (q (w 0x22c2e886dd08fe 0x18d2030c37d06b2 0x10ac1fc806105a6 0x138431f849b093e) (w 0x73400b851d00a2 0x191c21386370982 0xac31c81cd00ae 0x18f432280550c76)) (q (w 0x18ec04486d28057 0x190c01580550c7a 0xb431f402b89fa 0xeb4447819c80a3) (w 0x97c0da40578926 0x2bc30b81370df6 0x90400f877b04e6 0x18dc0f5863d06b2))) (q (q (w 0x19140158467000e 0xcf402a863b0da6 0x18fc015881f0c8a 0x1e341d1401f8c8a) (w 0x37c2e64061874a 0x1c31b801f06b2 0x1b4c322802b08ce 0xcf431e80550c76)) (q (w 0x73c31f401f8c8a 0x68c214842b018e 0x17b2015c1eb0242 0xd4441a871b0742) (w 0x11ba02ac4e506fe 0x1804354842d10ba 0x2a034c6070be6 0x1b203ec26f12aa)))) (q (q (q (w 0x115c03b804700e2 0x5bc00f404781ea 0x2433b406d8302 0x31c20f88ae80e3) (w 0xde437383a680ef 0x2c15880268107 0xc744aa890f0962 0x249a013c4bb04d6)) (q (w 0x65a043c29d0ec2 0x7c01c8647065e 0x22631d83330c7a 0x7c18f84010c79) (w 0x22c23c408f8112 0x136c2ff85030c6a 0x109400f808f06f6 0x11c01040918112))) (q (q (w 0xcdc31e802d0082 0xa023c01f0012 0x182c2a186370abe 0xe0c0801f09b6) (w 0x212c4b984ef0535 0xc29081771242 0x182c2bb80470c6a 0x14419b863d09b6)) (q (w 0x24432380090616 0x1094044801f07a6 0x7ac02a877a8007 0x2d4094806a808f) (w 0x11c31b80490c52 0xb2c01183470c62 0xebc27282bf0ea6 0x190421280510136))))))) (q (q (q (q (q (q (w 0x1abc30585830006 0x172c2ff86c30c02 0xdec00f84db0c12 0x7e2023c08f0112) (w 0x17da02ac04f05f6 0x18d407c81810602 0x11c272811f075e 0x15431c80510136)) (q (w 0x1aac001864106f6 0x23c26d85ff0d86 0x125a023c01f0112 0x4a42cf883d06ba) (w 0x2dc35c88930106 0x160c233863703d6 0x17fc2ee86ab0c16 0x23c26d86090b96))) (q (q (w 0x2400186410136 0x22400f80470c8e 0x1224214815280ab 0x5f410182d90c62) (w 0x14840bb825b03ae 0x1abc212802300aa 0x136c30485cb0c02 0x191c004802d011e)) (q (w 0x1ae044801f008e 0x4a417080830e35 0x96431480ad009a 0x5dc4908203116e) (w 0x1b431880550a42 0x754035863500ba 0x144016809b075e 0x172c02386470012)))) (q (q (q (w 0x15dc35486ab0bba 0x182c30085ff0c12 0xc320808f09b6 0xe00f8089084a) (w 0x18c403e803504f9 0xac421482b502a6 0x9ac25d83c70eca 0x180435780030766)) (q (w 0x104c00f808f09b6 0xf5c1b8830c805b 0x138c246835d0186 0xac43b88a90fe6) (w 0x140c32380410c6e 0x182c2a1839d00fe 0x17cc2ff86ab0d52 0x1cc418584130c0e))) (q (q (w 0xc321842b10be 0x22426d86010d5e 0x23c016863f003e 0x25bc04686be8057) (w 0xac31a818106fa 0x18fc21587b312b6 0x15dc0018643005a 0x1804357860b0a86)) (q (w 0x23c26d85ff0d56 0xae1e9801f0112 0x2431c80a30c8d 0xae00f808f0056) (w 0xf141d184430f39 0x9941ae82df00d2 0x163c1e1885f0196 0x1abc35483af0856))))) (q (q (q (q (w 0x1fc30485cb0c02 0x1da016c4cd003e 0x22a4020c05f0852 0x16c00d8027069a) (w 0x18dc01081eb10ce 0x133403f86010d5e 0xb431f826b083e 0x18c36188bb0c8e)) (q (w 0x23c26d88f10bfe 0xac320814b0c72 0xc321801f0112 0xd7c02081528037) (w 0x18a2010c6af03e6 0x84318804904fe 0xb431f841f0036 0x23c4031860100fe))) (q (q (w 0x22ec323814b0c72 0x17fc361802b0c82 0x190c047801f09b6 0x4200dc0890006) (w 0x1c6c00e835d05be 0x10ac224895b10be 0x180435783af06c2 0x18c30485cb0bba)) (q (w 0x190c00f84db0bfe 0x1d641dc822c8023 0x16c063800f0892 0x18042e9876d00ae) (w 0x17fc2ee860b0a86 0x9ac20f818109b6 0x18d4008863f0976 0x18e404788f10036)))) (q (q (q (w 0x22401586410296 0x3e0018643003e 0x3941ef848d0aa5 0x25bc37e80850fbe) (w 0x7c40f2808b06fa 0x18c00d8635001e 0x190c015864111e2 0x136c2ff86ab0006)) (q (w 0xe00f8089011e 0x3e07b802f07e5 0x9ac20f875503a5 0xc037818d01b2) (w 0x19141a186368023 0x761b483c88037 0xedc028800d0c85 0x18c41af8066801b))) (q (q (w 0x3431b81990096 0x107c4a3864311e2 0xc06c83b700a2 0x191c01c863b0c7a) (w 0x360b18645051e 0x135c30485cb01d5 0x18c401c863b06be 0x860c88030803f)) (q (w 0x82013c0030331 0x3cc00840218006 0xc31a83dd0652 0x524159400d801a) (w 0x460798103020e 0x191a006c33b0019 0x3432280090232 0x74401486308057)))))) (q (q (q (q (q (w 0x5dc0858035080a 0xae427280430c6e 0x106406c8635001a 0x3400486470006) (w 0x3402186ac805b 0x107c025862905c6 0x18d4001864301b2 0x18dc01680090c8e)) (q (w 0xae322800d0056 0xae409281170039 0x7600180d90216 0x131409d83130c6d) (w 0x18e431a865b0c76 0x34021802b082a 0xb6015881f0006 0x190a017c5f10c75))) (q (q (w 0x3431c402d805a 0x58401e810a8063 0xcd4017403d82ae 0xbe015803106b2) (w 0x9e40da83030709 0x1d7c37488b10dbe 0xdec2d386210c46 0x191c17d84e51176)) (q (w 0x106c19a82b70c76 0x73431b8003076e 0xb40158031005e 0xc0d3402b8c6a) (w 0xbe00181aa805b 0x692020c0030351 0xc03c40478006 0x12e001807a8093)))) (q (q (q (w 0xa7a026c0030321 0xc15240518006 0x15e00182b880ab 0x63a02ec0030319) (w 0xc168405f8006 0x1a600182e480cf 0xeaa035c00303f9 0xc174406d8006)) (q (w 0x1e6001829280ef 0xda203dc003061d 0xc104407d8006 0x20e001839e80ff) (w 0xfa2042c003013d 0xc15b40898006 0x1960018064811b 0x1042047c003048d))) (q (q (w 0xc1f240918006 0x2660018440812f 0x14a04dc0030651 0xc0c440538006) (w 0x27e001814e813b 0x108a039c00300e5 0xc0e840a18006 0x29600180d88147)) (q (w 0x46a053c0030171 0xc06b40a98006 0x6600180188157 0x1ba057c00301a1) (w 0xc1ee406f8006 0x11600180448167 0x64a05bc00301c1 0xc01940b98006))))) (q (q (q (q (w 0xe001840a8067 0x13f205dc02b0181 0x18f405d863b0002 0x102015c0310056) (w 0x60c33f40bb8146 0x1c60388674817b 0x2fe32280090c8d 0x1bc0ee800d0cbe)) (q (w 0xd8c19a802b0032 0xac0598033011e 0x54405f40c18062 0x3426a80010c7a) (w 0x18ec01580b300b6 0xa842cb86468003 0x10740088643011e 0x18ec17d80010c8a))) (q (q (w 0x1bc05280310182 0xac00c80b300b6 0x1b407681028187 0xc31b40c582ee) (w 0xac03784d30193 0x106406286368197 0x30c015806f014a 0x5404a40c38c86)) (q (w 0x174076807b038a 0xac059806f014a 0x107c0b38102802b 0x19bc1bd838b0c5a) (w 0x3b4060866d014a 0x1c4222867507fa 0x343398015098e 0x56061802b00a6)))) (q (q (q (w 0x1c41fe837b10e9 0x1ee337866d0cea 0x29400e812f0f61 0x29a00ec02b00de) (w 0x76295801d0e72 0xf6403d841d00ee 0x2cc337801500d6 0x8fc061846700de)) (q (w 0x14c33980c10032 0x135a00ac00d0056 0x19d403883fd02aa 0x14c33980c10cda) (w 0xcf400680c30056 0x640004015802a 0x191400a80c10056 0x119c00e80b28003))) (q (q (w 0x1dc060823f0186 0x760158001083a 0x18ec04785a10c8d 0x5406080b300b6) (w 0x146c052806f0022 0x420e8057003a 0x4606580018056 0x18ec31e85a7017d)) (q (w 0x30c01580b300b6 0x36018800d0022 0x4400682230c89 0x131c064400d8062) (w 0xac0378001001a 0x25c042800a8003 0x2ac017400d80aa 0x18f2008c0550096))))))))) (q (q (q (q (q (q (w 0x5631b86450232 0xfdc3988459122d 0x3bc1c1822b0fca 0x2a4005805f0226) (w 0x2ac04b80410112 0x9c0518635015e 0x402a80a10092 0x2c0558046803b)) (q (w 0xbe04b809b0057 0xc601a80ef0e9d 0x134c01980030019 0xa431a400d80ba) (w 0x18c4272835f001a 0xaa006c639003a 0x3400a401d812e 0x15402480ba801b))) (q (q (w 0x36006863c8053 0xec09b82f104e1 0x5dc1418629006e 0x245c05680b505b2) (w 0x8f440886ad0e62 0xe0c18586310086 0x2042015c0010456 0xe0c015835b0162)) (q (w 0x3dc3a7402b8456 0xac0064033806a 0x245c11e402b802a 0x134c00281c501ea) (w 0xac000863500ba 0x18ec31e8015001a 0x17c0188112800b 0x28c014801d015e)))) (q (q (q (w 0x1912006c049004e 0x10c1894005800a 0x1419880158c6e 0x199419d848e803b) (w 0x19b200ec005003a 0x135405e81b30676 0x4c2014c0010cf6 0x1200ec005003a)) (q (w 0x1c00e402b866a 0xac33c8029000a 0x6e00d8005800a 0x25940bd859d00c1) (w 0x1abc15f85cb068e 0x18043048213089e 0xebc26b87e50db2 0x18fc272837b07f6))) (q (q (w 0x8c0e2401d8002 0x18d407a84d100ba 0x191431b801d0c82 0x5419d801b000a) (w 0xfc01d862a8037 0xbc0ee806d0a9a 0xd7c03989170066 0x411f800d0c62)) (q (w 0x6c00286450c86 0x18e404f87f8801b 0x6c002800d0c8a 0x18fa003c01b000e) (w 0x62c31b400d8002 0x217c27683470e36 0x1b0c2e58143102e 0x112c3f286d90d5e))))) (q (q (q (q (w 0xffc30085ff0c12 0x10ac272837b10a2 0x1c002800d0c8a 0x59c084401b8676) (w 0x5600d8014803b 0x1b0c050869f0c69 0xffc03985ff0c62 0x8fc322863f10a2)) (q (w 0x5400380050002 0x22ec0e640158676 0x184403286c30c8a 0x10c2d381ad00b6) (w 0x54000863f0c72 0x1631e8005000e 0x13f40024007880e 0xc0174005800e))) (q (q (w 0x18ec01c86468007 0x563228007800a 0x1c400dc91b0451 0x5400683fb009e) (w 0x1d2006c635000a 0x191200ac37904ea 0x1fc2b5400d801a 0x20c014c09b0016)) (q (w 0x13340e280ed01e6 0x4402a80230c8e 0x13a015c00500ba 0xac03880090d1e) (w 0xf4c1da823f000e 0x360028001001a 0x133402e823b10dd 0x133402a80288063)))) (q (q (q (w 0x2bc04a80668053 0x7240e280250e72 0x44041802901e6 0xc4266805d00aa) (w 0x3600686448053 0x22019c0050c8d 0xcc00386350036 0xac004401b8c8a)) (q (w 0x400283b50d2a 0x3d401188d28057 0x1e2011c05d0056 0x174055810703a6) (w 0x8a015c0f509a2 0x8e00d823f001a 0x25ec40e84130055 0x1402e869301ea))) (q (q (w 0x2c01280948057 0x17402a8021005a 0x24c209800e8043 0xac266804700fa) (w 0x234c34b8739015e 0x17434980f512f6 0x1400680230036 0x3c20981d2801f)) (q (w 0x3d44698739015e 0x8c34b8693099a 0x14006801b00ba 0x185c37d86c0801b) (w 0x32007c4ff00b6 0x3bc00e401b8da2 0x2bc05581130016 0x44a005c05f009a)))))) (q (q (q (q (w 0x41c08580ef024a 0x17c00580470102 0x2e0288017013a 0x1124043812309fd) (w 0x139c2f9861b007a 0x1cf406385dd00c6 0x187c3c9878f0b5a 0xec005805b0d82)) (q (w 0x10c17d879b0c52 0xcd4213863d0c76 0xfe41d78635067a 0x10ac18580170c82) (w 0xcc38986430036 0x431f800d00a2 0x14397800c8017 0xcc38986428037))) (q (q (w 0x2e200ec00d00a2 0x14403580690122 0x8e0058031001a 0x175c2c780130785) (w 0x5413d84ff0c2e 0x8c325805907b2 0x10ac19a866d021e 0x19cc33883af07f2)) (q (w 0xed411f801b0052 0x340058019002e 0x1da009c001003a 0x3411f84270a56) (w 0x10ac00740158016 0x190431f81ef013a 0xcd4000863b0c62 0xf6402e8051002e)))) (q (q (q (w 0x7423380150046 0xc2c006800b073a 0x1b54006400b8026 0x8c2005c6370016) (w 0xbc12a8035016e 0x5dc2908425008a 0x190c03880330016 0xdf4481400d800a)) (q (w 0x1aa4355808b018e 0x7c30085ff004e 0x18d439888510856 0x1c00084670c7e) (w 0x3403880330016 0x58c31e8645000a 0x82003c00500e2 0x234c0e48739015e))) (q (q (w 0x17400884cd01ea 0xa404c8002801b 0x1c266800d076a 0x14000803300e2) (w 0xc2c00486448003 0x191a000c0330002 0x40058427011a 0xa)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h15 h20 h28 h36 h44 h58 h59 h62 h64 h76 h79 h92 h108
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u84 := (R (R (R Z3922 u12 12) u20 20) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u100 := (R (R (R Z3928 u12 12) u36 36) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have good : Claims4 f s2721029 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1538,(R (R Z2670 u20 20) u36 36),Z3859⟩,⟨(R Z511 u76 76),(R u100 Z1798 100),Z2907,Z4132⟩,⟨(R (R u84 Z1036 84) u92 92),(R u57 Z2076 57),Z3211,(R (R u84 Z1036 84) u92 92)⟩,⟨(R u57 Z1239 57),(R u15 Z2391 15),Z3616,(R u57 Z1239 57)⟩⟩,⟨⟨(R u1 Z104 1),(R u15 Z1565 15),(R u100 Z2690 100),Z3882⟩,⟨Z723,(R u101 Z1895 101),(R u121 Z2935 121),Z723⟩,⟨(R u21 Z1085 21),(R (R Z2191 u44 44) u59 59),Z3299,(R u21 Z1085 21)⟩,⟨(R (R Z1312 u28 28) u58 58),Z2439,Z3680,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z288,Z1609,(R (R Z2804 u117 117) u126 126),(R (R Z3933 u12 12) u76 76)⟩,⟨Z818,(R u37 Z1970 37),(R u121 Z3026 121),Z818⟩,⟨(R u21 Z1143 21),(R u37 Z2278 37),Z3337,(R u21 Z1143 21)⟩,⟨Z1384,(R Z2562 u58 58),Z3756,Z1384⟩⟩,⟨⟨Z469,Z1729,Z2850,Z4058⟩,⟨(R Z934 u81 81),Z2026,(R Z3100 u92 92),(R Z934 u81 81)⟩,⟨Z1202,(R u62 Z2346 62),Z3525,Z1202⟩,⟨(R u62 Z1504 62),(R Z2615 u59 59),Z3787,(R u62 Z1504 62)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1550 u126 126),(R u84 Z2677 84),Z3863⟩,⟨(R u15 Z530 15),(R Z1817 u97 97),Z2911,Z4140⟩,⟨(R (R u84 Z1040 84) u92 92),(R u121 Z2102 121),(R (R Z3236 u59 59) u64 64),(R (R u84 Z1040 84) u92 92)⟩,⟨(R u57 Z1251 57),Z2399,Z3635,(R u57 Z1251 57)⟩⟩,⟨⟨(R u65 Z118 65),Z1571,Z2753,(R (R Z3895 u12 12) u76 76)⟩,⟨(R u15 Z734 15),(R u37 Z1908 37),(R u121 Z2939 121),(R u15 Z734 15)⟩,⟨(R u85 Z1107 85),(R u108 Z2201 108),Z3310,(R u85 Z1107 85)⟩,⟨(R Z1337 u92 92),(R (R Z2461 u44 44) u64 64),Z3708,(R Z1337 u92 92)⟩⟩,⟨⟨Z404,(R (R Z1631 u28 28) u64 64),Z2813,Z3945⟩,⟨Z901,Z1983,(R u121 Z3036 121),Z901⟩,⟨(R u85 Z1157 85),(R u101 Z2304 101),Z3420,(R u85 Z1157 85)⟩,⟨(R Z1391 u92 92),Z2589,Z3761,(R Z1391 u92 92)⟩⟩,⟨⟨Z479,(R u100 Z1750 100),Z2862,Z4072⟩,⟨(R (R Z957 u17 17) u20 20),(R u100 Z2044 100),(R u62 (R u57 Z3112 57) 62),(R (R Z957 u17 17) u20 20)⟩,⟨(R u84 Z1215 84),Z2359,Z3560,(R u84 Z1215 84)⟩,⟨Z1511,Z2636,Z3817,Z1511⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u15 Z1556 15),(R u84 Z2682 84),Z3873⟩,⟨Z558,(R u108 (R u100 Z1853 100) 108),(R u57 Z2926 57),Z4150⟩,⟨(R u85 Z1062 85),(R (R Z2140 u44 44) u58 58),Z3260,(R u85 Z1062 85)⟩,⟨(R u121 Z1271 121),Z2414,Z3645,(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z130 65),Z1583,(R u62 Z2768 62),(R (R Z3918 u12 12) u76 76)⟩,⟨(R u15 Z781 15),(R u101 Z1934 101),(R u121 Z2944 121),(R u15 Z781 15)⟩,⟨(R u85 Z1112 85),(R u108 Z2252 108),Z3318,(R u85 Z1112 85)⟩,⟨Z1341,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3716,Z1341⟩⟩,⟨⟨(R u65 Z434 65),Z1642,Z2824,Z3953⟩,⟨(R u84 Z920 84),(R u101 Z1996 101),(R u121 Z3040 121),(R u84 Z920 84)⟩,⟨(R u85 Z1170 85),(R u62 Z2332 62),Z3496,(R u85 Z1170 85)⟩,⟨(R u21 Z1452 21),Z2593,Z3767,(R u21 Z1452 21)⟩⟩,⟨⟨Z492,(R Z1763 u97 97),(R Z2881 u64 64),Z4116⟩,⟨(R u84 Z969 84),Z2053,(R u121 Z3144 121),(R u84 Z969 84)⟩,⟨(R u84 Z1221 84),Z2382,Z3570,(R u84 Z1221 84)⟩,⟨(R u62 Z1518 62),Z2643,Z3827,(R u62 Z1518 62)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1560,(R u84 Z2686 84),Z3877⟩,⟨Z674,(R u100 Z1867 100),(R u121 Z2930 121),Z674⟩,⟨(R u21 Z1078 21),(R u108 Z2147 108),Z3295,(R u21 Z1078 21)⟩,⟨Z1294,(R Z2431 u79 79),Z3663,Z1294⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z1592,Z2791,(R (R Z3929 u12 12) u76 76)⟩,⟨Z791,(R u37 Z1959 37),(R u121 Z2976 121),Z791⟩,⟨(R u21 Z1133 21),(R u108 Z2261 108),Z3327,(R u21 Z1133 21)⟩,⟨(R (R Z1364 u28 28) u59 59),Z2547,Z3735,(R (R Z1364 u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z447 65),Z1656,Z2839,Z4034⟩,⟨(R u84 Z924 84),Z2011,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),(R u84 Z924 84)⟩,⟨Z1190,(R u62 Z2341 62),Z3517,Z1190⟩,⟨(R u85 Z1488 85),Z2604,Z3780,(R u85 Z1488 85)⟩⟩,⟨⟨Z504,Z1785,Z2894,Z4124⟩,⟨Z980,Z2057,(R (R u62 (R Z3180 u58 58) 62) u64 64),Z980⟩,⟨(R u84 Z1227 84),Z2387,Z3598,(R u84 Z1227 84)⟩,⟨Z1527,Z2648,Z3835,Z1527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1540,Z2674,Z3860⟩,⟨Z512,(R u100 Z1799 100),Z2908,Z4133⟩,⟨(R (R u84 Z1037 84) u92 92),(R u57 Z2080 57),(R (R Z3232 u59 59) u64 64),(R (R u84 Z1037 84) u92 92)⟩,⟨(R u57 Z1242 57),(R u15 Z2392 15),Z3619,(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z115 65),Z1566,(R u84 Z2691 84),Z3883⟩,⟨(R u15 Z727 15),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2936 121),(R u15 Z727 15)⟩,⟨(R u85 Z1103 85),(R (R Z2193 u44 44) u59 59),Z3300,(R u85 Z1103 85)⟩,⟨(R (R Z1314 u28 28) u58 58),(R (R Z2456 u44 44) u64 64),Z3689,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨Z336,(R (R Z1628 u28 28) u64 64),Z2806,(R (R Z3936 u12 12) u76 76)⟩,⟨Z819,(R u37 Z1971 37),(R u121 Z3027 121),Z819⟩,⟨(R u21 Z1144 21),(R u37 Z2287 37),Z3339,(R u21 Z1144 21)⟩,⟨(R Z1388 u92 92),(R Z2563 u58 58),Z3758,(R Z1388 u92 92)⟩⟩,⟨⟨Z476,Z1732,(R Z2855 u117 117),Z4068⟩,⟨Z936,Z2031,Z3105,Z936⟩,⟨(R Z1205 u20 20),(R u62 Z2348 62),Z3539,(R Z1205 u20 20)⟩,⟨Z1506,(R Z2616 u59 59),Z3794,Z1506⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z1552 u126 126),Z2678,Z3864⟩,⟨(R u15 Z531 15),(R u108 (R u100 Z1846 100) 108),(R u57 Z2923 57),Z4141⟩,⟨(R (R u84 Z1041 84) u92 92),Z2117,Z3246,(R (R u84 Z1041 84) u92 92)⟩,⟨(R Z1256 u17 17),(R u15 Z2400 15),Z3639,(R Z1256 u17 17)⟩⟩,⟨⟨(R u65 Z127 65),(R u15 Z1572 15),(R u62 Z2764 62),Z3896⟩,⟨(R u15 Z743 15),(R u37 Z1910 37),(R u121 Z2941 121),(R u15 Z743 15)⟩,⟨(R u85 Z1108 85),Z2222,(R Z3314 u126 126),(R u85 Z1108 85)⟩,⟨(R Z1338 u92 92),Z2485,Z3710,(R Z1338 u92 92)⟩⟩,⟨⟨Z405,(R (R Z1632 u28 28) u64 64),Z2814,Z3950⟩,⟨Z903,(R u101 Z1985 101),(R u121 Z3037 121),Z903⟩,⟨(R u85 Z1159 85),(R u101 Z2311 101),Z3488,(R u85 Z1159 85)⟩,⟨(R Z1392 u92 92),Z2590,Z3762,(R Z1392 u92 92)⟩⟩,⟨⟨(R Z480 u12 12),(R u100 Z1752 100),Z2863,Z4076⟩,⟨(R (R Z959 u17 17) u20 20),Z2045,(R u57 Z3117 57),(R (R Z959 u17 17) u20 20)⟩,⟨Z1217,Z2362,Z3564,Z1217⟩,⟨(R u62 Z1513 62),Z2639,Z3820,(R u62 Z1513 62)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1557,(R u100 (R u84 Z2683 84) 100),Z3874⟩,⟨(R (R Z560 u76 76) u79 79),(R u100 Z1854 100),(R u57 Z2927 57),Z4151⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z2141 u44 44) u58 58),Z3261,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u121 Z1274 121),Z2416,Z3649,(R u121 Z1274 121)⟩⟩,⟨⟨(R u84 Z173 84),Z1584,(R u62 Z2770 62),(R (R Z3923 u12 12) u76 76)⟩,⟨(R u15 Z785 15),(R u101 Z1937 101),(R u121 Z2945 121),(R u15 Z785 15)⟩,⟨Z1129,(R u108 (R u100 Z2254 100) 108),Z3321,Z1129⟩,⟨Z1353,(R u121 Z2516 121),Z3718,Z1353⟩⟩,⟨⟨(R u65 Z441 65),(R Z1653 u92 92),(R Z2829 u53 53),Z3954⟩,⟨(R u84 Z921 84),(R u101 Z1998 101),(R u121 Z3041 121),(R u84 Z921 84)⟩,⟨(R u85 Z1171 85),(R u62 Z2335 62),Z3500,(R u85 Z1171 85)⟩,⟨(R u21 Z1458 21),Z2594,Z3774,(R u21 Z1458 21)⟩⟩,⟨⟨Z495,Z1765,(R Z2884 u64 64),Z4117⟩,⟨(R u84 Z970 84),(R u100 Z2054 100),(R u62 Z3168 62),(R u84 Z970 84)⟩,⟨Z1223,Z2383,Z3572,Z1223⟩,⟨(R u62 Z1519 62),Z2644,Z3829,(R u62 Z1519 62)⟩⟩⟩,⟨⟨⟨Z87,(R u15 Z1561 15),(R u100 Z2687 100),Z3878⟩,⟨Z683,(R u37 Z1875 37),(R u121 Z2931 121),Z683⟩,⟨(R u21 Z1080 21),(R u108 Z2156 108),Z3296,(R u21 Z1080 21)⟩,⟨Z1305,(R Z2433 u79 79),Z3665,Z1305⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z1597,Z2792,(R (R Z3930 u12 12) u76 76)⟩,⟨Z793,(R u37 Z1960 37),(R u121 Z2980 121),Z793⟩,⟨(R u21 Z1140 21),(R u108 (R u100 Z2263 100) 108),Z3328,(R u21 Z1140 21)⟩,⟨(R (R Z1365 u28 28) u59 59),Z2551,Z3737,(R (R Z1365 u28 28) u59 59)⟩⟩,⟨⟨Z459,(R Z1657 u92 92),Z2840,Z4050⟩,⟨(R u84 Z925 84),Z2019,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R u84 Z925 84)⟩,⟨Z1191,Z2342,Z3519,Z1191⟩,⟨Z1496,Z2606,Z3783,Z1496⟩⟩,⟨⟨Z505,(R (R Z1787 u33 33) u36 36),Z2899,Z4125⟩,⟨Z982,(R u57 Z2067 57),(R (R u62 (R Z3181 u58 58) 62) u64 64),Z982⟩,⟨Z1228,Z2388,Z3613,Z1228⟩,⟨Z1529,Z2649,Z3837,Z1529⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1543,Z2675,Z3861⟩,⟨(R u15 Z525 15),(R u100 Z1801 100),Z2909,Z4134⟩,⟨(R u84 Z1038 84),(R u121 Z2096 121),(R (R Z3233 u59 59) u64 64),(R u84 Z1038 84)⟩,⟨(R u57 Z1245 57),Z2394,Z3620,(R u57 Z1245 57)⟩⟩,⟨⟨(R u65 Z116 65),(R u15 Z1569 15),(R u100 (R u84 Z2692 84) 100),Z3885⟩,⟨(R u15 Z730 15),(R u37 Z1906 37),(R u121 Z2937 121),(R u15 Z730 15)⟩,⟨(R u85 Z1104 85),(R (R Z2194 u44 44) u59 59),Z3308,(R u85 Z1104 85)⟩,⟨(R Z1335 u92 92),(R (R Z2458 u44 44) u64 64),Z3694,(R Z1335 u92 92)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R (R Z1629 u28 28) u64 64),Z2811,(R (R Z3937 u12 12) u76 76)⟩,⟨(R (R Z825 u76 76) u79 79),(R u37 Z1972 37),(R u121 Z3028 121),(R (R Z825 u76 76) u79 79)⟩,⟨Z1154,(R u37 Z2290 37),Z3341,Z1154⟩,⟨(R Z1389 u92 92),(R Z2565 u58 58),Z3759,(R Z1389 u92 92)⟩⟩,⟨⟨Z477,(R (R Z1734 u33 33) u36 36),(R Z2856 u117 117),Z4069⟩,⟨Z954,(R Z2034 u36 36),(R u62 (R u57 Z3106 57) 62),Z954⟩,⟨(R u84 Z1213 84),(R u62 Z2349 62),Z3545,(R u84 Z1213 84)⟩,⟨(R u62 Z1507 62),(R Z2618 u59 59),Z3810,(R u62 Z1507 62)⟩⟩⟩,⟨⟨⟨Z35,Z1553,(R u100 Z2679 100),Z3866⟩,⟨Z532,(R u100 Z1848 100),(R u57 Z2924 57),Z4144⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2135,Z3258,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u121 Z1265 121),(R u15 Z2401 15),Z3641,(R u121 Z1265 121)⟩⟩,⟨⟨(R u65 Z128 65),(R u15 Z1573 15),Z2765,Z3907⟩,⟨Z777,(R u37 Z1911 37),(R u121 Z2942 121),Z777⟩,⟨(R u85 Z1109 85),(R u108 Z2250 108),(R Z3316 u126 126),(R u85 Z1109 85)⟩,⟨Z1339,Z2488,Z3712,Z1339⟩⟩,⟨⟨(R u1 Z408 1),Z1636,Z2815,Z3951⟩,⟨(R (R Z904 u17 17) u20 20),(R u101 Z1987 101),(R u121 Z3038 121),(R (R Z904 u17 17) u20 20)⟩,⟨(R u85 Z1166 85),Z2329,Z3491,(R u85 Z1166 85)⟩,⟨Z1393,Z2591,Z3763,Z1393⟩⟩,⟨⟨(R Z481 u12 12),(R u100 Z1754 100),Z2878,Z4114⟩,⟨(R u84 Z967 84),(R u100 Z2049 100),(R u57 Z3118 57),(R u84 Z967 84)⟩,⟨(R u84 Z1219 84),Z2370,Z3566,(R u84 Z1219 84)⟩,⟨(R u62 Z1515 62),Z2641,Z3825,(R u62 Z1515 62)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1558,Z2684,Z3875⟩,⟨(R (R Z670 u69 69) u79 79),(R u108 (R u100 Z1859 100) 108),(R u57 Z2928 57),Z4153⟩,⟨Z1076,(R (R Z2143 u44 44) u58 58),Z3262,Z1076⟩,⟨(R u121 Z1277 121),Z2420,Z3651,(R u121 Z1277 121)⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z1586,(R u62 Z2771 62),(R (R Z3924 u12 12) u76 76)⟩,⟨(R u15 Z786 15),(R u101 Z1939 101),(R u121 Z2974 121),(R u15 Z786 15)⟩,⟨(R u21 Z1130 21),(R u108 (R u100 Z2257 100) 108),Z3322,(R u21 Z1130 21)⟩,⟨Z1355,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3719,Z1355⟩⟩,⟨⟨(R u65 Z443 65),(R Z1654 u92 92),Z2837,Z3957⟩,⟨(R u84 Z922 84),(R u101 Z2000 101),Z3052,(R u84 Z922 84)⟩,⟨Z1180,(R u62 Z2339 62),Z3501,Z1180⟩,⟨(R u85 Z1475 85),Z2600,Z3776,(R u85 Z1475 85)⟩⟩,⟨⟨Z502,Z1782,(R Z2885 u64 64),Z4121⟩,⟨(R u84 Z971 84),(R u100 Z2055 100),(R u62 Z3178 62),(R u84 Z971 84)⟩,⟨(R u84 Z1225 84),Z2385,Z3578,(R u84 Z1225 84)⟩,⟨(R u62 Z1520 62),Z2645,Z3830,(R u62 Z1520 62)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1562,(R u84 Z2688 84),Z3880⟩,⟨Z718,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2932 121),Z718⟩,⟨(R u21 Z1081 21),Z2168,Z3297,(R u21 Z1081 21)⟩,⟨(R (R Z1310 u28 28) u58 58),Z2435,Z3668,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨Z284,(R Z1603 u79 79),Z2795,(R (R Z3931 u12 12) u76 76)⟩,⟨Z797,(R u37 Z1961 37),(R u121 Z2981 121),Z797⟩,⟨(R u21 Z1141 21),(R u108 (R u100 Z2266 100) 108),Z3331,(R u21 Z1141 21)⟩,⟨(R (R Z1366 u28 28) u59 59),Z2553,Z3742,(R (R Z1366 u28 28) u59 59)⟩⟩,⟨⟨Z465,(R Z1658 u92 92),Z2841,Z4055⟩,⟨Z927,Z2020,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z927⟩,⟨Z1196,(R u62 Z2343 62),Z3521,Z1196⟩,⟨Z1500,Z2610,Z3784,Z1500⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z1788 u33 33) u36 36),Z2901,Z4126⟩,⟨(R Z988 u81 81),(R u57 Z2070 57),(R u62 (R Z3183 u58 58) 62),(R Z988 u81 81)⟩,⟨Z1232,(R u15 Z2389 15),Z3614,Z1232⟩,⟨Z1532,Z2652,Z3854,Z1532⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1549 u126 126),(R u100 Z2676 100),Z3862⟩,⟨Z528,Z1808,Z2910,Z4137⟩,⟨(R (R u84 Z1039 84) u92 92),(R u121 Z2100 121),(R (R Z3234 u59 59) u64 64),(R (R u84 Z1039 84) u92 92)⟩,⟨(R u57 Z1248 57),(R u15 Z2395 15),Z3632,(R u57 Z1248 57)⟩⟩,⟨⟨(R u65 Z117 65),(R u15 Z1570 15),(R u100 (R u84 Z2693 84) 100),Z3886⟩,⟨(R u15 Z731 15),(R u37 Z1907 37),(R u121 Z2938 121),(R u15 Z731 15)⟩,⟨(R u85 Z1106 85),(R (R Z2195 u44 44) u59 59),Z3309,(R u85 Z1106 85)⟩,⟨(R Z1336 u92 92),(R (R Z2460 u44 44) u64 64),Z3707,(R Z1336 u92 92)⟩⟩,⟨⟨Z403,(R Z1630 u64 64),Z2812,(R (R Z3939 u12 12) u76 76)⟩,⟨Z883,(R u37 Z1974 37),(R u121 Z3029 121),Z883⟩,⟨(R u85 Z1156 85),Z2299,Z3412,(R u85 Z1156 85)⟩,⟨(R Z1390 u92 92),Z2588,Z3760,(R Z1390 u92 92)⟩⟩,⟨⟨Z478,(R (R Z1735 u33 33) u36 36),Z2859,Z4070⟩,⟨Z956,(R u100 Z2043 100),(R u62 (R u57 Z3111 57) 62),Z956⟩,⟨(R u84 Z1214 84),Z2351,Z3551,(R u84 Z1214 84)⟩,⟨(R u62 Z1510 62),Z2630,Z3816,(R u62 Z1510 62)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1554,(R u84 Z2680 84),Z3868⟩,⟨Z554,(R u108 (R u100 Z1849 100) 108),(R u57 Z2925 57),Z4147⟩,⟨(R u85 Z1060 85),(R (R Z2138 u44 44) u58 58),Z3259,(R u85 Z1060 85)⟩,⟨(R u121 Z1268 121),Z2411,Z3644,(R u121 Z1268 121)⟩⟩,⟨⟨(R u65 Z129 65),Z1580,(R u62 Z2767 62),Z3908⟩,⟨(R u15 Z780 15),(R u37 Z1913 37),(R u121 Z2943 121),(R u15 Z780 15)⟩,⟨(R u85 Z1111 85),(R u108 (R u100 Z2251 100) 108),Z3317,(R u85 Z1111 85)⟩,⟨(R Z1340 u92 92),(R u57 Z2490 57),Z3713,(R Z1340 u92 92)⟩⟩,⟨⟨(R u1 Z414 1),Z1641,Z2823,Z3952⟩,⟨(R (R Z906 u17 17) u20 20),(R u101 Z1995 101),(R u121 Z3039 121),(R (R Z906 u17 17) u20 20)⟩,⟨(R u85 Z1168 85),Z2330,Z3495,(R u85 Z1168 85)⟩,⟨(R u21 Z1449 21),Z2592,Z3764,(R u21 Z1449 21)⟩⟩,⟨⟨Z491,Z1758,(R Z2880 u64 64),Z4115⟩,⟨(R u84 Z968 84),Z2051,(R u121 Z3143 121),(R u84 Z968 84)⟩,⟨(R u84 Z1220 84),Z2373,Z3569,(R u84 Z1220 84)⟩,⟨(R u62 Z1516 62),Z2642,Z3826,(R u62 Z1516 62)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u15 Z1559 15),(R u100 Z2685 100),Z3876⟩,⟨Z671,(R u108 (R u100 Z1862 100) 108),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4166⟩,⟨(R u21 Z1077 21),(R u108 Z2144 108),Z3263,(R u21 Z1077 21)⟩,⟨Z1288,Z2425,Z3661,Z1288⟩⟩,⟨⟨(R u100 Z180 100),Z1588,(R Z2776 u53 53),(R (R Z3925 u12 12) u76 76)⟩,⟨(R u15 Z787 15),(R u101 Z1941 101),(R u121 Z2975 121),(R u15 Z787 15)⟩,⟨(R u21 Z1131 21),(R u108 (R u100 Z2260 100) 108),Z3325,(R u21 Z1131 21)⟩,⟨(R (R Z1363 u28 28) u59 59),Z2541,Z3722,(R (R Z1363 u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z446 65),(R Z1655 u92 92),Z2838,Z3960⟩,⟨(R u84 Z923 84),Z2009,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R u84 Z923 84)⟩,⟨Z1182,Z2340,Z3505,Z1182⟩,⟨(R u85 Z1482 85),Z2601,Z3778,(R u85 Z1482 85)⟩⟩,⟨⟨Z503,Z1784,Z2888,Z4123⟩,⟨(R u84 Z972 84),(R u100 Z2056 100),(R (R u62 (R Z3179 u58 58) 62) u64 64),(R u84 Z972 84)⟩,⟨(R u84 Z1226 84),(R u15 Z2386 15),Z3579,(R u84 Z1226 84)⟩,⟨Z1521,Z2647,Z3833,Z1521⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u15 Z1563 15),(R u100 (R u84 Z2689 84) 100),Z3881⟩,⟨Z720,(R u101 Z1889 101),(R u121 Z2934 121),Z720⟩,⟨(R u21 Z1083 21),Z2170,Z3298,(R u21 Z1083 21)⟩,⟨(R (R Z1311 u28 28) u58 58),Z2437,Z3670,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨Z287,Z1606,(R (R Z2803 u117 117) u126 126),(R (R Z3932 u12 12) u76 76)⟩,⟨Z817,(R u37 Z1969 37),(R u121 Z2982 121),Z817⟩,⟨(R u21 Z1142 21),Z2276,Z3333,(R u21 Z1142 21)⟩,⟨(R Z1367 u59 59),Z2560,Z3749,(R Z1367 u59 59)⟩⟩,⟨⟨Z466,Z1712,Z2849,Z4057⟩,⟨Z929,Z2025,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z929⟩,⟨Z1197,(R u62 Z2345 62),Z3524,Z1197⟩,⟨Z1501,Z2613,Z3786,Z1501⟩⟩,⟨⟨(R Z508 u76 76),(R u100 Z1797 100),Z2906,Z4130⟩,⟨(R u84 Z1016 84),(R u57 Z2074 57),(R (R u62 (R Z3184 u58 58) 62) u64 64),(R u84 Z1016 84)⟩,⟨Z1235,Z2390,Z3615,Z1235⟩,⟨Z1537,Z2658,Z3858,Z1537⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
