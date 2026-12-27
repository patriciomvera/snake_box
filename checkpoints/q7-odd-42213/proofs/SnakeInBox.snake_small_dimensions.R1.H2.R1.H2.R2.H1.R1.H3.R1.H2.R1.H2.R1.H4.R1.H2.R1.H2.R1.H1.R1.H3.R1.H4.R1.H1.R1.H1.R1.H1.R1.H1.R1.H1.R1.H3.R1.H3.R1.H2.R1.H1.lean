import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2733371 : Store4 := (node (node (node (node (node (lf 155655) (lf 11745419407) (lf 9076798002144061472918) (lf 3187075)) (node (lf 1543675923) (lf 136902151184537) (lf 1843297) (lf 3408193)) (node (lf 33537319477275) (lf 8523358271) (lf 136904835899561) (lf 3187075)) (node (lf 1368103) (lf 6241787981) (lf 1728691) (lf 125358687682646))) (node (node (lf 11074117765) (lf 11879702673) (lf 14967070875) (lf 3473689)) (node (lf 86321931657349) (lf 16845856923) (lf 194620404039779) (lf 3227987)) (node (lf 4362346525) (lf 35738221944865) (lf 1135037413527748780) (lf 98965710602256)) (node (lf 10920940888539839889416) (lf 6376005711) (lf 25233924200) (lf 139654620758136))) (node (node (lf 13355786375) (lf 12550840499) (lf 123709890977949) (lf 3424553)) (node (lf 712727) (lf 68723570810909) (lf 13208364209916567371814) (lf 3514795)) (node (lf 53330676293649) (lf 1613893) (lf 16040960209) (lf 138548666662936)) (node (lf 12483674284) (lf 5436465169) (lf 17114833147) (lf 12483674284))) (node (node (lf 84122371432583) (lf 9002857885867424645268) (lf 6510338127) (lf 3473717)) (node (lf 119307817394313) (lf 103915996946589) (lf 57731273498665) (lf 3260783)) (node (lf 55528088969221) (lf 126457663250566) (lf 679987) (lf 136351522422836)) (node (lf 15906218125) (lf 14430134419) (lf 9335178535360133824700) (lf 15906218125)))) (node (node (node (lf 1204359) (lf 16040452239) (lf 136903762043033) (lf 3293443)) (node (lf 1220629) (lf 1116998273120764056) (lf 1585320401457250336) (lf 3547567)) (node (lf 103914654638235) (lf 516143) (lf 68726792429613) (lf 3416479)) (node (lf 6912598055) (lf 7315628109) (lf 16712114357) (lf 125359358771296))) (node (node (lf 13221798021) (lf 12953460909) (lf 68725987057755) (lf 3359007)) (node (lf 1237015) (lf 68723839311931) (lf 13134568226422340206660) (lf 3424599)) (node (lf 6509830169) (lf 1441187619047604256) (lf 1648378493358686254) (lf 126453501706256)) (node (lf 128104447385737) (lf 7449731143) (lf 1121531563521933528) (lf 128104447385737))) (node (node (lf 13356032135) (lf 1387141674136125476) (lf 139103322218653) (lf 3162411)) (node (lf 83573018345606) (lf 106115557187765) (lf 128108608413863) (lf 3391845)) (node (lf 123705863938193) (lf 13691822212) (lf 15906709713) (lf 123155772080156)) (node (lf 7315267629) (lf 12396644407632502292496) (lf 17114816699) (lf 7315267629))) (node (node (lf 92919001391241) (lf 170428463464470) (lf 8523604059) (lf 3408183)) (node (lf 7969822190145161576584) (lf 7084401006900703232156) (lf 8121032805) (lf 3482023)) (node (lf 10773348927599370608644) (lf 1477237857751449668) (lf 2007267) (lf 126456722931776)) (node (lf 3288719375) (lf 1540282755446358086) (lf 1720444884832075870) (lf 3288719375)))) (node (node (node (lf 2483101701) (lf 26941055115281) (lf 136354476007576) (lf 3514795)) (node (lf 15944596496389) (lf 4228358203) (lf 123709622460577) (lf 3490121)) (node (lf 6375612443) (lf 140200686117051) (lf 15906676941) (lf 3359103)) (node (lf 127005338443943) (lf 14832738501) (lf 17114800375) (lf 126459138850916))) (node (node (lf 4764803079) (lf 12953460881) (lf 53332555702301) (lf 3178789)) (node (lf 1677910023) (lf 35738221977645) (lf 9003074085041039229124) (lf 3178845)) (node (lf 18143888220177) (lf 106115557171377) (lf 16040911023) (lf 92369177608216)) (node (lf 8560118005452542083208) (lf 16040730831) (lf 1121531562716496056) (lf 8560118005452542083208))) (node (node (lf 2751537159) (lf 103916265447589) (lf 1826911) (lf 3309867)) (node (lf 10330320810210796666888) (lf 139100906021045) (lf 9076870068535266394278) (lf 3408231)) (node (lf 123708011454617) (lf 6912794631) (lf 130857723101360) (lf 98967321215016)) (node (lf 11879686309) (lf 123709085556881) (lf 1711436586065690684) (lf 11879686309))) (node (node (lf 9961593105863934074886) (lf 106115288703145) (lf 140202833862875) (lf 3522871)) (node (lf 10404369013426366930962) (lf 4362592315) (lf 15638257893) (lf 3252619)) (node (lf 125906229469349) (lf 745549) (lf 2023651) (lf 1753174)) (node (lf 7449468967) (lf 12617996332616565440534) (lf 14093884496544365527102) (lf 7449468967)))) (node (node (node (lf 9463472261) (lf 106114751783081) (lf 8255152219) (lf 3178773)) (node (lf 10182728842672787832836) (lf 12685107355) (lf 1013431976446263456) (lf 3260747)) (node (lf 10551960982613844475918) (lf 139650863194286) (lf 15906480301) (lf 3473791)) (node (lf 1384489) (lf 15906480269) (lf 17114783959) (lf 136354877866086))) (node (node (lf 4764917767) (lf 3959857203) (lf 12839492374438441861148) (lf 3211559)) (node (lf 5838675991) (lf 68723839311917) (lf 9003074085041038983332) (lf 3375457)) (node (lf 53328528777233) (lf 869299194305118368) (lf 140203773452495) (lf 117657945423896)) (node (lf 163831125229612) (lf 16040714383) (lf 8389615707) (lf 163831125229612))) (node (node (lf 22541666230281) (lf 9002857885867424759972) (lf 53332690001999) (lf 3211569)) (node (lf 1261025489527668744) (lf 139101174472885) (lf 9076870067985174806694) (lf 3539303)) (node (lf 29140078370853) (lf 118211393151111) (lf 1007699) (lf 123156577386536)) (node (lf 11611185293) (lf 6107619411) (lf 1139548161054703836) (lf 11611185293))) (node (node (lf 7674638256168252850316) (lf 136901614280873) (lf 140202699612375) (lf 3277117)) (node (lf 102265051635858) (lf 532543) (lf 15638257833) (lf 3449251)) (node (lf 125906229436549) (lf 1794255) (lf 2056403) (lf 2031736)) (node (lf 11879702695) (lf 9076798002144061571270) (lf 1148555359906676926) (lf 11879702695))))) (node (node (node (node (lf 141838207991812) (lf 16040452263) (lf 9076798001593970114710) (lf 3195139)) (node (lf 1812127763) (lf 136901614182553) (lf 53332690051105) (lf 3440961)) (node (lf 51129237069845) (lf 516155) (lf 16712016041) (lf 3219847)) (node (lf 3154452519) (lf 7315529805) (lf 9224480056518695862450) (lf 126458199326806))) (node (node (lf 13221601413) (lf 106114751766697) (lf 14698569883) (lf 3490073)) (node (lf 99516339658901) (lf 1548349) (lf 15504023779) (lf 3277139)) (node (lf 6509830173) (lf 11806208975238779502624) (lf 1957999) (lf 105562780467216)) (node (lf 10920940892388331929608) (lf 7449747535) (lf 3080313) (lf 139654889193596))) (node (node (lf 11208351879) (lf 12148170899) (lf 139103053766813) (lf 3457321)) (node (lf 5838659591) (lf 68723570745373) (lf 13208337187768711561254) (lf 3539297)) (node (lf 106113677893785) (lf 6778626117) (lf 16040960177) (lf 105563585773596)) (node (lf 1417261) (lf 6510223437) (lf 16980599003) (lf 1417261))) (node (node (lf 92919001325703) (lf 3422871575) (lf 8523620447) (lf 3506485)) (node (lf 6789122479188201341064) (lf 139100905971885) (lf 8121032807) (lf 3285391)) (node (lf 55528894341157) (lf 5436399685) (lf 1666398938913718322) (lf 139650057355316)) (node (lf 1433647) (lf 14698569875) (lf 1139544861982818492) (lf 1433647)))) (node (node (node (lf 9798992004) (lf 1450033) (lf 136904298930329) (lf 3326211)) (node (lf 15944596496403) (lf 1116994424494424216) (lf 1585320401323032608) (lf 3375433)) (node (lf 8117414157133615939732) (lf 8523341871) (lf 1639370194458083372) (lf 3441021)) (node (lf 6912532487) (lf 14027432133) (lf 16980549861) (lf 126458870415456))) (node (node (lf 1105927) (lf 11879686289) (lf 53332555816989) (lf 3440927)) (node (lf 1677910035) (lf 33539064504349) (lf 13134568226422340206628) (lf 3473751)) (node (lf 4362346513) (lf 1441187618913386528) (lf 1648386740299874350) (lf 138548129792016)) (node (lf 6789194545579406164104) (lf 7449862223) (lf 1121531563521933496) (lf 6789194545579406164104))) (node (node (lf 1122313) (lf 1387141674136125460) (lf 139103053652125) (lf 3195179)) (node (lf 1253401) (lf 106115557187741) (lf 127008828350631) (lf 3424613)) (node (lf 123708011454621) (lf 1630279) (lf 130857723298000) (lf 125354795368476)) (node (lf 4094009381) (lf 15101206735) (lf 16846119099) (lf 4094009381))) (node (node (lf 684626317392527492) (lf 170427658059798) (lf 8523604055) (lf 3424567)) (node (lf 7969822190145161560200) (lf 9298023808194401632412) (lf 66527500738601) (lf 3359091)) (node (lf 99517413531813) (lf 1477237857080344584) (lf 2007251) (lf 136352327729216)) (node (lf 7449485359) (lf 1540282755446358038) (lf 1720444884832075838) (lf 7449485359)))) (node (node (node (lf 2483200005) (lf 35737416572945) (lf 1794139) (lf 3547567)) (node (lf 29139004497941) (lf 4094124083) (lf 1013431976714764496) (lf 3162443)) (node (lf 6375612439) (lf 140200686117039) (lf 15906676909) (lf 3383707)) (node (lf 127004935774343) (lf 15906480325) (lf 16712130791) (lf 136354743648356))) (node (node (lf 1543626759) (lf 7084346957107568115856) (lf 68725987057693) (lf 3195173)) (node (lf 204823) (lf 35738221977629) (lf 9003074085041039229092) (lf 3277149)) (node (lf 35736342732825) (lf 106115557171361) (lf 17114718415) (lf 98966247473176)) (node (lf 8560118009301034123400) (lf 14966972615) (lf 1121530463204868280) (lf 8560118009301034123400))) (node (node (lf 22541666164741) (lf 101716973625493) (lf 53332690034775) (lf 3326251)) (node (lf 1261025489527685140) (lf 139100906021021) (lf 8781695141208057757862) (lf 3424615)) (node (lf 123708011454609) (lf 56630687948871) (lf 130857454665904) (lf 105564391079976)) (node (lf 12685025453) (lf 14027432081) (lf 1711436586065559612) (lf 12685025453))) (node (node (lf 95667176464518) (lf 106115288703129) (lf 123710025162959) (lf 3391803)) (node (lf 102814874558611) (lf 4362592315) (lf 136904835916005) (lf 3375481)) (node (lf 125905424130181) (lf 181425459019852) (lf 2023635) (lf 1835104)) (node (lf 4228243471) (lf 119311441748167) (lf 1148555360443678942) (lf 4228243471)))) (node (node (node (lf 10000343173) (lf 11879702697) (lf 6376087635) (lf 3375385)) (node (lf 86321931657363) (lf 16845873339) (lf 1013430876934635680) (lf 3293515)) (node (lf 1318945) (lf 139650796044462) (lf 139104127590605) (lf 3506559)) (node (lf 26940786663461) (lf 8707854109071898083468) (lf 16577781975) (lf 138553901154406))) (node (node (lf 4765048839) (lf 3557187603) (lf 12839492372788972978204) (lf 3309863)) (node (lf 188435) (lf 68723839311901) (lf 1892455) (lf 3408225)) (node (lf 53330676293661) (lf 869299194305052832) (lf 140203773452463) (lf 123155503644696)) (node (lf 1433773) (lf 8781650092566125265038) (lf 8389615675) (lf 1433773))) (node (node (lf 1677860873) (lf 9002857885867424759956) (lf 69825498701911) (lf 3375413)) (node (lf 88520954929301) (lf 106115557073053) (lf 1908841) (lf 3309933)) (node (lf 55528357437477) (lf 127007486173319) (lf 1007667) (lf 136350717116456)) (node (lf 15906218149) (lf 5839151123) (lf 1139548161054703804) (lf 15906218149))) (node (node (lf 7674638256168252850312) (lf 136901614280857) (lf 140202699579599) (lf 3326269)) (node (lf 119859250954395) (lf 8523358271) (lf 136904835915945) (lf 3473785)) (node (lf 810742502202318980) (lf 14631420108) (lf 2056371) (lf 2064508)) (node (lf 12819243183) (lf 8191327264458147414166) (lf 1148553160883421374) (lf 12819243183))))) (node (node (node (node (lf 1106053) (lf 12819226767) (lf 136904298930391) (lf 3227907)) (node (lf 10403111059) (lf 864792845361676440) (lf 1585320401457348688) (lf 3506497)) (node (lf 51129505521685) (lf 8523341883) (lf 1941613) (lf 3375485)) (node (lf 2751782919) (lf 6241755205) (lf 16980582645) (lf 136353804124246))) (node (node (lf 11074183301) (lf 11879686313) (lf 9224371956933029675162) (lf 3522841)) (node (lf 99516071190661) (lf 35738222026805) (lf 15436906723) (lf 3359063)) (node (lf 2214797329) (lf 1441187619047702576) (lf 69826438291535) (lf 1179664)) (node (lf 10920940892388331913224) (lf 5436465167) (lf 25233924200) (lf 10920940892388331913224))) (node (node (lf 11208417415) (lf 12550824083) (lf 139103322218701) (lf 3506473)) (node (lf 118207768879251) (lf 95507501207548606221221916) (lf 13208364209916567142438) (lf 3195235)) (node (lf 123705863938201) (lf 6778560517) (lf 16040927441) (lf 1277980)) (node (lf 3288703013) (lf 5436448785) (lf 16980598971) (lf 3288703013))) (node (node (lf 84122371432581) (lf 4228177943) (lf 69825364451415) (lf 3522869)) (node (lf 7969714099905612644488) (lf 139100905971869) (lf 66527500754985) (lf 3309935)) (node (lf 55528894275589) (lf 4765294601) (lf 2023669) (lf 1572928)) (node (lf 3288719399) (lf 1761367) (lf 2089087) (lf 3288719399)))) (node (node (node (lf 1089541) (lf 35737416622121) (lf 123159866687640) (lf 3350935)) (node (lf 29138736029715) (lf 1116998273120665752) (lf 123710025179345) (lf 3408201)) (node (lf 8117414155484147122316) (lf 1040447) (lf 1639378441399271468) (lf 3506557)) (node (lf 10847144907794660253702) (lf 14832771277) (lf 16980549813) (lf 138553498501216))) (node (node (lf 1543577607) (lf 12953460905) (lf 68725718605853) (lf 3490079)) (node (lf 1677910035) (lf 68723570860085) (lf 13134550210374361710628) (lf 3490135)) (node (lf 6509830161) (lf 106115691421857) (lf 17114718439) (lf 139647641436176)) (node (lf 8560118009301034123428) (lf 14027448519) (lf 1121531563521802424) (lf 8560118009301034123428))) (node (node (lf 22541666164743) (lf 1387137825643986964) (lf 1008927827197264028) (lf 3244331)) (node (lf 18143619768341) (lf 139101174472891) (lf 131407143297191) (lf 3539301)) (node (lf 106113677861009) (lf 6912925767) (lf 130857723297968) (lf 138548935098396)) (node (lf 7315234853) (lf 123709085573265) (lf 2072701) (lf 7315234853))) (node (node (lf 756688309476966532) (lf 170428463366166) (lf 8523604047) (lf 3473719)) (node (lf 1269787) (lf 9298010295745849426076) (lf 7047258153) (lf 3391859)) (node (lf 125905692598437) (lf 1477237857751449608) (lf 2007219) (lf 138551351017536)) (node (lf 4228243495) (lf 1540278906820018198) (lf 1720444884831944766) (lf 4228243495)))) (node (node (node (lf 4630683653) (lf 11215841098488869093392) (lf 6376104027) (lf 3383707)) (node (lf 29138736029701) (lf 94905178124558541550665754) (lf 1013431976714764448) (lf 3195211)) (node (lf 10551960982613844508694) (lf 105565935583406) (lf 16980484301) (lf 3408255)) (node (lf 95668787273862) (lf 13758931085) (lf 16712130775) (lf 138553766936676))) (node (node (lf 2617368583) (lf 1466419) (lf 68725718491165) (lf 3227941)) (node (lf 5838675991) (lf 68723839311925) (lf 8707908163813707907236) (lf 3293533)) (node (lf 53328528777241) (lf 7121298999747529801888) (lf 17114718383) (lf 105563317338136)) (node (lf 8560118009301034107016) (lf 16040714439) (lf 2056315) (lf 8560118009301034107016))) (node (node (lf 1677795333) (lf 103915996881045) (lf 69825498701915) (lf 3457327)) (node (lf 1261021641035644936) (lf 106115557138605) (lf 9076843046387410583718) (lf 3457383)) (node (lf 864779649611399312) (lf 56630687883271) (lf 129757943038128) (lf 1376296)) (node (lf 15906250925) (lf 15101206673) (lf 1711436585126035516) (lf 15906250925))) (node (node (lf 113261375774854) (lf 136902151184565) (lf 140202833862871) (lf 3522875)) (node (lf 120407060603027) (lf 69823350956091) (lf 128108608659625) (lf 3408249)) (node (lf 99517413499013) (lf 1695949) (lf 2023603) (lf 1867876)) (node (lf 7449600047) (lf 122610110881991) (lf 1148555360443678910) (lf 7449600047)))) (node (node (node (lf 11074084997) (lf 106114751783057) (lf 104576584825608357357961242) (lf 3408153)) (node (lf 99516071190675) (lf 12819325083) (lf 1859683) (lf 3342667)) (node (lf 2214830105) (lf 1581121) (lf 139104127590573) (lf 3539327)) (node (lf 22542605918217) (lf 1695823) (lf 2039929) (lf 139653412798566))) (node (node (lf 10134560903) (lf 483379) (lf 12839492374438441746460) (lf 3375401)) (node (lf 5838659603) (lf 33538661785629) (lf 61029808365607) (lf 3440993)) (node (lf 35736342700049) (lf 869299194036617376) (lf 131407143362735) (lf 125354526933016)) (node (lf 1532077) (lf 1712209) (lf 8523833435) (lf 1532077))) (node (node (lf 2751602697) (lf 9002839869819446395028) (lf 6510338135) (lf 3391797)) (node (lf 119307817394325) (lf 139101174472877) (lf 66527500755045) (lf 3342701)) (node (lf 29139809902597) (lf 127008023044231) (lf 811091) (lf 105565196386356)) (node (lf 12684992653) (lf 1522266157846519826) (lf 1139548161054572732) (lf 12684992653))) (node (node (lf 7674638256168252833928) (lf 106115288604825) (lf 1008928926708973774) (lf 3350935)) (node (lf 119859250946194) (lf 4362592303) (lf 16712016101) (lf 3506553)) (node (lf 1026915284316102788) (lf 1679437) (lf 1859795) (lf 2080894)) (node (lf 16040468655) (lf 9076798002144061571222) (lf 9408965512754617893054) (lf 16040468655))))) (node (node (node (node (lf 1204357) (lf 16040583343) (lf 123709622509721) (lf 3252619)) (node (lf 7748434236364146507923) (lf 1116998273120764072) (lf 1585320401457348640) (lf 3522881)) (node (lf 51131384569877) (lf 8523341883) (lf 68726792429645) (lf 3391869)) (node (lf 6912548903) (lf 7315497029) (lf 16712114405) (lf 139652339056726))) (node (node (lf 13221666949) (lf 106114751766673) (lf 1810525) (lf 3326235)) (node (lf 99516339626117) (lf 35738222026781) (lf 1876069) (lf 3408215)) (node (lf 4362346521) (lf 1441187619047702560) (lf 69826438291503) (lf 123154966773776)) (node (lf 101716705222823) (lf 6375989319) (lf 25233924200) (lf 101716705222823))) (node (node (lf 13355901063) (lf 1482805) (lf 123709890863261) (lf 3522857)) (node (lf 118207768879239) (lf 95509714830349899919622172) (lf 131407277777063) (lf 3375461)) (node (lf 106113677893777) (lf 125907840311429) (lf 16040927409) (lf 117658213859356)) (node (lf 4094042157) (lf 6510223377) (lf 17114816731) (lf 4094042157))) (node (node (lf 92919001325701) (lf 170428463464486) (lf 6376087639) (lf 3359031)) (node (lf 7969822190145161576596) (lf 139100905906333) (lf 7047274537) (lf 3342703)) (node (lf 10773348923201055662084) (lf 5436399625) (lf 2056437) (lf 123158187999296)) (node (lf 4228259887) (lf 52232641372183) (lf 69826438225983) (lf 4228259887)))) (node (node (node (lf 1409359877) (lf 35737416605737) (lf 136354006220952) (lf 3449251)) (node (lf 29139004465171) (lf 1531963) (lf 123709890961617) (lf 3424585)) (node (lf 8117414157133615890572) (lf 8523341871) (lf 16980484325) (lf 3539325)) (node (lf 96218610196615) (lf 15906513101) (lf 16443547829) (lf 139653010145376))) (node (node (lf 2617319431) (lf 11879653521) (lf 68725987057741) (lf 3522847)) (node (lf 47830433718291) (lf 68723570860061) (lf 130307766132901) (lf 3440987)) (node (lf 6510092321) (lf 106115691389089) (lf 16040911055) (lf 85772107743256)) (node (lf 8560081976655523119240) (lf 14966989007) (lf 9187586568371679461560) (lf 8560081976655523119240))) (node (node (lf 1677795335) (lf 1387141674136010772) (lf 1135028616763637916) (lf 3260715)) (node (lf 13745439023113) (lf 103916399665309) (lf 9076870068535266394310) (lf 3359079)) (node (lf 123705863905425) (lf 5839052807) (lf 1071986469257216176) (lf 139648446742556)) (node (lf 7315365933) (lf 15101206733) (lf 1711436586065690716) (lf 7315365933))) (node (node (lf 112710479126669) (lf 1396149972701069334) (lf 123710025195735) (lf 3506487)) (node (lf 3959660571) (lf 1564735) (lf 8121032745) (lf 3424627)) (node (lf 99517145063557) (lf 1477237857751433224) (lf 2056439) (lf 139650862661696)) (node (lf 3154436111) (lf 1540282755446259734) (lf 1720444884026638398) (lf 3154436111)))) (node (node (node (lf 4630814725) (lf 11215908654132681342992) (lf 6241869907) (lf 3293455)) (node (lf 29139004465157) (lf 12819341499) (lf 1013431976714698912) (lf 3244363)) (node (lf 10551960982613844508686) (lf 139650863194298) (lf 16980484269) (lf 3441023)) (node (lf 126455515504774) (lf 15906611405) (lf 17114783975) (lf 139653278580836))) (node (node (lf 2617434119) (lf 434227) (lf 12839366271999406604316) (lf 3309861)) (node (lf 1677910023) (lf 35738221912093) (lf 9003056068993060733092) (lf 3318163)) (node (lf 35736342732817) (lf 869299194305118384) (lf 16040714415) (lf 1245208)) (node (lf 385069) (lf 16040845519) (lf 8523849851) (lf 385069))) (node (node (lf 2751537157) (lf 6936804533563976614036) (lf 6510338139) (lf 3178801)) (node (lf 1261025489527685128) (lf 106115557138589) (lf 9076870068535266164902) (lf 3506535)) (node (lf 1351717) (lf 127008023109831) (lf 1007715) (lf 117659019165736)) (node (lf 12684992677) (lf 1008921229322190992) (lf 139104127525053) (lf 12684992677))) (node (node (lf 6493974569610265067656) (lf 101716973658265) (lf 140202833862863) (lf 3178813)) (node (lf 120409073885339) (lf 4362592303) (lf 16712016103) (lf 3424633)) (node (lf 125906229502117) (lf 1794253) (lf 2056419) (lf 1884262)) (node (lf 91277957943850287122137102) (lf 119311441649815) (lf 1148555360443547838) (lf 91277957943850287122137102)))) (node (node (node (lf 13221568645) (lf 12953460911) (lf 14967087323) (lf 3424537)) (node (lf 99516339626131) (lf 12550824091) (lf 6913040483) (lf 3211601)) (node (lf 2214830097) (lf 35738356162593) (lf 139104127393965) (lf 85771570872336)) (node (lf 10920940892388331929636) (lf 5436465223) (lf 25233924200) (lf 138555109113976))) (node (node (lf 11208302727) (lf 417811) (lf 139103322218715) (lf 3408169)) (node (lf 188423) (lf 68723570810925) (lf 13208364209916567371846) (lf 3490145)) (node (lf 53330676293657) (lf 869298094524989600) (lf 1144045712428351662) (lf 136349643374616)) (node (lf 1532079) (lf 6510223439) (lf 8523833403) (lf 1532079))) (node (node (lf 2751668233) (lf 9002857884217955877012) (lf 69825498701903) (lf 3424565)) (node (lf 119307280490633) (lf 139101174472861) (lf 7047274597) (lf 3211631)) (node (lf 55528894308389) (lf 117661570228358) (lf 811059) (lf 1474612)) (node (lf 15906349229) (lf 14698602707) (lf 1139548160517701820) (lf 15906349229))) (node (node (lf 1204243) (lf 136902151184553) (lf 1144037465621479630) (lf 3375425)) (node (lf 1286173) (lf 69823350956079) (lf 15638241449) (lf 3539321)) (node (lf 1026919682631049348) (lf 5436448837) (lf 1859763) (lf 123159664394326)) (node (lf 12819226791) (lf 9076770979996205891734) (lf 3162371) (lf 12819226791))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e9609082f9064d 0x9823d3c34d07d1 0x5bc12bc2570ada 0x16dc2f640a7814e) (w 0x7023d5c30d0f53 0x17b23d6c3110626 0x1c2436447af8ab2 0x178c2b385de8d93)) (q (w 0x178e22e83ee8bbf 0x1ec62cc847b07f1 0x9aa3d9c7130d49 0x199a3dac4c30abe) (w 0x1ee630d87b78e26 0x1eee11b80d304d2 0x1c1a3dec4630f55 0x1aee35d87bf8e12))) (q (q (w 0x12d625a85690971 0x6e4185818304cd 0x181c318864d02ce 0xc2ff86050c02) (w 0x15cc2bc85f28973 0x17b42ad82688f83 0x184438b866f0f87 0x1f1635486ad0c1e)) (q (w 0x9a23e3c56107d5 0x1f2e06087c9846e 0x1c423e6c5c10bb1 0x15cc20047cf8e26) (w 0x24c12543fb87f6 0x1f462b082b30803 0x65a2f1c0b50bc5 0xa0c3a947d383fe)))) (q (q (q (w 0x16143e647d58ed6 0x1dec28787748f9b 0x16242c6879e8faf 0x1f6e2b785d88fb3) (w 0x1bca3eec49f097d 0x168c3efc7110e26 0x1f8e2e085dc8fc3 0x1f52340c7090d01)) (q (w 0x15942d847e58502 0x1c0c34a45b38b66 0x1f9413e875a8fcf 0x16343f147d58faa) (w 0x1c4c35c47e585b2 0x12243f5c7110fd3 0x185437585628fdb 0x197e37c865e8dd7))) (q (q (w 0x1fbe36a86e90d55 0x1a923f8c7b70cb5 0x1fa61f486a58fd2 0x1a143f9c6c10d7d) (w 0x1fde340865c8feb 0x1cc439a827f0e7d 0x16142d647318faa 0x1f562e085da8e6b)) (q (w 0x19fa3fcc2fb0bd9 0x1edc33f47fb8e26 0x1ffe2ba825a8ffb 0x1df2400c2230381) (w 0x7bc13348038f5a 0x8b419f41ef83e6 0x2016333826683e7 0x1e1a403c2370499))))) (q (q (q (q (w 0x177a404c5910b2a 0x16143bc480b8a1e 0x203e2c6875e901b 0x1afc2d186110df9) (w 0x194435b869a8d7f 0x16b2408c1b906e6 0x90c12d48138b2a 0x205e1168336902b)) (q (w 0x20662c682d90bb9 0x194e0dc860d0ca5 0x206e32e87090de9 0x207e403881d8b46) (w 0x1772410c7af07d1 0x702411c2e50b1a 0xbbc19448258b8a 0x20a6051875e904f))) (q (q (w 0x7440e0482b8e8a 0x20be384865c905b 0x112c418c5150bbd 0x20d636086629067) (w 0x16aa3fdc7fb0e21 0x9e42d548378b22 0x1dcc0a887649073 0x20f611681b49077)) (q (w 0x20fe0a281430ecd 0x1a0c420c6f90ded 0xca4422c5a11087 0x212638986ce908f) (w 0x16f42f6484b8d8e 0x212e42584c2909b 0x124a427c5c30849 0x110c1bd4851888a)))) (q (q (q (w 0x194632881b890a7 0x208a42ac5910b59 0x3d421248578892 0x1ebc1f540f587c6) (w 0x50c16f833e90b3 0x21763fe832690b7 0x199c135485f84d6 0x197c38548618c2a)) (q (w 0x218e37c870a8cbf 0x174a32fc65f0ba5 0x1edc38248658866 0x16dc17d85d304ce) (w 0x21a613d875e90cf 0xbec133486b8e6e 0xbec42e826690db 0x1a06340870690df))) (q (q (w 0x2840754707864e 0x190437c868290e3 0x172e2e585828c83 0x121a32fc65f0491) (w 0x1f9c36f4873825e 0x21d629487e786e6 0x208243bc157033d 0x183c30887170d5a)) (q (w 0x116c133866b0cde 0x1be4354460f85f6 0x1fe41f487170c23 0x116c307855b0ac2) (w 0x1aa62c985a88c1f 0x1a3a410c3010651 0x69c2a9468f8df2 0x17042f94879832a)))))) (q (q (q (q (q (w 0x1c5c37c866a90f7 0x21f62f682670cd7 0x181243fc1f90aa5 0xc32688818de2) (w 0xb4417181c09107 0x221e18087a8910b 0xdcc00188810d2d 0x1aee35d85d29103)) (q (w 0xfa2444c2370491 0x146c259488b88b6 0x223e11b8266911b 0xb4e16982e70381) (w 0x12b2173c44b10a5 0x1fac2f6485382be 0xc0423184890fd7 0x182e306860a9123))) (q (q (w 0x183630a87110f79 0x1ab2388c0490329 0x224e33786ad8d82 0x67a40ac09f1029) (w 0xbec447489582be 0x22662e18582912f 0x17141bd851f0381 0xb4c2ef85dd0b86)) (q (w 0x16dc2e9451f85ce 0x118c186887c9137 0x1fd4193489d8b6e 0x1fa424347f5890e) (w 0x227e28884b08fd3 0x174a450c2a30675 0x1fdc19347078e0e 0xdea452c24b1147)))) (q (q (q (w 0x154c2a683ad0a32 0x1aee35d8486914f 0x22a62a981d50a95 0x17ca455c27f0629) (w 0x16cc2b388ad87ea 0x159c2d448af8b56 0x22c62fd85f507ea 0x2cc11b82b510bd)) (q (w 0x9e413f875f0eca 0x22c417781ff032a 0x6040948771115e 0x224c1f7485f8092) (w 0x152c45485209167 0x22de1d9835e916b 0x22ee02488b98be6 0x159c2e488ab0b55))) (q (q (w 0x1240ff81951176 0x69c0ca48ab87ca 0x22dc2fd48bb83f2 0xf9402488ab116f) (w 0x22ae26684c90b26 0x217a45ec5c90381 0x133426485931156 0x1a042e8485f8e6e)) (q (w 0x4fc15a886e9157 0x21fc43c48bf846e 0x21fe1af83ad10f3 0x154a449c89304d5) (w 0x230e1af88c1875a 0x1914348c6c10d21 0x22fc3b2464586da 0x60413c827f0ebe))))) (q (q (q (q (w 0x154c1de8890917f 0x22462db819503f2 0x2242312c6130c49 0x13342648049027e) (w 0x8dc44e4891917e 0x1d9413a875f117f 0x22460c0877d1122 0x1cda45fc181117d)) (q (w 0x682448c85f1122 0x1d7a322c4ed0c8a 0x164c2d58589117e 0x217c448877d0992) (w 0x20e62c4883890bf 0x181630386050005 0x12c2303c6151009 0x7e419d46158b0e))) (q (q (w 0xe3c290480583fe 0x121a448c54d0aa6 0xf7c2e548bf88c6 0x231e32986e6918b) (w 0x191a464c3870b9d 0x184c33846478c26 0x23360c881c09197 0x6e2332c6130cc9)) (q (w 0x14142e748839106 0x193632681b8919f 0xdca468c55f04cd 0xb240e046978d2e) (w 0xb8416781c091a7 0x170445685a885c3 0x6f418a48ad8b0a 0x235e28784b291ab)))) (q (q (q (w 0x197632e87090c39 0x161424584270bb9 0x9fc2d548d98af6 0x156c3fc48db8b0a) (w 0x237e341832891bb 0x9b2470c51d0965 0x184c36148e38166 0x21b4151867111b2)) (q (w 0x16aa309c23510de 0x4d43a146718b26 0x156c2f648d9827e 0x239e3dc80d691cb) (w 0x17fe30085ff0005 0x190a300c30d11c5 0x23a631086438dd2 0x35a449c89307d9))) (q (q (w 0x1be430f48eb816e 0x9b2341c6830c3f 0x21dc25b48ed85f2 0x23be2e085f490ef) (w 0xef41bd86131131 0x1df42a9854d0a2a 0x604460835f07e6 0x16a426584cd0092)) (q (w 0x4fc26485930b0a 0x7e447787650e6e 0x132e2c984cd03fe 0x184e06c865d0499) (w 0x1d1244cc05501b1 0x4fc11b886f0566 0x1d943af877d0a3e 0x69c4618357115a))))))) (q (q (q (q (q (q (w 0x1334024818104f2 0x13242c985ab0e6e 0x132c0ca84cb0b0a 0x8dc13544cb8092) (w 0x1f5c0af86448a3f 0x17c43c854d077a 0x9d445d87550ebe 0xd2c2d584cb11b6)) (q (w 0x132402481810b26 0x16142e68737099a 0x19162b0826a8997 0x35a43cc56107d9) (w 0xbec38348ad80be 0x2cc06b47078b6e 0x217e42f877a91b7 0x682478c09501b1))) (q (q (w 0x217a479c15f09da 0x217444744cb8996 0x23d62ad85d290bf 0x20d631188350495) (w 0x16a42d5840910fd 0x133426480490b26 0x1c4c31e487f8996 0x1dea333c66711ef)) (q (w 0x21fe43f88f98b0a 0x223a47dc1bb1121 0x228c12448fd85f2 0xa8414f85829147) (w 0xa862ac83e8853f 0xfa613d85890b5d 0x22d2469c2d511a5 0x10241af8375075a)))) (q (q (q (w 0xa0c2d585b10b0e 0x13240248593032a 0x21fc2e684cb099a 0x16a42c388908b63) (w 0x22c645888b691ff 0x173447f84091185 0x16c40dd81f90092 0x164c26484cd0996)) (q (w 0x159c45c44cb90fe 0x22c22d8c5ab115e 0x21fe024819503fe 0x229e2e388a71179) (w 0x9b23f8c7f10495 0x22e23fec3290ffa 0x22ec43f8191114e 0x12426685930992))) (q (q (w 0x22c623a8772915f 0x22bc45888a70be5 0x164c45d887f0322 0x132c26684c90092) (w 0x132402485930b62 0xfa2264c77d099a 0x11ac3fc44cd8816 0x154c1c7854c8b63)) (q (w 0x229e47388e290ff 0x22c617d88af8166 0x68a45bc20100e9 0x11ac1f748b980be) (w 0x157425f48c3869a 0x87446948e787da 0x16aa47fc33d0672 0x89c3d6490189fa))))) (q (q (q (q (w 0x204a481c339067e 0x87c19e4813880a 0x164c27b85aa920b 0x13cc25184d4920f) (w 0x162440949098b26 0x1b2e43186ca9027 0xfe2485c47307f1 0x95a486c3df08de)) (q (w 0x1552487c33f03a2 0x702263c551098e 0xcfa165c2cb05b6 0x1fbc1f649118452) (w 0x9040be82589227 0x52c19f4915837a 0x14942938810922f 0x246e27b85b29233))) (q (q (w 0xfc248ec46b0f55 0x19b4355826f0ac2 0x244616a89108d57 0xc34060846b0d55) (w 0x247e28285da8d57 0x126236ac6e90da9 0x126a490c3cb08e6 0x1252491c3cf088e)) (q (w 0x1b3a220c46f0882 0xd2c26c46cf91ee 0x3a400d80e691ef 0x249e0fc833c924b) (w 0x1bda494c57b04b5 0x218e2e986f790c6 0x1bca495c5b70b3e 0x167c1f7892d8f66)))) (q (q (q (w 0x167a498c34d125f 0x24ce3d487df8fbe 0x24d600d801d04ad 0x20b249bc50f0bb5) (w 0x10426a482d83f6 0x984120882c9273 0x17d2130c33f04b6 0x1eb4482493b8aee)) (q (w 0x15a42bf8258920b 0x24fe29685f2927b 0x25062b4857f04b9 0x126a0fec1fd0be9) (w 0x182c001438f871e 0xcf410385508c17 0x166c26a4943843e 0x9724a2c4a309e2))) (q (q (w 0x13024a3c58f02f2 0x1a243434949893e 0xd3424f84c28d0f 0x253645e85f49297) (w 0x1de01f804300ed 0x1252369c6f90da5 0xb340e0494f88a2 0x6fc176495185ba)) (q (w 0x128c26742ed8376 0x18be344862e92a7 0x16c24aac5b70bd5 0x210c19445b18b6e) (w 0x14d445e49578b46 0x17da4acc5fb0bee 0x98419c495b85de 0x15bc2fd426185b2)))))) (q (q (q (q (q (w 0x7640be45f98bf2 0x10c45b40218042 0x7662c5888c8087 0x252a2fdc58b11c1) (w 0x2d4461488d89be 0x230e06088ec916f 0xa458c1271161 0x180c00146098c12)) (q (w 0x180e32481b88007 0x6e2324c64b0371 0x19540fb41b98c9e 0x192e339829483ef) (w 0xdca14ac6750529 0x1a541b9464f8d26 0x19ce34c83728cab 0xdca33ac69b06e5))) (q (q (w 0x1a841ee43738d3a 0xf7635183dc8d27 0x128220ec6af0839 0x1bb42b144a18d8a) (w 0x158e37785628d2b 0x192a314c7130c51 0x1c2434a464b8e12 0x7de37481f68d2b)) (q (w 0x188a2b1c6f90ac5 0x1b0431646238d82 0xa5634482948c5b 0x193a301c7010c05) (w 0x1c0c319464f8e02 0xe38180028c67 0x1952324c7030c91 0x1c0c25046558e06)))) (q (q (q (w 0x18d637886348943 0x1b82344c6f10d25 0x1b8c0dc46938dc6 0x19ce37186728373) (w 0x1ad230bc6b70c2d 0x1adc30446998d6e 0x19d635b86748c13 0x19ea313c67d0c4d)) (q (w 0x138c498467b8cfa 0x1a6e422832a8cfb 0x1d3234ec301108d 0x220a350c2b3056a) (w 0x57411dc23b0472 0x9a2351c24f0496 0x1ad617c86af8182 0x1ade38e88cb04d1))) (q (q (w 0x30411b830d123a 0x90428982ea8d83 0x250412b825d0966 0xbae27f81710b1e) (w 0x7460d881d102fd 0x92a362c30d0f95 0x8dc370c5a11036 0x5c4121825c8dc7)) (q (w 0x1bb642183268dd3 0x1682377c3010b46 0x1be618086f18dda 0xc52377c2b30ddd) (w 0x170443d85f7040e 0xf6c1a78604862b 0x1e921a7c3eb07de 0x13a43cb4701908a))))) (q (q (q (q (w 0x1c2627487748e07 0x168a389c3cb0925 0x2cc13448439086 0x2386189833c908f) (w 0x904498c02504b1 0x840874915922a 0x754412494b84ae 0x17da412c5df0bba)) (q (w 0x76c0be495d8b82 0x15ec12c825b004a 0x96a012c5df0bba 0x70248ac241122a) (w 0x181210ec227043a 0x11544264227815a 0x257e0c38948909b 0x258618680b30f85))) (q (q (w 0x258e056823f04d1 0x169c4b2c6430df5 0x25a622a848692cf 0x9a24b5c59912b9) (w 0x17142ee496d8ac2 0x6e60dc867892df 0x130a215c42b12d1 0x25a624f8679830e)) (q (w 0x25c618684630bdd 0x99a4b9c08b0c11 0x61413549758ab6 0x25e618385ec92ef) (w 0x89a026c04d11d5 0x1f3c3e14227816e 0x23ae36186b91196 0x174a162c6770589)))) (q (q (q (w 0x25ee15786778b76 0x25f60f381eb0bd5 0x25fe0f381eb0bdd 0x79c0f2897512f9) (w 0x195e301865692eb 0x7242864217842e 0x189402f88da9303 0x169c09486ff1307)) (q (w 0x261e2af84c2930b 0x26260f381e504d9 0x17524c5c1e704cd 0xaa433b498d838e) (w 0x263e09484868cef 0x252201cc0390985 0x12fa4c8c1eb03ca 0xe24c9c3a70756))) (q (q (w 0x189437f4039806e 0x265e2d280d7132b 0x12a24ccc52d0aa5 0xb643ea499b893e) (w 0x15ec2ee499d8b1a 0x194c36e499f84be 0xe2425449819302 0x26564ca85a69343)) (q (w 0x17e24cfc58d133d 0x127c01c49a38a5a 0xbd617a8326934b 0xc9a1d2c3a50911) (w 0x6824d3c2a905e6 0x145c0be49a9830e 0x26b600981a09357 0x9aa4c6c1c91319)))))))) (q (q (q (q (q (q (q (w 0x118c499419d833a 0x26c62c6877a935f 0x34a4d9c62301a5 0x25940d249b5932a) (w 0x14b426b49658b4e 0x1c07e49b78b32 0x1e010817d021a 0x1cb2010c4630ef9)) (q (w 0x2cc135410d8462 0x26ee299887a9373 0x26f62d286d50df5 0x163417185170fa9) (w 0x19d436d850a937f 0x1b9e37385289383 0xbd24c2c4ef1309 0x83c32842f58552))) (q (q (w 0x183437949c3841a 0x27163e785ec8c1b 0x26143bc49c78cfe 0x1b0e4c186c29393) (w 0xc9a2fec5770bf9 0xadc32849838d0e 0x271e4e383269397 0x17ba341c68301b1)) (q (w 0xc044e6c3290ff6 0x1f3c46e8268939f 0x1eb44ac48dd8f6e 0x87c3d6894c92b3) (w 0x1b94294494d8452 0x156c03885f10c2e 0x9a401a81870306 0x1edc3e781190c02)))) (q (q (q (w 0x2cc06b861b0c52 0x188c06b4035861a 0x173c36584a880e3 0x130a1bfc50706fe) (w 0x127c270895f0752 0x56c4634617830e 0x68411e83090a56 0x190c4dc826d12be)) (q (w 0x186c31087b71092 0xfea310c1870166 0x1802365c0a90696 0x702372c0d70f72) (w 0x171426a84cf0406 0x177c2ee85170aee 0x61c05986e4918f 0x274633587bc8dcb))) (q (q (w 0x17142ed49d38c02 0x275e29884d693ab 0x27661fc80470191 0x276e23185b70d75) (w 0x14b42f9857709a1 0x118c3e149dd89ee 0x61c3bb89dd0efa 0x1edc3e7826d0302)) (q (w 0xbe405980d70c36 0x17cc2bb84ce8f87 0x13dc4ee852d0996 0x277e46586d893bb) (w 0xc9a3e1c5950f85 0x115434b48ab9156 0x1f0c4e449e188be 0x4623e1c05f0eca))))) (q (q (q (q (w 0x187c31486bd074a 0xe9605980d70c36 0xd430f821311bd 0xd605983a501ae) (w 0xc8a1d2c6070c79 0xbe445746078c82 0x26dc1fa85a8915f 0x16543be877709ee)) (q (w 0x148c2f749b78b12 0x114401a89b693c7 0x22bc0c382f90302 0x185c31040359392) (w 0xd43b246179092 0x20ca01ac7c300be 0x23a406b462185ca 0x8a410f81c08f87))) (q (q (w 0x17c372877691d3 0x26de1e387288dcb 0x186a4f2c3c70e49 0x1ddc05980d70c2e) (w 0x26fc3d646178eea 0x279e2bd825c937f 0x13dc26d805f0c2d 0x162401a82750b56)) (q (w 0x13dc37289c90b2a 0x9d42ca85890b56 0x100a01ac9c9006a 0x135230bc0a90696) (w 0xd2372c4030afa 0x1edc13440358252 0x1a0419549c98cfe 0x237617d88dc8d03)))) (q (q (q (w 0x135426782030329 0x187e30f88de93d3 0x247a46fc93104b5 0xf84005491f8546) (w 0x27ae2db85e89263 0x22ba4f6c5331169 0x118c4e749ef830e 0x27c62c885a8939f)) (q (w 0x1dc22a3c5471299 0x26ac12c4035806a 0x15bc2ba85db11be 0x1afe35f84869357) (w 0x27ce17b89910651 0x12a61a185070951 0x27d605982f904d1 0x11861df84610911))) (q (q (w 0x99a4c9c9930911 0x9aa4fbc2f70312 0xe7c25f49f98316 0x1e24c9c9930746) (w 0xfe200cc07b0032 0x2cc476407988f2 0x1af4420859e91db 0x132426846bd890e)) (q (w 0x16442f284cf0993 0x27f615a85d093f7 0x16b24ffc3b506c1 0x1bf2500c5950812) (w 0xf1c2444a038fe6 0x281e051825a940b 0xc5e18b81bf0631 0xc663d682d5121d)))))) (q (q (q (q (q (w 0x1762130c58d04c1 0x28262c5890f8a1e 0x2532505c6f50b3d 0xdea506c5970a5a) (w 0xfc49c4a0f879e 0x121c35283ea9273 0xcdc2a187d48d4b 0x2846477853512a2)) (q (w 0x3aa509c5170bbd 0x13f42d9406580ca 0x285e3d68338942b 0xf40754a199222) (w 0x15643524a1b81ce 0x5dc25946a58d76 0x132c2684a1d8a26 0x11742444a1f899e))) (q (q (w 0x1bcc2cf4a21825e 0x289625184b29447 0x289e27984a30c29 0x1542514c9bf1421) (w 0x161c4804a2b877a 0x121a517c591145b 0x128c50f4a318fd6 0x16aa519c59309e6)) (q (w 0x16ca51ac59309e6 0x1fbc25f4a37881a 0x1f6c4804a3987de 0xcfa3edc5870a1e) (w 0x130a10ec147043a 0x16444ae49018fde 0x1ecc42488e69477 0xae44c6832a91cf)))) (q (q (q (w 0x16dc3f085ea947b 0x290605c83ec947f 0x7ca496c92d0b45 0x1edc37941f384e2) (w 0x9a4522c5a31487 0x92a524c237148f 0x26cc3314a4b846e 0x29360a884949367)) (q (w 0x322438c06710e1 0x189406940c9810a 0x294611b86b4949f 0x34a529c09301a5) (w 0x14d42fc4a55827e 0x296637985a294af 0x95a52dc3d5092d 0x24fa52ec27702e2))) (q (q (w 0x1bfc2d1493f8b2e 0x298623b85f894bf 0x24da531c4eb0b41 0x163c37449378b16) (w 0x299637e85a28dd3 0x177a533c59b07fd 0x9c412b4a6985be 0xb742ed4a6b82e2)) (q (w 0x29b628e858b0b82 0xffa537c6650d99 0x121a538c3fd0766 0x4fc17c80b311d6) (w 0x29d613d825a94e7 0xff41ff83b308fd 0x29de11b884688ff 0x1f2a53cc2811401))))) (q (q (q (q (w 0x27241934a7b9196 0x29f610983289393 0x217a53ac58914e9 0xa042d9485f856a) (w 0x13dc2d44a7f8816 0x13cc3544a818b26 0x2a0e1868a768d53 0x16a2542c12701ad)) (q (w 0x11c1fe4a8789fa 0xd641fd404787f2 0xbe4097832886b3 0x16142ca85a89513) (w 0x165420285a89517 0x2a3e2b585a8951b 0x27ea4eec59313b9 0x2a4e2b48a918a5a))) (q (q (w 0x176c54ac2510965 0x2a662288492952f 0x183a54dc05b01ad 0x9f40d9460f830e) (w 0x18342d14a9d80c6 0x291e2ad8a468c1b 0x169254fc2c10495 0x15e40234aa189de)) (q (w 0xe3c2ef4aa38ade 0x2a960998326871f 0x25161ae81931289 0x299254fc237153d) (w 0xc9a532c0d70c46 0x2aa617c8aa7824e 0x1fe2555c2d903e5 0x293a556c5b70fc2)))) (q (q (q (w 0x293e2d286ff0166 0x27412183e1010d 0x11d42494aaf818a 0x210e421832a9563) (w 0x143c4ea4ab3826e 0x2ad60fd855093ab 0x11cc1acc0c706b1 0x2ae625184b6956f)) (q (w 0xc92427c46f109d 0xec42fc4abb85f6 0x140c2d94abd875e 0x2b0617d8268957f) (w 0x16ba561c3df008d 0x1fb42f745af89f6 0x2b1e2e08936958b 0xf4c037c06f00f9))) (q (q (w 0x162413a85aa80fb 0x2b2e172880a9593 0x6b2566c2370801 0x11442444acf8302) (w 0x2b4e29b854c95a3 0x154a56ac13b064d 0xd841fc4ad78a66 0x50c051810a95b3)) (q (w 0x2b76274859e95b7 0x243a56fc3df07f9 0x16aa487c58b0b82 0x2a4c2d54ae18b0a) (w 0x2b8e15986f89527 0x2b82377c1210ddd 0x27412e4ae589ee 0x26ea573c58f02e2))))))) (q (q (q (q (q (q (w 0x144c25949bb88ee 0x2ba615a83268a27 0x27b61ba83cb13d9 0x2a575c7c704d5) (w 0x24c2576c09d014a 0x166c1fd83fd06ba 0x26c050800a9263 0x219c241887c95df)) (q (w 0x120e17d85b710de 0x2bc60b8824104b1 0x6ca400c2191001 0x133a579c1910436) (w 0x10541b94af58b2e 0x165c26b4af78712 0xa40bd4af98a5a 0x12cc30a81d715f7))) (q (q (w 0x143c40585d90aee 0x10fc1ef884e95fb 0x2bfe3e38268909f 0x2c063d987b70172) (w 0x17640ef82970381 0x4745294b038bba 0x4c3058af694a7 0x9242e9824b0ba2)) (q (w 0x8ee11d824a95ef 0x1e62cc83df00f1 0x21962db82c110c9 0x2c161e3812d0911) (w 0x18d4061897702cd 0x18d6328864d0c12 0xafc12481cd0ba9 0xfb2583c7bf105e)))) (q (q (q (w 0x232c3d9826b0076 0x2c2606186ff0de6 0x2c2e17d845b10b1 0x1eba586c6df0a51) (w 0xc0449683eb0fc2 0x1fbc1f7492d88d6 0x1aea3f7c34d111a 0xfba587c4330576)) (q (w 0x13dc5644b118696 0x244e48984c29627 0x2c5615d81210de1 0x24b258bc301064d) (w 0x484193492d816a 0x2c6e28a87d49633 0x972511c7b71445 0x140c2d54b1d8b02))) (q (q (w 0x2c860bb85fa963f 0x14b4591c59711dd 0x162413d8a00964b 0x2c9e27b8a8c9403) (w 0x2ca629184510bf1 0xcf2595c3930691 0x116c2f44b2d82a2 0x32c2064b2f8b6e)) (q (w 0x275e0c889d69663 0x2bc2599c0a90805 0x2cd6138858f0592 0x234a59bc4e50b3d) (w 0x241650c8911120a 0x244626883b506bd 0x177250cc40b0b65 0x20bc5054b398892))))) (q (q (q (q (w 0x207640e82489417 0x126a59dc53512a1 0xe0421d4b3d875e 0x2d060948488967f) (w 0x2a42549c4f71525 0x1c3c2e94a9189ee 0xad42414b438b6e 0x2d1614087348907)) (q (w 0x2d1e13e806701d5 0xd22511ca23111d 0xf3c2aa4b498052 0xbbc4ae4b4b8a2a) (w 0xe3e222838e969b 0x2d3e0a783d50931 0xcfa419c2df1065 0x1f525a8c20b0546))) (q (q (w 0x165c5494b538b0a 0x287e2c98a1e9527 0x27525aac5910bed 0x13e457949d58b16) (w 0x2b6e16b8ada95e7 0x2b9a578c58f15e1 0x13e44eb4ae784ee 0xdfe1c0837e93af)) (q (w 0x26aa5abc3cb141d 0x163401249ab8aca 0x273e09789ce804b 0x135a57ec58715f9) (w 0x2b9a269c4d30ae2 0x13844af44d78486 0x2b9e27e8afc92bf 0x207a514c58d1451)))) (q (q (q (w 0x127c4294afd82be 0x246048897290a7 0x17ca4b9c4491595 0x159c2b2853908ee) (w 0x20401c88829597 0x93412481e70522 0x1994447826b033e 0x61c11b88cb0c8e)) (q (w 0x67c0e3824896b3 0x8dc323866516b2 0xe940cf4b59830e 0x61c270899103ea) (w 0x20430443a592be 0x12b413580150072 0x20bc36487b7049a 0x127c11b863f0c7a))) (q (q (w 0x26460c384e102be 0x19945ac800f0499 0xd942564b59846e 0xd960d08b590d9a) (w 0x138426186511322 0x8dc1d2849f030e 0xd9426143a582be 0xd9624f818709c2)) (q (w 0x208a4c8c1650499 0x2b825acc5c30886 0x2cc06a4b5b8a06 0x2d7e1c985de96bb) (w 0x2bae3db87b315d5 0x12cc5b0c3911691 0x143c3ed84b116c7 0x2d9e207849496cb)))))) (q (q (q (q (q (w 0x79c468c8d10981 0xd3425f4b6983d6 0x3525b5c49f097f 0xb8c2ef4b6d8172) (w 0x101c5a742e38a2e 0x9dc5034b6f88ea 0x2be05783ea940f 0x280e2cf8a030915)) (q (w 0x9aa1f6c34d07d9 0x5a25b8c88d13be 0x2940324169838a 0x31404e80e680cb) (w 0xf1c09c8a0296e7 0x8b40d541398866 0x118c22e878696eb 0x1c7c219872a8f0f))) (q (q (w 0x11ac186885896ef 0xc344994b798182 0x48c096871e96f7 0x120e11b848296fb) (w 0x100a59ecb3d0929 0xf725bfc59908ea 0x218c2d143dd8836 0x11402483fa8837)) (q (w 0xf402083fa90c7 0x2d423383ea807b 0xf441e6837a88cf 0x12241c08486879b) (w 0x82c1de85549703 0x2e161df88109707 0x1cda553c301154d 0x22925c3c7710812)))) (q (q (q (w 0xc0423188e5025e 0x182431d818c9713 0x19ce33986b28c77 0xcc30546b3967e) (w 0x40c0478115022e 0x193c3588b3f012e 0x12245c083a306e6 0x1fcc33f8629090e)) (q (w 0x21345c483270d0a 0xc042f7812f0f52 0x260c38e403388c6 0xce09783010066) (w 0x40e0b386090c6d 0x1e72314c4050e69 0x245a31bc5910b26 0x51c19d49178596))) (q (q (w 0x9ac2af84c09307 0x1bfc37988cb1092 0x2cfe17787ca8983 0x9325afc39116bd) (w 0x2cec4774b8982be 0x6cc00e81ac9677 0x23bc2b285d89717 0x24c3a24b8d8b82)) (q (w 0x544203849a971f 0x2e4e46684d29723 0x396063803d01c9 0x10de32786b1086d) (w 0x92412580130205 0x77c0ea833a8207 0x6ec0df82e883ab 0x64c1ae84d483bf))))) (q (q (q (q (w 0x114c34b464f8b36 0x7ac29446b188b2 0x23de0c088f6972b 0x9a2589c5931625) (w 0x13425cbc2370172 0x29ec37f4b998302 0x2e6e1778a7b8b3e 0x201a5cec04106bd)) (q (w 0x13c42684b9f8112 0x2e8e0c3888e9743 0x2462471c18711c5 0x2e962f587a908d2) (w 0x68a5d3c12501ad 0x3140734ba9830e 0xc140e783a49757 0x20bc11b8ba30492))) (q (q (w 0x12ac31e88490f6e 0x127c0af863f0d92 0x188c5294bad89c2 0x67a5d7c66314a7) (w 0x2eb60af8187175a 0x2baa5d8c5970be9 0x16dc2e74bb38172 0x1b9e32986e6976b)) (q (w 0x2ede13585611481 0x2bee2598afb0961 0x232c3e788e504cd 0x29025dcc6ff0de6) (w 0x232c05c8bbb92da 0x2ef637987b30dfe 0x12aa5dfc3e704d9 0x1e9a5e0c1cb039e)))) (q (q (q (w 0x2f0e3d987cf0f5e 0x2eb23fbc7f70649 0x11c56c4bad89c2 0x61c4c3886c95b3) (w 0x1bcc42486ff1196 0x11445dc85a0930f 0x2ee44658bbe978b 0x61c17d86ff130e)) (q (w 0x22543678948977f 0x217642e8b96912b 0x12fa4a4c5b70ba1 0x184436987a70aba) (w 0x12fe22d8b2f0e2e 0x183a5e3c45b0909 0x1f1c35b460f869a 0x2f260af82488d6f))) (q (q (w 0x190619586410349 0x26ba5e5c2ef11c5 0x8e412449af85de 0x2f3e11e8266979b) (w 0x17a622f85250bd1 0x2f460ad820f0349 0xf0c1a189a10915 0x2f4e02f836e9343)) (q (w 0x2f5632681850c09 0x2ba25ebc3db0c09 0xd0c1b44ae9827e 0xc40178bb68687) (w 0x192431c40318172 0x4dc3764bd9831a 0x112453446ed8b4a 0x2f6e213849494d3))))))))) (q (q (q (q (q (q (q (q (w 0x2f763e787b316f1 0x2f862d38bdf8de6 0x1ad25f1c3a31021 0x1ecc22e80c10f8e) (w 0x1bfc37988cb17cb 0x18125f4c5a717cf 0x66c4474beb8186 0x4bc378419b864a)) (q (w 0x28ae515848897db 0x2fbe1e384270915 0x1baa5f8c2e51671 0xea44f544198832) (w 0x27e04f808697e7 0x3525fac5090ba1 0x17aa5fbc0b500be 0x5a40d14bf985f6))) (q (q (w 0x6e416341698342 0x93a5fdc1c70373 0x2fd25fec2b102c6 0xb5c4a54bf58572) (w 0x134a4a5c2730146 0xb6419f49e393c6 0x252e0a1894a97ff 0x6924d6c00f1359)) (q (w 0x2ffa600c00f0026 0x93a5ffc27302a2 0x25e2601c1590562 0x56425c49798b7e) (w 0x17b225cc15f046e 0x2bd2602c5bf0522 0x301e278852d0946 0x19325e6c2ad1799)))) (q (q (q (w 0xcea179c2f305fa 0x9cc12b4c0985be 0x30362968bb09817 0x165c251852d1741) (w 0x13160c384c49743 0xdea607c1cd0349 0x304621f84451376 0x21ea609c5770961)) (q (w 0x12c260ac5970a76 0xc6419c4c1789e2 0xc9a60cc27302a2 0x305a082c107020a) (w 0xbdc32841078946 0xb1630182c4982f 0x234a301c5770be5 0xe841b44c1b8a6a))) (q (q (w 0x306c19b4369874e 0x307616a87ac9837 0xce419f82230f59 0x13fc0b68512983f) (w 0xb644df88168a27 0x1eb4400833c937f 0x200660f82dd059a 0x11243f14c2182a2)) (q (w 0x15d412083149847 0x15942a0887a984b 0x125c2e085dd0bbe 0x1ffe2b287fe8a83) (w 0x2ae2613c55b0491 0xac43284ab989ea 0xa8c3804c29854a 0x2aa43e587329857))))) (q (q (q (q (w 0x148c2fc473385f2 0x2e408e89b4985b 0x163c0b88ab8985f 0x86c11281c09573) (w 0x200613e88009863 0xb94503857b17e1 0xed42f94a078b1a 0x23bc1db847c97e3)) (q (w 0x14d42a84c3392ba 0x30de0eb85de986b 0x922413c20b104d 0x1c7a0b1c2b102c6) (w 0x63261cc145029e 0x24a440c418d83da 0xdba494c58d05b2 0x2e54192436f8702))) (q (q (w 0x25f41924b958bd6 0x143c2c58c129877 0x1b12609ca0909fe 0x135261ec6ff1196) (w 0x20da488c4fb1222 0xb1261fc5010b0e 0x19c2162c1f5039e 0x5b42fd4c4189f6)) (q (w 0x311629884d09887 0x17e2480c9011481 0x126a520c22d1836 0x14dc2a84c1b87aa) (w 0x24f42fd81c0988f 0x6d40fc888515e2 0x102c55f4af18362 0x2c7e2c88b1e9893)))) (q (q (q (w 0x95a625cb2b0965 0x2bc2626c0a305c2 0x18c0054af182e2 0x16ba578caf100ce) (w 0x9c59545af8b26 0x974595c4b70966 0x17aa627c5710aea 0x5ac0e04c518ab6)) (q (w 0xb8412d82570482 0x7460e881b298a7 0x17aa62ac585106d 0x187c06b4c5783e2) (w 0x31660a48a5a8c3f 0x2c0e43d82071605 0x316e2c885c11476 0x2d4a62ec1730691))) (q (q (w 0x13fc5784b538a2e 0x165c43d44d789ae 0x114449f4af18a72 0x107e20f844c98bf) (w 0x29ae535893d1655 0xb2c16d85351121 0x7044668c4498c3 0x31962bb85c518c7)) (q (w 0x319e21f844506f5 0x134a61dc2ff1875 0x11744394c698a46 0x31ae0fc819690e7) (w 0xc9a179c60505e5 0xa0c62446838d06 0x31b609380d29893 0x16aa637c4fb0b65)))))) (q (q (q (q (q (w 0x2242638c5010b0e 0xb2c60f4207840e 0x50c165833e98e7 0x31ce0a18c7298eb) (w 0x31cc18982190679 0x81e0dd820698e7 0x31ca488c5931221 0xd4c4404c738286)) (q (w 0x15a4548435386aa 0x31a61a58c6886ab 0x2b02008c01106d5 0x145c0e04ac1846e) (w 0x305e1788c1698ef 0x12620dcc1cb0371 0x2d46364c798816 0x31ee424836498db))) (q (q (w 0x209225cc15d0971 0xb7c59c41fb83f6 0x70429e837a904b 0xecc1d684968a7b) (w 0x2ce62bb89368767 0x1b34363864718f5 0x1b1e24f815f0956 0x2572366ca6d0f59)) (q (w 0xede2e085f5076e 0x2092402c8051889 0x12e412648258b0a 0x31ee0c3860094db) (w 0x35263ec5170f59 0x16145b24c7f8cba 0x32061f2840c96cb 0x14b45928c7d0a99)))) (q (q (q (w 0x162c46b4c7d941a 0x14ee29d8b2291af 0x19b432186d506c9 0x1eb429d4b2382be) (w 0x1e4a29dc95105ba 0x9c44df4c838b16 0x32164ea88e8937f 0x29ae138817114d5)) (q (w 0xca643c4e30ed1 0x3dc2124c898546 0x2e8a07bc56b0ace 0x323617d8c8b9646) (w 0x152a363c4e10d8d 0x2d8c51345378a6e 0x12ca5b1c4fd0946 0x15c449b8afb03ae))) (q (q (w 0x13f4287858b0ade 0x31a60c08c6883af 0x18542598b5f1691 0x143c2c289370aee) (w 0x13c4512461589fa 0x323e3048c28944b 0x324620581450935 0xba2649c0bd191d)) (q (w 0x30dc2fd42e9852e 0x56412445fb8a3a 0x3f621080fc986f 0x18a2028c0510345) (w 0x161c35444218b2a 0x1aa627088528c53 0x119a429c1c91301 0x13945d4446787b2))))) (q (q (q (q (w 0x1b962cd86e49303 0x135a5d4c27d18e5 0x9c452044d784ee 0x313e2b28c4e9483) (w 0x29aa5b2c4fd16c9 0x6245b44a6b8b1e 0x2256270889496d3 0x1502617c093185d)) (q (w 0x57c1b245418892 0x2dae26f8b6a86cb 0x2b92630c2df18c1 0x31ce13d8ae58b26) (w 0x325617280a30ffd 0x2d96516857116c9 0x253a54bc50f152d 0x171463b494f8236))) (q (q (w 0xb4e16985dd0bbe 0xd9250cc2831431 0x1cfa1b2c8490c86 0x277c261473f824e) (w 0x31de09980d28987 0x224a430c8610c35 0x240605c89010abe 0x187e02c813d0c3d)) (q (w 0x27ea64bc5910629 0x27ee25184f30a72 0x267c2e281db000d 0x215c1728b590bbe) (w 0x16144f840078892 0x2d6617d85ee933f 0x222c5dc8c690bdd 0x1bcc3e787b308b6)))) (q (q (q (w 0x31a61c583489117 0x168a55dc20b1575 0x25bc0e04be797ce 0x1e424b7c58d110a) (w 0x1cf264cc4e909c6 0x2e745c94c9b89d2 0x6fe0df853115e6 0x2e4e2bb85690bb9)) (q (w 0x214a5cec2b30065 0xd9c2444c9d854a 0x184e0af861286cf 0x59411d4c9f80be) (w 0x2b9a11dcbfd049e 0x20125b1c50f16c6 0x14ec3f148059726 0x3286298855297fb))) (q (q (w 0x13bc651c99501b1 0x7ec19f4ca580be 0x76c0bf41fb8672 0x31020bfc1ad1716) (w 0x11243a24b8b84fe 0x8bc1ea8ca0994f 0x30a411d4ca185a6 0x272e15389ca8477)) (q (w 0x11941ec85bd0839 0xaac15e8650883b 0x72c1488bd8857b 0x2db452581ed0062) (w 0x19943d98b9704d6 0x1bfc37988cb0c4a 0x2e411b881f0b46 0x72e5ef85a28063))))))) (q (q (q (q (q (q (w 0x12ec0cc80310ebd 0x207c0ce803088cb 0x240a0cec0b9046e 0x1d745ef87630a76) (w 0x1d4402c872118da 0x2db4069811b033a 0x168c37f88cb0c4a 0x12ec2ce84650516)) (q (w 0x1edc35a419d8172 0x8dc3b28c6d0c36 0x14ee5ee861a88cb 0x20342328b8b0ef1) (w 0x49c42e4465833a 0x11943af45bd85f2 0x19bc3118bf688cb 0x2b943b58a510eb6))) (q (q (w 0x1c86232819d050a 0xc141f583db14d9 0x8dc135818508b6 0x1d6e0ce87788ea3) (w 0x319a3aecbf70ea9 0x14ec3be8bfd076e 0x186c3db8b9705de 0x1d6c2c9819d101a)) (q (w 0x14ee232875d0e42 0x1c864068b630f11 0x19323aecb630f2d 0xa440ac815d069e) (w 0x28ec228824b049a 0x7b439087510eba 0x2e245cb826b05de 0x186c41787b70f66)))) (q (q (q (w 0x2e43aa8bf70c3a 0x8dc232819d101a 0x6763af853b0eb6 0x222a126cc3d0b45) (w 0x116c37987cf0f5e 0x9ac01d83ee869f 0x67439b403b8186 0x7ee0a581fa833b)) (q (w 0x1de2232c0b91615 0x56431a453b849a 0xb7c0fd415982be 0x14ec0e5876083f7) (w 0x14ee09e8a9a8397 0x328433787250c46 0x18d63b282851582 0x18d416f814b1009))) (q (q (w 0x1d143b98ca705a6 0x18d4240840c8c6b 0xf945408ae509ee 0x24c0e585930b0a) (w 0x72e3af80b9033a 0x2c020acc23702b1 0x24fc37982ef08a2 0x1df42d185c1164a)) (q (w 0x7b431d46358ef2 0x18d60e586348e43 0x1d461ba837708f9 0x209415185bd0ec9) (w 0x1d6e2e085851846 0x1d94619844317f9 0xf945cb86b505de 0xd9c2f1475d846e))))) (q (q (q (q (w 0x188c35687f301ae 0x4a422e875d0cde 0x1d1405a875b0ee6 0x67404981cb0efa) (w 0x67631a85930b0a 0xf641f541cb8ebe 0x17fc30c809886cf 0xc2c0c1888e8133)) (q (w 0x72e0e5873687d7 0x11ac06088dd14b1 0x18d606189768c33 0x1d6e04780970c11) (w 0xaf23aec2830b5d 0x162c51242bd8eb6 0x1de4126877c8eb7 0x2cf41bd424d8ebe))) (q (q (w 0xa8c159838f194e 0x1d8e3fb8bc88ec3 0x1fde2c2840b1501 0x9360e58773049a) (w 0x292a402c2371791 0xf5a40fc0d30cba 0x21762a98825957a 0x3045cb8a530cdd)) (q (w 0x24be060892e9117 0xc3406088b30f95 0xd0e1e1834292ef 0x8dc06088b30d69) (w 0x232c3d98afe9167 0x28ee2d286ff0de6 0x13042d24a5389d6 0x29663db8be48983)))) (q (q (q (w 0x29b616e87ad1675 0x16445368b530f59 0x145c0e985509537 0x2af613f8c7083a7) (w 0x222a46ac1bb11a9 0x247c5e44aff861a 0x23ca48fc2370d8e 0x2952367c88d0d9e)) (q (w 0x8dc1598093106a 0x9ac2ae84c2906b 0x24042b084c39126 0x24064ef895e9127) (w 0x311a127ca6f049d 0xb36166895111d2 0x28ea52ac471127d 0x61c4464a3b8182))) (q (q (w 0x28ee2288a3a94df 0x13b40b083450959 0x2cee05c881e9617 0x310c6188ad30381) (w 0x13fc28785770b8a 0x25de235897695a7 0x61c1a680b91125 0x239c1778c2c9127)) (q (w 0x239e05c86f3177a 0x2a523f8c7f1172d 0x1f6c4058ae70aee 0x1f6e27e850f1412) (w 0x61c53786d50d55 0x2a5622883ee8d57 0x247e36c8665123d 0x11dc5784b5394de)))))) (q (q (q (q (q (w 0x1ad42b083ec95e3 0xd2c5dd4b638182 0x186c26987b70f66 0x2e445380d70302) (w 0x319c171896e96db 0x224a171c52f0a62 0x9f4610489389ce 0x239c3d98a9492df)) (q (w 0xdea473c0b90de6 0xbbc5944a958a2a 0x2645fd8c009653 0x2e408e80d69777) (w 0xf0c218848a97bb 0x2f96106832897bf 0x3043e286b710b1 0x1ae443946b7861a))) (q (q (w 0xbfc5f247c594b2 0xb7416c8afa90b3 0x143c504880b0aee 0x121c17787ea90e7) (w 0x8840e047eb866e 0x2bee09184868443 0x10ea5f2c1870981 0x7740e0443b8ce6)) (q (w 0x19ce08d833c83bb 0x2542187c30f0bdd 0x1ec19f833d040a 0x2f45f54205829a) (w 0x2e0e5c1869a8bdf 0x1d2a5f5c2f10c91 0x138c3ce4bf789d2 0x26f64de84c497f7)))) (q (q (q (w 0x272a5fec0b91581 0x11ac35b4c018122 0x26d604989b48d6f 0x2c624b6c96d07d9) (w 0x17bc4fc4b198566 0xbc460b864d0c12 0x11ac06088dc9843 0x2be1ed80ae91bb)) (q (w 0xc921edc451125d 0x22643044c3185fe 0x271437940918122 0x271604080989133) (w 0x2f225a9c56f16a5 0x2842619cb89057a 0x195c10a4a119536 0x4ec0a0871e8caf))) (q (q (w 0xd5427b89f09537 0x30f620289f086ab 0xfe24a9c52f12a5 0xb0435d4c478ad6) (w 0x60c5ea4c6d8866 0x1a5c216809897ab 0x3bc325442d8c0a 0x134438884ce98e3)) (q (w 0x249e0ff89268e23 0x21414c810901f1 0xfec00483609943 0x2614c8ca101f2) (w 0x2b6207cc04706c1 0x2600485dd0aca 0x17742b289d915bd 0x12541ef884f0212))))) (q (q (q (q (w 0x3d621f85c301ea 0x166c56f80470191 0xde41ef884f0012 0x10fc24a814b0b86) (w 0x124c24a83d502aa 0x2b8a064c0f5087e 0x1774406880f0e12 0x282456f877d1942)) (q (w 0x166c49f87450eca 0x32452681450012 0x170c1bc83df109e 0x2621f84950236) (w 0x2c64064c95b0ef9 0x3d62b2880f0dde 0x1a1c07a8c2b0bb9 0x2824384859f0dfe))) (q (q (w 0x29340a287450eca 0x3d621f84950b86 0x2d402d8709132d 0x1cdc39287711412) (w 0x3d41ea843f0b86 0x10fc24a811b0926 0x15242d440f58012 0xfc2084c5d90926)) (q (w 0x18b4308871b0f5e 0x3041a681150c56 0x1ddc076830d08d6 0x16442c984250efa) (w 0x1dc43bc81090ae6 0x170c00480f5101a 0x2621f84950236 0x1a4406b861706d9)))) (q (q (q (w 0x3b637f86fd0c4a 0x182a07ac93f0eed 0x23c41b980ab0162 0x3b41e083c501ae) (w 0x1cdc092840f00b6 0x16742d286ff0c4a 0x208c3af80090826 0x108c39285c3087e)) (q (w 0x1be406486f081db 0x177415182df0eca 0x10fc07684250ad6 0x1cdc39281250b86) (w 0x166439987708193 0x1a1c46586f90efa 0xa8c16f86ff0eca 0x3242b285dd0b4a))) (q (q (w 0x208c39b8725024a 0x10fc62c85c3087e 0x137450487748193 0x426504870881db) (w 0x3262e1843f0192 0x30ba08ac11b16cd 0x1d7c3a2877701da 0x170c3b881cb0e6e)) (q (w 0x1bc20aac0c9087e 0x30543bb80ed05f2 0x221408a892d0efa 0x20643b2859d0e6e) (w 0x5544d885dd0546 0x1dc42e1843f0b9a 0xc044b5877c81db 0x45608486f105de)))))))) (q (q (q (q (q (q (q (w 0xa8c159880f0bb9 0x54c52d4115822a 0x24c651805b0e4a 0x4543b288190ebe) (w 0xf5439241158212 0x45408d8131092e 0x32407687370e8a 0x1df2064c43f0b86)) (q (w 0x1dc436287cb169a 0x1d52076c75f080e 0x1df4181896f02b2 0x101c3b886c50f96) (w 0x1d140f18097011e 0xb7c4a886e30492 0x3b42b285dd0546 0x1bfc4658665046e))) (q (q (w 0x1d9440c875f0b3e 0x3242e1843f0212 0x25b407a40ed8012 0x186406082f90efa) (w 0x1bfc37988cb0f66 0x170c21f81090b4e 0x2406484070ee2 0x49439140c981da)) (q (w 0xb7450940ed824e 0x42602d872481eb 0x2e9a08ac3330bbd 0x13ac3c0405980b2) (w 0x13620aac7570f0a 0x5662cd83f90afa 0xdea14cc59910f5 0x111420381511242)))) (q (q (q (w 0x283c5c842dd887e 0xcce24a846f167a 0x283a1e0c58514f1 0xf1624a8b3d08de) (w 0x101c0a882dd0665 0xcce1e78b9085bb 0x221fdc0c50015 0x1594623400988de)) (q (w 0x14e41ab8af48827 0x10961608acc8847 0x10fe06b800f01a5 0x4fc10782b90c81) (w 0x1ee0a9807a892f 0x164c25184f3099d 0x301c0248ba08a93 0x182e15f8c368ae7))) (q (q (w 0xdca30bc4f918c9 0x290c4c446198852 0x220a315c9570b46 0x10fc06b823d005e) (w 0x1894315826904da 0x168c37f88cb12c6 0x18b63f08974805f 0x19062ba858107f1)) (q (w 0x12da377cae50ef5 0xb2c3a244b789e6 0x117421987f48e47 0x181c0d247338242) (w 0xce2303c21300ba 0x2afa3d7c14b0596 0x8dc3f847e1880a 0x1ecc3e883ec8fe3))))) (q (q (q (q (w 0x31dc30e861b105e 0xad440e43ed8126 0x20761388b748fa3 0x1d5a411c5210a9d) (w 0x277c537484f806a 0x143c3ad48839746 0x24b620384988eb7 0x1f7e2db87df0bd5)) (q (w 0xd824adc281157d 0x11d4496496d875a 0x25d63f98ad0925b 0xd9632d83650cc1) (w 0x27221d9c3b306bd 0x11a330c237056a 0x303c2e8498988de 0xa108c2c30422))) (q (q (w 0x23d45e449b1811a 0x122a47ac82f0f7e 0x254a4ecc3c3085e 0x61c4dc4a1386ae) (w 0x61c28f4a79846e 0x227e27e889e959b 0x130a568c2b51145 0x35a261c187069a)) (q (w 0x2186027818b10c2 0x24c40380b3175d 0x282e505880695b3 0x23ca4d4c05f1351) (w 0x242a3e1c05f0f86 0x26d2485c59b06ae 0x72442149b5826a 0x2dc4cb4b19839e)))) (q (q (q (w 0xab45ea404f809e 0x182c0468095167b 0x199413588071112 0x1f425a6c2371196) (w 0x245447447d1846e 0x61c591826a922b 0x41a5bac23716cf 0x2e462c5875b18ba)) (q (w 0x12da5d3c46f15bd 0xfa225bc5870946 0x8b40d64baf8812 0x61c4254c0f84e2) (w 0x212e270849f0d52 0xd9611b83651791 0x152260ac5851905 0x132625186370992))) (q (q (w 0x8dc09980931149 0x221c1d585ea985f 0x23c01b87cf085a 0x272421a867f0026) (w 0x1c1c1938ad1114a 0x30bc2db823710de 0x29f2216c2bb05f6 0x3141ff44358256)) (q (w 0x1d6104807487ff 0x306a104c2970635 0x31c1fd4297829e 0xfee30184d88637) (w 0x1d72301c4090509 0x25b424c47078812 0x236e08e88da8ebb 0x31ba61bc1271041)))))) (q (q (q (q (q (w 0x13f44f84c4784fe 0x161c54349f18b0e 0x31662028a878b2a 0x1aea333c6670c01) (w 0x24ec50f4c5d88a2 0xb2c19d493b8b22 0x31be11e8bd498cb 0x23860a188e118e9)) (q (w 0xeca51ac5871469 0x128c2a484d10092 0x22ea1d9c59309e6 0x152626784d10092) (w 0x87e10f89511909 0x284a043c245010d 0x2b0c1b048bb8b36 0xee403a407980f2))) (q (q (w 0x301c2b9835e80eb 0x25462db841a8773 0xec41d687c10f61 0x168c52388988763) (w 0x27e244cc30d0166 0x118c5ac40398072 0x166436683b693f3 0x291e2318b409427)) (q (w 0x260a44cc4631131 0x11ec14c49838462 0x13c445d45338a66 0x2b0e17c8bec9177) (w 0x2d0622f83bf0909 0x1f3c2e782c513d5 0x1bd437982910f7e 0x16dc2cf89331256)))) (q (q (q (w 0x2d662cc8958858b 0x1a5a533c35d14cd 0x116c29287a717ae 0x2fb622b881097af) (w 0xdea4c7c463131d 0xba641c46f08e6 0x2c0c2fb4c85838e 0x118434b4b038b82)) (q (w 0x2ae05580b10c0a 0x310a058c5b718d9 0xd2227ac4a309ea 0x26c2011c023072a) (w 0x24c3a34395812a 0x4ec58749b18e72 0xdd41d68822961f 0x6fe10d89d7037e))) (q (q (w 0xd141ec89a517ad 0x12a425687a707de 0x1c5c36486110da6 0xd3424f845b0e2a) (w 0x421d6c4df097e 0xdc1ec8bd7068a 0x1e9c5b583ef0952 0xd341d684df111a)) (q (w 0x184438a86c908b6 0x127c38b86d30d1e 0x1403181d08023 0x19c441c85691222) (w 0x74627d84090b26 0xdc621e83710871 0x1d121d6c3e30b95 0x28721f1c7650576))))) (q (q (q (q (w 0x1bdc5da44398b1e 0x4ac393443d8b46 0xeac20a8874895b 0xc942f685eb03d6) (w 0x1bcc3e786ff0d0e 0x226c2db89fd0712 0x172e37a87bf056a 0x17540f383831021)) (q (w 0x28f433b832b064e 0x19c635b877c8bdb 0x143c0838b610eb5 0x13440c882e08d1f) (w 0x2cac6278a5d05d6 0x9dc251858f02e2 0xe243f342eb89f2 0x16dc49585d1172a))) (q (q (w 0x1a1c2db85d3082a 0x1f3c37a87bf0dfe 0x24cc1d585a10de6 0x13cc26446d38fbe) (w 0x12242148b848993 0x9aa37bcb81090e 0x17420c6c269031a 0x1c5615c83250392)) (q (w 0x1f9e3d481f513d5 0x2a02411c5851715 0x16545d749118b0a 0x132625d84c8934b) (w 0x24b2409c2751025 0x13c44a9492d82a2 0x26261ef898892a7 0xffa44fc587113d)))) (q (q (q (w 0x11ec1d843ff87c2 0x7ee22481fa8763 0x185a3edc5870fb5 0x13944de46178ade) (w 0x275e2c28a10937b 0x26a2508c50f1721 0x162c54b49a989ce 0x187e109861e943b)) (q (w 0x18aa1c0c3810d65 0xaec399462b85ee 0x130e27384c28577 0x1e6a359c0b710c1) (w 0x2334607473389c6 0x128c21c8171166a 0x13440fc871090c3 0x171c52a454f8a9e))) (q (q (w 0x49c15c802e919b 0x22f40fc84d0805f 0xeea0fcc5970aee 0x5c462543bb8796) (w 0x22f6251858f1572 0x6d252ac11b17b5 0xbac259801f0a86 0x163c55c8171117a)) (q (w 0x7e13b88610946 0xafc4a481cd1111 0x1bd43df86ff0cca 0x150e2818ac885d7) (w 0x21862dc84150ba5 0x2a9a45ec3cb06f5 0x2f1a2d8c5b10ff6 0x1b7c32a842f0786))))))) (q (q (q (q (q (q (w 0x2cbc38687f30a52 0x116c38287cf0fce 0x71425543d987b2 0x1f9e4c5819e8cab) (w 0x24640fa83a30dcd 0x1fee49989eb090a 0x9a2200c2c10801 0x302a149c2930522)) (q (w 0xd6c4a9498b814a 0x164c251889f06f6 0x5c4634854e86b7 0x2894251859b02f2) (w 0x153e2c784f1020e 0x16ba44fc13714f9 0x11041e645af84f2 0x254e0a484490936))) (q (q (w 0xdec52ec4730e25 0x271e18089c694fb 0x27aa1d3c3a717e5 0x168a1d1c3a30742) (w 0x9ec2d642eb85d6 0x12541c6849893d7 0x3e607c8412892b 0x31e24fdc9fb0771)) (q (w 0x21243da45458a8a 0x1ed637f86f31196 0x2a5e2728187166e 0x66e46586870335) (w 0xcf244ac1871129 0x27a255cc22d04fa 0x27dc610435f86be 0x24ee296893a966b)))) (q (q (q (w 0x30fa510c6b91441 0x109c3e24b6184fe 0x222415e88068f8b 0x21164228434857b) (w 0x279a34dc11b0d35 0x15ac58e49e78ace 0x2dae1398904963b 0x211a422c2f91089)) (q (w 0xe642904b85861a 0x2f044a441e183c2 0xe663df86c90a12 0x121c49581010589) (w 0x1fcc4208429083a 0x2fe2080c45b0dfa 0x8f44e442c58b6e 0x21e4134441d8552))) (q (q (w 0x2fe2420c7b70f66 0x8ac11048798e3a 0x3e62b580f88443 0xc0409784631461) (w 0xff24a4c5b70457 0x2fd2547c595151e 0x1a0615c820f0d02 0x281256ac2fb15a9)) (q (w 0x17b42454a058282 0xd4e21f83528bdb 0x10bc24283830b9d 0x2d405783529723) (w 0x2be22e81290bc6 0x9b21a9c45b1559 0x61c27289870d96 0x178e37f88cb05f6))))) (q (q (q (q (w 0xbe55480b3005d 0x265a0cbc03f032d 0x245202dc05b024a 0x2ffc5558125843e) (w 0x544139858d05b2 0xb642c681248d97 0x202c0124125845a 0x12240e38be2804b)) (q (w 0x25fc42689791702 0x1f3c3f98b1713f2 0x1bfc37986fd0d0e 0x71e180812f12ae) (w 0x60c46586470fcd 0xb3616685da8b1b 0x1d7a2edcb6b0ebd 0x290c59b47e791a6))) (q (q (w 0x11c406448d391c6 0x11c616c875e8193 0xba1c2c3851191 0xbe2d186ff0d0e) (w 0x10e625184f10871 0x16fc11e83050c95 0x2ec05f80988c97 0x2b4445289c90026)) (q (w 0x210a04cc2f9046e 0x66c44448a5827e 0x8fc637419b8cca 0xb64092833e9193) (w 0x25fe3db8a82922b 0x13224c3c6b70ee1 0x2a1c3ba49978a5a 0x274454149f98ee2)))) (q (q (q (w 0x24c4d9840093a3 0x1dda4d9c0b3046e 0x8dc0ce80b916ce 0x91c3aa87710eea) (w 0x2a1e62a877c9487 0x149c0c48b6903ed 0x2d320f7c30b03de 0x19ac3d541f782be)) (q (w 0x7b40dc466b9506 0xa4e13582690526 0x2ab62cc847915bd 0x1ea56fcb8f0ebd) (w 0x2e443fd407b8462 0x4043df87cf0fe6 0xabc37a86f30dfa 0x16dc495859f0586))) (q (q (w 0x5d44c541018866 0xabe219874482eb 0xb0e3be898f0e6d 0x13d430b868f1411) (w 0x185e34787da89eb 0x185a3edc5490aa5 0xeb41bd46178b0e 0x1fee2028008875b)) (q (w 0x16c21a3c34706f5 0x16dc45545b1856a 0xf461e8849a9317 0x1dea4c7c2b90ca5) (w 0xb6615182d913b6 0xfba4edc0350ebd 0x181a58bc7170c22 0x15dc5d846078602)))))) (q (q (q (q (q (w 0x134a5a6ca910a5a 0x31025b3c52f06ae 0x1d7c2c48b6b84f2 0x2ebe2c98838972b) (w 0x18a25e0c5891501 0x10146234bc78812 0x2e4c0c88c4497af 0x16be2c485ae97b7)) (q (w 0xd9a5d7c4f3175d 0x2e463b436788a6 0x235646a889088a7 0x10725f1c2b51495) (w 0x2964510441d85e2 0x4d43918c1e9443 0x9fc54947238236 0x4bc15d809897e7))) (q (q (w 0x1cc4177875f056a 0x1674549893b1072 0xaee27d81990b26 0x262019c0330ef9) (w 0x2fe204cc2b5025e 0x6043e784d10a46 0x16dc44d88670e0a 0x20e614187368e63)) (q (w 0x7443b981810905 0x1cdc51a85b31432 0x1df2241c4fb1072 0x120e41c84831526) (w 0x314c0dd8531037d 0x116c587882b0e8a 0x20e415d877d0b6e 0x2e1c1f285890b9a)))) (q (q (q (w 0x1cdc26687730b5e 0x13ec2c984830ebe 0x13ec2e68737003e 0x20e437784830ebe) (w 0x6fe5888908803f 0x6040df81d11235 0x1c5c465861104de 0x1eac060830d0e3a)) (q (w 0x1dc45f9877d08b6 0x1dcc411877b1072 0x13ec00f876514fe 0x6fe3af82370e6e) (w 0x193c0058aef1755 0x102438388710ad2 0x2a7400541d189f6 0x205405381910432))) (q (q (w 0x162405182d718a6 0x13ec0a181d1037e 0x7c3b287371072 0x29e2c985428147) (w 0x12742b18b4107b1 0x1fcc5978523143e 0x1c14385870d0f9e 0x29c3af823710ca)) (q (w 0x1dc45f9877d0b6e 0x28c15787450976 0x29fc3b988230ef6 0x1cdc27d801f0eca) (w 0x28e204891a803f 0x7e41c8737003e 0x1df2053c2f91391 0x60437241bf86aa))))) (q (q (q (q (w 0x74656088970152 0x164c3ed848f0765 0x18a451a84f30946 0x1dcc53f87368577) (w 0x9b21ecc4f70767 0x1df2241c2691192 0x14e4530448f861a 0x158e2c489ea899b)) (q (w 0x123e24782ef1699 0x6dc10687630a15 0xeac33a88750db6 0x221c2f584150712) (w 0x1c3c38e889b0ba2 0xad411b85b70336 0x1fdc3bd81bf082b 0x1dcc20584bb091e))) (q (q (w 0x123e00f87550e6e 0x123c285cbc10ebd 0x123e39b87730816 0x15262a488fb0e21) (w 0xf661ec848f0ec9 0x19942c686351865 0x123e0af82371196 0x28c22d7c2bf1679)) (q (w 0x1746231830d0246 0x28e3b882810145 0xa042f5ca930ce1 0x307447f40a38146) (w 0x28c3b246119206 0xf944fd86708147 0x2e4c2658c448c53 0x161416f88c705a6)))) (q (q (q (w 0x1cda265c4f70b26 0x4bc1ec40a38146 0xef445a46358146 0x14b44ee87511442) (w 0x28c1ec85cd0902 0x1ce433884f70e72 0x18a439e464f894e 0x1052314c7390c9e)) (q (w 0x29d43af441585f6 0x1d7c13d85ea8c9f 0x4bc13dc0c10cc2 0x18a405183d905f2) (w 0x164c1f48b870bd7 0x17ac3c084f30c52 0x2a4420a877c8db7 0x1b6c3af84158976))) (q (q (w 0x17ac3ab87810946 0xfa22f5c0a3003e 0xfa627b8593170e 0x1b6e11b815f15a1) (w 0xbe409783e90ebe 0x1d5c2f5862907b2 0x1df21f4c0a3003e 0xbbc17d85eb9276)) (q (w 0x13dc05183d90dcb 0x18a413d80a28ddf 0xf6409786ef07d2 0x269439b427b8146) (w 0x2a4a1f4c4f704f6 0xc7400f83550c06 0xad4019827b0146 0x28c1ec83e90ebe)))))))))) (q (q (q (q (q (q (w 0xcc50e87408067 0x28d414284f30946 0x9ee051831d003e 0x9ec2e185c50a79) (w 0xa1459083d91466 0x28c18e801f146a 0x128c27980330e82 0x289c1288b5e84f7)) (q (w 0xa1413d851b03b2 0x28c18e801f146a 0x13cc25180330e82 0x28cc3ba41d98e7a) (w 0x2b9a13dc3d90a5e 0x146c513839118e6 0xcc00f877b06f6 0x9ee3ba827b03b2))) (q (q (w 0x1dec1a4850f144d 0x7c2c9835f000a 0x9ec1bb83790066 0x2f1c3ba84f30946) (w 0x1dea0ecc1d90eea 0x2e1c13dc9110066 0xdde4358ae486bf 0x1dea1afc6b706bd)) (q (w 0x1f8a1bbc03306ee 0x18d445182a30f8a 0xddc11b815f0dde 0x1d540ec80a307b2) (w 0xcc3bd8585003e 0x9ec5c3835f0efa 0xce427877e803f 0x28e09980070e89)))) (q (q (q (w 0x12da0a4c14907a1 0x2a120ecc179068e 0xd7e312827b8166 0x261c3be43778e3a) (w 0xf662518a9107a3 0x132426881811161 0x17c27984a30b26 0x10143af8baf0eb2)) (q (w 0x2fe21f4c01f0a16 0x2a443be85b706ee 0x128c3bd83e90a46 0x1d7c5d7875900be) (w 0x185c00f850b080a 0xf642028baf0ece 0x229a1bbc50b0ebe 0x10143b943d99666))) (q (q (w 0x7a25bc50b07d3 0x2be2264c50b1662 0x2d343be451b8302 0xf2229ec2ef05f6) (w 0xda45e9869f06fe 0x8f43e383450c92 0x120c0c1855b0abe 0x1dec29e826d04d2)) (q (w 0x35c5e880890146 0x1a34353853b01aa 0x1d7c334861d0c7e 0x13b40cc87710172) (w 0x7c3b9805f0eea 0x1df42918878868b 0x9a454885491196 0x164c2af8557093a))))) (q (q (q (q (w 0xb121b4c53d09ee 0x14b4465877d0e3a 0x14242a584830a46 0xb1629e84f70a0a) (w 0x120c337862304f5 0x2c2c16284ab02b6 0x13b40cc85cd06d2 0x1c941ea805f0eea)) (q (w 0x7c05c853d0c3e 0x4cc42b874484f7 0xb8c3ed8b6d0aee 0x1c941ea827b0ef6) (w 0x13dc483853d0c3e 0x2e43af85890b26 0x7c3b9805f0ee2 0x1d5213dc3450d92))) (q (q (w 0x12dc3b2827b16d6 0x9ee3af858906ee 0x21ea162c127114d 0x2c2a1a2c53908f6) (w 0xda613484830abe 0x9ee3af8b1304f5 0xcfc337811b00e1 0x1c6177882d04d2)) (q (w 0x32021bbcb130ebd 0x142c00f837f8196 0x17aa1e4c27b0902 0x274c3b6449d89ee) (w 0x604263820b139e 0xdec48483930716 0x22ec1bb835d06b6 0x162412088c50a46)))) (q (q (q (w 0x142c00f80cb081a 0x1d7c21c81c10902 0x128c13d8a330a62 0xa7c04f435b8b26) (w 0x27a41f983f70016 0x90446281d906b6 0x13dc2c485930382 0x22ec3af84390946)) (q (w 0x142c00f80cb081a 0x9ec51985310902 0x76601a8754813f 0x7c13d875f013e) (w 0x185c0ec409f8792 0xf2413d875f013e 0x2e5413d849d003e 0xd2c22883fa813f))) (q (q (w 0x6044208b0103b3 0x2e445688a70c36 0x82c3fe429f80be 0xdec0c0887f0166) (w 0xfd423c847b15f2 0x1d4c09f837f0066 0xbbc240850b0ebe 0xddc00f8b95013e)) (q (w 0x14b42f2899709ee 0xa7a019c27b13ba 0x14b401980350252 0x1d7c2c985e5132e) (w 0x7c04f82ef04f6 0xce1bb809f062e 0x27e13d84810991 0x1c7434383e3064d)))))) (q (q (q (q (q (w 0xbec46c85b717f2 0x265c3be429f8ef6 0xddc019829f062f 0x9ec5198523003e) (w 0x27c1f280350c2e 0x1d9413d875f003e 0xce5ca875506ee 0x30ba01ac1350c25)) (q (w 0x2f6c142409f8566 0x164c27b8ae505a6 0xcc123801f0196 0x6743b8427b8b0a) (w 0x7c0658033048e 0xa7e0598834833b 0xd6e2c284f50c2d 0x17c479897f0c79))) (q (q (w 0x9ec21382c286ef 0x21bc04f82a30e8a 0x1dcc09f85e5046e 0x19bc3f982fb080a) (w 0x1d544118765112e 0x32c1ad877506ee 0xb0e019819d003e 0x1d141738c8904f5)) (q (w 0x7c3b282fb013e 0x2d9c01984050ee6 0x67427b82c30302 0x9ee17384ca813f) (w 0x9ec56f80350e89 0x27c411875500be 0x13dc161818116ce 0x8dc12387730eea)))) (q (q (q (w 0x674202801f0066 0x19744c8403586b6 0x1d9204fc05511e2 0x327c3aa8823053e) (w 0xb9c56f8745026a 0xd1400f8237048e 0x1dcc2c980350efa 0x6741ad8775080a)) (q (w 0x11e454a427b8066 0x9ec3e68b030587 0x67401a877d068a 0x27a01ac5850b26) (w 0x6143e1409f812a 0x334135419d816e 0x18f441787b71712 0x17c11b88f30c7e))) (q (q (w 0x9ee63f8b88819b 0x35a1a2c8eb148d 0xd4488435b8212 0x318c12283ac806b) (w 0x1dfc235866a848b 0x254029827a86ef 0x4d44d9803280a7 0x4d601a877b003e)) (q (w 0x198c311809316b9 0x8dc01a877b0802 0x31da1bfc01f0066 0x1d545eb87650166) (w 0xdfc3b9877100be 0x100433186230126 0x8dc01a81350ef6 0x1dea049c01f0066))))) (q (q (q (q (w 0x262c3be4135806a 0x12cc2828a910a7a 0xcc15a813f02e6 0x7c27984a30b0e) (w 0x144c288824482e7 0x161c2c984a31176 0x9164a2800b09e6 0x12cc0ab82f91145)) (q (w 0x4fc11b8173048a 0xcc3b282b5003e 0x13cc2518587026a 0x5cc20a875482e7) (w 0x1d9409a80330946 0x23424b82f282e7 0x327c0af86db033a 0x4fc04f805f09da))) (q (q (w 0x27d400f409f846e 0x19fc3db8033046e 0x676019801f15d2 0x1d540ce84fb0dc9) (w 0xcc00f8775013e 0x27e09a876502e6 0x16ba0b9c05f04f5 0x4a40b987c3011a)) (q (w 0x20120b9c2370166 0x5ce30e8173105e 0xcc09a89d10ef9 0x2fcc3aa419d803e) (w 0x5cc456419d833a 0x8dc059812900a6 0xcc3ba819d00a7 0xc5a0b9c01f026a)))) (q (w 0x5cc09a803313a2 0xdea04fc09f003e 0x2c9c2b5890b1246 0x1d14202814b0882) (w 0x1738ee6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,216055242866692),(3,76472970819332340091953300),(4,1139534415481471191),(8,115759333264102050753159255),(12,7674638256168252850309),(15,16711999512),(16,17046446175),(17,1613965),(18,9335043396581497151656),(23,563016478237376537),(24,36573769570975876607320084),(25,16711999540),(26,16980582631),(28,108210298305266003730644999),(29,12618969113984703545351),(30,999917878961578119),(33,13825794191),(35,9076798002144061571207),(38,1261030437799796743),(39,544992731664162823),(40,10920940892388331929607),(41,4612140935319623376921),(44,1261030437330010129),(45,544992731194376209),(50,65288783476248604302254213),(55,62871706577752443885592712),(56,32071499804067069513915323426053210120),(58,16040190086),(59,6494006103054195196039),(60,631423777459952433327488295118),(61,8301971688004395319432),(62,7563957791726800871560),(67,7748474768760792842387),(72,122414069556793613960232966),(73,136904700510237),(76,4612122903328927744024),(79,136904701567073),(81,5132014198390542582027688131960857),(83,292766964483620886),(85,871539107428789592719733481476),(87,846835615479039309905115316249),(88,38388006895683748143300637),(100,1148557008301678713),(102,3726481016212118839321),(114,67103352950413652806238343),(118,105562780213273),(122,139102986444973),(123,9039904516195933970589),(124,74357977846845786507894990),(126,122608030015634),(128,21104030033898921098614673870168686621),(129,6247229764068414440926157362839558),(130,11806335077677747380245),(131,1099008066954502340),(132,9663881225),(134,1144020420103487504),(138,9335115471768325136545),(146,1139516820946329777),(154,16711999612),(156,4612231011163414175761),(164,8302025743848334139537),(170,9150611998933997396054),(172,71939609662750368669941926),(177,11363649248705133297709),(180,6004316231099598000573751083728900),(185,9187518998431732072476),(186,7121289988699245977733),(191,586853704731351957705168593062),(198,93702598165043754723098630),(203,126455515504777),(205,15975173135897138208809),(220,37479061866046405432614940),(223,136904701575294),(227,13909417055256641781825),(229,1139537711398584407),(232,6288121451133903653367543031668789),(233,1139541561568633005),(234,1067459227310989472),(235,9335174033409303806120),(236,77078097870500591034949703),(238,103916332499085),(239,864795044384989340),(240,138554371768461),(247,1052357243690982083009507115055),(249,869298094323605664),(251,130870832114194737724071958),(252,77078282337941882249027756),(253,9335151503314123161757),(254,9408965512751396298927),(258,626460531142294351366656761992),(259,9298203973620308770991),(260,139650796069038),(264,63144333702548070753345090521059696648),(267,2361444477154332344336),(270,7121289991448763277457),(271,139103590424753),(272,12483698833),(275,218254736023556),(277,572024229395660865),(285,1000348642757232654570198564870),(294,9372085527155850346583),(295,1607818055877165076),(299,846777897163456660),(304,9334921797192333394068),(329,767560303418801812444239069206),(330,130870721258093759498174490),(331,1013430876934185105),(332,1148557009174118615),(335,436884901539848217),(336,1540298698834763846),(343,85770296369245),(349,75264413961647174977241248),(350,11363433065476518027270),(353,9408979018604690989262),(354,2398355973651537510408),(357,106115557081245),(358,76473782561670215486791873),(361,1139544860908699805),(364,58337644480887077942820896),(366,1139534415212847257),(368,103915996954781),(369,1139542112868245685),(371,139103053660317),(372,7084410015749225414812),(373,572025880273395757),(374,1135011022027219100),(378,11806488233050628382752),(391,1720444884026638383),(394,9408979023552426016954),(396,77076142303933757819977876),(397,118207768879236),(409,8302025743298578620569),(417,12101532542246559785030),(418,38386973864497125548826646),(419,1031444175261311109),(423,113949818828330340369227838),(425,4686036011202611175489),(426,140204444541144),(428,8191327264457945718919),(429,1261087062648627222),(431,238048629694472),(434,463926290983329833),(435,1540284404982276118),(436,107605835381925346648858646),(439,12101532537847171022856),(440,1567320846489067548),(441,224306412503116),(443,67707741676908660067311641),(448,4575211414528773963804),(450,1711436586065436741),(455,9335065929974206136480),(458,1769943792292634630),(460,126035202730826948493983789),(465,1720444885033164879),(466,108202661339683947062591529),(467,1720444885033148487),(472,1148536666665394383),(473,1121523863516872728),(475,1148557009710866622),(476,1148544913942167758),(477,8781663611061588770958),(480,1139547609352380569),(482,8302025743849005654176),(486,123709689569425),(488,2080982),(492,40878264097695866566059366890449608712),(493,1004369244337135686),(494,1801492083522560018),(497,105563586273341),(500,136903762042976),(501,1396185707030372393),(502,31133049881308641494245398),(511,9076770979995400216723),(521,1103503968993730758),(524,15237452008780970213426),(525,563017031751532604),(526,562985691508899862),(527,1008928926910218396),(528,1139547610023649464),(529,9408884439714182652111),(530,1387177408263856153),(533,12987079838376621506589),(534,4686035980413332357149),(538,1441187619047546897),(539,3542193746400837730332),(540,127008962420909),(541,4575211414528572620828),(542,572025880273846364),(543,1261025489527685125),(544,8302021240249377882269),(553,10330568530181004402708),(560,193520556695584),(562,115465033918153988346748953),(563,188022595969049),(568,139101174472756),(575,628947897160002727845331353750),(577,11437260573068826427396),(583,130870057350962334426013725),(586,1013431976446238880),(592,216060880781411),(596,13134644787616005505101),(598,1008885487811174433),(602,1062977070777794724),(604,767561209891769560786784108550),(607,38388006954236044213231703),(608,4464607518978239414294),(609,463918593730748438),(610,13208364209916567142441),(614,1148544913673674942),(617,1071984270166769830),(619,1139536611954204825),(634,1139544861647347881),(653,1148545463832068135),(655,170427859386390),(665,140204712845519),(667,1062977069368598703),(669,1261043631469543441),(672,77078356066365881487458461),(673,1121531560098963625),(674,75264450864140322426060953),(675,1148553160547639473),(679,8781713155606768705717),(689,1121531561642467481),(697,140203236565127),(710,15975348769684663377956),(727,37781182604447477131264004),(728,4686035992508765741081),(729,136904768684216),(734,391848905736101913),(741,113945944534679554819080245),(744,572024229395660829),(749,1148524018590228532),(751,139104060407996),(753,7647018131244049389835519529590825),(756,14093884496543895789647),(758,517287690242321588260938783469957032673312),(759,218258896773124),(764,140203706269886),(765,9335097462319832858797),(766,9408947493957323702462),(767,213856219611140),(768,170432825442329),(770,218254266122244),(771,314468204448143538285208403985),(772,222652312633348),(773,11363757328498919055401),(774,69827377963105),(775,4685936918815998222377),(776,9408708773487171600529),(778,139104932896956),(780,15053106167432971141196),(784,139101979713693),(785,3514649),(786,3547417),(787,3350811),(789,544971292194111510),(790,1396185711593791535),(791,3547423),(793,3219749),(795,136905774579814),(797,30829305680793252013326340),(800,999917878962077875),(801,3481897),(802,170429872652310),(803,3547433),(804,216057927548972),(805,1878070867628875802),(806,217707194990636),(807,9187325323304106098740),(808,222105241501740),(809,224854020571180),(810,107598382910851810972803117),(811,2140043014223769698320),(815,37783433282875301464260644),(816,4611978786491584479254),(818,3547445),(819,163285999861785),(821,572025878461456409),(824,2080855),(825,869299194036617249),(826,222657145061452),(827,1711436584052072507),(828,13208337187768711561257),(829,3350845),(830,544992186069606422),(832,37783433323410446352719904),(833,19647332235236435579535368),(835,3547457),(836,1787978535861379090),(839,1139544861647347933),(840,3514697),(841,3285359),(842,1878068121400131634),(843,217709342736460),(844,3318109),(845,5940396584468354662448),(846,4686017987456105054240),(848,1134992872366907445),(849,762589200042650530363560067078),(850,309514329740872988338164072470),(852,13134545706772720951337),(853,4685936921015021518889),(854,3514711),(855,170430141284402),(856,1783478785128718412),(857,463898251557543943),(858,170430141308978),(859,1040471),(861,37783433305411993916112928),(862,4464580493531580956704),(863,544988887534764064),(864,69827377684533),(865,194066554028057),(866,170432825843765),(867,486445391383273513),(868,3416421),(869,1139534413736353945),(870,1148557008569901247),(871,31133566489221897969254408),(873,314474553374930043264500744252),(874,3481959),(880,4464580473187864035348),(881,544992733543440404),(883,4095636594410358423596),(884,8449437547607555735699),(885,1860053722890649650),(886,36573843258877928787910673),(888,4464580475937247166496),(891,871547570167862391244243435552),(892,4686017987456105152544),(896,544992733879042077),(897,1144039658134380649),(900,15301812329),(905,1013431976714764495),(906,114859759342613973703311405),(912,30829932870091758138081284),(913,631407757495525884431752765465),(920,40878466961410817424020331675230109746),(921,1135033558257049705),(922,1139547611432943800),(927,1116976278525190177),(936,123160269340877),(941,139103724937380),(942,69521536662592224731857030),(944,626465669999509023612203409461),(963,139652338819167),(978,175926223011869),(979,1540287703718486098),(980,1720444885033271358),(981,210015244755038),(982,140200686117036),(983,8301904132363334828189),(984,9408812373322977894598),(985,3383639),(986,13909313462567795212310),(987,3383607),(988,2547993),(989,2287634973514098982932),(990,210015244755041),(991,3416445),(992,140203706269907),(993,30527332484809677464608790),(995,1540282755446104086),(996,170428463489046),(997,170430141284405),(998,1148557009912430812),(999,3383679),(1000,563016478237302820),(1001,126456656355462),(1002,1148557009576886460),(1003,15905816676),(1004,134702322122872),(1006,13208364209916567396422),(1007,4686036011203483729982),(1008,1121520016703291561),(1009,1148557009576755388),(1010,1148557007965921461),(1011,106115557081140),(1012,29319919527919614859722784),(1013,32071438946931713826949519468458115104),(1014,1724931989905735712),(1015,3800484194429417340950),(1016,3210012724991264759828),(1017,3514721),(1018,29319919527907518889558048),(1020,1720444884831944769),(1021,1139547610023682263),(1023,1112492474403037332),(1024,9408978994411810848921),(1025,106115691282558),(1026,1387164214594281513),(1027,169328347742228),(1028,136905774579798),(1029,139103590645948),(1030,16980549752),(1031,16980549684),(1032,3320765255823988736044),(1033,1121520016703365301),(1035,869299194305118377),(1036,1139548159443738805),(1037,3088693),(1038,7121258456904314945672),(1039,2213847997219260776468),(1040,1441221704109391904),(1042,9408848398821059182736),(1043,1441256895997812768),(1044,86321931657268),(1045,84122639171612),(1047,3416373),(1048,139102986543292),(1049,139101979811997),(1051,1148554810553598136),(1053,88520954478656),(1054,8560158546095726952584),(1055,725165861937872960),(1056,1860034479557951510),(1057,544971293066657824),(1058,544992733878886417),(1059,170428463464473),(1060,3383655),(1061,3800484181234002862121),(1062,1720444883154198590),(1064,9335065933273479381197),(1065,4575283464424686755886),(1066,1148554810553467064),(1067,1139548159779184797),(1068,11806488200064071442464),(1069,9334921797191997825177),(1070,631421359682109179315149471888),(1071,4611978786491584528416),(1072,1711436584253612092),(1073,999917878961823879),(1074,14020097521897922011165),(1075,38388006873149807557754918),(1076,136901614051380),(1077,136901613223960),(1078,1396185707835703334),(1081,76473561146694287958220968),(1082,4095636601008770613294),(1083,49186385326458575875424773454640259110),(1085,1148557009711120606),(1086,4686022485557972975654),(1087,130857454641328),(1088,3320765255821304053764),(1089,3800484190579449045033),(1090,139100905971886),(1091,1720444885033271361),(1092,169328817643556),(1093,391847255998701593),(1094,1612345298226176038),(1095,170428463489062),(1096,9298230997419579277484),(1097,56630687637529),(1098,4058747622506614882345),(1099,1396185707835727910),(1100,69827109330969),(1101,1711437685778513980),(1102,572025878662758438),(1103,11806208975237504278545),(1104,869299193499615293),(1106,4464548950739721256985),(1107,2287567419519688425480),(1108,130857454665901),(1109,37783433354935644885319712),(1110,1261030437799796758),(1111,292754868647698440),(1113,423386198426787893),(1115,1540300898461999129),(1116,10920940892388331929625),(1117,127008962699471),(1118,123709689569484),(1119,1585336894333091872),(1120,1071984268556165296),(1121,170430141308966),(1122,74357940935341591244529842),(1125,3547447),(1126,140203236532443),(1127,1711498158918287452),(1128,108210298332288151586324518),(1129,544992183921745945),(1130,76171108330861194515046576),(1131,1139538264443338916),(1132,864776896871931929),(1133,153933574250504),(1134,227057674674241),(1135,9002857885867424759941),(1136,9408708773486836031641),(1137,1396172513494769689),(1138,1720444882952634419),(1139,113950666806587383521787929),(1140,12953534641),(1142,170428664692761),(1143,1148557009711120574),(1146,126035128835757662777286697),(1147,9076870067985173766183),(1148,16712114300),(1150,170428664815654),(1151,7121298997548305088657),(1152,1400679964164792361),(1154,1148524020201070752),(1158,9076811514592278274246),(1159,140204712960220),(1161,257522661627167870579594543126),(1162,1139516820946329760),(1163,8301904129064263073949),(1164,38387490413869084560539692),(1166,210015244755031),(1167,888917421989464634468352827433),(1168,1013428677844263072),(1170,7969822190145161576581),(1171,869295894897680544),(1172,9335043399330276221076),(1173,4686036011203080978492),(1174,9408852905719489896601),(1175,544992735825420358),(1176,8523395679932774531204),(1177,4686036011203080994878),(1178,846777897163235461),(1179,139105000005820),(1180,9076843046387410083975),(1182,1022420481855627428),(1183,140204511650014),(1184,1022418282630906004),(1185,8707800057628622971040),(1187,8449437547608159715461),(1188,572025878663102529),(1189,68916889154720540321357977),(1190,1148553160883183793),(1191,1013430876933709857),(1192,572025880273715260),(1193,9335065929974876971153),(1194,1720444885033402430),(1195,544971293200875552),(1196,1148553159809441964),(1197,1121515067424448665),(1198,1148557009710989502),(1199,1612349146651205673),(1200,1720545490481430553),(1201,170428463259667),(1202,4464580466589988847624),(1203,19932323944),(1204,13208337187768912887849),(1205,1148557008100319422),(1206,126457864577158),(1207,9408979012005607579801),(1208,210015244632161),(1209,1139536614907093149),(1210,1932166842198655008),(1211,69824827408437),(1212,210015244501051),(1213,1711436584052023325),(1214,1720444884831576111),(1216,10921017483819036778504),(1217,869299194304897169),(1218,66526963376153),(1220,9076811514592278274183),(1222,1711436584051941421),(1223,15089999637986056552494),(1225,886471457437845056170932953120),(1226,18858582120),(1228,1148545463832150192),(1229,13134568226422474448964),(1230,1148557009039663285),(1231,1148557009912398040),(1232,881519697280694527872081698848),(1233,140203236507838),(1234,1121523864993964185),(1235,1441220604597854240),(1236,1333122117302255641),(1237,76473671809121789301661864),(1238,10920940888539839766533),(1239,7047228262037322530913),(1240,7895909108658213396501),(1242,36573843402988166981034006),(1243,1035907085978312785),(1244,170427658059801),(1245,1148557009711014095),(1246,544996034964144169),(1247,1148557006153883817),(1248,4021840617514677665836),(1249,1819489987478298665),(1250,1033125767164584837124),(1251,4686022485558174384160),(1252,2398355985747843219478),(1253,1819489987679600669),(1254,38387453479834795660148768),(1256,572025878662783001),(1258,139103590383803),(1259,9408979025203304079544),(1260,1585335794821341216),(1261,8412152194057900466201),(1263,2941239),(1264,1783495277937418316),(1265,945856316234855744563084771390),(1266,9664471121),(1267,1130504673687797908),(1270,9408974512256620175567),(1271,3800322035702082773000),(1272,140204444524760),(1273,886461786031288140784654999584),(1274,170428664791065),(1275,1396172513696170031),(1276,136903693992022),(1277,1148554809681158358),(1278,14020088513050138124341),(1279,131407076188294),(1280,136903627546777),(1281,4464580493531446640672),(1282,1585320401457127441),(1283,9335065910730336477337),(1284,139105000005852),(1285,544992733073539092),(1286,140203236270257),(1287,123709689569486),(1288,1139537714687344809),(1289,9408979014206107541697),(1290,136904567357624),(1291,9408708775686396280992),(1293,7969822190145161560199),(1297,544992733677658150),(1298,1099008066954502308),(1300,9408979023550479794357),(1301,106394253839212728713723936),(1302,136905708314808),(1303,140204444524728),(1304,38387896215219308503482400),(1307,9187523506980571775128),(1308,272378244514564324466885181462),(1309,1004369244337135678),(1310,114859759342597481028755488),(1311,572025880273862718),(1312,9408839382824771821737),(1313,76472970769785596290703385),(1314,2547833),(1316,66524614664214),(1317,169328817643540),(1318,8302034753247350628505),(1319,544992731664162836),(1320,170430141308981),(1321,36573732709031619754008598),(1322,1013431976445321249),(1323,140202632265903),(1324,227055661408321),(1325,1013431976714305681),(1326,1013430876934693071),(1327,3539065),(1329,206716307021865),(1330,544953148775776264),(1331,8523368657784918950023),(1332,1139540463197888669),(1333,8560320680631389823145),(1334,1148557009710751933),(1335,1612345298226176041),(1336,9076770979996205965462),(1337,4685909895569302102041),(1339,170428463489049),(1340,1396172512890789913),(1341,544992735355453493),(1342,8302025744948584440012),(1343,1121523865665151129),(1344,136905574113496),(1345,170432825565209),(1347,1139547610493157502),(1348,175928370536496),(1349,1139547610493419735),(1350,1121530463204942039),(1351,9187523505881194619030),(1352,140204444541154),(1353,140204444541112),(1354,139104127500494),(1355,544992184458616854),(1356,1013430876934635615),(1357,702640713217089569),(1359,1387177408263856148),(1360,25233924137),(1361,1130525566757953671),(1362,11806208975238779346969),(1363,1441221704109490201),(1364,175926223011865),(1365,1139516820744904864),(1366,1148538315999994006),(1367,968373436022988947),(1368,9408852908468806017232),(1369,4464404832802060869649),(1370,1071986467646464175),(1371,8302007728900203028615),(1372,869299193029853337),(1373,1441249196060975164),(1374,1121531562514981033),(1375,136903694680233),(1376,1396185707835727894),(1377,544992736026566716),(1378,38387453493361538668937248),(1379,140204712960188),(1380,1121531562716307637),(1381,1148552610657870031),(1382,1396172512890789910),(1383,8560118009301034106919),(1385,1139548709803647145),(1386,11806488217657465602077),(1387,1148545462288638128),(1388,29139474292761),(1389,8117436686676624883865),(1390,25233924197),(1391,98966515687445),(1392,1139547611433074872),(1393,38387859353240412939878429),(1396,96718677692073663508422681),(1397,1860038328989302806),(1398,99516071190662),(1400,1148557008704381135),(1401,1040432680737775752),(1402,9408911461862038323398),(1403,517280375533267470266346813816649917022214),(1404,1148545463832068262),(1405,1585320401457348637),(1406,544991083806138388),(1407,572004984988868633),(1409,9408979023553902657756),(1410,193520556818449),(1411,15385147558008279416877),(1412,1697904893777821703),(1414,1765472083670319150),(1415,4612235510914549817373),(1418,4612231011161266962461),(1419,1724930340168450070),(1420,544995482657988640),(1421,1148557009576632508),(1422,950360688592978068),(1423,1148554810553204905),(1425,1400676115739484201),(1426,140204712976574),(1428,140195182403647),(1429,9003056068993060470933),(1430,8301904132363334844569),(1434,6287802019076645556862311177797636),(1435,206716307038249),(1436,139103590703292),(1437,3210003713942310035476),(1439,170437120811061),(1441,1945624866401779772),(1442,9335174032858675683481),(1443,65289115463598735545761925),(1444,13691822245),(1445,1139538264174731440),(1446,140204444541118),(1447,1013431976445812881),(1448,869295893890179121),(1449,626472320050238656713551421481),(1450,1148555360644874430),(1451,15101280465),(1452,1148539965200146604),(1453,1139547611432681641),(1456,1148554809546645673),(1457,1540401503775940673),(1458,139104932896952),(1460,13209264929842041069615),(1463,1148541614467260561),(1464,3800484190578643615766),(1465,65289927187903518518485139),(1466,463926290513469462),(1467,9297861653862831333392),(1468,210029673177175),(1469,572025880273813598),(1470,85771571437601),(1471,9408852905719624155286),(1472,1585320401457225760),(1473,584377820704817622978061107232),(1474,170432825540633),(1475,136903760986136),(1477,1121530463137570985),(1478,9408979019155319259326),(1479,85765463941141),(1480,114860939934234693262360653),(1483,1396163717401845785),(1484,9076870068535266394151),(1485,860254056261279797),(1486,572010483352510493),(1487,169334790332452),(1488,140203236565158),(1489,1396172513494868009),(1490,7748194943148349920961368431214636),(1491,9076811514592278274198),(1492,1148524019194241177),(1494,4685936921012739637289),(1496,1148555359906750654),(1497,1860038328989302809),(1498,1711437685778645084),(1499,103374594950228147397926934),(1500,1697926884815781926),(1501,27039163078392112585850225518999891879081376104454),(1502,1697904892972613657),(1503,113945944440104513876533289),(1505,15237582618667923464254),(1506,8227819880554569383974),(1508,11363649245956354228265),(1509,1396220894757855257),(1510,1387177408666705956),(1511,170428463538214),(1513,12101532530699741241369),(1514,2140020493476518051844),(1516,30829748429675369062522886),(1518,1261055726365909000),(1519,1585320400316006429),(1520,69827109388375),(1521,1387177409069359124),(1522,4464607518978239438870),(1523,66526963753025),(1524,544992736026746945),(1525,1769950391912742956),(1526,29319956358351318570876972),(1527,1585388571379105809),(1528,9408965512753544028359),(1530,14020088513049668362285),(1531,1026906485068472348),(1532,1720444884832075841),(1533,1144040757646008425),(1534,11437553330685716373529),(1535,9335065917328211706009),(1536,19647295278696244109811718),(1537,11363487112520941248532),(1538,1720444882952626235),(1539,140203236565190),(1540,9334921800490532733085),(1541,7121289988698641997972),(1542,140204511649982),(1544,1148557009711014109),(1545,1139536614571671721),(1546,139104663568484),(1547,222105711403052),(1548,77077322904563873509220500),(1549,1013430876934242449),(1553,9408979022453115682973),(1554,9408979010356273127603),(1555,1387176309222187044),(1556,1819489987679658030),(1557,851246857006358557),(1558,140202632265839),(1560,11806488200064943915055),(1562,1148547661311639727),(1563,1441221704109391897),(1564,1013398437112283152),(1565,115464222261428487545389103),(1566,9408961008055076266199),(1570,9076843046387410395302),(1572,136904298537113),(1574,6789217066326187810969),(1575,9113736533432499347620),(1576,1720444884026376243),(1579,14093884496541143916583),(1580,136904567431383),(1581,9408979025203170099420),(1582,67402226679026490905428000),(1583,140204511649887),(1584,77077581316609641717039261),(1585,74357498236005666696560809),(1586,7121298993149788815517),(1587,139103322218702),(1589,126455716831366),(1592,126035017979635242799349789),(1594,7121271971552024567961),(1597,1396185710385766425),(1598,1148557008771539137),(1601,123710025162956),(1602,299601136839301775907113607190),(1603,1035933475532513344),(1605,463926291117547561),(1606,4685936921013544984617),(1607,19647295310230786880356356),(1608,9187491979583754051737),(1609,215421214130966398619663515652),(1610,9335164991572211376281),(1611,9408979025201693458618),(1612,126459139006569),(1613,1026904286045216792),(1614,307042075775556673538286297134),(1617,4464580457792821952520),(1618,544958097047887892),(1619,139103322218524)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733371,get4 s2733371 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733371 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbec3988a550cc1 0x2a43b28237056a 0x1144335419d87fa 0x2a042b4856b033a) (w 0xcc00f859309ee 0x5cc01a877b080a 0x27c3b98405037e 0x1982049c7710126)) (q (w 0x47440f409f85f2 0x2b7c3a281738582 0x3343e1419d848e 0x6fe2d88764819b) (w 0x15a45c580cd0ea9 0x134c26787750302 0x1c742f885230576 0x25dc0a588cb0696))) (q (q (w 0x674541830d08d6 0x16dc0df80b907ca 0x24c09a877d0b26 0x1dca066c01f0066) (w 0x27441bb41bf93a2 0x24c1f2801f0066 0x13dc06681350efa 0x2e2c0d388d4819b)) (q (w 0x2a4c1f289fb006a 0xd2c57c85690a5a 0x2e5c33786ad07de 0x11440198b4d05de) (w 0x2e45488577127e 0x33427b801f0126 0xf5c0f08076826b 0x21fc2a6848d075e)))) (q (q (q (w 0x654506832f0aa6 0x2be40ff8135050a 0x19bc35683ef0696 0x24fc1778451172e) (w 0x2a4c2968577169a 0x32c4fd8a9106aa 0xf9401a8033048e 0x7c04980cd0172)) (q (w 0x2fc407c401f89ee 0x11d4019c5670826 0x1de13c875e806b 0x124c24c8145089d) (w 0x1982049c37906ea 0x16142d440cd85f6 0x4d62ca890c81f3 0x1d7a0a4c4470291))) (q (q (w 0xd461e41e185ae 0x9162c8801f080a 0x21ea13ac2750ebd 0x166423d87b1076a) (w 0x40c283869684f3 0x23c04b8b090c0a 0x292c2ea85590b72 0x8dc1608b070836)) (q (w 0x1bd43df86ff0cca 0x48c22e86be84f7 0xe7c15042bb8866 0x1ecc160827b0836) (w 0x16d446742a18de6 0x1f2216bc5f30aa2 0x8c403742f38152 0x114457d406f828e))))) (q (q (q (q (w 0xd5646f875e862f 0x71a02dc0b300b5 0xbe401741c788c6 0xdde1e78850805f) (w 0xdfe29a8ab50be9 0x17042fa81d305d1 0xde423c807885d3 0x90e121875e80f3)) (q (w 0xe4e2dc84290d75 0x70c3ba80c106d1 0x232c17787ad0d9a 0x2c9437a86c90dfe) (w 0x2de43be43698b4e 0x1f3c3d98369073f 0x1f921b4c5a70de6 0x25bc57881cb18ce))) (q (q (w 0xeb63b98b790efa 0xed61b489bf0ea9 0x534392845d1609 0x1fcc1da81cb1002) (w 0xda43aa83ad0dfa 0x169c37987b30f9e 0x1bcc3e787b3073e 0x48c3a241cb8b4e)) (q (w 0x302459f875e86d3 0x29bc3aa822d03e6 0x1bfc37988cb1092 0x1f5c0e5877715ba) (w 0x17343a282df14d2 0xe7e4df839e83e7 0x309a139c2730ebd 0x2c6419589fd038a)))) (q (q (q (w 0xec4496432b8562 0x6bc12981b2875b 0x5ae0b5875e835f 0x1d7a0d9c2590ebd) (w 0x96c3af425384ba 0x96e164875e84b3 0x1d7a12ec2d50ebd 0x95c3af425f84be)) (q (w 0x27604e875e84af 0x1d7a052c0a50ebd 0x163c3af42c98b12 0x9c6138875e85ab) (w 0x1d7a13bc2770ebd 0x9043af416f82de 0xb3e167875e8483 0x1d7a168c2d10ebd))) (q (q (w 0x5dc3af417182e2 0x5e60bc875e82ef 0xa12145c2470515 0x91c1444285848e) (w 0xa1e12382868513 0x1d7a0bdc24702f5 0x9543af425184a2 0xb96172875e84ab)) (q (w 0x1d7a1d8c7d90ebd 0x24d43af42e185c2 0xf26442875e876b 0x1d7a1f9c9470ebd) (w 0x24f43af43f591fe 0xfee4a0875e87ef 0x1d7a176c24705d9 0x1ba43af426184c2)))))) (q (q (q (q (q (w 0x1056310875e8803 0x1d7a227c7e50ebd 0x215c3af43198632 0x125e514875e891b) (w 0x1d7a24ec9ab0ebd 0x20643af44ab920a 0x131e557875e896f 0x1d7a264ca010ebd)) (q (w 0x2bb43af44cb9592 0x13ce56d875e89a7 0x1d7a27bc9730ebd 0x1943af44fb96e6) (w 0x77e12381de80cb 0x1d7a285cbff0ebd 0x252c3af45139832 0x14f6520875e8a73))) (q (q (w 0x1d7a2a4cc250ebd 0x281c3af454b9556 0x163e494875e8b13 0x1d7a2c9c7ff0ebd) (w 0x31343af45b1937e 0x17ae627875e8b73 0x1d7a26bc4d70ebd 0x29ac3af4007800e)) (q (w 0x180e64a875e8be3 0x9320ebc24703ad 0x91c0bf424d848e 0x181640e875e82ff) (w 0x1d7a309cc0b0ebd 0x204c3af4617934a 0x150e2a1875e8c3b 0x1d7a2a7c54f0ebd)))) (q (q (q (w 0x2c743af461f93ce 0x18a648a875e8c43 0x1d7a31ac6cb0ebd 0x4943af417582ea) (w 0x18fe4ce875e824b 0x1d7a012c0250ebd 0x10e43af42d985b2 0x158e2b1875e8873)) (q (w 0x1d7a308c6110ebd 0xb8c3af40a38146 0x91e12382e885c7 0x1d7a174c39f0ebd) (w 0x272c55241af835e 0x4cc17d88210c5a 0x18b600f8776873f 0x2f2c2fc465d8ef2))) (q (q (w 0x130437f85231196 0x2a40c384e5166e 0x13063bc877708ea 0x2cdc37f88cb1795) (w 0xd2c26246618ef2 0x17e42bc852316fe 0x1bcc42486610bee 0x139423a8599166e)) (q (w 0x130626087790eee 0x27a330c40700f1 0xe9c1b6409f8182 0xc24328436d8746) (w 0x30d2184c6090606 0x29da165c2cb0662 0xc1425c433185de 0x15541c584b4860b))))) (q (q (q (q (w 0x4743dd438b8a22 0x1d1c4d880b3061a 0x7ea1d1c8090196 0x9ec2d143a7901a) (w 0xa84242427b8866 0x1bf43f9827b08b2 0x97a13dc4330b46 0x263a12fc241059e)) (q (w 0x14430442a18552 0x1564587405197aa 0x11662db8ba4859f 0x29bc3ba4485847a) (w 0x13244348771142a 0x156662487550816 0x1cd450a8b530ee9 0xbdc64946638eaa))) (q (q (w 0x2dc41b2802d00ae 0x8dc0c386cf1106 0xa043b28755005b 0x2034624840b0cc6) (w 0x13f407c46638ef2 0x30443e640f983ae 0x16543b28c8d0efa 0x198c282877105ba)) (q (w 0x102c07c87750d8e 0x3e63bc8c490eaa 0x1c944728451169d 0x1c6417d889f10da) (w 0x1df43a286871196 0x180c3b286d90daa 0x21a431a85590b22 0x1d540c380f90ac6)))) (q (q (q (w 0x3e63bc8c490816 0x2124133855f0cf1 0x75e37f86f31196 0x61c272834d0b4e) (w 0xbbc59286708ab3 0x162c27a87548c07 0x1ddc32e870909de 0x19743bb87710396)) (q (w 0x7260e486548cc7 0xba232ac803066d 0x2c1435c87b30f9e 0x1dcc0a6872508ba) (w 0x16c433842e98a16 0x19ae0a685da8a17 0xb2c5e485110ee9 0x260c47082370546))) (q (q (w 0xef439282310cd6 0x19943f98489160a 0x1afc37f86fd055e 0xa3c429468d9542) (w 0x2c8c5d186c703ce 0x18fc3ba88950382 0x24dc3bb85230a6a 0x2c9453688ef0a2a)) (q (w 0x79e1be877b0b82 0x1dd4550881b1009 0x238415182cb0a22 0x8c4335898307a6) (w 0x4b409187250e8a 0x261439b42318d1a 0x1dcc1bd81e70462 0x114423a847908f6))))))) (q (q (q (q (q (q (w 0x1df42cc8b591006 0x171c23c85f283cf 0x2d40b942318b32 0x245c3b88745171e) (w 0x2d63b983b3080a 0xbbc4538071159d 0xb6c10e83370212 0x6ec39180b3033a)) (q (w 0x1532038c237037a 0x28e40c0852302fe 0xd3422e87ef02e7 0x127c0388b870182) (w 0x6ec05a877509be 0x2af455f89d70ef6 0x9fc28185910a86 0x1c632e8779045a))) (q (q (w 0x6744018c61066d 0xf945c380b300e2 0x1dec2a18503045a 0x164455e8abf13ae) (w 0x2d63be877904fe 0x114429180c11471 0x5fe2c88b550bea 0xd340bf80710f59)) (q (w 0x127c26f80b50ee2 0x2af458f87750ace 0x1df42c8865d04fe 0x11743f740718ef2) (w 0x19141f840b58182 0x20ec2a2417f869a 0x11742f987730766 0x1ab4060817f08a2)))) (q (q (q (w 0x1b6436b87371196 0xd3433c81871126 0x1d54273831d0ee2 0x16445168775093e) (w 0xd920bfc01f0eee 0x151c47087450582 0x10245a285b30ef6 0x1ddc2ca82810992)) (q (w 0x18743b9419d803e 0x1ddc0598b7513b6 0x6f625383e5003e 0xd945d6883b16a1) (w 0x8dc3bd877d113a 0xa042648b45033a 0x61c0de8737170e 0x1ddc2ca83e5063a))) (q (q (w 0x6fc5c3419d803e 0x1f845ad85b30ef6 0x9fc281854300e2 0x6f62ca83e50b3a) (w 0x4a413587b91159 0x9d43b980b3046e 0x27e45168c59170e 0x1d540c3819d0eea)) (q (w 0x1ddc2ca83e5037a 0x2914541419d803e 0x1960a78064837b 0x6fe2b2857504a5) (w 0x13120ebc18703ad 0x75c42482ef185a 0x48c45f421d8de6 0x61405f826a851f))))) (q (q (q (q (w 0x24b41c68a4c830b 0x319c24d42cb88ea 0x19ec36e42db9242 0x1f8a163c50d058e) (w 0x115c33a437d8b0a 0xece24584870786 0x2ae21f8c40b1429 0x8b40a18c75040e)) (q (w 0xb944148258840f 0x14360e385a288af 0x3aa2a1c24304b1 0x5542d045459052) (w 0x1eb440b41558b3a 0x15d62b885fc8a8f 0x6040c38ba10f31 0x14de29b83c88bfb))) (q (q (w 0x2ba31fcc1310e5 0x118c4bc40af88ce 0x2ae21580aa88cf 0x2222215c11b138d) (w 0x2441cf4645838a 0x26241b040918266 0x4d62ca8405026a 0xe7e234846d06e5)) (q (w 0x4d600f83790269 0xde44780370f91 0x177a33dc2a31585 0x1114418468d85ca) (w 0x47446582928d2f 0x282c52786e10dfe 0xa4e11b80b30b3e 0x1df234fc27d0ea9)))) (q (q (q (w 0x138c3b8896f17c2 0x1e9a353c2dd0cc6 0x8742ae877d0bce 0x1d542ac89bd0cf2) (w 0xf6c3d988490d4e 0x168c1a684e30de6 0x1cdc16e87710cc6 0xb7407c866287b7)) (q (w 0x19c21edc3db0e6e 0x1dc4449875516c2 0xb322aec77907b6 0xa2c1e5850f15a6) (w 0xa2e1ed80cb18b2 0x157414584210ef1 0xa2e32e8775182a 0xbbc2e0847716a9))) (q (q (w 0xf6c57f888b0efa 0x10840fd87710e8a 0x19745ba875504fe 0x2cc3bc85850516) (w 0x11dc2a041fb87b6 0x2e3c3be814b05be 0x1bfc46582931506 0xc742e684e90b4a)) (q (w 0x29a2145c1fb07b6 0xb3614585cd0fae 0x138c0ab875b0eed 0x2e3c3a2829315b2) (w 0xf6c18e85cd059a 0x7ee145877503f6 0x1c243bb8b4b1421 0x1d5427184db045a)))))) (q (q (q (q (q (w 0x137c32e428b89de 0x2a343c942938516 0xa2c26d8293182a 0x2d2c1a383488527) (w 0x176410f863f0b86 0xa4c2c5850f18ce 0x21ca10fc1fb09b6 0x2d92149c4db18ce)) (q (w 0x20343bc829304fe 0x2a1c57f83a28527 0xe9c5ad87370e8a 0xa2c26d8a7f04fe) (w 0x87e1458779043e 0x87c3aa84ed0ee9 0x87e0fd828b0526 0x197407c88930e6d))) (q (q (w 0x2a1a145c7710eaa 0x1de413f85030d6e 0xdea149c7710516 0x45424d42cd83f6) (w 0x2d5c16684450a2a 0x1de420284210ff6 0x2e3c39b41158526 0x20cc2ef82a31496)) (q (w 0x1bfc33284450a2a 0xa4e08a821f0b4a 0x324166ca830ef9 0x232c149837b0e6e) (w 0x87c0fd85a50dfe 0xc143be40c9822a 0x30c3eb8b8d057a 0x148c0fa82ef017a)))) (q (q (q (w 0x2a5c4658665091e 0x1bfc3aa89bd03ae 0x198c2d186a7069a 0x5443b881f318ce) (w 0x7ec2e680c905ba 0x1de2064c115043e 0x4561be88e70b3e 0x1d520ebc0c90c69)) (q (w 0x1dc433188930a16 0x7ce0eb87370192 0x1d5426d85f10e11 0x143c00341fb89de) (w 0x47465387450bbe 0x35404480d708e2 0x35e39b875500be 0x152c08d815306b5))) (q (q (w 0x75c4ca873701ae 0x7cc30e877903f6 0xd22064c0c908e2 0x2cc06440d782f2) (w 0x95a064c1d70e6e 0x19420ebc27102de 0x2c7c3be405180a2 0x1dc40787710d6e)) (q (w 0x90c0b7800a83e7 0x203c269825904ae 0xa9c5ec421f84ee 0x2d8c461862b056e) (w 0xac06087010242 0x1ecc3b88199043e 0x1d1437f86f31196 0x1cdc27485890b4a))))) (q (q (q (q (w 0x7cc3b287750ef2 0x258c048421f8192 0x13c34388cb0c4a 0xf3454c40918dfe) (w 0x1df42da85c30ff2 0x2aa2149c7e30bba 0x114c027862b1802 0x1c941498ca70266)) (q (w 0x1f3c3b880b90a76 0x1bfc37986870c4a 0x1de420784e90b4a 0x87c06587650eea) (w 0x13e40780c903e6 0x1edc3d98b630cb9 0x13c15187a50cfe 0x13a461541f38ee2))) (q (q (w 0x1d9402781f30eea 0x32402782e50e8a 0x1df41518114809f 0xfb465389770b7a) (w 0x1cdc3b8834d0172 0x1de432e84df1892 0x13c06487650eea 0x18e417b8bea822b)) (q (w 0x4040818d0f92 0x1ad43b84001846e 0x1d9437f88cb031b 0x4543ba84e90b4a) (w 0x13e064804f046e 0xa2a08ac8930cb9 0x23743be41f3809e 0x16943798c6715e2)))) (q (q (q (w 0x1a10fc75509de 0x28ec52d40079052 0x1d1444f8725029e 0x3243b2821f000e) (w 0x1ddc30186ff0d0e 0x1694379884914de 0x13c3aa84ef0eea 0x3243b28a5103e6)) (q (w 0x13bc2d286ff1196 0x1dc40f9804f0eaa 0x17c1af86fe800f 0x1d543b2873902aa) (w 0x13c0f980c9000e 0x35404480a2829f 0x17c521862514ca 0x2a8439b86ff0172))) (q (q (w 0x7cc3b28007029e 0x1e064804f0eaa 0xf542a882e30eed 0x82c18f87d70ab2) (w 0x13e06487650b9a 0x1f2426186030eed 0x2a8437f88cb046e 0x4dc27b87448147)) (q (w 0x1d141518c2281ab 0x1adc09083250efa 0x354392804f05f2 0x1c2c584a70146) (w 0x1d9455086ff0d0e 0x1312027c0c10192 0x148c2788777069a 0x1c941ea85510aaa)))))))) (q (q (q (q (q (q (q (w 0x173410582130fae 0x21242778007094e 0x3243b28aa10de6 0x32417c87648147) (w 0x354027832881ab 0x2a8437f86870146 0x1dda027c0c90eca 0x13d43bb40a396c6)) (q (w 0x13d206ac58b09c6 0x232c3d980a30b16 0x3542d386ff0de6 0x3243b2804f0eaa) (w 0xc0c3e5404f800e 0x1f3c62b888e8147 0xeca06ac30b0f6e 0x11845f6414f88c2))) (q (q (w 0x7ce25481558dee 0x17fa109c2fb0b95 0x20f2056c0ad016e 0x60428f40b784fa) (w 0x9f6157877a843f 0xa2e2038151168d 0x94630a825116c9 0x2ae5ef80550155)) (q (w 0x188c3f980d901a6 0xdd41bc844c81a7 0xa4e206899e81b3 0x1efc37f86870bd9) (w 0xa9e37e87f30dea 0x17da15bc1b50ea9 0x120a16fc4750632 0x232c32387bf0422)))) (q (q (q (w 0x13bc2d086ff0dea 0x1de43a285b7061a 0x78416f877d0e4a 0x741da861f037e) (w 0x3ac3bd80a90096 0x101c032875501ce 0x1874145815104c2 0x9cc00680a50ee6)) (q (w 0x13ec005401d8ee2 0x196203827302a2 0x3ae407847104b1 0x1dc400e80650ee5) (w 0x113c1cb87d4803b 0x17d2032c80f08e2 0x15fc12c42118c3e 0x55c0d942618ad2))) (q (q (w 0x299c0d2856b0b02 0x12c03180df0eaa 0x8b43aa41a5818e 0xb7e0b887548517) (w 0x2d5c24d83971285 0x18743bc42e38fce 0x26040d2879c8607 0x1d54025893312ce)) (q (w 0xbbc10584ef00c6 0xb8c3aa8339067e 0x11bc23a847306f6 0x3a4031803d08a2) (w 0x101c3bd8a1b018e 0xc0c139815105ba 0x763b8801d0ee6 0x1bcc3e787bd0ef9))))) (q (q (q (q (w 0x9f424541a58b42 0x2da4296872885bb 0x25ec228865105ae 0x1c7c0a7898d090e) (w 0xb741de83c716ee 0x1efc37f88cb0b9a 0x1fcc37988490dea 0x166410585a10dfa)) (q (w 0x176c08d8143029a 0x50c2ed414f834a 0xb763de872c85af 0x53e00e814f0ee1) (w 0x7345ea81610ee9 0xabc2e985d50b76 0x94c15181e105aa 0x1fc04e82430c26))) (q (q (w 0x168437a87bf04e6 0x25440f3407f82ae 0xa8c0f0825d055e 0x2a0e6c273076a) (w 0x191c0d181cd00fe 0x12c4b285a10dfe 0x37c310407f8eaa 0x11442cd803d0806)) (q (w 0x31c5018487136e 0x184a020c04100c2 0x10206fc82903c2 0x1fc03082af16fa) (w 0x260437e87f304e6 0x37c2d086ff0c8e 0x12c3aa896502ae 0x10600e8771029e)))) (q (q (q (w 0x1fe04e824304a5 0x1063aa84ef0081 0x176a0a7c25d02e9 0xa3c3be417581ba) (w 0x4e4392814d0bb6 0x13bc2cf86fd0fe6 0x20a4157882b0eaa 0x279450141a3803a)) (q (w 0xb8e08d814d039b 0x2c3de814f03cd 0xb8c07180c5018e 0x1bcc3e784ef04e6) (w 0x21400543038b46 0x14e40718179018e 0x9f4279814301be 0x1d541398303084e))) (q (q (w 0x1dc402081a30b9a 0x90c0754041803a 0xb8a042c273013a 0x7ec3148025084e) (w 0x1dec238801d04e6 0x2df435e40258082 0x2bcc64c404188a2 0x2d6415787e70082)) (q (w 0x5c43358ba90a8e 0x16c43bd827302d6 0x95c06e886282f3 0x114429e832d0fa6) (w 0x46c37e87f3090e 0x13e415785db0b3e 0x2dc06f81ab09b6 0x1dec116827302f2)))))) (q (q (q (q (q (w 0x7401287710b62 0xc442e48c0c82f3 0x2ab453880fb06c2 0x176c5d480e107fe) (w 0x2c06283e1098e 0x942cc817900c6 0x136c02040e18ee2 0x2ea45ac80b7055e)) (q (w 0x53c0b780670cd6 0x1dc42d8877b01c2 0x1df2020c01d004a 0xa8c26d82af1256) (w 0x5bc0eb80b701be 0x1040d240e1814a 0x17445fb40fb803a 0x6d40b887030b6e))) (q (q (w 0x9cc15780fb09b6 0x74012822d0082 0x50c18d80e281f7 0x9cc07080fb1052) (w 0x1dc4012801d0082 0x1dd427481cc81c3 0x18a40a6811b09ae 0x11fa071c2730ef6)) (q (w 0x36c2b785790b86 0x9cc2c784b701ba 0x36c21380e281b7 0x9cc070877b0c52) (w 0x10400e84810ee2 0x21400540e1804a 0xb6423187ea810b 0x2143bd877d0b6e)))) (q (q (q (w 0x18c11682730236 0x318c64c408580ce 0x5ac0d4829d034a 0x164c3098261066a) (w 0x27420084c7045a 0xb6438140e384e6 0x100404280e3034a 0x18c0058273013a)) (q (w 0x1dc401280e100ce 0x38e3bd801d0082 0x1bcc3e7812d05b9 0x6a46318c990b3e) (w 0x3cc2c9826102d6 0x131c20081e101be 0x38c0058b7d013a 0x19c03182730ef6))) (q (q (w 0x9402080e100d2 0x2143148771003a 0x104012801d04e6 0x36c314408581c2) (w 0x26bc19a40db84e6 0x7840a1877d03f6 0x109c06d877b04fa 0x1dc4139822d010a)) (q (w 0x10400e8481004a 0x964ef8678803b 0x150a00ec01d0ef1 0x277c1374041813a) (w 0x1dc4264801c810b 0x159c2bd8258803b 0x37e0b5854681b7 0x117435e84eb0eaa))))) (q (q (q (q (w 0x7413985db0236 0xb5c3b9827d0eea 0xb5407586130a26 0xcda070c27304b2) (w 0x38e3d681c103fa 0x257a075c64f0ef1 0x14b43cc8187010a 0xebc1eb40858a46)) (q (w 0x2142f985510ea2 0x5ac17787930eaa 0x38c19b817703b6 0xf9433588e90182) (w 0x9cc06d8593003a 0x90411a86130a26 0x2c7c0bf408581d6 0xf94075856d010a))) (q (q (w 0x21613980db003a 0x3ae3c482bb0e95 0x298c37f88cb0d5d 0x23a419b82ef046a) (w 0x5dc0b5875501d6 0x50c06d824101c6 0x164c24b877b0bb6 0x144c04280e104e6)) (q (w 0x1dca042c01d0c26 0x1adc00e40db88ba 0x216042877d01c3 0x16dc3c3827d1461) (w 0x7435b878e81c7 0x3ee2ed877c81d7 0x4b600e81510d6e 0x19ac29a887f10b9)))) (q (q (q (w 0x21412e87e70f5a 0x21412d88e9025a 0x53e3a888248287 0x148425781bf0421) (w 0x295c3a8814f0aa2 0x1f9c3d6866b0a6a 0x11c412e801d07ca 0x9cc0a1812d010a)) (q (w 0x50e042825b11d2 0x2df43a4811f0e4d 0x1df409180e2823f 0x3ac17783e50e8a) (w 0x78400e827307ea 0x4b404284710ef6 0x1a92071c14d0286 0x3843a784330182))) (q (q (w 0xa8c00e83e50f0e 0x3ac238877b03c2 0x4b4071811f0286 0x19f2042c08503c2) (w 0x3ec00e80c108d6 0xb2442a40e182a2 0x3843bc877d0816 0x1aac3ba40e384e6)) (q (w 0xd344ad8a150eaa 0x38c139801d0816 0x37a070c0e10ef2 0x604031860504aa) (w 0x2124537888d0eaa 0x741398add0de6 0x37e04284d30ef2 0x1dec23887d70fa9))))))) (q (q (q (q (q (q (w 0x176a071c77505aa 0x37c071843305c6 0x138c07087731056 0x1ae206fc0850ef2) (w 0x1c941778b051786 0x18a4092814d066e 0x116c080877b08e2 0x1de427180df0efa)) (q (w 0x1dcc4158273063a 0x37e00e80e1010a 0x374174849d0e69 0x11c43148b65024a) (w 0x37c042801d04e6 0x9f42db85d081bb 0x20ac41480dd0ef6 0x37604280e10ee6))) (q (q (w 0x3743be817510a9 0x21413980df0592 0x5c40c9879081bb 0x21411680b7035e) (w 0x2c3aa806301ba 0x27405284e909de 0x1d5205bc4db010a 0x24743be406380c6)) (q (w 0x1c94379866b0f9e 0x4b43b981390b3e 0x20ac05b81cb0ef6 0x3743bb801d0cba) (w 0x140c3aa401d810a 0x2de6248754810b 0x1dea06ec4470665 0x123c16340df8782)))) (q (q (q (w 0x1b6414881cf070e 0xd9444186c71096 0x137c1a6875514de 0x3040b980b481c3) (w 0x384281822d01b6 0x2d943ba849f09be 0x19740648773069a 0xc7406f87710ef6)) (q (w 0x2d6140859d003a 0x2244177811b03a9 0x148c3d480b10a9a 0x12fc008874508b6) (w 0x8b45c382070ee6 0x1c44ad85031892 0x17340658281003a 0x19743ba84df016a))) (q (q (w 0x85c02840118b3a 0x17415686470b1a 0xd9436c80bd00ae 0x8dc5378b710d9e) (w 0x14240af818709be 0x6743b840518d8e 0x44028875480bb 0x2d400e831d094e)) (q (w 0x4602e859d0cba 0x116c0608b171239 0x13f43be8a7f0ee6 0xd340088775145e) (w 0x197405a828100ba 0x6c43aa40118b3a 0xee450688c080a3 0x1762788c070a5a))))) (q (q (q (q (w 0x11ec2118577127d 0x304575407186f6 0x2d60f2863a8163 0x13441a58181176d) (w 0x146a06fc0b9099e 0xbbc5de826d0696 0x14b405c80df0aea 0x1ecc37f88cb0b2e)) (q (w 0x209c43f40df8de6 0x101c1d640e18bea 0x3ae1d586e681c7 0x156c47280fb97f2) (w 0x47e00989c48203 0x1cba092ca49006e 0x1cea096c121024e 0x12b209cc12f024e))) (q (q (w 0x145c3464143825e 0x21841c9414f8892 0x27e09f809e82e3 0x1ea0b9c129149d) (w 0x166403c407b87aa 0x5d6205856280f3 0x316a037c3d300dd 0x203c22b41778b0a)) (q (w 0x5fe20382ca82f3 0x19820c9c58b0d1d 0x159401941a38b32 0xd62cc80348067) (w 0x30ea090c12115c5 0x175c29b41a58b6e 0x6ae14187548353 0x88c3aa41af8b66)))) (q (q (q (w 0x6d611287548363 0x1d520b5c16b0ea9 0x14043aa41bf8432 0x73627f87548397) (w 0x1d520eac4f90ea9 0x9c43aa41d784fe 0x7ee117875483cb 0x1d520fec21b0ea9)) (q (w 0x1a43aa41a7834e 0x19e033875480d3 0x1d520b7c16f0ea9 0x6443aa418f831e) (w 0x5b60b687548323 0x1d52103c2770ea9 0x6b43aa407780ee 0x6560cc8194835b))) (q (q (w 0x5ea0bec19902f9 0x664119417b8332 0x8660cc828c8423 0xa12036c19900d9) (w 0x664143421b8332 0x30dc6428aa68333 0x88e17d80b3024e 0x8964ab8c85064d)) (q (w 0x168c37f86870445 0x26e411e82168447 0x1bfc465805b11da 0x1a7c47042178b4a) (w 0x7fe0ff8194845b 0x6ac117c0850b65 0x8d62c885628467 0x95637f88cb14f1)))))) (q (q (q (q (q (w 0x9b411e81f10201 0x2184153410184d2 0x122c1d086f50f7e 0x9b212cc6fd0fe6) (w 0x2fd4080425b9652 0x4062db82fb17f2 0x9be1f2804f0ee5 0x133c26c819503a9)) (q (w 0x65649f852d0aee 0x29ca138c1e5066d 0x7f40e0427388c6 0x46c3ae41b5836a) (w 0x2a3c20980a9019a 0x23e44438451008e 0x214546856b0592 0x11e2028595003e))) (q (q (w 0x155213bc40514b9 0xf3c288828b039a 0x92c009816684ff 0x19241568239179a) (w 0x3cc04341678c66 0x1f3c6288846810f 0xc3437f86f31196 0x945d140f38b42)) (q (w 0x50e0fd81428503 0x2ee2141c0bb191d 0x402142c5e308a2 0x1bcc46587bf0f9e) (w 0x95a080c6ff0dea 0x142052c0a502de 0x201a0b7c2b718d6 0x2f3a00ac017002a)))) (q (q (q (w 0xa1e10789c3182e 0x20da146c08515c1 0x149c4aa4291810a 0x1a7c42d429d85fe) (w 0x166453642a78516 0x10fc02680028577 0x14ac19d86df0236 0x7d411f82ef129a)) (q (w 0x9ac13685230752 0x18944658a9717ca 0x2cc0c385a50dfe 0xf241c6837e8007) (w 0x170428a8b1b0bb2 0x3dc581404d901e 0x166423c8443062a 0x7d656384a481ef))) (q (q (w 0x1eb211fcbe50eed 0x5ac15b426b82d6 0x63e0c7803f0382 0x794138826b04ad) (w 0x7540c88c4484d7 0x5ac0f281b284e3 0x9e43d689db0b02 0x203c2cc83b71426)) (q (w 0x61c468427988e2 0x1bcc42486ff1196 0x235c5a58b48858f 0xa6c2bb81b50962) (w 0x162c287880b1412 0x804039429b839a 0x101c5a7835902b2 0x1ce23983570776))))) (q (q (q (q (w 0x14fc0e982110aa1 0x74e064876482b3 0xb7c0d48b3911ad 0xa40bd41a9839a) (w 0x5ee287854e8053 0x12d2049c3cb0125 0x7e2100c1cd05be 0x7e629689991152)) (q (w 0xcfa0a9c1530c21 0x2cb2108c69f02a2 0x68c1bd42cb8d3e 0x2dfa071c17f01c6) (w 0xd2c29180a90f82 0x61c10e82c704da 0x5fe37f88cb08ea 0x6b210ec14b18c9))) (q (q (w 0x21fc45e418f831e 0x23340ea828b1332 0x1145bf42d78a5a 0x1f042cb819509b2) (w 0x11d449f85770a5a 0xf3c28c8550808b 0xd5c16cc37b032b 0xd5c02242dd808a)) (q (w 0x6cc1978499081e 0x154449f81db0af6 0x14b41e584771596 0x9741148313003a) (w 0x3741bd404585b2 0x3760a889210882 0x162c28e816d0965 0x5b6033800a82a3)))) (q (q (q (w 0x76e17c80b30449 0x15e455189ff07f1 0x8962cc85f70bf2 0xc542c182d103e9) (w 0xdec23c83df0a92 0x1704299880f009a 0x1a415b41f58b32 0x1f41bd422983f6)) (q (w 0xa8c5c18a0280fb 0x243c2878ac7084e 0x1a403e42d9839a 0xdea03ec0f703f6) (w 0x105c20c42e3809a 0xbc4082823a85d3 0xba440886750876 0x266a082c23702c6))) (q (q (w 0xca41b182a510a6 0x148c17787dd0de2 0x121c228829912ba 0x268401c81051406) (w 0xb643ba849f1326 0x199434385cd0b32 0x1bcc42486f50d92 0x8dc4fb86fd0fe6)) (q (w 0x138c2d386ff1196 0x1c9403e87448073 0xe408d81410276 0xe63bb81f50a66) (w 0x1ddc27182b51585 0x63c0b682b680fb 0x20a42dc825f03fa 0x81c16a807f039a))))))))) (q (q (q (q (q (q (q (q (w 0x964243410585be 0x1bf43f982af07c6 0xc9c0e48c168283 0xdcc33a82a11086) (w 0x1bd436486ff0d0e 0x28f40f941c98b3e 0x264c0e484290cee 0x4143ba849f13e6)) (q (w 0x1bfc34389d90282 0x212437a87bf0d92 0x167c37e87f30de6 0x1dec03e812f09c6) (w 0x1dc201cc7770072 0x138c01c807d97d2 0x4fc0ed40398eee 0x169c37f86870e6e))) (q (q (w 0x1d943bb84e30072 0x49c0ed40398ee6 0x76e6088b028393 0xdea07bc0f71529) (w 0x68c0498145092a 0x2b5a049c475080e 0xb7c1c5837b0796 0x11d40ed41a3839a)) (q (w 0x1bb43a241db8b32 0x76c3bd809307c6 0xcc112872505de 0x1ddc271840716de) (w 0x72439b403388ea 0x169c37f86870066 0xce3bb84e30072 0x1bcc46587b316c5)))) (q (q (q (w 0x1dc427185a70dfe 0xce3b287770066 0x1ed201cc1b1142d 0x24e1a880bf0316) (w 0xf94032827906f5 0x78401c833e80cb 0x1c9201cc1e50296 0x19540a680f517de)) (q (w 0x2fe2f282bb067e 0x5c404b808f1101 0x2fc3bd82c1153e 0x48c049846117be) (w 0x199434f822d0e8a 0x1fcc37a87bf0dfe 0xa2c271859f0dfa 0x1bc23d837a811f))) (q (q (w 0xbbc5c7804b044a 0x211c0b9872514ca 0x1e4094805b0166 0x8dc04784110e6e) (w 0x16742cf86ff1196 0x1dcc3bb84e30066 0x7940a3861080df 0x9f418b8958811f)) (q (w 0x9ac047825d0e8a 0x293c02d80890e4a 0x1fcc14584ab0236 0x1e4032859f0dfa) (w 0x740f284110e6e 0xcc2ce877300de 0x1963bb84e30b32 0x10943a283310439))))) (q (q (q (q (w 0x19941458b590376 0x1cdc2cf86ff1196 0x11d43bb84e301c6 0xc7403281d30ef6) (w 0x16c392406f8066 0x740f2873702a6 0x1ddc271806500de 0x36c497405b8066)) (q (w 0x1ddc3b884e3069a 0x2e6c165406580b6 0x1bc473873680df 0xd34271859f0516) (w 0xcc03287710eee 0x4c4532406f80b6 0x54c39281090172 0x1dc401c87450e6e))) (q (q (w 0x1bc00e81e500ca 0x502019c03300b6 0xe63b287450276 0x16e4658a510ee1) (w 0xada032c1450a89 0xbc39b406f83fa 0x24e01c877a811f 0x126028804902dd)) (q (w 0x14637f86870391 0x52c19e81bf0f5d 0x4a45c080ae812f 0x2be39b877301b6) (w 0x134426a835d00e9 0x50c07040438086 0x14cc118837b10fe 0x108c50740758b82)))) (q (q (q (w 0x11d449f857703f2 0x8c403840bf919a 0x8c41bd40718a5a 0x94a026c533009a) (w 0x9c459581c10482 0x128c21c82df05aa 0x1442d140e183aa 0x644170826081c7)) (q (w 0x7542968af915ea 0x75443f807081eb 0xb8a038c28b0a5a 0x69c07041099376) (w 0x23342cb8ba10346 0x32c17c81248263 0x1dec5f187d11196 0x1d404980ff0cca))) (q (q (w 0x75429686ff0d0e 0x1d943b985a30b2e 0x87a049c03300e2 0x82c32681ad044e) (w 0x229419582f705e2 0x1cdc144813f15d2 0x2f8c0ab80130126 0x1d43bd82b50fa2)) (q (w 0x1a1c46586650f7e 0x1d942d186ff0dea 0x1dcc2cb859d00e2 0x4e01981d50a5a) (w 0x1bfc4658237031a 0x9ec3a240758b46 0xa2c63e822d0ef6 0x7543b980750eca)))))) (q (q (q (q (q (w 0x1d600987710066 0x23428f803b0e41 0x2e45cb8451012a 0x1d439b80df0062) (w 0x1bfc37988cb0f66 0x4c3b882370b46 0x4e01981d50976 0x1d940ea80bf00b5)) (q (w 0x297c019801305ae 0x31404381c08027 0x2c0b5827107c2 0x81c052825704c2) (w 0x3d41ae867b1052 0x81c08288290e12 0x2fc3b980710eca 0xcc2cb801303aa))) (q (q (w 0x1d942d18039011e 0x75405f877300e2 0x4c296804d0ef6 0x1dc2018c0330b2e) (w 0xe63b9803117ce 0x9a40fc8c5f0f8d 0xbe41e788cb0f66 0xdec37f86f30182)) (q (w 0x4c408489ed0b46 0x7542cb8039119a 0xcc00980310ee2 0x1bf44ba80de8073) (w 0x46c1de87730b46 0x1cdc255899905ae 0x1d9400e81e50516 0xc43b881d50072)))) (q (q (q (w 0x1d02009c0330026 0x66a018c76d0392 0xbe40c187c90506 0x8dc465818511fa) (w 0x90412180fc8073 0x6600c806c8077 0x231202dc3f71655 0x27640aa406d8482)) (q (w 0x8dc2c682bc80e3 0x1d62d086ff0cca 0xc240ae89ad100d 0x2e8c56681870176) (w 0x8dc0c286650c8e 0x18c40b440879196 0x23e4d680ad019e 0x24e5d0857303fd))) (q (q (w 0x173a056c2370c15 0x28aa05fc41b039e 0xdec0cd85150642 0xa6411882ef08a2) (w 0x82c2998b25009a 0x197a067c52d0b2e 0x97400140df856a 0x14b446682dc8007)) (q (w 0x3d623a8b590376 0x3f610782b91085 0x25ac29182ef058d 0x83403841098532) (w 0x1c54544812f024b 0xbe4133855b047a 0x1bfc4658687030e 0x1bf43f986f50f7e))))) (q (q (q (q (w 0x4c2d381090ef6 0x1340aa877a8213 0x99c5c08523047a 0x23f4106820f058e) (w 0x114454482f9025e 0x1a1c46587f30212 0x16642d386ff0dfa 0x1ddc3b98013030e)) (q (w 0x1c203ec77300fa 0x269c19586f105fa 0x1bd43df8665025e 0x1dcc15a86fd0fe6) (w 0x1c62d386ff0d0e 0x33e34380cf1511 0x1dcc06780710ef5 0x1bf43f986ff00fa))) (q (q (w 0x1dc2038c0130b4e 0x1bcc3b9807114b2 0x3f409240718b4e 0x1a1c0978a89134e) (w 0x1dec37e87f30dfe 0x165c2968771009a 0x1dcc2d3807100fa 0x169c3798a590026)) (q (w 0x5fc3b8404d8ee6 0x1bfc46582f91186 0x4c2d3804d030e 0x1f1c0ec884080e3) (w 0x230c35a80c10302 0x1cdc3928b6f0ee2 0x13417c81c9108a 0x1ecc37f88cb0d0e)))) (q (q (q (w 0x165c00985a70de6 0x13603887770a5a 0x132038c2b50335 0x72026c01309de) (w 0x70c37f84e5010e 0x1d9400985e503ce 0x954001407d809a 0x16640f3807d0e6e)) (q (w 0x1d9427285a70bca 0x2b32001c013009a 0x1343b2801d0182 0x2bc00986ff1196) (w 0x1ecc3f980030ee2 0x1bfc37986fd0c4a 0x4c3bb84e50b4e 0xd2c00a836a8007))) (q (q (w 0x2bf426c85af001e 0x1dd40c080bb100a 0xbbc0498a230f92 0x24fc2fc877b0aee) (w 0x14b42cb80130532 0x1a4437f86651196 0x1d9400e85a30dfa 0xf4c392400f809a)) (q (w 0xdec28c8551160a 0x8c4506845108f6 0x13bc00740158a5a 0x168c37e87f3002a) (w 0x1dcc00985e503ce 0x3e02687650006 0x24c3ba805313b5 0x14b414c85f90ef6))))))) (q (q (q (q (q (q (w 0x4a4361405387ca 0x17940f38053002a 0x1d9400187730026 0x3e0078737009a) (w 0xd9c0f6839d1021 0x29ec05180b108fa 0x1ecc37f88cb0182 0x13bc22885a30de6)) (q (w 0x16d42e380ad1722 0x268c5d8877b08a2 0x1efc3f98b3f164a 0x1bd437e88cb0cca) (w 0x1d9400e85a30dfe 0x14b43b98013009a 0x5600787710006 0x24c3ba80db14a5))) (q (q (w 0x2e4001801305de 0x3c3b880150e6e 0x2ecc47b83ee80a7 0x15dc2d186f30f66) (w 0x14c4d18bb108a2 0x165c00a87370172 0x3c3b880030a5a 0x2b3406087708007)) (q (w 0x1bfc465801d00fa 0x1340098765166e 0x4c2ce84c0801f 0x2ecc12d823e802b) (w 0x1cdc00a87710172 0x1bcc2728187001e 0x1ddc59b86ff1196 0x2012007c0030026)))) (q (q (q (w 0x20ec00e8b3f1142 0x2f743a240158eca 0x1eb2029c33b03c2 0x299408d8053008a) (w 0x1cdc02f80b903ee 0x1dec240859d002a 0x1dc4466852d03a6 0x283407a805d0eea)) (q (w 0x1bfc33286251196 0x1d94001800f1542 0x3c2001c013009a 0x3e08c81170106) (w 0x1b8a009c0030ef9 0x1dea00aca0b0372 0x71c3b282a70f56 0x1bcc3e7873708c6))) (q (q (w 0xb32022c0130b3e 0x1142d386ff1196 0xc01040458006 0x1df45ce87448043) (w 0x1a7c102404d8006 0x1a40fd804d0eca 0x12241de83c70e4a 0x1dec37e87f30042)) (q (w 0x167c37a87bf10ca 0x863a280030efa 0x2e3c4da80ab1945 0x1bf43f980210e6e) (w 0xc3be87450b3e 0x1141b44021808a 0x2e645dc40218042 0x118c4b8830d0a46))))) (q (q (q (q (w 0x168c25186f30f9e 0x1c2427187770b36 0xc01084db0efa 0x246418788108043) (w 0x14cc07b87cc808b 0x7a4317800e809b 0x149c02289cd0e3a 0x1494562400f836e)) (q (w 0x195a022c45f077e 0xca450282b1054a 0x1c6c34387f3064e 0x14e22a884d0e3a) (w 0xd1202ec1eb0dcd 0x14c1c084630166 0x1df409f82fb008a 0x2e1c0f1804d0cba))) (q (q (w 0xf9404285a905a6 0x3fc2e6831d084e 0x1163bc8595101a 0x4ec56a80d30d09) (w 0x1f341618176809b 0x1343be40538a66 0x1cdc1598b8f00a6 0x109c14681ab0e8a)) (q (w 0x1163bc80450b2a 0x1e7a026c0851515 0x2cc05340698132 0x4fc15a823700fb) (w 0x1e7c21980690107 0x72c2d54069808a 0x2e1c0d740878b0e 0x2141f280830e6e)))) (q (q (q (w 0x116022877b00d2 0x1a60af824f0d51 0x20e21980830131 0x1df204cc2f91915) (w 0x3272051c77b00a6 0x1b1c5d683650712 0x161416981e30146 0x12c2053c4270ef6)) (q (w 0x28242bb88d70052 0x1dd43eb84fd0053 0x161416981bb014e 0x1de432e84270ef6) (w 0x702053c0450106 0x77c2bb85c50bf6 0x1dd430a84fd1412 0x2b618e80ab8ef6))) (q (q (w 0x2b43a282b306c9 0x20c0228427014e 0xa2022c65d0ef2 0xa62c284fd0a1e) (w 0x181a041c0990f29 0x10144a98725027a 0x13843b987371852 0x57c0f185cd0146)) (q (w 0xb4c0dd80290eea 0x3e43b940298b0a 0x1dca04cc01f0eee 0x2640148085151a) (w 0x1a6400f87770b0a 0x11421385cd06e2 0x4d4507402981fe 0x1dcc13b8c910133)))))) (q (q (q (q (q (w 0x1df405980cc8147 0xf3c0a48ab101da 0x101413b813506f6 0xc7405187730e6e) (w 0x11421380290ef6 0x28e20482328053 0x77c1cd85c503b9 0xf3c34b83410bb2)) (q (w 0x2ac1bd80690a2a 0x2e3c3fd858504ee 0x1d14159831d0e6e 0x19743b98405009a) (w 0x10b43be40698ef6 0x4d41bd83cf1562 0x1cdc099840504ee 0x1a603487730e8a))) (q (q (w 0x70429f82210329 0x17640ef81590b8a 0xdec28a83cf0d2e 0x14c2c2801f04ee) (w 0x1c4c04c40a78ff6 0x26620284750926 0xa4022842700d1 0x29e18e80a680d3)) (q (w 0x124c24d84510855 0x9dc09a837b079e 0x1dec35085b70812 0x2643be8773014e) (w 0x1a43b980b70ee6 0x1de402284270052 0x1161e282da8053 0x1a61bb800914f9)))) (q (q (q (w 0x26604281d70b65 0x1974053cc8b0ee9 0x2b60ce87648157 0x17a2014c7790052) (w 0x372057c3bf0fda 0xafc32640b1880e 0xf0c24540c1855a 0x89c34289e10fe6)) (q (w 0x4fc4e483270fea 0x14bc03940cd85f6 0x33e2038ab680e7 0xbec15a80711685) (w 0x1b442dd83a480e3 0x34e47a80df0a12 0x3760d68197056d 0x1a0a056c0ad0ef1))) (q (q (w 0x1df417d80cd00aa 0x1df202ac237027e 0x8dc02a8095019a 0x185415a877a80ab) (w 0x31643b980550546 0x9cc3be40558e6e 0x3341f4804c819b 0x1f3c0238772809b)) (q (w 0x1df415a889b0e0a 0x1cdc066804d0ef6 0x15417d80aa808f 0x1de40568029008e) (w 0xad403e40478efa 0x13611b813f0ef6 0x14c173829f0e89 0x2b4023804d0a66))))) (q (q (q (q (w 0x9143b9404d8ef2 0x86c2d64055810a 0x1543b98405006a 0xc742ca801f009a) (w 0x1cdc3bc8047015a 0xa042ab887c806b 0x13617d80a6808f 0x13202ac0110ec9)) (q (w 0x18b42048a8b09fa 0x134038877a809b 0x1363be80a300aa 0x148c3ba891f12bd) (w 0xe342258b1b048e 0x14cc2e0805306f6 0x1e44f885950b0a 0xad40694053803e))) (q (q (w 0x1dd40af86c70106 0x154008823700a6 0x1024026823313e2 0xa43bc80350c5a) (w 0xa635b87848023 0xd342738187008d 0xb3c3f44035846e 0x1cda023c13b0866)) (q (w 0x75c04b404d80aa 0xc4c0d8891680a7 0x14e0eb80530f5a 0x1dc202ac45f015d) (w 0xd344bb40718022 0x1d94206809880f3 0x1f600887790196 0x1f4041c1d30ef5)))) (q (q (q (w 0x2cec1778672812f 0x1e43bb40998fe2 0x1e63bc8071003e 0x2e3c3a282c10131) (w 0x75c03c877d00a6 0x1d943bc80710516 0x1e2a029c09700fa 0x1c74232801f116e)) (q (w 0x2ff433786ad1196 0x1e63bc805300e2 0x1f6504857711ad 0x443bd82930ef9) (w 0x1de403c80850196 0x32c09c8b3a80f3 0x27c0384097856a 0x62410a409980a6))) (q (q (w 0xc8c29d8103111a 0x19fc30d865b0daa 0x305c5cb88410cda 0x8dc359834d0172) (w 0x9240e28322813f 0x19a43db882f0cfe 0x196404f89f505f2 0x8dc35983950c12)) (q (w 0x1e2c09c808d012a 0x1c406580970132 0x14c15a8779003e 0xfb4653407980f2) (w 0x4400387770536 0x2e40298779003e 0x1914191400780e2 0xbe4420867f0cb6)))))))) (q (q (q (q (q (q (w 0xe543048659013e 0x1acc40f8095011a 0xd3415a80b9046e 0x1c3bd8777024e) (w 0x1e43bc801f00a6 0x454038400780e2 0x6943514007800e 0x1c608e874280a7)) (q (w 0x1e600f860f0eed 0x18b41a680db1165 0x1c3b88779009a 0x217a046c4810022) (w 0x219c01a8427129e 0x61c15a823705f6 0x1dd44f8877c806b 0x1ddc026802d006a))) (q (q (w 0x102c0088771003e 0x1de40038737016e 0x1ddc39b80f90ef6 0x1de400f808d0ee6) (w 0x44414a4007800e 0xab411c8979060e 0x16dc37987cf0dfe 0x1dcc01087708023)) (q (w 0x4c003402d800e 0x2360de8006806b 0x1e8a04ac1930535 0x23401a40978006) (w 0x266001876e811b 0x1682046c08d0e6d 0x24c266409f838e 0x20c3b940938772)))) (q (q (q (w 0x29e00187968147 0x7440c0845113c5 0x1bfc46582fb112e 0x1a055c6f30f9e) (w 0xc3a740ad8242 0x2de1ee86ea815f 0x266a05cc42f0c31 0x154a066c3850a0e)) (q (w 0xad402940d38516 0x36e10985a280a7 0x1a06fc709000d 0x82410840db81b6) (w 0x2c32078c28b0596 0x1eac4aa816708da 0x19943e780d5061a 0x168c17586ff0de6))) (q (q (w 0x1df406ac0070b6e 0x37c0038003094e 0x25604a877a81eb 0x222415181930bc1) (w 0x7040ab86650b8a 0x143c0a8875b0dfe 0x1e342d182710b16 0x1dc42cd80f5012a)) (q (w 0x37c26d80070946 0xa8c55d40df8eee 0xdec3bd86971696 0x2ac0548357174e) (w 0x166c20382131582 0x1bfc465868703aa 0x2ae003808d0b42 0x23f401b80b50649))))) (q (q (q (q (w 0x2224000816505f2 0x8dc0b182b517c6 0xa8c105869a8003 0xf3c34b8b4b0936) (w 0x24039837b18ce 0x2ac0538001012e 0x1bfc34388cb0cca 0x75420380df0b42)) (q (w 0x842000c007011a 0x2c414580f105da 0x1d9404680070006 0x1dc400080830b9a) (w 0x352000c02d0eee 0x1df40008095094e 0x1dcc00380030eee 0x36c126877a8003))) (q (q (w 0x28a016c5e50002 0xc3be802d0d82 0xb63bb80070002 0x32c124811f0495) (w 0xf9c1a14095811a 0x183401640a78d62 0x21d2055c0070976 0x2134218846103e2)) (q (w 0x25c41478123111e 0x232c3e787f3061a 0x168c37f86f30dfa 0x1df205ac007005a) (w 0xb400187650a1a 0xd2016c0070976 0x2d43a240ab8156 0x234055877b054e)))) (q (q (q (w 0xb601a84bb005a 0x1c01680330ef9 0x194a019c7710d6e 0x1be41cf80110e2a) (w 0xad400385b70602 0x1bd43df86ff0d0e 0x24ac1c483011266 0x1c2db82b513fa)) (q (w 0xca008c6f50f7e 0x1d82010c0070042 0x101c0a280950012 0x8dc04687450ee6) (w 0x2b0405686650ef6 0x232c17d80370042 0x1c01985a10dfe 0x51402240ab8eca))) (q (q (w 0x2ac3be40458892 0x42055c0070006 0x168437987cf053a 0xcc1f28001000e) (w 0x1df405580210eca 0x1a008c0070006 0x138c00040ab8a1a 0x4401983e50156)) (q (w 0x1c0168c87000e 0xb40088bfb0022 0x28a008c0070006 0x1a24060402d863a) (w 0x12f405d869515ee 0x9a401b846d08d2 0xc345bd87df111e 0x1bd43df866507ca)))))) (q (q (q (q (w 0x8dc379884903de 0x168437d86ff1196 0xb400380330b6e 0x138c01983e50002) (w 0xcc1f280070002 0x1c00180210efa 0x71c3b240018022 0x1dcc01a80070b42)) (q (w 0x41068c308023 0x860008c030d46 0x314005800d0071 0x16840738a1b0dfe) (w 0x1c000859d0332 0x2340088145080e 0x1c422872a801b 0x11bc1bd838f0002))) (q (q (w 0x6640748061007a 0x33c0a284070b3a 0x14c01082a3018e 0x1a1c601800b0056) (w 0x1bfc33286f30f9e 0x28400380010b42 0x34044808d0136 0x18439640218022)) (q (w 0x16740cc80e9108a 0x51420380030002 0x28400580c70022 0x84046800d0136) (w 0x2e7c073400d800e 0x10d401c8c3902ba 0x1a1c04680ad0602 0x42d086ff0cca)))) (q (q (q (w 0x66418082f3000e 0x168437f88cb0b3a 0x23420380070002 0xacc38040218022) (w 0x340038021015e 0x114460284b8801b 0x22449886e3100e 0x2ec3b480e7124a)) (q (w 0x6141348ba30152 0x16740cc8237061a 0x232c0468011080e 0x1bcc3e786ff0cca) (w 0xc006876f0b42 0x120441f80070002 0x460468011001a 0x12e42df82ab18e1))) (q (w 0x61413480750176 0x232c37a8237061a 0x1c00085a10dfe 0x1c001876f0043) (w 0x3600680110e86 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,434216),(1,2089081),(3,983093),(4,1139534415481471191),(6,118210385739829),(7,25760382595489226053896558349919545527977566797852),(9,1032313),(10,2515318403776746949055696645357588),(12,4219177000816017149921387940462633),(14,12953264180),(15,2040039),(16,69825968119837),(17,1613965),(18,11474343244840013709353),(20,136353804181624),(23,68727597441049),(24,11807051219843528228985),(29,122607560253492),(32,9002857885865545457716),(33,74357498236005668642996367),(34,9335065929974876971161),(35,37782510954693659789369373),(36,70126183936239890450153512),(38,16710631448),(39,1139534415145148503),(40,207266062540825),(42,4686022490508124348448),(44,1261030437330010129),(45,604184865318258786297902702644),(46,4095636594410358448172),(49,84121834545192),(50,68010047175511386971242548),(51,84121834528808),(52,9335065933273747882199),(54,74357940935341591244529716),(55,8560118008750942519336),(56,864776894657339417),(57,1040455223410811033),(59,136901613223976),(60,9187050559192185708585),(61,1013416028762390664),(62,1139538264443289764),(63,9002839860471919697972),(65,15100510272),(66,16712015912),(67,1121531562514907176),(70,1245237),(71,6003850764434129941003437680549909),(72,7646782893920501495295865021243417),(73,9408879935014976536617),(74,93089501958333561519136774),(75,138546921832569),(76,105561572974656),(78,84122639949876),(79,572023680109649985),(81,8322285632),(82,6936804518167793008680),(83,980547646868607261539073450007),(88,1013428126611644569),(91,1022659369533132528965334220818),(92,1837537373954220110),(95,14020088513051010760749),(100,16980385985),(102,940942028867070225683328049229),(103,1013428127551135879),(105,1071984268623224872),(107,1031436478075674676),(108,123160135065756),(110,70126183868681498664402984),(112,9076838541685451817000),(113,8120705049),(114,67103352950413652806238343),(117,4095636603756207259692),(118,105562780213273),(121,572023680512360473),(125,7748194942240917650452603566669868),(128,113945944534679557235023894),(130,1031410636598706216),(131,1099008066954502340),(134,1144020420103487504),(138,65976536473625),(150,85772108046369),(154,136904298946775),(164,1013428677172764817),(167,1139534412393979956),(182,689131016531525672),(183,70126183868674899044253736),(186,1121531562246217780),(188,9334881261495541506100),(189,9335124485017309995060),(190,1026915284114505769),(194,170427658084359),(199,574460400068223070638363279400),(212,76473007694820935024934952),(214,8560118009300832780328),(217,9002857885867223318580),(218,12483698728),(230,15638241320),(240,106115556941876),(242,106115287646248),(253,11879456808),(254,11879702568),(256,1062975419294580776),(259,101715093651496),(267,36573843186811537583292441),(268,1116998273120534569),(273,69827109068825),(274,9408875427566454497470),(276,8560118002702890442792),(277,572024229395660865),(279,136903694680104),(282,1148554808673902644),(288,12550823988),(296,1139547610291675188),(297,9002839868169239298100),(299,846777896022474804),(311,139096341872727),(312,1108012517094187048),(314,136902151184436),(315,1121520017039089871),(319,1031448023484866600),(322,62644250834191154023465735342528995366),(323,14906365363179219132454),(325,12953460776),(328,1148554810553204776),(331,1013430876934185105),(336,1842040971433844782),(343,85770296369245),(347,8560118009300698333224),(354,2398355973651537510408),(356,16712114228),(360,139100906020916),(362,16443547700),(367,125905154768936),(370,139100905775156),(378,11806488233050628382752),(423,113949818828330340369227838),(425,4686036011202611175489),(426,9002857885867223064628),(438,115464517409335318783057928),(439,12101532537847171022856),(450,1711436586065436741),(460,126035202730826948493983789),(472,134698496884788),(484,139100905914420),(488,2080982),(492,40878264097695866566059366890449608712),(497,105563586273341),(501,1396185707030372393),(504,1121522216397635737),(505,8449437545956878884916),(507,1022420481855488052),(509,1022418281489924148),(522,139101979516980),(526,562985691508899862),(527,1008928926910218396),(528,1139547610023649464),(538,1441187619047546897),(539,3542193746400837730332),(540,127008962355252),(542,572025880273846364),(556,945824578020953225473837973548),(563,210015244525627),(568,139101174472756),(578,945824578020953225473837916204),(582,1139548159778988084),(592,216060880781411),(596,13134644787616005505101),(602,1062977070777794724),(609,463918593730748438),(612,136903627317300),(613,1121531562716307508),(635,1139536614906896436),(637,65289927187891973176582196),(646,69827109331009),(679,8781713155606768705588),(753,7647018131244049389835519529590825),(757,9113736533432499208244),(759,218258896773124),(766,9408956496201593987111),(768,170432825442329),(772,222652312633348),(775,4685936918815998222377),(778,139104932896956),(779,1121523864993734708),(782,1121520016703365172),(785,3514649),(786,3547417),(787,3350811),(795,136905774579814),(800,999917878962077875),(801,3481897),(803,3547433),(805,1878070867628875802),(814,983142),(818,3547445),(819,163285999861785),(832,37783433323410446352719904),(835,3547457),(840,3514697),(841,3285359),(843,139103322087612),(846,4686017987456105054240),(854,3514711),(859,1040471),(866,170432825843765),(868,3416421),(873,314474553374930043264500744252),(874,3481959),(883,4095636594410358423596),(888,4464580475937247166496),(921,1135033558257049705),(927,1116976278525190177),(941,139103724937380),(978,175926223011869),(979,1540287703718486098),(980,1720444885033271358),(990,210015244755041),(991,3416445),(992,140203706269907),(996,170428463489046),(999,3383679),(1003,15905816676),(1007,4686036011203483729982),(1031,16980549684),(1032,3320765255823988736044),(1044,86321931657268),(1045,84122639171612),(1060,3383655),(1068,11806488200064071442464),(1076,136901614051380),(1077,136901613223960),(1083,49186385326458575875424773454640259110),(1091,1720444885033271361),(1097,56630687637529),(1100,69827109330969),(1109,37783433354935644885319712),(1111,292754868647698440),(1116,10920940892388331929625),(1117,127008962699471),(1125,3547447),(1129,544992183921745945),(1131,1139538264443338916),(1132,864776896871931929),(1133,153933574250504),(1137,1396172513494769689),(1142,170428664692761),(1152,1400679964164792361),(1161,257522661627167870579594543126),(1168,1013428677844263072),(1171,869295894897680544),(1177,4686036011203080994878),(1180,9076843046387410083975),(1188,572025878663102529),(1200,1720545490481430553),(1204,13208337187768912887849),(1206,126457864577158),(1214,1720444884831576111),(1216,10921017483819036778504),(1236,1333122117302255641),(1248,4021840617514677665836),(1249,1819489987478298665),(1251,4686022485558174384160),(1258,139103590383803),(1261,8412152194057900466201),(1271,3800322035702082773000),(1298,1099008066954502308),(1303,140204444524728),(1307,9187523506980571775128),(1311,572025880273862718),(1330,544953148775776264),(1335,1612345298226176041),(1350,1121530463204942039),(1357,702640713217089569),(1360,25233924137),(1369,4464404832802060869649),(1418,4612231011161266962461),(1429,9003056068993060470933),(1434,6287802019076645556862311177797636),(1445,1139538264174731440),(1458,139104932896952),(1460,13209264929842041069615),(1469,572025880273813598),(1474,170432825540633),(1475,136903760986136),(1498,1711437685778645084),(1501,27039163078392112585850225518999891879081376104454),(1503,113945944440104513876533289),(1506,8227819880554569383974),(1513,12101532530699741241369),(1530,14020088513049668362285),(1536,19647295278696244109811718),(1549,1013430876934242449),(1557,851246857006358557),(1580,136904567431383),(1582,67402226679026490905428000),(1587,139103322218702),(1597,1396185710385766425),(1601,123710025162956),(1611,9408979025201693458618),(1612,126459139006569),(1613,1026904286045216792),(1618,544958097047887892)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2733371 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x3400084ef000d 0x2ec5dd8094801b 0x1ef423380150f92 0x32c010830d030a) (w 0x1f3c3328647011a 0x232c1f582370de6 0x1c00085a10dfe 0x3418e80030efa)) (q (w 0x2c43a24011800e 0xc046877d0042 0x443b9800d000e 0x1bcc3e7836c801b) (w 0x32008c6fd0d22 0x1dc4003800109de 0x1bfc465877d0d8a 0x13bc00380030b42))) (q (q (w 0x178a000c001000e 0xa142d3400788a2 0x1322006c2fb030e 0x403640158002) (w 0x4cc04885a68043 0x232c63d402b85f6 0x13bc04f402d8dfe 0xb7c0e6807c8067)) (q (w 0xb444ea40358002 0x1dc04340378002 0x24c3cc40398002 0x12e02588da807b) (w 0x216417a80fb110d 0x128405b40538b6e 0x1ea429486df0d26 0x1862db8011147e)))) (q (q (q (w 0x26040e28b69042d 0x182036c1871352 0x99413186f30f9e 0x2994040808f0306) (w 0x191c02f84ef194a 0x1860008aa10dfe 0x1d621b838506dd 0x27041c1838517a5)) (q (w 0x13bc2db8bb5017e 0x21e02f89ee8103 0x1bd43df80750101 0x17c2d186fd0d22) (w 0x118c4e340758b6e 0x189c00782a08103 0x10bc21480b90552 0x118c180822b0102))) (q (q (w 0x1584489400f8b6e 0xd340c384c30abe 0x68400b836a8103 0x5e345863d00ae) (w 0x15e00082070e6d 0x63c005809d0e6d 0xf24168802703fa 0x235c10083f707f6)) (q (w 0x40e682df0a1e 0x15f462e8402804f 0x6cc12982a31656 0x7ec0da8a9b0482) (w 0x18c06382b70092 0x17ac07082af05aa 0x16dc08281cd05be 0x19c0b740498002))))) (q (q (q (q (w 0x1243be40678016 0x1fc2f580e100ce 0x40e682df05aa 0x15c013877b0e6e) (w 0xc3bc40278ee2 0x24ca013c0270093 0xbec27285a1000e 0x1de4019877c800f)) (q (w 0x2f142f14027804e 0xce17d84e5030e 0x1cda013c049004d 0x1260008765003a) (w 0x226000801d0ec9 0xf22013c0270091 0x19c1fb806300de 0x1fc0e6875b11ae))) (q (q (w 0x1be00082df05aa 0x1bc3bd83530ef9 0x15e013800300ae 0x169c5df834f0eed) (w 0x13bc3bb84f105f6 0xc02b877d0c1e 0x1243bc8737004e 0xc44c877c804f)) (q (w 0x16c12b4027804e 0xb7c16a81e103ca 0x1de202bc001039a 0x21ac5b24027804e) (w 0x16e01380010ef6 0x116c08280470e89 0x1343be8079069a 0x185c3b8859d0cba)))) (q (q (q (w 0x44348a2f09fa 0x11e39b802700b6 0x1df41b082fb07b1 0x1dc41a48c97000a) (w 0x15f406c8391083e 0x61c449805f0ae2 0x1f425a876511b2 0x11c4172807711ae)) (q (w 0x18545b2803704a2 0x129c32e87d70ef6 0x13f42ce801f0902 0x1601380470002) (w 0x1544a48433001d 0x1dc148877d0b6e 0x167432e813f05aa 0x167432e80870002))) (q (q (w 0x165451b400f827e 0x13600082750996 0x134002800f0ec9 0x9c02380cb09fa) (w 0x101c00340058902 0x13942d08bbf0ee2 0x4c27b81050ef6 0x439b801d0eca)) (q (w 0x7ec5598724801f 0x18c1f182b70416 0x1bc03f80670ef6 0xb5416f81cd040e) (w 0x1cdc00e87650976 0x143b9800f0e8a 0xbec58a40278002 0x101c006404789ca)))))) (q (q (q (q (q (w 0x11c3bd826f0ee2 0x3c3a2802709ca 0x1d9400287730026 0x360008737003a) (w 0x439b886b07e1 0x4dc1148724801f 0xf8c28285b71156 0x414259877b0e8a)) (q (w 0xb5416f820700de 0x4c39b801d0eca 0x143b9800f0ef2 0x13c3b840278002) (w 0xdc0e0853102f6 0x11e00084390ef6 0x191c0c1802310ed 0x1bfc02e86e7021e))) (q (q (w 0xeac15182a90572 0x1f7c36989330b42 0x4c17d82d509de 0x13c4251801d0eca) (w 0x143b981450eee 0x41a011c0011052 0x10f42828a2501ae 0xb540118427088e)) (q (w 0x1ddc00980050ee6 0x13bc36940238002 0x9c023802307c6 0xbec3bb84a309e2) (w 0x3c3bc8013001a 0x1cdc3b9801d0eca 0x6ca006c001000a 0x413a400f8002)))) (q (q (q (w 0x9e00082c88047 0xb52023c001101d 0x4172404d8002 0x156000882a809f) (w 0xf2202dc0010761 0x41f9405d8002 0x19e000841480c7 0xd52037c00113b5)) (q (w 0x427b40798002 0x1fe00084fa80fb 0x17aa043c0010919 0x430e408d8002) (w 0x246000854e811f 0x10e2049c0010995 0x40ba40958002 0x27600088288137))) (q (q (w 0x1da04fc00102f1 0x416f40778002 0x76000801c8143 0x792055c001040d) (w 0x402040ad8002 0x2be000814e8083 0x292058c0010469 0x403240a58002)) (q (w 0x2d600081a880cb 0x26a000c0010075 0x23401c403b8b22 0x143b9403980ee) (w 0x24429881c08137 0xae40754091812a 0x1b4c49987df0552 0x319c1e580b4816f))))) (q (q (q (q (w 0x1f40184035806a 0x1bfc34380cb063a 0xc604d800d0b46 0xc43a687330055) (w 0x1e7c00680970976 0xae04d8c59006a 0x704288802106f5 0x22ec2cd8271144a)) (q (w 0x1e6c010c4a3012a 0xd4050804d0056 0x88c3bc402b8136 0xc604d8c59001a) (w 0x3164006802f0ef1 0x1e62015c02b0136 0x86050804d0042 0x31643bc82fb11a5))) (q (q (w 0x143c01b8090806b 0xd411187990f3e 0x4c3bc403598b2 0xbc62c8035006f) (w 0xbe006809b0056 0x17c065873f115d 0xc401787a10bfa 0x3404d8c590056)) (q (w 0xbe00183d08057 0xe2018c0e30019 0xa401ac1cd0142 0x1dc2014c02b0062) (w 0x197400680399126 0xa601580310052 0xf201ac0350ef1 0xf63c287a11126)))) (q (q (q (w 0x61c17c80b30589 0x45400f878300be 0xc40148035007a 0xa604d800d0056) (w 0x34c06e82030359 0x1d12015c0ad0516 0xa2c02b82b70096 0x7340508765015a)) (q (w 0x342d186ff0c4a 0x6c03140318052 0x25b403584910c82 0xac01f892707aa) (w 0x6b415b80dd1906 0x2b4145827f0976 0x734018876b0042 0xa400680cb0142))) (q (q (w 0x168a00dc09b18b2 0x140514021805a 0x8400d402b8052 0x11a403a4021801a) (w 0x1bfc4658961023a 0x17c00886f30f9e 0x129c03084ef0b46 0x3400d83e5000a)) (q (w 0x1b2002c0210056 0x212437f86471196 0x13bc02f85a30de6 0xf5449c80188023) (w 0x1cb4086807b0236 0x2cc02c804314ca 0x22ec2cd805f0196 0x443ce84a309e2))))))) (q (q (q (q (q (q (w 0x1bfc31280050132 0xa404d80030b46 0x31643bc800d0036 0x224c3c240038136) (w 0x55c33389a8800b 0x13f40118093011a 0x1d9401a8187000a 0x340148003005e)) (q (w 0x16001802f0cba 0x3401788930069 0x24a008c0030ee2 0xd401e84fd0c6e) (w 0xbc00280110eca 0x26c00680290006 0x1603b84208007 0x1de2006c0ef0c95))) (q (q (w 0x1cda008c765011e 0x14343b94019803a 0x40200dc7650ef2 0x6200ec0530226) (w 0x1de43b9801b1132 0x6e00187748033 0x21403b85950b55 0x863b88019004e)) (q (w 0x2a41a5802504d9 0x8e0c383fd07f2 0x54001806f0e6d 0x1dc43b980190042) (w 0x1dc11740198d6e 0x9626e80cc8043 0x51403480010215 0x1124027809f013a)))) (q (q (q (w 0x2a000c4070156 0x294020837b019e 0x2405580470d2e 0x319c60d400b880e) (w 0x46c09589210e3e 0x2c15187a50de2 0x101c2d086ff0d0e 0x1cdc00c82fb0002)) (q (w 0x1cc1bd40018ef6 0x1740fe8b4b1932 0x101c26d800b0012 0x640008c9b0006) (w 0x112000c0030ef6 0x30ac38f400b880e 0x319c1bd82970d2e 0x2421a877700e6))) (q (q (w 0x1bfc343800b080e 0x6420380330b42 0x6c27585a105f6 0x1dc43bd80010e6e) (w 0x39403f816c8003 0x1d1402a814500ca 0x114458a84070156 0x13a400c82fb1266)) (q (w 0x2042004c0010036 0x11a405b800b804a 0x1f7c499897d0756 0x1f3c36483010d3a) (w 0x1bfc34382f50de6 0x168437a87bf17ea 0x1dc2014c01b0b6e 0x7444340098012))))) (q (q (q (q (w 0x2fd437f8687000e 0x42db86f50f7e 0x13ac2d086f30f9e 0x2400c84070036) (w 0x9424240078ee2 0xa4089810104d2 0x2fd436486ff1196 0xbec2db86f50f7e)) (q (w 0x168437987cf110e 0x1c64d80010036 0x543bc40018006 0x19c13b837a800f) (w 0x1cda004c1350892 0x2240008771000e 0x168c02880018e6e 0x1c0418018800f))) (q (q (w 0xe6400586e6800f 0x11a40f8855f047a 0x2dec3008b8508da 0x1b2437f88cb01e6) (w 0x6c2d086f50f7e 0x13a400080070b6e 0x143bc40078036 0x5f400740058ef6)) (q (w 0x242bd821900f2 0x32402780af010e 0x344e140098006 0xd4404586091802) (w 0x25a40688161041a 0x1b5431189a91172 0x19a4336866f0c86 0x1d14471818700be)))) (q (q (q (w 0x2cc09382fb0cba 0x16c3bd80050012 0x400d80190196 0x1dec0648765000e) (w 0x13b400240098032 0x6c3b880090032 0x1c3bc4005800e 0x1c7425484588013)) (q (w 0x107433488cb0d92 0x1a0424f88e30166 0x64008865d05f6 0x1c000801b0b6e) (w 0x24840a4837a800f 0x4003811b01da 0x1014010808f000a 0x2e00c8009026a))) (q (q (w 0x101401080070009 0x1c2002c0090032 0x32c0058005025a 0x64004808f0002) (w 0x240138a8c8003 0x1dc400c800109b6 0x1601b80018d6e 0xa44003c0010ef9)) (q (w 0x160028077004e 0x15840ad8b3504cd 0x29c14387a7033e 0x1ab400b85ef0c12) (w 0x212446586470d22 0x2f406186d90dae 0x2e1c0408a6f069a 0x1df401b87370162)))))) (q (q (q (w 0x19740c3877509be 0xc00080050026 0x14449806e8013 0x24024400b8006) (w 0x4009865d0016 0xec39b40098ee6 0x240038001006e 0x23b429189008017)) (q (w 0x89417780230f82 0x127c0c3840508ea 0xe400f859109be 0xdc009865d0eea) (w 0x1400480070016 0xe2001c0010006 0x24009865d0022 0x400280030016))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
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
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h36 h42 h44 h58 h59 h64 h91 h100 h106 h120 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3995 u42 42) u106 106)
  have u81 := (R (R Z3996 u42 42) u106 106)
  have u33 := (R (R Z4081 u42 42) u106 106)
  have u97 := (R (R Z4082 u42 42) u106 106)
  have u53 := (R (R Z4118 u42 42) u106 106)
  have u117 := (R (R Z4119 u42 42) u106 106)
  have good : Claims4 f s2733371 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1167 85),Z2221,Z3318⟩,⟨(R u1 Z408 1),Z1439,Z2435,Z3615⟩,⟨Z674,(R u15 Z1563 15),Z2688,Z3866⟩,⟨Z936,(R u37 Z1907 37),(R u121 Z2944 121),Z4125⟩⟩,⟨⟨(R u65 Z67 65),(R u120 Z1218 120),(R u101 Z2317 101),Z3436⟩,⟨Z496,(R u85 Z1493 85),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3701⟩,⟨(R u15 Z780 15),Z1620,(R Z2804 u117 117),Z3901⟩,⟨(R Z1013 u28 28),(R u37 Z1960 37),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),Z4166⟩⟩,⟨⟨(R u65 Z118 65),(R u121 Z1268 121),Z2359,Z3510⟩,⟨(R u27 (R u15 Z531 15) 27),Z1519,(R Z2616 u59 59),Z3763⟩,⟨Z797,Z1712,(R u120 Z2888 120),Z3938⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u36 Z2018 36),(R u121 Z3132 121),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z172,Z1340,(R u15 Z2391 15),Z3568⟩,⟨Z609,Z1543,Z2651,Z3822⟩,⟨Z899,(R (R Z1814 u97 97) u100 100),(R u57 Z2928 57),Z4047⟩,⟨(R u85 Z1112 85),(R u121 Z2106 121),Z3209,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1171 85),Z2259,Z3325⟩,⟨Z459,(R Z1443 u91 91),(R (R Z2460 u44 44) u64 64),Z3620⟩,⟨Z700,(R u27 (R u15 Z1570 15) 27),Z2771,Z3875⟩,⟨(R u27 Z954 27),(R u37 Z1913 37),(R u121 Z2976 121),Z4133⟩⟩,⟨⟨(R u65 Z71 65),(R u120 Z1223 120),Z2332,Z3460⟩,⟨Z512,Z1504,(R Z2562 u58 58),Z3719⟩,⟨(R u15 Z784 15),(R (R Z1631 u28 28) u64 64),(R (R Z2829 u53 53) u56 56),Z3911⟩,⟨Z1031,(R u37 Z1970 37),(R Z3099 u128 128),Z1031⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1310 u28 28) u58 58),Z2371,Z3517⟩,⟨(R (R Z559 u79 79) u91 91),Z1527,Z2630,Z3776⟩,⟨Z818,(R (R (R Z1760 u97 97) u100 100) u106 106),(R u120 Z2897 120),Z3952⟩,⟨(R u21 Z1080 21),(R Z2035 u56 56),(R u121 Z3144 121),(R u21 Z1080 21)⟩⟩,⟨⟨Z184,(R (R (R u27 Z1364 27) u28 28) u59 59),(R u15 Z2398 15),Z3574⟩,⟨Z616,Z1547,(R u36 Z2661 36),Z3830⟩,⟨(R Z908 u17 17),(R (R u36 Z1839 36) u44 44),(R u121 Z2932 121),Z4072⟩,⟨(R u21 Z1132 21),(R (R Z2191 u44 44) u59 59),(R (R Z3232 u59 59) u64 64),(R u21 Z1132 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1194,(R (R Z2275 u100 100) u106 106),Z3337⟩,⟨Z470,(R u21 Z1449 21),Z2479,Z3658⟩,⟨(R u15 Z728 15),Z1583,(R u120 Z2791 120),Z3880⟩,⟨Z969,(R u101 Z1936 101),(R u121 Z3026 121),Z4141⟩⟩,⟨⟨(R u1 Z92 1),(R u120 Z1228 120),Z2344,Z3488⟩,⟨(R u15 Z517 15),Z1511,Z2588,Z3742⟩,⟨Z788,Z1643,(R u120 Z2839 120),Z3922⟩,⟨Z1039,(R u101 Z1987 101),(R Z3103 u128 128),Z1039⟩⟩,⟨⟨(R u36 Z151 36),Z1325,Z2382,Z3524⟩,⟨(R Z586 u28 28),Z1533,Z2642,Z3786⟩,⟨Z822,(R u36 Z1775 36),(R (R u120 Z2909 120) u128 128),Z4017⟩,⟨(R u85 Z1103 85),Z2052,(R (R Z3180 u58 58) u64 64),(R u85 Z1103 85)⟩⟩,⟨⟨(R Z323 u5 5),Z1431,Z2411,Z3579⟩,⟨(R Z643 u5 5),(R u27 Z1554 27),(R u120 Z2674 120),Z3854⟩,⟨Z924,(R u37 Z1875 37),(R u121 Z2936 121),(R (R Z4114 u42 42) u106 106)⟩,⟨(R u21 Z1142 21),(R Z2196 u59 59),(R Z3237 u59 59),(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1213,(R u37 Z2284 37),Z3412⟩,⟨(R Z481 u42 42),(R u85 Z1481 85),(R Z2486 u128 128),Z3666⟩,⟨(R u15 Z749 15),(R (R Z1604 u79 79) u91 91),(R u120 Z2795 120),Z3884⟩,⟨Z989,(R u101 Z1941 101),(R u121 Z3037 121),Z4151⟩⟩,⟨⟨(R u1 Z103 1),(R u57 Z1242 57),(R Z2352 u42 42),Z3500⟩,⟨(R u27 Z522 27),Z1515,Z2593,Z3758⟩,⟨Z792,(R Z1655 u128 128),Z2849,Z3930⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z2000 101),(R u57 Z3111 57),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z158,Z1336,Z2387,Z3546⟩,⟨(R (R Z591 u28 28) u44 44),Z1539,Z2646,Z3792⟩,⟨Z894,Z1809,(R u57 Z2924 57),Z4025⟩,⟨(R u85 Z1108 85),(R u57 Z2076 57),(R Z3205 u128 128),(R u85 Z1108 85)⟩⟩,⟨⟨Z403,Z1435,Z2420,Z3602⟩,⟨(R (R Z665 u69 69) u79 79),(R u27 (R u15 Z1559 15) 27),(R u120 Z2680 120),Z3861⟩,⟨Z929,(R u101 Z1895 101),(R u121 Z2940 121),(R (R Z4121 u42 42) u106 106)⟩,⟨(R u85 Z1156 85),Z2217,(R Z3261 u128 128),(R u85 Z1156 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1168 85),Z2222,Z3319⟩,⟨(R u1 Z417 1),Z1440,Z2439,Z3616⟩,⟨Z678,(R u27 (R u15 Z1565 15) 27),(R u120 Z2691 120),Z3868⟩,⟨(R u27 Z941 27),(R u37 Z1908 37),(R u121 Z2945 121),Z4126⟩⟩,⟨⟨(R u65 Z68 65),Z1219,(R u101 Z2320 101),Z3437⟩,⟨Z497,Z1500,(R u121 Z2516 121),Z3703⟩,⟨(R u15 Z781 15),(R Z1627 u28 28),Z2806,Z3903⟩,⟨(R Z1014 u28 28),(R u37 Z1961 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4167⟩⟩,⟨⟨(R u65 Z126 65),(R u121 Z1271 121),Z2365,Z3512⟩,⟨(R u27 Z532 27),Z1520,(R Z2618 u59 59),Z3764⟩,⟨Z815,(R u36 Z1724 36),(R u120 Z2889 120),Z3946⟩,⟨Z1076,(R u36 Z2022 36),(R u121 Z3137 121),Z1076⟩⟩,⟨⟨Z175,(R u27 Z1355 27),(R u15 Z2392 15),Z3569⟩,⟨Z612,Z1544,(R u36 Z2655 36),Z3823⟩,⟨Z901,(R u36 Z1819 36),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4049⟩,⟨Z1129,(R u121 Z2109 121),(R Z3210 u128 128),Z1129⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1182,Z2268,Z3327⟩,⟨Z460,(R Z1444 u91 91),(R (R Z2461 u44 44) u64 64),Z3652⟩,⟨Z720,(R u27 Z1571 27),(R (R Z2776 u53 53) u56 56),Z3876⟩,⟨(R u27 Z956 27),(R u101 Z1932 101),(R u121 Z2977 121),Z4134⟩⟩,⟨⟨Z88,(R u120 Z1224 120),Z2333,Z3463⟩,⟨(R u15 Z513 15),Z1506,(R Z2563 u58 58),Z3721⟩,⟨(R u15 Z785 15),(R (R Z1632 u28 28) u64 64),(R (R Z2830 u53 53) u56 56),Z3916⟩,⟨Z1036,(R u37 Z1972 37),(R Z3100 u128 128),Z1036⟩⟩,⟨⟨Z141,(R (R Z1311 u28 28) u58 58),Z2375,Z3519⟩,⟨Z565,Z1529,Z2636,Z3778⟩,⟨Z819,Z1765,(R (R u120 Z2906 120) u128 128),Z3953⟩,⟨(R u21 Z1081 21),(R u120 Z2045 120),(R u121 Z3150 121),(R u21 Z1081 21)⟩⟩,⟨⟨(R Z189 u100 100),(R (R (R u27 Z1365 27) u28 28) u59 59),(R u15 Z2401 15),Z3575⟩,⟨Z617,Z1550,Z2662,Z3833⟩,⟨Z920,(R (R u36 Z1842 36) u44 44),(R u121 Z2933 121),Z4076⟩,⟨(R u21 Z1133 21),(R (R Z2193 u44 44) u59 59),(R (R Z3233 u59 59) u64 64),(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1199,Z2276,Z3339⟩,⟨Z471,(R u21 Z1452 21),(R Z2482 u128 128),Z3661⟩,⟨(R u15 Z731 15),Z1588,(R u120 Z2792 120),Z3881⟩,⟨Z972,(R u101 Z1937 101),(R u121 Z3027 121),Z4145⟩⟩,⟨⟨(R u1 Z99 1),Z1229,Z2345,Z3489⟩,⟨(R u27 (R u15 Z518 15) 27),Z1512,Z2589,Z3746⟩,⟨Z789,Z1644,(R u120 Z2840 120),Z3923⟩,⟨Z1040,(R u101 Z1995 101),(R Z3104 u128 128),Z1040⟩⟩,⟨⟨Z155,Z1328,Z2383,Z3525⟩,⟨(R (R Z588 u28 28) u44 44),Z1536,Z2643,Z3787⟩,⟨Z823,Z1782,(R (R u120 Z2910 120) u128 128),Z4019⟩,⟨(R u85 Z1104 85),(R u120 Z2053 120),(R (R Z3181 u58 58) u64 64),(R u85 Z1104 85)⟩⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z1432,Z2413,Z3591⟩,⟨Z650,(R u15 Z1556 15),Z2675,Z3858⟩,⟨Z925,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2937 121),(R (R Z4115 u42 42) u106 106)⟩,⟨(R u21 Z1143 21),Z2198,(R Z3258 u128 128),(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u120 Z1215 120),(R u37 Z2287 37),Z3432⟩,⟨Z486,(R u85 Z1482 85),(R Z2487 u128 128),Z3668⟩,⟨Z777,(R (R Z1605 u79 79) u91 91),Z2796,Z3885⟩,⟨Z990,Z1957,(R u121 Z3039 121),Z4152⟩⟩,⟨⟨(R u1 Z104 1),(R u57 Z1245 57),(R Z2354 u42 42),Z3505⟩,⟨(R u27 (R u15 Z524 15) 27),Z1516,Z2594,Z3759⟩,⟨Z793,(R Z1656 u128 128),Z2850,Z3931⟩,⟨(R u85 Z1060 85),Z2009,(R u57 Z3112 57),(R u85 Z1060 85)⟩⟩,⟨⟨(R u36 Z159 36),Z1337,Z2388,Z3563⟩,⟨Z592,Z1540,Z2647,Z3816⟩,⟨Z896,Z1810,(R u57 Z2925 57),Z4031⟩,⟨(R u85 Z1109 85),(R u57 Z2080 57),(R Z3206 u128 128),(R u85 Z1109 85)⟩⟩,⟨⟨Z404,Z1436,Z2425,Z3604⟩,⟨(R (R Z668 u69 69) u79 79),(R u27 Z1560 27),Z2682,Z3862⟩,⟨(R Z930 u81 81),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2941 121),(R (R Z4122 u42 42) u106 106)⟩,⟨(R u85 Z1157 85),Z2218,(R Z3262 u128 128),(R u85 Z1157 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1169 85),Z2255,Z3321⟩,⟨(R u65 Z443 65),(R Z1441 u91 91),(R (R Z2456 u44 44) u64 64),Z3618⟩,⟨Z684,(R u27 Z1566 27),Z2753,Z3873⟩,⟨(R u27 Z944 27),(R u37 Z1910 37),(R u121 Z2973 121),Z4130⟩⟩,⟨⟨(R u65 Z69 65),(R u120 Z1221 120),Z2325,Z3439⟩,⟨Z499,Z1501,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3716⟩,⟨(R u15 Z782 15),(R (R Z1628 u28 28) u64 64),Z2823,(R (R Z3907 u42 42) u106 106)⟩,⟨(R Z1015 u28 28),(R u37 Z1962 37),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),(R Z1015 u28 28)⟩⟩,⟨⟨(R u65 Z128 65),(R u121 Z1280 121),Z2369,Z3514⟩,⟨Z542,Z1521,(R Z2619 u59 59),Z3767⟩,⟨Z816,(R u36 Z1728 36),(R u120 Z2891 120),(R (R Z3950 u42 42) u106 106)⟩,⟨(R u21 Z1077 21),(R u36 Z2024 36),(R u121 Z3138 121),(R u21 Z1077 21)⟩⟩,⟨⟨Z178,(R u27 Z1358 27),Z2394,Z3570⟩,⟨Z613,Z1545,Z2656,Z3824⟩,⟨Z903,(R u36 Z1822 36),(R u121 Z2930 121),(R (R Z4068 u42 42) u106 106)⟩,⟨(R u21 Z1130 21),Z2170,Z3211,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨Z35,Z1187,(R (R Z2271 u100 100) u106 106),Z3328⟩,⟨Z462,(R Z1445 u91 91),Z2466,Z3653⟩,⟨Z722,(R u27 (R u15 Z1572 15) 27),(R (R Z2777 u53 53) u56 56),Z3878⟩,⟨(R Z959 u17 17),(R u101 Z1933 101),(R u121 Z2979 121),Z4139⟩⟩,⟨⟨(R u1 Z90 1),(R u120 Z1226 120),Z2339,Z3465⟩,⟨(R u27 Z515 27),Z1507,(R Z2565 u58 58),Z3722⟩,⟨(R u15 Z786 15),Z1635,(R u120 Z2837 120),Z3917⟩,⟨Z1037,(R u101 Z1985 101),(R Z3101 u128 128),Z1037⟩⟩,⟨⟨Z149,(R (R Z1312 u28 28) u58 58),(R Z2377 u106 106),Z3521⟩,⟨Z566,Z1530,Z2639,Z3783⟩,⟨Z820,(R u36 Z1773 36),(R (R u120 Z2907 120) u128 128),Z3959⟩,⟨(R u21 Z1083 21),Z2046,Z3158,(R u21 Z1083 21)⟩⟩,⟨⟨(R Z191 u100 100),(R (R (R u27 Z1366 27) u28 28) u59 59),(R u15 Z2402 15),Z3577⟩,⟨Z618,Z1551,(R u36 Z2663 36),Z3835⟩,⟨Z922,(R (R u36 Z1843 36) u44 44),(R u121 Z2934 121),Z4077⟩,⟨(R u21 Z1140 21),(R (R Z2194 u44 44) u59 59),(R (R Z3234 u59 59) u64 64),(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1205 u56 56),(R u37 Z2278 37),Z3341⟩,⟨Z473,Z1470,(R Z2484 u128 128),Z3663⟩,⟨(R u15 Z747 15),(R (R Z1600 u79 79) u91 91),(R u120 Z2793 120),Z3882⟩,⟨(R (R Z983 u81 81) u91 91),(R u101 Z1938 101),(R u121 Z3028 121),Z4146⟩⟩,⟨⟨(R u1 Z100 1),Z1235,Z2349,Z3491⟩,⟨(R u15 Z519 15),Z1513,Z2590,Z3747⟩,⟨Z790,Z1653,(R u120 Z2841 120),Z3925⟩,⟨Z1041,(R u101 Z1996 101),Z3105,Z1041⟩⟩,⟨⟨(R u36 Z156 36),Z1331,Z2385,Z3540⟩,⟨(R (R Z589 u28 28) u44 44),Z1537,Z2644,Z3789⟩,⟨(R Z824 u79 79),Z1785,(R (R u120 Z2911 120) u128 128),(R (R Z4023 u42 42) u106 106)⟩,⟨(R u85 Z1106 85),(R u120 Z2057 120),(R (R Z3184 u58 58) u64 64),(R u85 Z1106 85)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1433,Z2414,Z3596⟩,⟨Z651,Z1557,Z2677,Z3859⟩,⟨Z926,(R u101 Z1889 101),(R u121 Z2938 121),(R (R Z4116 u42 42) u106 106)⟩,⟨(R u21 Z1144 21),Z2201,(R Z3259 u128 128),(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1216,Z2299,Z3433⟩,⟨Z488,(R u85 Z1487 85),Z2488,Z3670⟩,⟨(R u15 Z778 15),Z1606,Z2797,Z3886⟩,⟨Z992,Z1958,Z3052,Z4153⟩⟩,⟨⟨(R u65 Z116 65),(R u57 (R u27 Z1248 27) 57),(R Z2355 u42 42),Z3508⟩,⟨(R u27 Z528 27),Z1517,Z2607,Z3760⟩,⟨Z794,(R Z1657 u128 128),Z2851,Z3932⟩,⟨(R u85 Z1062 85),Z2011,(R u57 Z3117 57),(R u85 Z1062 85)⟩⟩,⟨⟨(R u36 Z160 36),Z1338,(R u15 Z2389 15),Z3564⟩,⟨Z604,Z1541,Z2649,Z3817⟩,⟨Z897,Z1811,(R u57 Z2926 57),Z4035⟩,⟨(R u85 Z1110 85),(R (R Z2086 u33 33) u42 42),(R Z3207 u128 128),(R u85 Z1110 85)⟩⟩,⟨⟨Z405,Z1437,(R Z2430 u79 79),Z3613⟩,⟨(R (R Z670 u69 69) u79 79),(R u15 Z1561 15),(R u120 Z2684 120),Z3863⟩,⟨(R Z932 u81 81),Z1905,(R u121 Z2942 121),(R (R Z4123 u42 42) u106 106)⟩,⟨(R u85 Z1159 85),Z2219,Z3263,(R u85 Z1159 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1170 85),Z2256,Z3322⟩,⟨Z455,(R Z1442 u91 91),(R (R Z2458 u44 44) u64 64),Z3619⟩,⟨Z690,(R u15 Z1569 15),Z2770,Z3874⟩,⟨(R u27 Z945 27),(R u37 Z1911 37),(R u121 Z2974 121),Z4132⟩⟩,⟨⟨(R u65 Z70 65),Z1222,Z2329,Z3449⟩,⟨Z502,Z1503,Z2541,Z3718⟩,⟨(R u15 Z783 15),(R (R Z1629 u28 28) u64 64),Z2824,Z3909⟩,⟨Z1020,(R u37 Z1969 37),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z1020⟩⟩,⟨⟨(R u65 Z129 65),Z1288,Z2370,Z3515⟩,⟨Z547,Z1524,Z2627,Z3775⟩,⟨Z817,Z1757,(R u120 Z2892 120),Z3951⟩,⟨(R u21 Z1078 21),(R u36 Z2029 36),(R u121 Z3143 121),(R u21 Z1078 21)⟩⟩,⟨⟨Z181,(R (R (R u27 Z1363 27) u28 28) u59 59),(R u15 Z2395 15),Z3572⟩,⟨Z614,Z1546,(R u36 Z2657 36),Z3825⟩,⟨(R Z906 u17 17),(R u36 Z1825 36),(R u121 Z2931 121),Z4070⟩,⟨(R u21 Z1131 21),Z2188,Z3231,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1193,(R (R Z2273 u100 100) u106 106),Z3333⟩,⟨Z465,Z1447,Z2472,Z3654⟩,⟨Z723,(R u15 Z1573 15),(R u120 Z2790 120),Z3879⟩,⟨Z968,(R u101 Z1934 101),(R u121 Z2981 121),Z4140⟩⟩,⟨⟨(R u1 Z91 1),(R u120 Z1227 120),Z2343,Z3467⟩,⟨Z516,Z1510,Z2580,Z3737⟩,⟨(R u15 Z787 15),Z1638,(R u120 Z2838 120),Z3918⟩,⟨Z1038,(R u101 Z1986 101),Z3102,Z1038⟩⟩,⟨⟨(R u36 Z150 36),(R (R Z1314 u28 28) u58 58),(R Z2380 u106 106),Z3522⟩,⟨Z567,Z1532,Z2641,Z3784⟩,⟨Z821,(R u36 Z1774 36),(R u120 Z2908 120),Z3960⟩,⟨(R u21 Z1085 21),(R u120 Z2051 120),(R (R Z3179 u58 58) u64 64),(R u21 Z1085 21)⟩⟩,⟨⟨Z288,(R (R u27 Z1367 27) u59 59),Z2409,Z3578⟩,⟨(R u15 Z621 15),Z1553,(R u36 Z2667 36),Z3837⟩,⟨Z923,(R (R u36 Z1844 36) u44 44),(R u121 Z2935 121),Z4078⟩,⟨(R u21 Z1141 21),(R (R Z2195 u44 44) u59 59),(R (R Z3236 u59 59) u64 64),(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1206 u56 56),(R u37 Z2281 37),Z3388⟩,⟨Z476,(R u85 Z1475 85),(R Z2485 u128 128),Z3665⟩,⟨(R u15 Z748 15),(R (R Z1602 u79 79) u91 91),(R u120 Z2794 120),Z3883⟩,⟨(R (R Z988 u81 81) u91 91),(R u101 Z1939 101),(R u121 Z3036 121),Z4147⟩⟩,⟨⟨(R u1 Z102 1),(R u57 (R u27 Z1239 27) 57),(R Z2351 u42 42),Z3495⟩,⟨(R u27 Z520 27),Z1514,Z2591,Z3756⟩,⟨Z791,(R Z1654 u128 128),(R u120 Z2842 120),(R (R Z3929 u42 42) u106 106)⟩,⟨(R u21 Z1044 21),(R u101 Z1998 101),(R u57 Z3106 57),(R u21 Z1044 21)⟩⟩,⟨⟨(R u36 Z157 36),Z1335,(R u15 Z2386 15),Z3545⟩,⟨(R (R Z590 u28 28) u44 44),Z1538,Z2645,Z3791⟩,⟨Z883,Z1808,(R u57 Z2923 57),Z4024⟩,⟨(R u85 Z1107 85),(R Z2059 u100 100),Z3204,(R u85 Z1107 85)⟩⟩,⟨⟨Z400,Z1434,Z2416,Z3598⟩,⟨Z654,(R u27 Z1558 27),(R u120 Z2678 120),Z3860⟩,⟨Z927,(R u101 Z1891 101),(R u121 Z2939 121),(R (R Z4117 u42 42) u106 106)⟩,⟨Z1154,Z2205,(R Z3260 u128 128),Z1154⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u120 Z1217 120),(R u101 Z2304 101),Z3434⟩,⟨Z491,(R u85 Z1490 85),(R u57 Z2490 57),Z3690⟩,⟨(R u15 Z779 15),Z1614,Z2799,Z3896⟩,⟨(R Z1011 u28 28),(R u37 Z1959 37),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4165⟩⟩,⟨⟨(R u65 Z117 65),(R u57 (R u27 Z1251 27) 57),Z2358,Z3509⟩,⟨(R u27 (R u15 Z529 15) 27),Z1518,(R Z2615 u59 59),Z3762⟩,⟨Z796,(R Z1658 u128 128),(R Z2858 u117 117),Z3937⟩,⟨(R u85 Z1066 85),(R u36 Z2016 36),(R u57 Z3118 57),(R u85 Z1066 85)⟩⟩,⟨⟨(R u36 Z161 36),Z1339,Z2390,Z3566⟩,⟨Z606,Z1542,(R u36 Z2650 36),Z3820⟩,⟨Z898,(R (R Z1813 u97 97) u100 100),(R u57 Z2927 57),(R (R Z4039 u42 42) u106 106)⟩,⟨(R u85 Z1111 85),(R u121 Z2102 121),(R Z3208 u128 128),(R u85 Z1111 85)⟩⟩,⟨⟨Z406,Z1438,(R Z2432 u79 79),Z3614⟩,⟨Z671,Z1562,(R u120 Z2686 120),Z3864⟩,⟨(R Z934 u81 81),(R u37 Z1906 37),(R u121 Z2943 121),Z4124⟩,⟨(R u85 Z1166 85),Z2220,Z3317,(R u85 Z1166 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
