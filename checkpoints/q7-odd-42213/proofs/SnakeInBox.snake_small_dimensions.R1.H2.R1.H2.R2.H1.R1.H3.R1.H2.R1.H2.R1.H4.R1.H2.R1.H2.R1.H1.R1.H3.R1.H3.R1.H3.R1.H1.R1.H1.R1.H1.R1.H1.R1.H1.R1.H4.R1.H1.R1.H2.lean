import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2722680 : Store4 := (node (node (node (node (node (lf 57349) (lf 132504104607917) (lf 61029942616135) (lf 3473791)) (node (lf 46732801122323) (lf 1564735) (lf 811059) (lf 1753174)) (node (lf 3959660571) (lf 7315497029) (lf 3326217) (lf 3959660571)) (node (lf 1324087980348203014) (lf 6510321741) (lf 3391829) (lf 1324087980348203014))) (node (node (lf 13221568645) (lf 1387141674136010772) (lf 16175145191) (lf 116558433779736)) (node (lf 99516339626131) (lf 8523341871) (lf 3080313) (lf 126458199326806)) (node (lf 6375612443) (lf 14027448463) (lf 3244331) (lf 6375612443)) (node (lf 127555161325704) (lf 53332690001999) (lf 3490145) (lf 127555161325704))) (node (node (lf 13356032135) (lf 1531963) (lf 1957999) (lf 126454307012636)) (node (lf 1677910023) (lf 106115557105825) (lf 1720444884832075870) (lf 139654083887216)) (node (lf 18143888220177) (lf 5839151123) (lf 3424567) (lf 18143888220177)) (node (lf 8707709976289488437388) (lf 140202833862863) (lf 3211631) (lf 8707709976289488437388))) (node (node (lf 95667176464518) (lf 4362575917) (lf 62129856913457) (lf 123157516910646)) (node (lf 118207768879239) (lf 125908377182341) (lf 3162371) (lf 118207768879239)) (node (lf 123705863905425) (lf 1540282755446259734) (lf 3342661) (lf 123705863905425)) (node (lf 16040583343) (lf 194620404039779) (lf 3449251) (lf 16040583343)))) (node (node (node (lf 1204357) (lf 3691421747) (lf 61029808365607) (lf 85771570872336)) (node (lf 46730922074117) (lf 35738356211759) (lf 2040039) (lf 1966192)) (node (lf 120409073885339) (lf 14832738501) (lf 3375385) (lf 120409073885339)) (node (lf 15503581351) (lf 6241755165) (lf 3359063) (lf 15503581351))) (node (node (lf 1105927) (lf 12148048020) (lf 1117024664621465828) (lf 126454038577176)) (node (lf 99516339658901) (lf 140200686117047) (lf 1040507) (lf 126458870415456)) (node (lf 10551960982613844475918) (lf 53331750395921) (lf 3211569) (lf 10551960982613844475918)) (node (lf 1532079) (lf 6510338127) (lf 3342691) (lf 1532079))) (node (node (lf 1188959098322862084) (lf 4228341811) (lf 69826572574799) (lf 100067638165556)) (node (lf 47830433718279) (lf 1153027620231151792) (lf 1153061708313116862) (lf 47830433718279)) (node (lf 53330676293661) (lf 1531274456545771588) (lf 3522875) (lf 53330676293661)) (node (lf 7449485359) (lf 1585320401457348688) (lf 3375473) (lf 7449485359))) (node (node (lf 1543675923) (lf 4094009373) (lf 13577312605488242360368) (lf 136351656640566)) (node (lf 18143619768341) (lf 56630687948871) (lf 3252619) (lf 18143619768341)) (node (lf 55528894341157) (lf 8255168603) (lf 3162443) (lf 55528894341157)) (node (lf 35737416605713) (lf 59930430971973) (lf 3187075) (lf 35737416605713)))) (node (node (node (lf 1409359877) (lf 3691405331) (lf 13208364209916567371814) (lf 126453501706256)) (node (lf 46732801187861) (lf 69823350956079) (lf 2089175) (lf 123159530176596)) (node (lf 51131384602653) (lf 7449747535) (lf 3522847) (lf 51131384602653)) (node (lf 11879637157) (lf 123709890928845) (lf 3539287) (lf 11879637157))) (node (node (lf 2617434119) (lf 34638307680279) (lf 7584194605) (lf 98966515908636)) (node (lf 117110136316053) (lf 35738356260913) (lf 8523833403) (lf 126459138850916)) (node (lf 4362346525) (lf 132506252353743) (lf 3309875) (lf 4362346525)) (node (lf 4094042157) (lf 8523604059) (lf 3457381) (lf 4094042157))) (node (node (lf 9731907717) (lf 1548349) (lf 69826438094895) (lf 123157382692916)) (node (lf 47832446984211) (lf 1153027620096835744) (lf 141304358772929) (lf 47832446984211)) (node (lf 53330676293649) (lf 14765695172) (lf 3408193) (lf 53330676293649)) (node (lf 4228243471) (lf 1585320401323032608) (lf 3359091) (lf 4228243471))) (node (node (lf 10403111059) (lf 103916399665309) (lf 9445818464107210014928) (lf 117660629778496)) (node (lf 1261025489527685128) (lf 126458200121478) (lf 3350935) (lf 1261025489527685128)) (node (lf 15369347237) (lf 53332555817045) (lf 3293515) (lf 15369347237)) (node (lf 11216124826914795126800) (lf 13134550210374361710628) (lf 3416479) (lf 11216124826914795126800)))) (node (node (node (lf 4630683653) (lf 33538661720085) (lf 66527500755045) (lf 98966247473176)) (node (lf 83418980840616371454885892) (lf 8523341883) (lf 1761463) (lf 136353669906516)) (node (lf 8117414157133615939724) (lf 7449862223) (lf 3227943) (lf 8117414157133615939724)) (node (lf 127555161342116) (lf 1826911) (lf 3318163) (lf 127555161342116))) (node (node (lf 11208302727) (lf 1396149973036613654) (lf 132507057823949) (lf 116558702215196)) (node (lf 1237015) (lf 11806208975238779502624) (lf 208915397443644) (lf 131956831289446)) (node (lf 6509830169) (lf 5839167571) (lf 3506485) (lf 6509830169)) (node (lf 7315365933) (lf 8523604047) (lf 3424615) (lf 7315365933))) (node (node (lf 95118293082253) (lf 4094124061) (lf 140203907735727) (lf 105565330604086)) (node (lf 47832446984199) (lf 55531042021381) (lf 141303419248833) (lf 47832446984199)) (node (lf 106113677893777) (lf 52232641470535) (lf 3547567) (lf 106113677893777)) (node (lf 12819243183) (lf 9445746397716005126304) (lf 3252619) (lf 12819243183))) (node (node (lf 29138736029715) (lf 103915996946589) (lf 1007715) (lf 131954281152576)) (node (lf 87971199107220) (lf 5436448837) (lf 3547567) (lf 87971199107220)) (node (lf 125906229436549) (lf 6241869853) (lf 3211601) (lf 125906229436549)) (node (lf 132504104607919) (lf 1062977070777794724) (lf 3359103) (lf 132504104607919))))) (node (node (node (node (lf 155655) (lf 12953460881) (lf 61029942616103) (lf 3506559)) (node (lf 29139004497941) (lf 35738356244535) (lf 679987) (lf 1835104)) (node (lf 6107144219) (lf 7315628109) (lf 3178773) (lf 6107144219)) (node (lf 1324114368627269638) (lf 6510321693) (lf 3424597) (lf 1324114368627269638))) (node (node (lf 11074183301) (lf 103366241058964) (lf 16175145189) (lf 117657945423896)) (node (lf 117108525670547) (lf 106115691405495) (lf 25233924200) (lf 136353804124246)) (node (lf 4228128791) (lf 8781650092566125265038) (lf 3309867) (lf 4228128791)) (node (lf 163831125229612) (lf 69825498701911) (lf 3514795) (lf 163831125229612))) (node (node (lf 1122313) (lf 4228358203) (lf 69826572574823) (lf 131951865233436)) (node (lf 3691192343) (lf 141300197728433) (lf 1720444884832075838) (lf 139654620758136)) (node (lf 35736342732825) (lf 12470404365078758055954) (lf 3506487) (lf 35736342732825)) (node (lf 1433647) (lf 1843297) (lf 3285391) (lf 1433647))) (node (node (lf 6493974569610265067656) (lf 4362575901) (lf 62129722695761) (lf 125356540198966)) (node (lf 118209782161559) (lf 116561924366468) (lf 3187075) (lf 118209782161559)) (node (lf 123708011454617) (lf 122060220711062) (lf 3211591) (lf 123708011454617)) (node (lf 1450033) (lf 1876069) (lf 3473785) (lf 1450033)))) (node (node (node (lf 1204359) (lf 3959857203) (lf 56631493189671) (lf 1179664)) (node (lf 46732801155093) (lf 4362592311) (lf 2040023) (lf 2031736)) (node (lf 102265051635858) (lf 15906480325) (lf 3408153) (lf 102265051635858)) (node (lf 12282290311) (lf 105180088500219139439820828) (lf 3424599) (lf 12282290311))) (node (node (lf 1543577607) (lf 103366241058964) (lf 1941613) (lf 131951596797976)) (node (lf 117108525703317) (lf 140200686117039) (lf 1007707) (lf 131956428636256)) (node (lf 1318945) (lf 62128917192721) (lf 3244337) (lf 1318945)) (node (lf 12483674284) (lf 8523620447) (lf 3375461) (lf 12483674284))) (node (node (lf 9731907719) (lf 94905178124558541550665754) (lf 69826572574767) (lf 105565196386356)) (node (lf 47832447000599) (lf 1153027620231151776) (lf 141304358969537) (lf 47832447000599)) (node (lf 35736342700049) (lf 1531274456545771540) (lf 3178813) (lf 35736342700049)) (node (lf 4228243495) (lf 12986944728738600452128) (lf 3408241) (lf 4228243495))) (node (node (lf 3422724115) (lf 95507501207548606221221916) (lf 13577312604388730732592) (lf 139650191573046)) (node (lf 10330320810210796666888) (lf 56630687883271) (lf 3260675) (lf 10330320810210796666888)) (node (lf 55528894275589) (lf 104576584825608357357961242) (lf 3195211) (lf 55528894275589)) (node (lf 62126769446957) (lf 59930162274341) (lf 3219847) (lf 62126769446957)))) (node (node (node (lf 2483101701) (lf 11289668611578937106450) (lf 13208337187768711561254) (lf 131951059927056)) (node (lf 46732801122309) (lf 8523358271) (lf 2089143) (lf 125358553464916)) (node (lf 103914654638229) (lf 6375989319) (lf 3178789) (lf 103914654638229)) (node (lf 15637815461) (lf 123709890928797) (lf 3391835) (lf 15637815461))) (node (node (lf 4764917767) (lf 1396149973036711974) (lf 7315693645) (lf 100066027552796)) (node (lf 99516339626117) (lf 35738356260897) (lf 8255283293) (lf 131956697071716)) (node (lf 6509830173) (lf 132506252353741) (lf 3375413) (lf 6509830173)) (node (lf 7315267629) (lf 69825364418639) (lf 3539301) (lf 7315267629))) (node (node (lf 10268778629) (lf 35738222026805) (lf 13503521126143398363182) (lf 125356405981236)) (node (lf 3691175943) (lf 1613893) (lf 141303956250849) (lf 3691175943)) (node (lf 88521223381137) (lf 14765695124) (lf 3440961) (lf 88521223381137)) (node (lf 7449600047) (lf 123709890896033) (lf 3391859) (lf 7449600047))) (node (node (lf 84672462880915) (lf 106115557138605) (lf 9445818464107210014896) (lf 123158187999296)) (node (lf 1261025489527668744) (lf 745549) (lf 3416479) (lf 1261025489527668744)) (node (lf 12148056197) (lf 6510321755) (lf 3342667) (lf 12148056197)) (node (lf 12953460911) (lf 13134568226422339960868) (lf 3441021) (lf 12953460911)))) (node (node (node (lf 4630814725) (lf 1387141674136125476) (lf 66528037642343) (lf 100065759117336)) (node (lf 86321931657363) (lf 4228309039) (lf 2039929) (lf 139652204838996)) (node (lf 8117414157133615890572) (lf 7449731087) (lf 3309863) (lf 8117414157133615890572)) (node (lf 1044931881714614408) (lf 53332690034775) (lf 3375457) (lf 1044931881714614408))) (node (node (lf 13355786375) (lf 105015642742935) (lf 132507057823917) (lf 117658213859356)) (node (lf 1677910035) (lf 1441187619047604256) (lf 208915397312572) (lf 136354877866086)) (node (lf 4362346513) (lf 6107603027) (lf 3522869) (lf 4362346513)) (node (lf 11879686309) (lf 123710025195735) (lf 3457383) (lf 11879686309))) (node (node (lf 918828891648401540) (lf 35738221977645) (lf 1974385) (lf 1490998)) (node (lf 100615582834835) (lf 1459212463857246212) (lf 1157564758855909600) (lf 100615582834835)) (node (lf 123705863938193) (lf 1540282755446358086) (lf 3178821) (lf 123705863938193)) (node (lf 16040468655) (lf 1153045214564843680) (lf 3375481) (lf 16040468655))) (node (node (lf 46730922074131) (lf 864795044787683500) (lf 1007699) (lf 136352327729216)) (node (lf 84122707067016) (lf 6241787981) (lf 3383707) (lf 84122707067016)) (node (lf 1368103) (lf 53332555767885) (lf 3293521) (lf 1368103)) (node (lf 12953460909) (lf 127558718357668) (lf 3383707) (lf 12953460909))))) (node (node (node (node (lf 141838207991812) (lf 16174817457) (lf 57731273252903) (lf 3539327)) (node (lf 46731190542357) (lf 4362592315) (lf 1666398938913718322) (lf 1867876)) (node (lf 102814874558611) (lf 14027432133) (lf 3277077) (lf 102814874558611)) (node (lf 12282355879) (lf 6241820749) (lf 3490133) (lf 12282355879))) (node (node (lf 13221666949) (lf 12617949348) (lf 16712016101) (lf 123155503644696)) (node (lf 117110136283283) (lf 140200686117051) (lf 25233924200) (lf 139652339056726)) (node (lf 6375858209) (lf 62128917192783) (lf 3326251) (lf 6375858209)) (node (lf 1433773) (lf 6510338135) (lf 3539297) (lf 1433773))) (node (node (lf 13745036271623) (lf 4094124083) (lf 62129856897103) (lf 136349911810076)) (node (lf 5838675991) (lf 141300197728417) (lf 1720444884831944766) (lf 5838675991)) (node (lf 53328528777241) (lf 1744981) (lf 3522871) (lf 53328528777241)) (node (lf 3288719399) (lf 53332690051153) (lf 3309935) (lf 3288719399))) (node (node (lf 7674638256168252833928) (lf 4094074925) (lf 13577312605488510992464) (lf 126456051843126)) (node (lf 963870385950048390) (lf 125358017388676) (lf 3195139) (lf 963870385950048390)) (node (lf 123708011454609) (lf 6376104027) (lf 3227975) (lf 123708011454609)) (node (lf 35737416622097) (lf 59930162520133) (lf 3506553) (lf 35737416622097)))) (node (node (node (lf 9798992004) (lf 3557187603) (lf 61029808136231) (lf 123154966773776)) (node (lf 29139004465157) (lf 69823350956087) (lf 2039991) (lf 2080894)) (node (lf 1286173) (lf 5436465223) (lf 3490073) (lf 1286173)) (node (lf 15503515783) (lf 123709890978005) (lf 3473751) (lf 15503515783))) (node (node (lf 2617319431) (lf 1499191) (lf 7584194661) (lf 136349643374616)) (node (lf 99516071190661) (lf 1144019321196298414) (lf 1007675) (lf 136354475212896)) (node (lf 2214830105) (lf 12396644407632502292496) (lf 3326257) (lf 2214830105)) (node (lf 1417261) (lf 69825364451415) (lf 3391845) (lf 1417261))) (node (node (lf 10268778631) (lf 12819341499) (lf 69826438291535) (lf 1474612)) (node (lf 3691175955) (lf 9445602264933595480224) (lf 141304358904033) (lf 3691175955)) (node (lf 53328528744465) (lf 1531270608053633044) (lf 3350935) (lf 53328528744465)) (node (lf 3154436111) (lf 1585320401457348640) (lf 3457393) (lf 3154436111))) (node (node (lf 10134659219) (lf 106115557187765) (lf 132507192107185) (lf 1572928)) (node (lf 1261025489527685140) (lf 1468220762757849094) (lf 3293443) (lf 1261025489527685140)) (node (lf 1315106069726666756) (lf 122060556427418) (lf 3244363) (lf 1315106069726666756)) (node (lf 62126769446929) (lf 13134568226422340206660) (lf 3375485) (lf 62126769446929)))) (node (node (node (lf 4630585349) (lf 1482805) (lf 1908841) (lf 136349106503696)) (node (lf 83417800140907063963435012) (lf 4228341815) (lf 1892567) (lf 126458065109076)) (node (lf 6936696433977169445004) (lf 7449731143) (lf 3227941) (lf 6936696433977169445004)) (node (lf 15637717129) (lf 123709890863261) (lf 3178845) (lf 15637717129))) (node (node (lf 4765048839) (lf 1396149973036711958) (lf 7315693613) (lf 105563585773596)) (node (lf 117110136348821) (lf 1441187619047702576) (lf 7315628093) (lf 136354743648356)) (node (lf 2214797329) (lf 132506252353681) (lf 3391797) (lf 2214797329)) (node (lf 4094009381) (lf 6376054863) (lf 3359079) (lf 4094009381))) (node (node (lf 10268844169) (lf 4362575931) (lf 140203907735783) (lf 136351522422836)) (node (lf 5838659591) (lf 55531042086981) (lf 141303956250817) (lf 5838659591)) (node (lf 106113677893785) (lf 14295793812) (lf 3506497) (lf 106113677893785)) (node (lf 91277957943850287122137102) (lf 1153045214564942032) (lf 3424627) (lf 91277957943850287122137102))) (node (node (lf 1220629) (lf 106115557138589) (lf 9445818464106941382832) (lf 125357211287616)) (node (lf 720660063086346376) (lf 181425459019852) (lf 3449251) (lf 720660063086346376)) (node (lf 15369412773) (lf 53332555816989) (lf 3359055) (lf 15369412773)) (node (lf 16174686383) (lf 128108474179749) (lf 3506557) (lf 16174686383)))) (node (node (node (lf 10000343173) (lf 1387141674136125460) (lf 66528037642341) (lf 105563317338136)) (node (lf 99516071190675) (lf 69823216672815) (lf 25233924200) (lf 123159664394326)) (node (lf 2214813719) (lf 100949364644900102929432590) (lf 3162411) (lf 2214813719)) (node (lf 127554490237064) (lf 69825498701915) (lf 3408225) (lf 127554490237064))) (node (node (lf 11208351879) (lf 12282290327) (lf 131957301805228) (lf 123155772080156)) (node (lf 30238247673875) (lf 1441187618913386528) (lf 208914457788476) (lf 139653412798566)) (node (lf 6509830161) (lf 5704933395) (lf 3359031) (lf 6509830161)) (node (lf 12685025453) (lf 140202833862875) (lf 3178861) (lf 12685025453))) (node (node (lf 3154255887) (lf 35738221977629) (lf 62129856946257) (lf 116560447045686)) (node (lf 118207768879251) (lf 1459221259950268420) (lf 1157564758855909568) (lf 118207768879251)) (node (lf 123708011454621) (lf 1540282755446358038) (lf 3227973) (lf 123708011454621)) (node (lf 12819226791) (lf 1153045214430625952) (lf 3408249) (lf 12819226791))) (node (node (lf 29139004465171) (lf 864795044787617948) (lf 1007667) (lf 139650862661696)) (node (lf 87971199107208) (lf 7315529805) (lf 3178761) (lf 87971199107208)) (node (lf 56628540203047) (lf 6510321749) (lf 3227987) (lf 56628540203047)) (node (lf 16174686381) (lf 129757741613220) (lf 3408255) (lf 16174686381))))) (node (node (node (node (lf 1106053) (lf 16174686353) (lf 61029808365639) (lf 83572547584016)) (node (lf 29138736029701) (lf 69823350956091) (lf 2089209) (lf 1884262)) (node (lf 120407060603027) (lf 15906513101) (lf 3326229) (lf 120407060603027)) (node (lf 11745419399) (lf 6241820701) (lf 3539285) (lf 11745419399))) (node (node (lf 13221798021) (lf 12617949332) (lf 16712081641) (lf 125354526933016)) (node (lf 86321931657349) (lf 106115691372719) (lf 17181909224) (lf 125359358771296)) (node (lf 10551960982613844508694) (lf 62128917192781) (lf 3457327) (lf 10551960982613844508694)) (node (lf 1532077) (lf 69825498701903) (lf 3309923) (lf 1532077))) (node (node (lf 13745036271621) (lf 8254890043) (lf 62129856897071) (lf 139648446742556)) (node (lf 30238247673863) (lf 869299194305052832) (lf 1720444884026638398) (lf 30238247673863)) (node (lf 53328528777233) (lf 51132995510293) (lf 3359035) (lf 53328528777233)) (node (lf 4228259887) (lf 53332690051105) (lf 3342703) (lf 4228259887))) (node (node (lf 1204243) (lf 4094074909) (lf 13577312605488510992432) (lf 131953610063926)) (node (lf 1253401) (lf 1630279) (lf 3227907) (lf 1253401)) (node (lf 1351717) (lf 6376087635) (lf 3342663) (lf 1351717)) (node (lf 62126769446959) (lf 59930162520101) (lf 3539321) (lf 62126769446959)))) (node (node (node (lf 1089541) (lf 3959873587) (lf 13208364209916567371846) (lf 125353990062096)) (node (lf 46731190509573) (lf 4362592303) (lf 2089191) (lf 117661971955796)) (node (lf 51131384569883) (lf 6376005711) (lf 3522841) (lf 51131384569883)) (node (lf 1035927981531652230) (lf 123709890977949) (lf 3490135) (lf 1035927981531652230))) (node (node (lf 4764803079) (lf 34638307680295) (lf 7584194637) (lf 139648178307096)) (node (lf 117108257235077) (lf 1581121) (lf 8523833435) (lf 139653010145376)) (node (lf 2214830097) (lf 12396716465226540220432) (lf 3227955) (lf 2214830097)) (node (lf 3288703013) (lf 6376087639) (lf 3424613) (lf 3288703013))) (node (node (lf 84122371432581) (lf 12819325083) (lf 69826438291503) (lf 116560312827956)) (node (lf 5838659603) (lf 1153027620231053472) (lf 141304358904001) (lf 5838659603)) (node (lf 53330676293657) (lf 1531274456545656852) (lf 3375425) (lf 53330676293657)) (node (lf 7449468967) (lf 1585320401457250336) (lf 3482023) (lf 7449468967))) (node (node (lf 10403094675) (lf 106115557187741) (lf 141303419347121) (lf 116561118134336)) (node (lf 1261021641035644936) (lf 1468229558850871302) (lf 3326211) (lf 1261021641035644936)) (node (lf 12148121765) (lf 1810525) (lf 3260747) (lf 12148121765)) (node (lf 11215908654132681342992) (lf 13134568226422340206628) (lf 3391869) (lf 11215908654132681342992)))) (node (node (node (lf 2483200005) (lf 29140480991253) (lf 62129454243941) (lf 85772107743256)) (node (lf 83418980732527781374738436) (lf 69823216705591) (lf 1892535) (lf 131955623329876)) (node (lf 8117414157133615939732) (lf 5302181903) (lf 3211559) (lf 8117414157133615939732)) (node (lf 96768164659336) (lf 995415378645057692) (lf 3277149) (lf 96768164659336))) (node (node (lf 10134560903) (lf 1396146124410372118) (lf 13429734148748914294828) (lf 1277980)) (node (lf 117110136283269) (lf 1441187619047702560) (lf 208915397443676) (lf 139653278580836)) (node (lf 4362346521) (lf 1080987069898670284) (lf 3424565) (lf 4362346521)) (node (lf 7315234853) (lf 8523604055) (lf 3408231) (lf 7315234853))) (node (node (lf 684626317392527492) (lf 4094124085) (lf 140203907735759) (lf 139650057355316)) (node (lf 5838921751) (lf 46734412128261) (lf 141303956119745) (lf 5838921751)) (node (lf 123705863938201) (lf 1761367) (lf 3522881) (lf 123705863938201)) (node (lf 11879702695) (lf 1153045214564941984) (lf 3506547) (lf 11879702695))) (node (node (lf 15944596496403) (lf 106115557073053) (lf 9445818463007429755056) (lf 126456722931776)) (node (lf 720660063086346376) (lf 14631420108) (lf 3514795) (lf 720660063086346376)) (node (lf 15369281669) (lf 6241869909) (lf 3178833) (lf 15369281669)) (node (lf 106114751783057) (lf 129757943210148) (lf 3539325) (lf 106114751783057)))) (node (node (node (lf 11074084997) (lf 1387137825643986964) (lf 15638257893) (lf 1245208)) (node (lf 117108257235091) (lf 8523341879) (lf 25233924200) (lf 125358687682646)) (node (lf 4228128795) (lf 14966989007) (lf 3195179) (lf 4228128795)) (node (lf 127555161342088) (lf 6510338139) (lf 3440993) (lf 127555161342088))) (node (node (lf 11208417415) (lf 104465886920854) (lf 130307430383788) (lf 125354795368476)) (node (lf 47830433718291) (lf 141300197744817) (lf 2089087) (lf 136355548954736)) (node (lf 6510092321) (lf 6107619411) (lf 3408183) (lf 6510092321)) (node (lf 15906349229) (lf 123710025162959) (lf 3309933) (lf 15906349229))) (node (node (lf 5301739535) (lf 4362575925) (lf 62129856946225) (lf 117659958689846)) (node (lf 100615582834823) (lf 125908377247941) (lf 1157564758318907584) (lf 100615582834823)) (node (lf 106113677861009) (lf 1540278906820018198) (lf 3293509) (lf 106113677861009)) (node (lf 12819226767) (lf 6913040483) (lf 3424633) (lf 12819226767))) (node (node (lf 46731190509587) (lf 851282596235411612) (lf 811091) (lf 1736788)) (node (lf 87971199090824) (lf 6241755205) (lf 3227913) (lf 87971199090824)) (node (lf 56628540137479) (lf 53332555767837) (lf 3375445) (lf 56628540137479)) (node (lf 106114751766673) (lf 1892455) (lf 3441023) (lf 106114751766673))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b16098828b056d 0x1b1e17483a106b5 0xa7c364c4a90989 0x1b3619c835c8d97) (w 0x1b3e25b847b0691 0xa9615282ab0355 0x16b2368c47b0989 0x1b562e586d38be2)) (q (w 0x87236bc3a506c1 0x162236cc2090116 0x17ec29e46db8bf6 0x1b761d586ca8a7b) (w 0x167436fc5f10bdd 0x1b8e1e684b70dc3 0x5b2372c4330702 0x1427084e30a26))) (q (q (w 0x1b9e06580ec8a27 0x1422374c4430985 0x8d2375c35d0db6 0x1bbe26286ed88fa) (w 0x13d427b85ff0a86 0xd722a1c58b0b1e 0x82411a46f18906 0xd2a37ac0d70de7)) (q (w 0x17ec2fc46f78672 0x131437dc5ed0df3 0x1bf625483b70976 0x35c1db854306b9) (w 0x1b7c2e546ff8672 0x1b5e06286d68b97 0x176a380c3df081d 0x1284381c5f90bf6)))) (q (q (q (w 0x1c1e05883528e0b 0x1c262c485fb0afd 0x174627d85d10909 0x15aa385c5f10aa1) (w 0x17ec2cd470d8bd6 0xf5a388c5f90e1f 0x178429b471389a2 0x16ec2e7858c8e2b)) (q (w 0x8cc29e85328b1b 0x1c662f885808e2f 0x177c250471b8b3a 0x1c7e2cf871d89ea) (w 0x1682387c70f0b11 0x12a426045a18b46 0x1c5e38b821e8e43 0x1302391c5e10b05))) (q (q (w 0x1c9e1ad872588f6 0x13cc394c5dd0941 0xd34396c5810e57 0x12a4261472f8672) (w 0x1cce14684c48e63 0x17ec2a747358952 0x1ce638e85528e6f 0x153c15d473b8576)) (q (w 0x1cfe2fd85ec8e7b 0x1d0631880b10c71 0x14d23a1c1fb0355 0x734119472b8e56) (w 0x81416841cd83a2 0x1d16104821e83a3 0x19fc3a3c0b10c99 0x1d2e2fd85c88e93))))) (q (q (q (q (w 0x195632a80b10d31 0xbd429185990ae1 0x122c340474d8346 0x89a3a8c68b0e9f) (w 0xc6c3934753814a 0x8141644317862e 0x68c27885248637 0x1c5e10487168a4b)) (q (w 0x1c9e29a85f10bb9 0x193a3aac18b047d 0x193e3a080a90156 0x6aa3a0c443098d) (w 0x17c429a47578376 0x16142d185388eb3 0x1d760c2823e8eb7 0x161239bc7370bf1))) (q (q (w 0x58c325475f8b46 0x8140d047618ca2 0x55c0aa86728ec7 0x1d9e2f085de8ecb) (w 0x1da624f85538aa6 0x1c642ee476b8576 0x1dbe2fd85b48edb 0x68a257c4af0989)) (q (w 0x1d2c2fc45238a46 0xdb23b8c4c30e97 0x1db424e4107820e 0x7ec0b781a08ee7) (w 0x1dde10282ce8eeb 0x323bcc6d106b9 0x14fa3bdc0e101ba 0x82429a823509e6)))) (q (q (q (w 0x36c006477d8e8a 0x1c542f9477f81be 0x1e062f085f28e2b 0x12ea3c1c7150975) (w 0x1bec25c47858706 0x1e2629e85ec8f0f 0xadc385c70b0bdd 0x1e3605380fe8f17)) (q (w 0x170617a870d0b81 0x17842c5470d88a6 0xd6c3c8c5ff0f1f 0x17fc2f085408f27) (w 0x1e562ec84e68a83 0x17e627d85f90db9 0xbd400287950ad9 0x13cc2f784ba8f2b))) (q (q (w 0x1e6637084ba8f2f 0x15b23cdc2090435 0x11e41f7479d8bb2 0x1e861d1835a8f3f) (w 0x8ca3d1c4810465 0x1c4426247a58412 0x13be27884ee8f4f 0x16b41a4847f07d9)) (q (w 0xf22278c4f30b02 0x17b22d6c6030b42 0x168c2c747a98db6 0x1eae05082268b1f) (w 0xf3425d82b30d91 0x13d42cd85ed0bfe 0xd6c2c4858b09f6 0x13ee1be84a90672)))))) (q (q (q (q (q (w 0x1e922c4c4a9096d 0x2441a5458b851a 0x12a425d47ad86fe 0x1b8637083d08f5f) (w 0xf323d8c2a30595 0x10b433347b3829e 0x1e2c25d47b58cc6 0x1e663cc83cc8f17)) (q (w 0x12e2387c70f0799 0x10c425c470b8e16 0x1ee622f84b88f6f 0xf3a287c4f90a1d) (w 0x21431847bb8656 0x1c8e39185f28f7b 0x10ac16984b7069e 0xd2a3dfc3f707f6))) (q (q (w 0x17cc2c284bb08f6 0x14dc29c84f509ee 0x148629081a289ef 0x14de00284e709d2) (w 0x139e27484e70009 0x120c27a85830695 0x13dc25d821d0be6 0x11d4183843e89d3)) (q (w 0x10b4344443f88e6 0xc0425b44f58d0a 0x151627c85448a73 0x14ea0c4c1890355) (w 0x13dc10e44f989f2 0xd2a29dc47d09ef 0x161625b85838e46 0x1f061a5847b096d)))) (q (q (q (w 0xbd23e1c47907d9 0x9b40d5456d8ada 0x9e413881aa8f8b 0x1f1e23d84ba84f3) (w 0x16042f787c98692 0x173c2e647cb89e6 0x1f3604286368b9b 0x1cca3dec08b0f79)) (q (w 0xcac30547cf88fa 0x13cc2c0834e8fa3 0x1f5606182388fa7 0x142a3ebc47d0989) (w 0x138400247d98e32 0xa7c3ea44e189c6 0x1f561bf834a89c7 0xf323edc251058d))) (q (q (w 0xe8c27d47dd86fe 0xd2c3ec80ec89f7 0x1f7e14582388fb3 0x1f861d1870f0f41) (w 0xd4a3ecc3390fb1 0x1f9603a87e386de 0x8da3f3c3a50d49 0xfea3f4c35f0906)) (q (w 0xa343c542e185c2 0x11f425d478b8952 0x13cc29a85ef043a 0x14d614f86fe89e7) (w 0x13da2f7c28b0f49 0x1e6227bc2670122 0x12da37fc2670266 0x99425c47eb885a))))) (q (q (q (q (w 0x15407f47ed8862 0x1fc613386348fdf 0x1f123f9c47b06b5 0xeac1e647c584e6) (w 0x12a41c186fe8feb 0x13043a584668dff 0x1fe639183488fef 0x131227bc38709ed)) (q (w 0x119a3fdc3b70526 0x11fc20747718ee2 0x1f123ffc35f0ffb 0x200616782cb03ee) (w 0xa92401c0850c65 0x201616582d103fe 0xd2a403c4430981 0x40c3a64809870e))) (q (q (w 0x17842ff41018202 0x16be3c085ae9017 0x6ee16881bb0445 0x1c2636687090695) (w 0x203613782770355 0x16d2407c2d307f9 0x10b420884b90e7e 0x160c25d45b587be)) (q (w 0x2142c1c4a9070e 0x20460ae82d08e7f 0x1d32409c1670445 0x16d240ac44d089e) (w 0x8a240bc4a90886 0x206605680ff003e 0x119a40dc3b70d95 0x7e416746d58daa)))) (q (q (q (w 0xb44153880c903b 0x20343d8481f859e 0x207c10081f90356 0x208623c840e8f63) (w 0x16ea405c80b0b71 0xcc41ed45bb8b9e 0xcc41df83da9047 0xeec1c783d6877f)) (q (w 0x17602e810087b7 0x16c2080c42d0971 0x7407c45b18b9e 0x8040d5482581fa) (w 0xb2c16882a3054e 0x17cc2c087c8904f 0x177c2ee85e10be2 0x177e3c085de8b03))) (q (q (w 0x1f2624e87818976 0x1b6c2ed48298952 0x20b624e83611057 0x1272417c3871051) (w 0x20ac1ae47038e06 0x20ce19c8831893a 0x1b2241ac2a30355 0x7c11148378e06)) (q (w 0x1db41a5401d803a 0x110c34a476d893a 0xce435048398d2e 0x7643ab483b8d2a) (w 0x20f6415849c8eaf 0x20ca41fc0b106a9 0xa7c37e4841876e 0x13be27780049087))))))) (q (q (q (q (q (q (w 0xb2a422c5df0939 0x1f12423c2510502 0xa9c3e241f983f2 0x1bf2424c2d1059e) (w 0xe1c25d484b8526 0x6a60d4827c909b 0x131a13ec1790451 0xae622182b90e6e)) (q (w 0x2022427c3df0821 0x214e19c88518ee6 0x2156004800701c9 0xae61db82930571) (w 0x215e0bd8281047d 0x212a409c2511025 0x155a425c263070e 0x1e441ae45578ab2))) (q (q (w 0x1e4625483b70ff6 0x16e239fc3390e7d 0xe641eb45b98bc2 0x216e048880890b3) (w 0xd52384c3390e11 0x217605780ff0042 0x1b22288c5590a21 0x12a43fd47878f0e)) (q (w 0x217e149873a8ff7 0x1902430c2630c65 0x98c31b486384c6 0xbd43ce855c90cb) (w 0x10b4217855d85ba 0x21240fc88268f3b 0x9cc10082d083f3 0x219e1db86c89093)))) (q (q (q (w 0x205a3efc0d70fbd 0xecc18b4817882e 0x16d620b85b4862f 0x12276c4ed0009) (w 0x13ac00244e589ca 0x13ae28e81a2800b 0x7520d1c51f0345 0x14bc10941d58a4e)) (q (w 0x84e29882128a3b 0x92a28fc5470495 0x15a417a424b8a92 0x14be2b582f48a4f) (w 0xbd2298c56f05e9 0x15cc17a45478ae2 0xc762ba831c85eb 0xdaa1a1c57d0685))) (q (q (w 0x16a41f0436b8b26 0xf862d383e08a93 0x12122b4c5d30909 0x175c242456b8baa) (w 0x147e2fd851e890b 0xdaa18ec5fb0639 0x17c42b4436b8be2 0x7562e781d48ad3)) (q (w 0x14322b5c5e10ad5 0x1564125450d8b46 0x13ae2f484ea8497 0x1392293c5e90a4d) (w 0x17ac0d144e58bd6 0x14be2f5852e8347 0x145227fc5d909fd 0x176428c45158bb2))))) (q (q (q (q (w 0x15662ec85648a33 0xd0a28ec5d90a39 0x170c00243438bb2 0x14c62e18530800b) (w 0x15ea2afc5990abd 0x166427645658b32 0x151e2cc854689db 0x141a280c54d0a01)) (q (w 0x153429645078a9a 0x12f421583fc8a5b 0x15363b482bc87fb 0x14da2b7c2930ed5) (w 0x8d22b8c20d0416 0x8d22b9c28b01ae 0x15ee30285758a8a 0x35c104829f1036))) (q (q (w 0x10e419984708afb 0x40408784b68b27 0x17f428886df024e 0xedc14f881b0c0a) (w 0x1bd2087c42d0952 0x1c9c10e4599853e 0x8a22d1c209093e 0x154c15b45a782ea)) (q (w 0x16a614984a10aa7 0xa4c2a9c553093d 0x108422a84728b87 0xed41d7854688ab) (w 0x174e0f6876a8b9f 0x199a2eac1730451 0x1a122ebc663083a 0x107435c45d9883a)))) (q (q (q (w 0xcc41ea45e18832 0xa2c32d45e98782 0x49c02e81288bd7 0x1b1202ec12900be) (w 0xb3a02fc2630e72 0x7fc41a41278556 0x4a616882cb03ee 0x12da011c0230449)) (q (w 0x1b4c36f83ef08f2 0x13a629d84e883ff 0xbd2257c39d095d 0x3229dc325064e) (w 0xe7c1e640a18142 0xa7c06186ee8be3 0x199e10785368bf7 0x8d2377c7110799))) (q (q (w 0x2f605e87278422 0x1dae1b8839d0799 0x3b241ac3710be1 0x8d2434c07b0176) (w 0xf942e8486b8906 0x16002850490db 0x103a282c0b506a5 0xf42437c3df0886)) (q (w 0xa642624871864e 0x21d6061823490e7 0x9aa43bc4a90201 0x91c135c4eb0a96) (w 0x152e25684ba848f 0x724261487984b2 0x724263487b838e 0x149c2bb487d838e)))))) (q (q (q (q (q (w 0x13bc2b04577865e 0x148243fc01905b6 0x8e228ec2490a3a 0x12f2440c1c7038a) (w 0xb5427848838362 0x9542a544f18866 0x1600280988a97 0x213a04cc0330825)) (q (w 0x178a442c1c9038a 0xf7c25183ef0b62 0xc4c18c840e8b63 0x2660188098910f) (w 0xfb2444c50f0bcd 0xc0c1f9488b87be 0x2224252488d85fe 0x223e1ef80989113))) (q (q (w 0xe9c1e783110981 0x10d40d884b89123 0x225614382b69127 0xada44bc7c30971) (w 0x224a44cc255050a 0x220a3cfc4350f3e 0xe641b148838366 0xa3c15d489385ce)) (q (w 0x227625884c29137 0x227e17c82fd0d9d 0x22862a385bf086d 0x14da451c5c708a5) (w 0x95444a48a584c2 0x229e14882ba912b 0x8d2454c33b0691 0x1f3e29e86f90f9e)))) (q (q (q (w 0x22ae13a80b5044d 0xfb2456c6f90989 0x10cc17c84b70b5e 0xd5418482e487db) (w 0x2405285af86a6 0x1bbe37786c88013 0xeac457c4a90f31 0x1c2e38582b69163)) (q (w 0xf42459c37d0799 0x2dc00643298652 0x22de13a8222916b 0x22e62a7853d0469) (w 0x22d245dc4ab096d 0xa343e748b5814a 0xd2a39ec28d0e7a 0x89a38dc3cd0e36))) (q (q (w 0x1c4426040238046 0x79444d4711879a 0x226e38f83cc8f9f 0xaea38fc71f07a1) (w 0x221c1e748bd910a 0xbb601a82ec910f 0x10dc16e855f0b7d 0x157e1a581b90032)) (q (w 0x1c6421982d50d9d 0x63c0cd46cf8dbe 0xa240be8232917f 0x230e0bf82369183) (w 0x221c188830d081d 0x23161d483ce910f 0xd3a463c42b0979 0x1f22464c2d90112))))) (q (q (q (q (w 0x1d9c24e47c988f6 0x97c25c48cb8b3e 0x233e1c682f6919b 0x23460a283830dc5) (w 0x1fda469c5690bf9 0x4023fbc4430952 0x43a46ac5fd0dbe 0x12a43b8410f81ae)) (q (w 0xce43b64771885a 0xa9413981ba91af 0x180c26141bb89a2 0x1b6c1ae48d98b1e) (w 0x1bfa46dc3cd0b36 0x1e5c2fe46ff8756 0x99c3cbc6c90952 0x11ec3cc48dd8706))) (q (q (w 0x238636d86cc91bf 0x2124471c2a50595 0x239e06b86cc91cb 0x3fa465c8cb07a1) (w 0x236a474c0f9006e 0xb72475c79908f6 0x12f22adc4e10ab6 0x176c24e46e18dc2)) (q (w 0x23be3d383cc91db 0xc72478c4490981 0x16342074317862e 0x1d2c232431d86c2) (w 0x1d2e22188070b1b 0x12742efc5df096d 0x1dbc3ff48f38952 0x238428447ff8db6)))) (q (q (q (w 0x2106062884091c3 0xfba47ac80b0985 0x236a47bc3df082e 0xdcc1cd88f9867e) (w 0x98444182bc91f7 0x12a438284c291fb 0x2f40be866691ff 0xd2a333c239046a)) (q (w 0xd7a1b3c36506ce 0x20ac25049018196 0x1cb639683489057 0xb44165824f0ead) (w 0x240e29e85da8eaf 0x824482c2350942 0x2426104821c920f 0x3b2485c0530f19))) (q (q (w 0xdfc1a7490d8106 0xa342a1490f810a 0x1ee426149118746 0x244e3ad821c8f73) (w 0x24561d2813311b5 0x176c250491781ae 0x246e19a83d89233 0x88a48ec82b06bd)) (q (w 0x1794250491f82ea 0x1d5e3ab82229243 0x164241ec83d1201 0x13e42d945758aea) (w 0x16ce10488748b23 0xd52491c05501e9 0xada492c3530612 0x4e41e648b99172)))))))) (q (q (q (q (q (q (q (w 0x24a626b84a6924f 0x16ce2a2829f0b65 0x24ae145813f0575 0x201a496c2e307f5) (w 0x24c61d1892f8952 0x1eea499c04d033d 0x17e42ed4935829a 0x11f448245f98942)) (q (w 0x24de133821c920b 0x24da49cc143056d 0x1c1436449378412 0x24f622188fe9277) (w 0x3c4490c50d1241 0x250613a891e927f 0xa2c4a1c137056d 0x12a43828732928b))) (q (q (w 0x1ce639c82bc8e67 0xdb24a3c28d0569 0x9843db436d877a 0x252614682348f6f) (w 0x6fc21e494b8412 0x253621384a6887b 0x45a4a7c16707f1 0xada08bc1550152)) (q (w 0x1be43fd495184be 0x12a408085ed12a7 0x255e058822892ab 0x25660ba809d0451) (w 0x8924adc6f1046d 0x7cc3a1495d82ea 0x247619c891c8e87 0x257e181836505e9)))) (q (q (q (w 0x25861be84a90dc5 0xdf44b1c4a90e21 0x20404984ee92cb 0x1f2e1be87ca92cf) (w 0x257a486c12d1219 0x87425c801709de 0x8724afc21b0976 0x99c3c245718ae2)) (q (w 0x99425d47858952 0x86c0db84bc92d3 0x25ae36f875904ca 0x1b6c11b803506bd) (w 0x3642f385db0a8a 0xce41be88da92db 0x1b424b7c3a5027e 0xa4c415835d0e0a))) (q (q (w 0x22240764705876e 0xe0c13187989113 0x25ce056827c92e3 0x154a4bac0b70ba9) (w 0x3b24bbc2630262 0xa9c3ae49219242 0x1c16062870492f3 0xd724bdc131056d)) (q (w 0x150426147258e4a 0x25f618582e28a83 0x13024bfc163059d 0x1bda4c0c4a90746) (w 0x9b44ae46f786fa 0x1f14152881c9307 0x1dda40ec8e51092 0x4e41e748498552))))) (q (q (q (q (w 0x26161bd887091cb 0xf724c3c72b0435 0xa4c15b431f863e 0x1ece1d187b29313) (w 0x25323adc75b0695 0x14c07f494d89aa 0x202e40588069317 0x17a24c6c39306a5)) (q (w 0x106444745e9899a 0x45e13a8116911f 0x16c2437c41710dd 0xe1436745b18832) (w 0x1f3e09d87ce8d9f 0x20721f6c2fb07d9 0x6bc3cf481d899e 0x13c61c284f08f3f))) (q (q (w 0xbd244fc385113d 0x246a1b8c37106f6 0x1b6c4ad491b899a 0x16441f8495b8a7a) (w 0x23840764591843e 0x12ec391880891c3 0x8ca4c7c47d0906 0x1042122c243048a)) (q (w 0x1e8e0e481c70f46 0x249401383f505c9 0xfd6058883f004f 0x3ba4c8c04d0019) (w 0x2fc1ae49938196 0x1340c5819c932b 0x26661748794932f 0x8460688211046d)))) (q (q (q (w 0x1c641c285390691 0x64452499b8dbe 0x1c641a583490976 0x140c04a48a58dbe) (w 0x27407c499d89c2 0x58c07f499f81ba 0x1f9e1d587e69343 0x1a224d1c47f06b9)) (q (w 0xa7c3bc49a58bb2 0x20da4d3c0d7076e 0x26ae1db89a9853e 0x344d6c9590011) (w 0x65a4d7c0b111d2 0x89c160819f07ea 0x3402680fb007e 0x25d405889af135a))) (q (q (w 0x4cc09e860887eb 0x26be1958688935b 0x267218fc31f07ad 0x26c606580d101b2) (w 0xf66199839507b1 0x1282478c47b11e1 0x98425d47818f02 0x2942d380089367)) (q (w 0xdc01d83628013 0x3141db87248077 0x3141d7835c936b 0x26e648284c2936f) (w 0x159e277856705dd 0x3c4076802f0112 0xb5c1a649bb90d2 0x158c29784e50112)))))) (q (q (q (q (q (w 0x8e405e803505de 0x1b6c48089bb024a 0xebc2a2850f0e32 0x20cc2f385dd0bb6) (w 0xb5e06283390946 0x14be1d683b30e99 0x158e2fb85570569 0x26ee062813701e1)) (q (w 0x26f61e782fb0799 0x67a4a1c2931285 0x19924dfc04d0316 0x146c0c149c18912) (w 0xeac364451b89da 0x7a43a649c38526 0x271e4b382f4938b 0x27263028557056d))) (q (q (w 0x270e09f82931386 0x272e29085190301 0x186a408c80d1021 0x273614082a90dea) (w 0x113c14e85410f49 0x58c1ee454182fa 0x38401d80f6939f 0x149c2ca838a8077)) (q (w 0x87400b851281ef 0xc3c23245138436 0x176c37c84490982 0x114a4e8c5e30b9a) (w 0x32c11a49d38392 0x3141ae49d58412 0x151437a49d7876e 0x15b42ac82ee93b3)))) (q (q (q (w 0x3f403680fe93b7 0x277625486e880db 0x20523b8c4430ee1 0x277e26186c90762) (w 0x26824f0c4310e99 0x2bc07f49e3815e 0x27961b2874c815f 0x176c36d86f9134d)) (q (w 0x32c1b049a78942 0x8dc241890093cf 0x27ae068835c93d3 0xe8c0a780cb0e79) (w 0x1e5618787948e7b 0x1514065886b1201 0x21ae2ed86db0bce 0xaee14981370575))) (q (q (w 0x27b60da81b907dd 0x1dc24f7c1d30e99 0xddc25b4771882e 0x97c39c49f18956) (w 0x153c29e85ee93e7 0x27de25484b893eb 0x144a4e1c25f1385 0x82410e823500d2)) (q (w 0x162c3db810102fe 0x13e42a284a904be 0x27742fe86df0c0a 0xdcc40a458b851a) (w 0x27e614089dc8f6f 0x110c25488d50985 0x27ee1d183c891ab 0x40423382b10dd1))))) (q (q (q (q (w 0x16ec36f85c90c02 0x110c21685b70ede 0xa4c26342b18952 0x16ee05580f88b6f) (w 0x150c2bdc6f10af5 0x172614680cb0e6a 0x402300c793100d 0xe8c4f345638ac6)) (q (w 0xe9c22684c08f27 0x16f627585bc93cf 0x12da4fec2871139 0x14ea4ffc4ab06ca) (w 0x28061e683cf06e6 0x280e05f80c909dd 0x281625682570971 0xad2503c1b10e99))) (q (q (w 0x282e1308a0983d6 0x27a2506c14f12a1 0x27a6065802f005a 0x122507c03509dd) (w 0x140617a8501026a 0x119228bc1a30a2d 0x1b7c21784b705f6 0xbee2f185cd0bba)) (q (w 0x1d320c1c5170305 0xa1c291451785f6 0x20843744a118522 0x208619c899a8dd3) (w 0x254e24f89530bb5 0x201c4cdc4790821 0xc443a64a138886 0x35c3788572942b)))) (q (q (q (w 0xe041944a17874a 0x151436d8a168653 0x256a50bc5e70bb6 0x74c208495b81ae) (w 0x5542dd4a198396 0x286e1be88288b77 0x11a250ec09309cd 0x282234c319061e)) (q (w 0x276c1af40a18166 0x4dc06288888167 0x2136131884c943f 0x280c27782eb06bd) (w 0x227c217846a9443 0x289618a87209447 0x1e02513c3b306b6 0x28ae1bb8a298956))) (q (q (w 0x199a516c4350971 0x9241094a2f8512 0xdc650183708427 0x1402518c0c51065) (w 0xd9c17f82d913d2 0xd2c1a686e71326 0x1b3419c89010626 0x12b425c45018196)) (q (w 0x28d614684c29467 0x157251bc0150ab5 0xd7c0778313002a 0xd3417f86cd06ce) (w 0x1af21b3c3390696 0x28b251cc4970926 0x215c3a04a2d84c2 0xa9c0d548579426))))))) (q (q (q (q (q (q (w 0x12c443942a78546 0x84c18a854690e7 0x84e23e87d70982 0x1f5e25882430989) (w 0x284e1c283770ad9 0x476091811d0a3d 0x157417c830108d5 0x11a61d7809308d2)) (q (w 0xbd228fc0930ab9 0x189251dc967076a 0x37c0064a3d87ae 0x6000855c947f) (w 0xb2a068c0d10e4d 0x1f12393c1630376 0x58c39382cf03b6 0x58c31e41db89a2))) (q (q (w 0x76c264472782aa 0x13640fc41bb8376 0x7fc40984bc83b7 0x12ce259886c9027) (w 0x18bc31584cd1479 0x28f614a874c90db 0x1ec16a8a2105e9 0xce4464834b0692)) (q (w 0x134426786aa9193 0x1fc17584e69443 0xd2c2b6835f011e 0x176c38c84f10db6) (w 0x35c24e83390bba 0x290424786289483 0x186c40e815d0c2e 0x1b7c4094a418926)))) (q (q (q (w 0x235c2ee80751027 0x2904315842d093a 0x742520c61d0c4a 0x196a0e8c27502ba) (w 0x232416b4a438926 0x17742ed87190db6 0x290452182d78946 0x1a341d783b5074a)) (q (w 0x290610c84bc9193 0xf6422b838f05ed 0xf66312862b10da 0x195c317808b0ed9) (w 0x1db6249861a8caf 0x1c6427889c70695 0x824251896d0bba 0x13c619c86190eda))) (q (q (w 0x19223b6c1f31019 0xb5c46b808b0926 0x195c1da83af09e2 0x1aaa16bc3391192) (w 0x204c2ee44f1903a 0x25b2409c42d093a 0x271e4b388c98412 0x13c2522c1630d05)) (q (w 0x204c5108a450376 0x9cc15244f180ea 0x292616782d1148f 0x7cc0fd87c511c5) (w 0x13c446b48e39492 0x1c9c048885289e3 0xa92429c3a50ec2 0x81416782d104ee))))) (q (q (q (q (w 0x7fa524ca210d56 0x12742ee86df1482 0x24431e8a49085a 0x18da328c65111ae) (w 0x20443268a418122 0xb3c155820509a2 0x19442688689040a 0x12f410c864c8ca3)) (q (w 0x12742ee86df03fe 0x214c46b8651085a 0xe941cc84f1074a 0x866336868d05ae) (w 0x247c04282750c85 0xb5e03a86b30c56 0x18f2278c5a70c4d 0x214328c6a71282))) (q (q (w 0x91a408c0750c4a 0x12f423288830392 0x1e7417c8a231042 0x6427880850aba) (w 0x1c6436f85cd0692 0xce424e85dd0bc6 0x18fa123c075042a 0x74427880850b4e)) (q (w 0xebc268824705ae 0x91e4088075076a 0x21448f82750c8d 0x91c03a862f0d6e) (w 0x91e46b83a50432 0x70c256830113c1 0x94440684bb097a 0x11cc21d82a485af)))) (q (q (q (w 0xf6410284230992 0x18940ae84d10c56 0x78c4e682cc87b3 0xed41d7846905ae) (w 0x1c6436f85cd0692 0x179c2ee85e30a8a 0x185c0ae83d9093a 0x189430c84d10122)) (q (w 0x195c1d283990c4e 0xb3610c82470672 0xb2c16881fb0549 0xb34045864c85af) (w 0x10ec1fb4247848e 0x235a166c42302e2 0x58c0dd4247848e 0xb4c1fe41bb89a2))) (q (q (w 0x1dcc2ee83490dbe 0x5d448f8251093a 0x6ec19c83a50d4e 0x1c9a0ddc39900ea) (w 0x63a1ecc7610122 0x6840cc8455009a 0xa940b8843b08ab 0x81426786530846)) (q (w 0x1152232c2ab0552 0x18fc0b8843b0846 0x814267880d054a 0x119404882ab0552) (w 0xe941ec82d1059e 0x6ec34484cf040a 0x198222ac219048e 0x134414082a90dea)))))) (q (q (q (q (q (w 0x12f412882d7058e 0xd24234879d03c6 0x151438c86df0b9a 0x12742f385dd0bc6) (w 0xebc1da80930672 0x11541d283d90c9a 0x6ee12382190376 0x108c0b8843b07f1)) (q (w 0x247c12883fc8433 0x6ec346424782ea 0xb3a0ddc66d11ae 0x1d0a1ecc2a50e86) (w 0xa8e16882cb0546 0x5b21fec339138d 0x97c25e416d87d6 0xd7a232c64908ab))) (q (q (w 0x198a234c4ef005e 0x11f410d4247848e 0x31423489ba88e7 0x252234c33900f6) (w 0x186c14580d100be 0xed417a850708d2 0x177438c83490032 0x8542f385450a1e)) (q (w 0x12742ed86db0376 0x159a256c8d70672 0x152c4f488a5145e 0xce41af86df1366) (w 0x12b61d784ac89e3 0x17c28380d10129 0x182a283c2f50516 0xa2411c465380aa)))) (q (q (q (w 0x2674281803509d6 0x14942a44095812a 0x15a414483e50816 0x25403580d10422) (w 0x26cc13189b106be 0x141c1b489ff1456 0x152c32d806b876a 0x179c2a282150376)) (q (w 0x642ed86db0dbe 0x12742ee87190692 0x25607388d70672 0x1f7c0688a0f06bd) (w 0x84617a828b01ae 0x15ca04ac0950959 0x91c1f2c82108fa 0xb5416986df00ea))) (q (q (w 0x25419c87190692 0x17742f385450376 0x159a04ac8d7093a 0xacc11c80350cce) (w 0x28ac4d984f101e2 0x1992108c21106d2 0xc641fc840f083e 0xfac28f86630626)) (q (w 0x11f423c821b02ce 0x97c21584bb1456 0x179c27c864908ca 0xd2c2ed876f0dbe) (w 0x177438c834905a6 0xce40dd8095093a 0x86c1f58512848f 0x82422a825f12d6))))) (q (q (q (q (w 0x179c27c80811192 0x1c641a4834b0dbe 0x842159c3390bba 0xed403d89010196) (w 0xd2c1a480190c32 0x6ec36f83390e32 0x844073806a8423 0x143c2a282470566)) (q (w 0x642ed86db0bce 0xce438c834b0692 0x12742ee86df0a96 0x1192035c1bb012a) (w 0x1514035830107ca 0x1c641a486df0bce 0x6ec04a849d0bba 0x6bc15a406b8672))) (q (q (w 0xbd204ac21b0a26 0x124c03541bb88d2 0x944113406b8d1a 0x91e23984ba8423) (w 0x1862159c3df07e1 0xda63de86170122 0x6ea1f2c3391079 0x176c044850f0db6)) (q (w 0xd942518a1f0bce 0x238a0ddc3b500d6 0x6ec32c84d102ba 0x13ba0ddc61b0cc2) (w 0x3c4434808913d2 0xd9a1f8c0d70dce 0xd427380890a02 0xfc409280d10472)))) (q (q (q (w 0x151428787190db6 0x128c2f385dd0bb6 0x1d32092c0d707ca 0x154c0f281e904aa) (w 0x1874303828b0e76 0x796095815d02b6 0x187413a84d105ad 0xad425a846683d3)) (q (w 0x83c3a68881039e 0xa2c2b987df1416 0x155c2a285cd03d2 0x21b424e85e70bc6) (w 0x35c092862503ca 0x15b41b783990376 0xd941c283b505ea 0x49430b41bb80d6))) (q (q (w 0x15b417a81bb0c66 0x1ac1b28385076a 0x6ee0968888824b 0xe9403583870249) (w 0x9d42688756824b 0x148a0f2c0a9022e 0x173c2a987cf04c2 0x128c2f38557070a)) (q (w 0x15142b9820f03d3 0xa2c30684a30bce 0xf96095876502a6 0x1b4c36d88f70165) (w 0x127401485dd0bb6 0x88c216800d02ce 0x9d43288a4900e2 0x1c631e80a9022e))))))))) (q (q (q (q (q (q (q (q (w 0x1832059c13b03d1 0x15cc10780b30fde 0xa2c25185e70a8a 0x21541c280710ce6) (w 0x18f405483e501f2 0xd941b7833906ae 0xe1c33080d7076a 0x1c609283a500d6)) (q (w 0xa2c05982550aa5 0x55c0b086350c12 0x7a61c3812b02c6 0x19b21f2c42d07e5) (w 0x1d320f2c36f03ca 0x276c344817d1416 0x2cc305891b006a 0x15143ef8573041e))) (q (q (w 0x128c48e85e70aae 0x35c1b281e50516 0xed41c2865b03d2 0x494038839906de) (w 0x1344471407180d6 0xe1c03886368167 0xf62038c49300d6 0x134416b826f04ee)) (q (w 0x1c6038864c824b 0x3f20f2c04501e1 0x9de00681e9809a 0xbc02443d98efe) (w 0xd7c077813505b2 0x13fc06280ed06ce 0x4d619c834d1426 0x168c14d82651479)))) (q (q (q (w 0x179c2a283fd0dea 0x1d521f8c2f5093a 0xdf434143f381be 0x32c1b343fd80d6) (w 0x31448643678a02 0x11960ae81248817 0x4d2234c6170c3a 0x176c28787190db6)) (q (w 0x22c25185e70bba 0x4d61da807100d6 0x1534303828f1389 0x4ac0ad88990aa6) (w 0xbac24b862882b7 0xce451d80d506be 0x176c36d861b06ca 0x139a256c3850946))) (q (q (w 0x83400d81010002 0xd3410e822108fa 0x97c0ad886d095a 0xe6419c83851426) (w 0xf0c035836506de 0x13e42ab8617076a 0x177436f87190bce 0xff409a84690946)) (q (w 0x3140dd400180e2 0x1ac1c38000826b 0x18cc09286588003 0x4961e186330eca) (w 0x56e0b181570c69 0xff400084930249 0xbac24b86868003 0xce451d80d506be))))) (q (q (q (q (w 0x128c2ed86db070a 0xfac2ae40d586ca 0x88423e801b0972 0xed406a834d043a) (w 0xd9419c838504be 0x1b7c38c85e709f2 0x1c400084a30bba 0x1ac1c3865b00d6)) (q (w 0xd941da83f08003 0x1c4000806b070a 0x4ac07c40018d1a 0x179403a85a1079a) (w 0x20cc05c849d11ae 0x1c604d80f880d7 0x1eea06ac37d00d5 0x200c30d412582a2))) (q (q (w 0xdae255836a8377 0x441980d71485 0x79c39d40018d1a 0x97c10e43eb8512) (w 0xedc00043f18412 0x280c18682f487fb 0x2241e7876b137a 0x187a234c3a301d2)) (q (w 0x1b6c1b344ad818a 0x176c2a2850f0e32 0x89a1b3c5e70bba 0x186c11f81850f8a) (w 0x20dc1408075018a 0x239c00088330172 0xff424e85db0db6 0x174420383e0830b)))) (q (q (q (w 0x1f5c51982490966 0x92625486f90982 0xf862e8840713b5 0xc5401980cf0426) (w 0x1b6c1ad86f90982 0x8c41f042138672 0x130401983150426 0xddc36d86f906b6)) (q (w 0x235c41985db070a 0xce42548837093a 0xff40c282138002 0x614518861c830b) (w 0x210430c418587fa 0x7420c2c001030a 0x84441741d189b2 0x84a06ac0d50e4e))) (q (q (w 0x406a821180ea 0x3e206ac3fd030a 0x354109c8330172 0xff4108818507fa) (w 0x1ae1bf806a81ab 0x18c206ac0d50cd9 0x192c3b0815500d6 0x3540c283fd0426)) (q (w 0x44a983fd0422 0x35622584c280d7 0x86a0c2c0530019 0x274c15a4211836e) (w 0x13643d842138986 0x6dc00d816c8463 0x5b612f84b90442 0x284a1f0c44b08cd)))))) (q (q (q (q (q (w 0xd24040809309ce 0x41403944b3869a 0x6ac00686370136 0x1ce32d83f30eba) (w 0x57440684d9104d 0x186c30b862b0eba 0x3c33680730c4a 0x6b406280cf09de)) (q (w 0xbbc0b68523125e 0xbd428a85590492 0xddc509837d0a8e 0x1b7c05c8281068e) (w 0x74c42d84a91042 0x1be439083150966 0x1c6436d835b0066 0x24c29b40738672))) (q (q (w 0xd2c4b487d70102 0xcc0e980731052 0x1b6c37c835b0e42 0x176c27c87190dbe) (w 0x127441985e70bba 0x419c84a9106e 0x1662039c3fd00d6 0x425185e70a8a)) (q (w 0x207a000c07300d6 0x554035c2a30eda 0x33e0ca80fe80e7 0x1a2a082c4930d85) (w 0x656246816d8002 0x1684366846906b5 0x9aa124c3390b1e 0xbbe0e982a38372)))) (q (q (q (w 0xff619c80c50f21 0x19a2234c5cb0201 0xcd41ee44b38a6a 0xe8c48886cc896b) (w 0x5360a6861489e3 0x25ba27fc13911b5 0x564163450181ae 0x109c26984a68a0f)) (q (w 0x121c29a868c884f 0x5b60b681950cb6 0x1a320cac7c30fd5 0x1be44ee4515890e) (w 0x9e4111451f8bda 0xdfc48b42238152 0x196c31b868304f3 0x152e29a865a8a93))) (q (q (w 0x159a1f0c87b07c1 0x1224343454d806a 0xfdc012897c8abb 0x1666114802587f6) (w 0x172e21285a382ea 0x22722e7c5350d79 0x12c6258820f11a6 0x13c22e8c47d0985)) (q (w 0x5f420844f18196 0x10bc4f04447888e 0x13fe1d284fe8c0f 0x1aa30cc5f5096d) (w 0x9448f463182ba 0x192e22c843e8c93 0xc72328c13701d9 0x87218ec3b305d2))))) (q (q (q (q (w 0x26c13b46578de2 0x544197409b814e 0x8dc189854c814f 0x9de19c835f0d9a) (w 0xe8c3d787a90d99 0x15364e1868c865f 0x63a333c8f5109d 0xddc3a641d783ae)) (q (w 0x11742c24755870a 0xdf419c84a91302 0x1d9629a862e8ec3 0x1be42ce87610791) (w 0xce41a5857f0e32 0xf722bfc3a306fa 0x203416b47618666 0x55440682d085af))) (q (q (w 0xb5e0aa82d68ed7 0xb5c15581f3059d 0xb5e29a861a8557 0x1a143b6c425094d) (w 0xaae0aa82aa8ee7 0x14da3c8c2eb1331 0xafc4df479d82fe 0x15d436642bf87e6)) (q (w 0xd2c16c837087e7 0x272a1a6c339069a 0xdc6143829103d6 0xf2a2bac0c50ca1) (w 0x2e442b413d827a 0x1b6c3b786f906ba 0xedc14f83f28797 0x107435343f381ae)))) (q (q (q (w 0x20ac36646518d56 0xd5c3f388e68d9b 0x32c36647a99056 0x1acc20d86b08d9b) (w 0x19260ba86488d67 0x26da36ac6d511ed 0x105c15847bb867e 0x8c60ae82308563)) (q (w 0x263a3dec4cf1091 0x5f43d147c3870e 0x12c614b84b08f47 0x17236ac4170da9) (w 0xbc51b405d825e 0x13fe06284fe8f9f 0x21623efc41d1025 0x105c0b648038256))) (q (q (w 0x204e0a180ec9023 0x14923e6c7cd0c3d 0x922417c1eb03ce 0x20ac47342498746) (w 0x20ce200835a9057 0x3c41d089e90acd 0x53c36680cb1202 0x151419c807b0112)) (q (w 0x176c36d85e70a1e 0x10642ad46cd8942 0xf4401786cd05f2 0x53c065890101e2) (w 0x179c287800100f6 0x17942d085db0db6 0x1c641a583490032 0x6619c84a10bba))))))) (q (q (q (q (q (q (w 0xd322adca170941 0x1e841e787cf061a 0x1c6436d85a101e6 0x179405f837b0a1e) (w 0x1c6c2f385dd0bb6 0x53c250872f11c2 0x1a1a05fc3a30672 0x1aca1a6c6850832)) (q (w 0x1074321437b8bc2 0x106c34345e18c7e 0x1bac07646b38d12 0x1bae18a89ee8d9b) (w 0x11aa397c3130acd 0x6aa235c1b7035e 0x5dc17041d983b2 0xc1618282e48f43))) (q (q (w 0x96c11081af0579 0x8dc01a83608f9f 0x1c1433a40d981b2 0xb7c17b483d8d6a) (w 0x41e08382f69083 0xeb4424c33f06b9 0x13842818096909f 0x13861a089ea812f)) (q (w 0x203a281c5251145 0x27c006480f8856 0x1d6436d865690a7 0x20c076850b0a12) (w 0x35c4164083818a 0x20b60b782248caf 0x69e0d281a70559 0x20a156c48d1381)))) (q (q (q (w 0x1b32041c3b7025a 0x1de2366c3b7025a 0x35c2a1c5430af6 0xa043d3457b853e) (w 0x25a3bcc2c9079a 0x11ec1e5409789c2 0xba438043cb900e 0x74c22944e1888a)) (q (w 0x11ec36884538982 0xd7401989da8da3 0xa84263470186b6 0xa241418182898f) (w 0x13ba141c907046e 0x103a3d3c08700f2 0xf2a1acc47f06b2 0x19d21e5c8ed0df2))) (q (q (w 0x15ea42ac679083a 0x9744bd457b876e 0x3f404f899084bb 0xbac1b04825904a) (w 0xd044ca48578192 0x32417587fe90b3 0x21a645685da8fff 0x17ca05bc0b704f9)) (q (w 0x99c3cc427d8e3a 0x5f4333471d8706 0x244c42d4667853a 0x304277485b8122) (w 0x1b3205dc2f50176 0xa8406a46cd818a 0x25cc4cb800c90db 0x125c1a6895902ea))))) (q (q (q (q (w 0x440764883882a 0x954297488981e2 0x840cd452f84c2 0xb820cdc17707f6) (w 0xbc209417982f2 0xb8644780f1005a 0x1cec25089031101 0x83c01685368827)) (q (w 0x8d411c888901e2 0x151405e850f0826 0x158a05ec4a10bce 0x19c22b1c28d0952) (w 0x193c11348818002 0x223e10a825104c6 0x22760ae880d0595 0x261a451c0531321))) (q (q (w 0x1c0c26148a584be 0x48c1b048ad8952 0x3de18180f69193 0xb92469c13f0aa5) (w 0x14ac0f842e5924a 0x20450e452b8276 0x2386381872091af 0x103a0f7c52d03dd)) (q (w 0x22ea176c41105da 0x1b7c3e0452d86e6 0x1f0625085dd0e32 0x110c254846908cd) (w 0x2142234c42d082e 0x12f23e4c3870f92 0x52c15e4851868e 0xe4c282414b83da)))) (q (q (q (w 0xa343dc89469177 0x16cc2f347b98952 0xbb62ac82ec8b67 0x96413483e10e99) (w 0x1c4a1f0c38906f2 0x11ec1af455982c6 0x181c13484b886bf 0xf8408047138a4a)) (q (w 0x10b4254858913a2 0x176c37c85dd0dbe 0x121f0c5e30b9a 0x22f2002c0d113aa) (w 0x91a45ec3df1432 0x216a123c7590dbe 0xb9441f485b84ce 0xde41c4874c85cb))) (q (q (w 0xf4212cc25904d2 0x9c1aa483f8702 0x1941908062804f 0x7de0fb880c80c7) (w 0x1d82190c47d0201 0x6cc39c43558722 0x209407c43918372 0x1d8603b887e8e73)) (q (w 0x209613484310979 0x14a406481e503e1 0x71c29181a309da 0x662064c2bd056e) (w 0x227c38f41a3840a 0xe8c45741e586fa 0x14a620e84a483e3 0xdbc1c1864f06a5)))))) (q (q (q (q (q (w 0x211c3b8464f868a 0x147c25c471f88d2 0xb4416782510502 0x12a4216871f03c6) (w 0x1b2c37d87ea8a3f 0x11f445c46cb8952 0x2ac4c6470b8e16 0x5860b084b48e3f)) (q (w 0x21ba182c30506a1 0x7840d544b58562 0xbb6176852083c3 0xeec198833305ed) (w 0x7821ddc3d707ba 0x93423b8475037e 0x181c1c584b6837f 0x165c15082990e26))) (q (q (w 0x78625482f50a62 0xeec1df8355119d 0x14c61d187088777 0x165e21684171115) (w 0x1c261be83390e35 0x13fe19c837d09fd 0x49e0aa81270ed5 0xa5e14b829d04d5)) (q (w 0x150e1d180cb0a85 0x4a640f81f70251 0x22b20fbc4a90f01 0xa3414b471b853e) (w 0x1b1e363874c852f 0x110c3b786f90dd1 0x128448288688dd3 0x230a3b5c29f0186)))) (q (q (q (w 0xeac2db40998132 0x207e1d588e48b6f 0x272a376c6ed1469 0xeac3b54869806a) (w 0x114e22984c48ed7 0x1c8243fc28b11a5 0x1b7c37c84b705de 0x20a42ee85db0486)) (q (w 0xbbe254849d106e 0xbba365c3b70d95 0xeac49342ef828a 0xf340a782ee913f) (w 0xbbe24e85e50b42 0x1c72457c1b10179 0x93c0ec471d8952 0x1b4c36f88969187))) (q (q (w 0x18dc054861e912f 0x6f40ec48cf8c9a 0x7660cb81bd849a 0xb6a469c14912e1) (w 0xa1427542db802a 0x97c3f84285851e 0x18323f8c21b09d7 0x2443e148e58276)) (q (w 0xddc1b544f789ee 0xc0c38647c38676 0xc641b281c908c2 0xad424f87af119a) (w 0x17742fb84c50986 0x1d6427c86f90aa2 0x118612f84a90a66 0x117c18c83650e19))))) (q (q (q (q (w 0xad426284c30392 0x176c37c85e70aae 0x1ebc25488cd0606 0x117e2ee86df04be) (w 0x1fa2151c2430545 0x179c2a2802f005a 0x1702016c5db0db6 0x20a425c82130606)) (q (w 0x12a425d83650952 0x177436f85e70aae 0xc6424f85db0df2 0x12109c8ad106e) (w 0x1b9c11c8889006a 0x143c2a280cb10d6 0x6cc25c40058bce 0x1c820d9c261056a))) (q (q (w 0x20b21b2c6c903a6 0x6f40df45c184e6 0x13de13384f6837f 0xb9218ec44d0639) (w 0xa2420942e58162 0xf8620e83e08513 0x1932170c41905c1 0x10ac4a744139106)) (q (w 0xb4c1a38455048e 0x1c02123c25f0dbe 0x157c4544347876e 0xbcc1bb8a2b13e2) (w 0x177436f87190672 0x98405e42f38942 0x20cc39040bd826e 0x22a22afc3b708ab)))) (q (q (q (w 0xddc4f882f307d2 0x177436f87190002 0x11044da42f38942 0xb8c01081a086ef) (w 0x8640b884770666 0x123c1a681fd0876 0x19320fec4cd082a 0x20ac32d421992ba)) (q (w 0xc8a21dc4930732 0x64449644778662 0x64623884750872 0x193407e83690e2d) (w 0xf4c1c7816702ea 0xbdc171836d07f6 0x93c23b81910666 0xe401f8041007a))) (q (q (w 0x7740c781ab000e 0x1324140834502f6 0x14f437a403d899a 0xe3c01fc7f10a66) (w 0x229430e40418412 0x22c08d819182ae 0x35c3be41dd80ea 0x93c13d810b03ba)) (q (w 0x1934104804106da 0x16c1fd816702ea 0xccc19a82f705c6 0x196c1a684150662) (w 0xa941408493091e 0x7f421d84cd0992 0x1c00583450002 0x42e020836c8017)))))))) (q (q (q (q (q (q (q (w 0x4520eec75b0e89 0x77403a808b0322 0x8241a2836f072e 0x193408582f70bd2) (w 0x16c1fd816702ea 0x10e410388c305c6 0x2c2388475037e 0xd3420a8339000e)) (q (w 0xa04249848f0cb6 0x10ec26684c9054a 0x2e1a2800103fa 0x11d40ef820700c1) (w 0xfa02dc3310646 0x104083403f8412 0x5dc326800d007e 0x196c1a6816702ea))) (q (q (w 0x161a01fc00105ee 0x19341b7834913b2 0x6f4461822b06da 0x9416982e30336) (w 0x16c17b803f07f6 0xf400582f10b26 0xd5c2648281054a 0xd3426684150672)) (q (w 0x7f421d848f0cb6 0x2e0008493068a 0x82419c885b0c6d 0x29040ee403d8212) (w 0xf41b6836f071e 0xce40b381750c9a 0x6ac249865b069a 0x2c22b82f708b2)))) (q (q (q (w 0x41a281fd091e 0x11b400388be807b 0xfec1fb82e30042 0xd342498415007a) (w 0x11640008345091e 0xccc1ea40078016 0x2e21d8007099a 0x5d4326809103b9)) (q (w 0xc2431b83f902ce 0x10e4005836f072a 0x123c1a6865b000e 0x420a83390926) (w 0x1c24786b2800f 0x125c2a540078002 0x2e34680010d66 0x2c22d82f3068d))) (q (q (w 0x12a42ee882107fe 0x176c36d86f9144e 0xce4003868d0942 0x1be42af86868017) (w 0x1a3425085db0db6 0x419c80070016 0x27dc0db879a800f 0x1b7c2f384f904ca)) (q (w 0xe2c2c4400b8bba 0xbd425486070e26 0x1a0a010c5270b2a 0xf6346868b1436) (w 0xd7201fc1a50351 0x1c442ff80e90f1e 0x1061d18443100e 0x19ec33780070ce1))))) (q (q (q (q (w 0x18625487ea80b7 0x74c22e83110a05 0x20dc39083c9102a 0x19fc4ba82e4820f) (w 0x126c3a8816d0eda 0x42632684a7082a 0x1a12085c16d0e9d 0x42c20a84170b46)) (q (w 0x1a1c26986890cfe 0x272a085c64d0912 0xd437c89fd146a 0x12d42f681e703d6) (w 0x1a1443b85b508d2 0x2c44c685a710ca 0x122434384430216 0x134c34484d70cda))) (q (q (w 0x1934243868d0952 0x272451a40b18212 0xd4a084c143051a 0x1f343ec40a38146) (w 0x42e30f810d070e 0x22403d840504ed 0x176c1b3891d0db6 0x32c11b80010942)) (q (w 0x45627f86828113 0x42c326812b11c5 0xce4232863710b6 0x5de11685ea8217) (w 0x135c08583f30d19 0x1a2c08a81770cda 0x32c07382350112 0x18dc3e686cc8113)))) (q (q (q (w 0x1a1420b868903a2 0xd1424485cb0d0e 0x121c34680e70672 0x2402085c0070d16) (w 0x1574202840311b2 0x42c336828d0472 0xce40b684870d1a 0x1a2c326847d0196)) (q (w 0x2260448209000e 0x16a2085c4990cc9 0xc4c5124115826e 0xc44187872082ef) (w 0x66e00584a08323 0x6963ae82cd0355 0x82411a88470439 0x260c3a181988353))) (q (q (w 0x74621181bf82ea 0x21d2015c02b0059 0x14ec41f402d853e 0x28041d0839b05ea) (w 0x77e3f582dc83bb 0x27da0fec0ab01fd 0x1b7c369843513da 0x10b4296853a840f)) (q (w 0x93e1d185c88473 0x268a13bc39113ed 0x12da13dc0c5076e 0x10dc0e281c91336) (w 0x1d3414788bd0e76 0x151c2df889911fa 0x177436f85e70aae 0xa3e25285db0ede)))))) (q (q (q (q (q (w 0x1e42166c0c506c1 0xbf425b42dd9112 0xb72171c3810792 0x4e436b80c510b2) (w 0xe8c39942dd874a 0xaae26782aa85cb 0x2f64a280c30179 0x6640d08039031d)) (q (w 0xa2c09d85d2831f 0x1fe03f853685e3 0x26f41e781b11429 0x16dc43e84af10e6) (w 0x155c37c85a11312 0x1cec2f385db0bca 0x208a179c293027e 0x207432642fd8782))) (q (q (w 0xc3e04889368613 0x1932188c3bd0ab1 0x260c32643138f8a 0xbfe17f85388647) (w 0x12842f385570179 0xe0c1be8638817b 0xcd639586d88663 0x24441d186f11171)) (q (w 0x25343444347829e 0xda627f865c86cf 0x1e1a1a5c37d0695 0xe8c384436d8952) (w 0x74c01985368717 0x24c477826504ae 0x7c44b288db0102 0xe8c1c587e10952)))) (q (q (q (w 0x10fa019c37d0672 0x16cc250438f8882 0x5f43d181d4872f 0x5f614e81cd089e) (w 0x7360ae839307ad 0x1bcc11b81cb0f39 0xe1c3c141cb8412 0x1e520eac30f04ce)) (q (w 0xcec00a82f9018e 0x3b41e880f3067a 0x2143ea890f0fba 0x179c287814506fe) (w 0x17942d085dd0e32 0xe9438440158942 0xbc16e8566818f 0x1b5c1e789bd061a))) (q (q (w 0x176c36d83a511f6 0x222407885e50b42 0xbe609c85e70a1e 0x27da187c49706f5) (w 0x74326433b908a 0x1a94003869a803b 0x18ec0038638867b 0xe401b823e86f7)) (q (w 0x1a840038694806f 0xef6103874c847f 0x20c1e0c4930d19 0xa9c18d408384ce) (w 0x20c32685c10f8a 0xde41de43d392f2 0xc7414c85dd0712 0xf7c41b849d1052))))) (q (q (q (q (w 0xedc0e88685069a 0x124c11e81c30d1a 0xa9c16482510f8a 0x70e10286870b82) (w 0xf4c0e180830c99 0x125c30f80c509b2 0x1a040b1815d0c6e 0x102c31886368107)) (q (w 0x179c287868909b2 0x1934340861f0942 0x1a2426c808303f2 0x17405c87388387) (w 0xe2428881610c16 0x1b2437e860506de 0xaa40d6868d076e 0x8c431b8281054e))) (q (q (w 0x1ddc26c882704a2 0x136434080830386 0x193202ec4990d12 0x1264340408389ee) (w 0x17433f800702c3 0x6b6139808280bb 0xaa434683ab0ddd 0xb44164812b0502)) (q (w 0x8040d6863706fe 0x20c31b41ad8c6e 0x4ac45883c08107 0x18dc1bf808303f2) (w 0x6b4153831b04a2 0x1eb439187848107 0x1a0400083390826 0x20c267868d0932)))) (q (q (q (w 0x1c400640838c6e 0x105415f890b0efe 0x1c60aa86810002 0xb8c083811f0f85) (w 0xeac41b87d7079a 0x16842ed86f90952 0x1b7c2c481b90bca 0x41e1be849d0bba)) (q (w 0x1264038403d807a 0x1a0c04181550f62 0x133c01e868c80e3 0x1740388688807b) (w 0x55437f863680e3 0x1932041c6830782 0x19fc04181ad87ea 0x70e0d6867e8107))) (q (q (w 0xd841ae83410f21 0x38c00786810fce 0x2032007c0b90efe 0x1b6c31b800f12f2) (w 0x176c1c0838306e6 0x944346849d1052 0x1e843bf81a4801f 0x38e1c1863704de)) (q (w 0x260436484011191 0x7c42f686db0df2 0x10541a680e30976 0x126434083a3001e) (w 0x81434382c704a2 0x3e3de868d0952 0x16ea071ca050e99 0xd340b881a30476))))))) (q (q (q (q (q (q (w 0x17fc3b3849d082a 0xeac46e84c50c6e 0x12a40078281054e 0x20c0e187bd0d1a) (w 0x1a24038867f092e 0x1932007c05d0d06 0xa0449d40719156 0x20e154868d0756)) (q (w 0x68e2f285a1113d 0x20c18d41a58942 0x44c1a941d18d06 0xdf433f836f00d6) (w 0x74434183830c6e 0x16f2035c05d0d12 0x27dc10e84370416 0x1d3409c88908227))) (q (q (w 0x13e4254811304ae 0x1be42ee86df0bce 0x12842f285a10bb6 0xe9c22887208227) (w 0x27dc0db822083a3 0x7442b641b784ca 0x8340b5857109ce 0x2ea0fcc21d0442)) (q (w 0x3b4448860b008e 0x2ee095815901e6 0x168405d80830fb5 0x12a42ed86f90bca) (w 0xe041b983830c6e 0x12842f3850f040a 0x187c03584cf0d1a 0x1a2402e8683001e)))) (q (q (q (w 0x44c0e888a08177 0x1b7c0db85db0df2 0x12842f384f90bba 0x20541e384c08227) (w 0x7e424b868705c2 0x874240820b0226 0xe040db80bb13ee 0x13e428784a906e6)) (q (w 0x1dbc2ee86df0bce 0x1a3425085db0df2 0x1a0c344806b099e 0x2ee007861f00ba) (w 0xd0c17083a30da1 0x1e41f382170ad2 0x125c17086868227 0x44e089821b0902))) (q (q (w 0x108c3d080a30019 0xdbc4fb81130d0a 0xe0c31b837d0cfe 0x1b7c2f384f90a1e) (w 0x17142b6876f0bba 0xbd427780290a8e 0x17942d081391122 0x12a425085db0df2)) (q (w 0xdcc03584cf0d1a 0x1a2402e86830702 0x187c05d8079010e 0x11449f40a3801e) (w 0xb1c0ac860b0182 0xbd427780a304a2 0x20c10281391122 0xe0c31b83730702))))) (q (q (q (q (w 0x16842ed86f90952 0x133c34684a10bca 0x174341868900d6 0x187c05d8079010e) (w 0x227c346406b801e 0x12842f285a10926 0x1a0c007861f00d6 0xd3401e406b80ba)) (q (w 0x1a0c24b895d0636 0x20c455867f04ea 0x25741a6403d8d06 0x7c41d1825105de) (w 0x1a3424b81610c9a 0x18dc0a283830926 0x187c035864d007a 0x1a241b38683001e))) (q (q (w 0xa843a6400f80ba 0x4cc46f403d8532 0xc0416d406b922a 0x1eda041c5b10566) (w 0x1c3c1b040a38702 0x44e246865a8177 0x22c20e8c2610a49 0x13bc0ee41f984a2)) (q (w 0x36c027800c83bb 0x80607c80ff11d2 0x140a106c8d30c65 0x28431c4217862a) (w 0x8c61cd88488443 0x10b436986df0329 0x193405a88b6832b 0x38e3f680e28477)))) (q (q (q (w 0xeac14f813311dd 0x20145238800847b 0x89e113864c84df 0x1612154c2510f95) (w 0x1cfa042c387010a 0x98c31d42b384c6 0x1fe43f542bf8ce2 0x182163c38505aa)) (q (w 0x406254810104b2 0x23e212cc9af0c25 0x18da16dc39b06ea 0x94c0c142e1847a) (w 0x94e397835c8307 0x84613282110971 0x105c27086670201 0x1db2080c4a90886))) (q (q (w 0x1a1c2c5866d09ae 0xbbe243868d0912 0x89433682510211 0x5d430f84a709ae) (w 0x1094177864d0162 0x123432d81010d0a 0x16e42fe86df0886 0x1a3425488070bfe)) (q (w 0x12243438689090e 0x40631b874f0732 0xbbe49786fb10ed 0x1b7c44b88510439) (w 0x2243a743018eb2 0x162c32688bb0cfe 0x18142a281130202 0x1a342448687125e)))))) (q (q (q (q (q (w 0x2263448399090e 0x57418ac51f0ee5 0x404044866d09ae 0x121c34684890d0e) (w 0x135c18a40898d12 0x2c40ab858b0cda 0x1a1c34680890c3e 0x122408086890226)) (q (w 0x19fa044c427090e 0x1a22080c68d07fa 0x122434384271022 0x19b218ac74f0cfe) (w 0x109c49486890b16 0x1a3424486870162 0x123432d8425090e 0x1a04080866c8637))) (q (q (w 0x121c253848b09ae 0x1a1418d861f084a 0x219449c4101862a 0x18142ab88bb0c6e) (w 0x1a242218a35051a 0x12a42448687084e 0x44c243868d0202 0xc762c58112862b)) (q (w 0x122434383150c9a 0x121c34684270d12 0x147c095810e862b 0x1db432d86370d0a) (w 0x135c24681cd0ea2 0x109c34483150cda 0x122434380890936 0x22608084870d1a)))) (q (q (q (w 0x40626b81630a3d 0x7ac37c89fd1395 0x11a401a85ed03ce 0x97c25a88cd102e) (w 0x110c080866d0b16 0x1a2434284f50952 0x187c05884270636 0x1224343868d0112)) (q (w 0x1be44fc4035890e 0x1b7c19083008113 0x1cdc4ee41cd885a 0xdc2180c2931286) (w 0x1be422a431585d6 0x1042bf431b8db6 0x106254837d0672 0xc8619c837d0691))) (q (q (w 0x19321a4c2750c99 0x21041a8426f84de 0xdc62d6892e86a3 0x110c25483ab0e21) (w 0xb640b5859086eb 0x144c219856c82d7 0x1f4046896d09ce 0x242425e847b0956)) (q (w 0x824133896b0f02 0x177436f85e709f2 0x1e0418687f280fb 0x176c36d826700fa) (w 0x9d419a864c811b 0x31417c427584a2 0x176c36d88590942 0x8c32642d98942))))) (q (q (q (q (w 0xdf408388288047 0x6443e1874c820f 0xb8c0dc82a1023e 0x1b243c083cd0792) (w 0x1b7c1be84a90b12 0x21cc2f285a10bba 0xeac25085db0df2 0x6e61d582f2823f)) (q (w 0xb6213bc2771421 0x1be437642d9874a 0xa342f385db0a8a 0xbe645d864c85e7) (w 0x193205ec28b0179 0x71c36340b5816a 0x283415e84830416 0x155410e87cf06e6))) (q (q (w 0x14343ac84f30db6 0x53c12f850b0a12 0x2a6054864c838f 0x13ca19ac25f09d1) (w 0x71e28581c70702 0xe6e193842f0dc1 0xe9e25583730f31 0xaf446681af08e5)) (q (w 0x19321c8c25b0722 0x894326416f82de 0x8a6114864c844b 0x1932136c26d0c99) (w 0x8ac326427384e6 0x27604e864c8457 0x1932052c0a50c99 0x5cc32640ad815a)))) (q (q (q (w 0x85610a827e82e7 0x1932138c2710c99 0x1dd4326417582ea 0xef640c864c84ff) (w 0x19321e3c5a70c99 0x141432643d3916a 0xf5e3ab864c87ab 0x19321f3c9570c99)) (q (w 0x1c1c3264117822e 0xfd64cf864c87e7 0x1932004c0090c99 0x28432643fd92e6) (w 0x10063ef864c8143 0x1932059c0b30c99 0x76c326440591c6 0x88e111864c83b7))) (q (q (w 0x1932209c5990c99 0x172c32644378f56 0x10ee324864c8873 0x1932228c88f0c99) (w 0x1d4c326417982f2 0x2de05b864c88ab 0x19320dfc1bf0c99 0x88432644578baa)) (q (w 0x1a8c25986c28443 0xee41d8803c88b3 0x90c43d8a06807b 0xcec4e8846713fe) (w 0x178c2e685dd0dbe 0x176c37c8721115a 0x1176254849f05f6 0x7861d883b903c1)))))))))) (q (q (q (q (q (w 0x1f61c1807d0941 0x1f41d0808d0791 0xe0c25085e50b42 0x1d3416a819480fb) (w 0x10b436f89f10eaa 0x656138822a811b 0xe6a0e8c25503a1 0x110c38d42718702)) (q (w 0xe6e381892e85ab 0x1a3a233c4a913bd 0x26f42b6446d8af6 0x3a604380e909ce) (w 0x1fd21bdc37b0c89 0x27d436244718266 0x11d61b7880288e7 0x1d1c25380270451))) (q (q (w 0x97c12387ca804f 0x1282123c37d066a 0x2a407f43358372 0xad63b482b488ef) (w 0xfe213ec27d0b11 0x8a2255c6df118e 0x1be439240a5814a 0x10f411544af8db6)) (q (w 0xe8c22189628967 0xb763dd82dc897b 0x1b6c3b787fd06b5 0xd6e1d0844505d2) (w 0x14342d0888903b9 0x12ba0eec58f10ae 0x9da1d0c3a30886 0x155c15b85dd0dbe)))) (q (q (q (w 0xf3213bc4a10bce 0x21ca1cec39d06e6 0xa4c4e444458756 0x1d5451444af8ff6) (w 0x91c39444c18e9a 0x6be0d7879a848f 0x1106220829f11fd 0xbd2264c80f069d)) (q (w 0xa3a266c3b10772 0xc4379428f827e 0xea414740318f4a 0xd24115428f873e) (w 0xea60d382c8873f 0xa0a269c1730455 0xe104800300d2 0x21ba141c2090129))) (q (q (w 0xa5437a44e19016 0x11341d98316852b 0xc5e37c86db0322 0x12ea0e6c25f0399) (w 0xdf43e044bb8fca 0xc8c0c481be89d3 0xa3422f4189883e 0x13ce1be865c837f)) (q (w 0x51e195814707a1 0x1cb4250847b0bbd 0x1974003865e89eb 0x58c4c545058cc2) (w 0x142e2c684c28a13 0x229a286c5810941 0xbd413b81d110f6 0x544194839d0a8e))))) (q (w 0x1be42f385570952 0x12842f285a10bb6 0x2b4284868282a3 0x58c1fa800c84ef) (w 0x9de13b86810d06 0x384341816303d1 0xf4c68104ee 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(1,6287846589451531618079919199920147),(2,933433086857085603257308643353),(3,123703179010133),(4,14295392308),(5,1697926882198462509),(7,106115153993840),(10,4464548961734501834777),(12,299610809352780450746820124697),(14,103363288014900),(16,63140905945606634144033648414097358894),(17,12617556020),(18,1044961021859758229),(19,1153058408099946548),(21,1697904891965546503),(22,1396185707164614681),(24,1396149973036736519),(25,4685909891720541544480),(26,2040033),(27,104465886683271),(29,8191322730618124664967),(30,572009384579162156),(31,105565801275548),(32,38387564200849228427862041),(45,9150598488138068787264),(46,1013416031312355440),(47,66524816007197),(48,1711437684973281372),(49,7637744768020833730696),(53,29319919527919613382991894),(54,87971199082632),(56,117110941655092),(57,1153027619761135769),(62,4464548962834013659165),(63,210467337800197687965095346180),(65,7221340040619295027379512805720073),(66,4501491989479633952793),(68,1860091657988218983),(70,8458044610607422997860232032796716),(74,53175367061162214819954161126564052998),(75,56826403581734853130793640006887981060),(76,886458763716739102561779728391),(77,720662262310944917),(78,84122639949876),(80,86321663098932),(81,38387490413872933992087596),(82,117108995416116),(83,831929559901757939104627564577),(84,86321931657268),(86,84122639835188),(87,959354691828908165),(88,136904298405940),(89,1148541612990922804),(90,117108525670452),(91,125908376657972),(93,29319919527919614054105110),(94,66524816007193),(95,314473343563590142557753122836),(99,436896998315261972),(100,3568500366626807825299474953578387378423349252),(103,1049429433625288852),(104,1396163717401862163),(106,14093884496544566591535),(108,103374594981762691779411975),(113,7707617740913359700087078841131054),(116,479133691420899604187727744184777600811014),(123,32946770778245046251143196),(128,616562148762605032812288204901),(130,136351723798648),(131,572023680109650005),(132,314473646274561299195126587417),(133,126458266435638),(135,38387564191836529467064349),(137,2039862),(138,572023677492101145),(139,8117436673482284015668),(142,124826092151012864009969687),(143,69827109331029),(146,12987016787982039916561),(147,9445881489758954430617),(148,9445602261083425579153),(154,4464580488029660192788),(158,12986944728738600452113),(163,12987016787981905403921),(165,11806425149670160539665),(166,9150233644883486449689),(168,4686017983608686911505),(173,1013398437112578076),(176,1499222),(181,257522057164249040121491521541),(182,6980034645),(183,11611185204),(185,11074052148),(186,15369281588),(187,210015244378183),(188,1044961021926613044),(190,8620910540316525224013882622099503),(193,252559415309527806868046798854),(194,84122438541446),(196,1040457420957384756),(199,8560325178182897877156),(200,210015244394575),(202,842263300809064500),(205,572023676820955181),(209,1697926885017354265),(210,572023679639846937),(211,139650796011693),(212,6288309625574591244827885333299220),(214,117110941622324),(215,11363464595622852960301),(217,14020966714974589665325),(219,14020912674527034843156),(220,1697926886628008001),(221,6715317487940734992405),(222,12819341489),(223,13909417044809133514805),(225,106113140424756),(227,5699612143593873329356354464456724),(229,6287802010311564384735479185162244),(230,126034686127415642110304309),(232,224854490456110),(234,549485887474802717),(235,1035927981732978822),(236,860291443818004616),(237,8892344059559316553780),(238,71282143441296294335518267652475895826),(239,940932357349792305212144787460),(240,940872817421058331854657650751),(242,114860497194348781022847008),(244,869278847165186100),(247,15089724909611687182352),(248,4685909894469454888992),(251,69827109290044),(252,851250155071701024),(254,959354692097482888),(255,15385071003414905454628),(256,824246703007891601),(259,15385156571807825543213),(262,55011880726109111991148598),(264,14020912671778255814701),(265,314473344117069035308554108988),(266,851282595698409525),(267,33854018585800178959499308),(268,15369470004),(272,7822090597270244720668),(273,783716505653289012),(274,12617809972),(275,12617678900),(276,11007066164),(277,103365100077108),(280,1540284404982276118),(284,15054254594134580666449),(285,959372834509135924),(286,4686022487209253724189),(287,8486515701484524347494),(290,1396149423549374502),(291,70126146691423138038161461),(292,129661980063560699528552469),(293,130870721258093759498174490),(295,4685909891719199383577),(297,6936836650514047664979981656702980),(300,1080943082923106385),(302,1441187619047645213),(309,19345063877848428137775132),(310,106115557187636),(311,9445881489757880590388),(312,508960089374687264),(313,106115557072948),(314,58337644372797387545436185),(316,3579060210201981804573),(317,1540300898193563673),(318,69827109421148),(319,1044941228032983092),(321,53175367061162214819954162226277007366),(322,213859374194732),(324,4464404830053214715926),(327,2454448892046523822640134351323201),(330,1396163717200535605),(331,38385719337267581029810204),(337,32945590051500394952376348),(338,140200686117036),(339,106115691372716),(340,1878104954972577860),(341,1148550409083920537),(342,16710942774),(344,13245334264205454123073),(345,4685864854623413837849),(346,4464580475937247166512),(348,314470925933311831188466696224),(349,1441221704109391897),(351,963875883843239997),(355,4501514516274065588301),(358,1540282755446259737),(362,4686017992406525075511),(363,6715299459798464634904),(364,66526963752985),(365,3579078225696647258134),(366,103373488217656165558485017),(368,5755956175226775765047),(369,14021110830164813267021),(370,4686017983609290891319),(374,59485184133954048623355364925325557804),(375,4685981958111746572348),(376,4464621029774571528209),(377,13909417049207180025878),(378,224306412503116),(380,123709353599028),(381,13909394532861330915405),(382,9445881516150522241184),(383,208915397189701),(384,4685981958109330374681),(386,1026941675615428740),(388,1148550409083945012),(391,1080989267176398953),(392,9408852908469007163545),(393,106115557081140),(394,21103786600412696970201225015891206183),(395,15237582618667453636678),(397,124826276821139776546201682),(398,9187050567989352472629),(399,1153045214430617760),(400,1531277205459083332),(401,125907034923060),(407,38386973855493776128573462),(408,116558702321757),(410,69827109331009),(413,572023680378142780),(414,9371959417022582866041),(417,14647120165776485146642),(419,2576106206327918440218564071989270),(420,106115556941876),(421,1531277205324840980),(422,126459139006569),(424,1031445275578376398),(426,9445818456958840709280),(428,108202919607636519708975187),(429,124825760307802113252712527),(431,1540298698364862486),(434,210015244501039),(435,16711688304),(436,7822239195717184176153),(437,15385007946422381330458),(438,572016532612694076),(440,38387564200849228897681488),(442,4685981958111478120480),(443,14094852834786821201945),(445,9150598488138068492316),(453,4685909891720541372436),(455,77380144830940264873164911),(456,940931155286197499954991570976),(459,572023676820955161),(461,4686017992406525075550),(463,869284898573287476),(464,124826276857168573766492182),(467,436900847008841760),(468,77380624270623806024188077),(477,9445818456958974992544),(478,87971198967860),(479,9445818456958974943392),(480,1499262),(483,15369142324),(485,453124442237842974866498371671),(489,117107988676660),(490,120960574529588),(491,77378373745313420347080756),(492,824246703007875204),(493,9445746396066401747101),(496,13909417055257715580957),(498,13134590744420476813348),(499,117108995465268),(501,4464621008333423632416),(502,4501473983878291660877),(504,1387144423049437204),(505,120960574496820),(506,968361891083739188),(510,125904350126132),(512,5460781243502124826676),(514,1153061705292709940),(517,1261055727976554521),(521,1044961021859758132),(531,16712081633),(539,103364630306868),(540,136904567324724),(541,1044961021859954740),(542,131957301805245),(543,77380144857964065150337196),(544,131400163336247),(546,210015244525627),(547,108203030288100962167349295),(552,689096926838628404),(553,945896811412547764048678862926),(554,117110606028852),(555,9933201460),(556,9372062999811999072341),(558,4686017992406927769704),(559,13909417044809133572149),(560,93394205583216460339593269),(562,140202833617053),(563,115457101710104355632791596),(564,4685981958111746293808),(565,13577312602188096577573),(566,963886877013344311),(568,1585336894333091869),(569,2398346975800010784797),(570,1153045206041075745),(571,720662262310830132),(578,1927607717301207090),(597,126039077015507370509041724),(598,10201260055),(599,572004985794428960),(600,4685968444562810036279),(601,8855504620653464682548),(602,4685981958111746375745),(605,1711484964576919573),(606,38387564200849228763422752),(608,299607182058763219455162302508),(611,1720444884026638383),(612,102767144014679507271852052),(614,224308895670348),(617,103364026212404),(624,38387896287281850947977286),(625,1396185707164516377),(626,216055242866692),(627,218254266122244),(628,544994935049986068),(629,105563585749045),(630,222652312633348),(631,224851335888900),(632,38386973832974677137874969),(633,954863183070994486),(634,544994934714441796),(635,5704687645),(636,3547445),(637,4685909891720541683777),(639,53332153114649),(640,436896998315532343),(641,33854018585804027250196524),(642,7896161326732369723446),(643,7121298999746992775313),(645,314473646385444452012183388222),(646,544986138151518268),(647,3547417),(649,762601289559132622183368638470),(650,2039934),(651,62642344035143504190247107892770881580),(652,3252519),(653,3763342978061292322820),(654,19042574141505591390339090),(655,77378373619194486019907685),(656,217707194990636),(657,222105241501740),(658,224854020571180),(660,206716307120229),(661,119687788505281716136804385),(662,208914457829467),(663,38386900045993434497392686),(664,38386973855493776128262164),(666,69824827531319),(670,3383607),(672,4686022490505305563183),(673,4685909891718998056985),(674,3547447),(676,8264961085921806688338),(678,139644486819893),(681,4464580475937247166496),(683,3547457),(685,544988887064780855),(686,2039910),(689,38387564191824435174891568),(690,3318097),(692,1878068121400131634),(693,1896082519909613618),(694,217709342736460),(695,4686017987456105054240),(697,1396163717603188786),(698,1261055728781828116),(699,4132476041012858945552),(701,8523538487),(702,69824827285557),(703,4685981954812272091156),(705,4685855845774556110868),(708,208915732987996),(715,1603343596663906372),(720,3514721),(727,125358620967044),(732,3449191),(733,959372834039341206),(737,4686017987456105152544),(740,4685896380920317272089),(742,3481969),(743,9371981873439679619127),(744,1720444884026376243),(747,8855464076159304409142),(748,125352446664809),(752,8855464061865653248028),(759,1396151622304178214),(760,1585320401323122720),(764,69827109330999),(765,14094708658023879335961),(768,314473646385412919117069566022),(771,4169455102501000265774),(780,235303676510300),(805,633902378027490737355931115692),(807,959350839779762228),(808,8855464099249048592480),(809,10268778512),(810,9150274193224595308596),(811,4464580491881843572791),(819,314473646274736963223181254703),(857,131956831363177),(868,210015244501054),(869,4685981957011630907447),(871,229254953082957),(873,3416421),(874,34156213174254881670037540),(877,3383639),(878,210015244525623),(879,3416445),(881,4501491996077509541920),(882,4501460470880117825568),(883,10330568524683647590420),(884,124826276857169123924820030),(885,33551012250551835888664620),(887,4685909895569302077472),(888,1540282755446104086),(889,1396149973036736534),(890,1396163717401862197),(891,1531277205459083284),(892,3383679),(893,3137917),(895,69825498357789),(898,572023678968537113),(901,32643395485580735895830550),(902,33854018585810625662386222),(904,38387896273767753061204000),(906,3121461),(908,3416405),(910,4685909895566684586013),(911,123709353599129),(912,210015244632158),(915,869283249036984348),(916,3407993),(920,210015244632126),(922,1720444882952658999),(924,117108727029910),(925,544971293200875552),(926,38386973832963681350451225),(927,4685864854623078293529),(928,14093884491596093440062),(929,12953534641),(930,1387138925356941332),(931,117108257234996),(932,84122639433780),(933,314473646385435442613838397520),(934,3320765255823988736044),(935,2039894),(936,983126),(938,3431477246563149266988),(940,3416373),(943,3514709),(944,25390246427770735405735942),(945,1085495066498465928),(946,9371630584422273048600),(947,3449209),(949,572023679639543833),(950,17181909221),(951,3383655),(952,4685981958111746310192),(956,42539210835689464898702162003615252512),(957,118207768879236),(959,100615582834820),(960,67078330220604),(962,1711437683899146269),(964,3121463),(965,4685887361626099081248),(966,720662262310830213),(967,3449175),(968,31133160660864922755940356),(969,103367843486942513972305945),(971,572008835897081916),(973,1387141674270367780),(975,14021128834667986165805),(978,1396149973036736550),(979,1842001386330562566),(980,9371490978331517165623),(982,12544222866021097578525),(983,208915732856892),(985,106390158035981836829073433),(986,1080989267109191734),(988,945901049773382146248086618167),(989,188022595969049),(991,70126146885091666380365844),(995,208913383972924),(996,4464580486932228972564),(1000,79172421296209),(1001,1878051627853185044),(1003,1720444882952626235),(1009,14295400541),(1011,139652338819167),(1014,1711434936193818669),(1015,87971199090833),(1019,38387564223371075929227312),(1021,210015244443713),(1023,124825649627337670323806215),(1027,14093884496544566927454),(1028,1531270608053313556),(1033,10330469431197724491796),(1034,38387490413869084560539692),(1035,4685981958111746293798),(1037,210015244443703),(1039,1585336894332993561),(1042,1711429986982141981),(1044,572023680109609020),(1047,1842034374364053553),(1048,4464580491881843671062),(1050,1585320401255964704),(1051,572023680109625406),(1052,8855473099851636269140),(1053,1035945576267300947),(1054,74961813396165574542417945),(1057,572007736049893431),(1061,572004987136647197),(1062,1711434934314868765),(1063,1540300897656692758),(1065,959350843269759108),(1066,8855464081656862548032),(1067,12618036868861837647879),(1068,1540282755445891091),(1070,117108727029893),(1071,572023677492002848),(1072,819740898450972726),(1073,1035913683047817277),(1074,10469515325),(1075,210015244443710),(1076,2619698896935045136423),(1078,1720444884832100399),(1080,12987016787981905797152),(1081,210015244501051),(1082,1396149973036711961),(1083,1711437684973281340),(1084,208913383776285),(1085,1720444884831576111),(1087,4464580493529634537527),(1088,7896071221203576725568),(1090,13208337187768912715823),(1091,886471457437845056170932953120),(1092,1261025489527685125),(1093,13134568226422474448964),(1094,13134550210374026240036),(1096,115465402853049207104331808),(1097,118207567093831),(1098,1441221704109482016),(1100,175926223003680),(1101,544988887534764064),(1102,9445746381771072979101),(1103,1585336894333091865),(1105,10268852361),(1110,572023680512360510),(1111,2454332512987560175262018752946198),(1112,572010485164507168),(1113,1585320401457291296),(1120,11437445232199360462895),(1122,1585320400517718048),(1125,4464580493531446640672),(1126,1711434935858372661),(1127,81917106159640),(1128,4501491996077509025817),(1129,549492487161913373),(1130,4685981958111746310204),(1131,1787975784867209222),(1133,29319919527919614859411478),(1136,572023680512360542),(1138,1008885487811174433),(1140,87971199090823),(1141,29319919527919613383016470),(1143,38387896215219308503482400),(1144,14093884491595489370191),(1145,572023680378142812),(1147,13134590746619634556964),(1151,69827109437502),(1152,12617964804669589348377),(1156,1387141674270367764),(1163,3579082729299630284829),(1164,3375225),(1168,544953148775776276),(1169,720660063086346385),(1172,136904768757953),(1173,1441205211435032624),(1175,1720444884228038750),(1176,14093884491596093464663),(1177,1044931881714524295),(1178,12987016787982039588881),(1179,1387138925356883988),(1180,11806208975238779346969),(1182,572023680713678910),(1183,544953148775776264),(1185,1441221704109490201),(1187,11806488200064943972400),(1188,11437553318590417354774),(1189,11437553318590417379350),(1190,16712081601),(1192,1441187619047645216),(1194,4685981957011295182908),(1197,1860038328989442086),(1199,63144577084027513129232366251744051206),(1200,4685959436814605000736),(1202,4685968444013859741728),(1203,1842018980395655174),(1205,1878051625705553965),(1211,544992733879058461),(1212,106115154436246),(1215,9445746381771072995481),(1216,1720444884026662999),(1218,12987016787981436035104),(1225,10330568524683177787400),(1232,1013416029299310728),(1234,131956697145449),(1235,69827109249079),(1236,572023680109625399),(1237,572023680109568055),(1238,85771571437601),(1242,14094852773213029195801),(1244,115457101791187840623108118),(1245,1261055728781828104),(1249,69825498456117),(1255,9445746396615688069273),(1256,113945944521174806136946767),(1259,1540300897388216345),(1261,3763541157889266212870),(1262,1720444884228038718),(1265,8301994206003068993669),(1266,28715419661567709145317420),(1267,14093884496543895789647),(1270,13134550210374361653293),(1273,544971292596895776),(1277,12987079838376689066064),(1284,11806425149670295044141),(1288,1819524072808636460),(1296,1157565304919687264),(1299,14094852773211485651023),(1302,1711434935388610605),(1306,14093884496544365289527),(1308,12281954406),(1311,824242854582960260),(1313,2089014),(1314,106113677860960)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722680,get4 s2722680 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722680 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8a213bc0a9073d 0x1f4412c4329813a 0xe76083868c84b3 0x26921cfc4710c6d) (w 0x1d9c24e84150876 0xf4612c83d10b3e 0x232c35981891349 0x4ac12c83d104e6)) (q (w 0x124434043d182be 0x11c6414868c8877 0x9dc12884150662 0x2b40b984d30ec6) (w 0xe7c3464277835a 0xcc424e85e50b42 0xe7e0f4843b035a 0x125c25482e10cb5))) (q (q (w 0x6840ba834d0d1a 0x10ec198839f082a 0xb860f481ad040a 0x2a40aa877b01e9) (w 0x7a421d827705c2 0xeac3bc40f58d02 0x9de34684a903f2 0x1a32170c09d044d)) (q (w 0x13400682e103f2 0x7a421d80f500a6 0xe761ce867e83f3 0x26b404e8349044d) (w 0x14c02681f9001a 0x3d60f480f500aa 0x6b407a837d0cfd 0xf5c08b40f583d2)))) (q (q (q (w 0xcc4054834902aa 0x126c1b783c309b6 0x26941ce4117835a 0x7e60d687430646) (w 0x944168812b04ed 0xb4213bc9a508e2 0xe72191c1ad07a2 0xc8c13981890d66)) (q (w 0x45c0d681f904ee 0x3d424d83c309b6 0x1a2a07ac1e90876 0x3d43a841178916) (w 0x209443c807e81eb 0x1a5c198840080ff 0x245a0f4c6910d26 0x19442f085d70662))) (q (q (w 0x7a419c8001061e 0x19a413c864483d3 0x1a420fcc3390d5a 0x1c33f4277874a) (w 0xc8e22c869884f3 0x321cec35704f2 0x7e47480ff003e 0x19a432283830479)) (q (w 0x6b4348439f8952 0x1abc330853507a3 0x1c22c43d781ea 0x33c114445986ae) (w 0xe72067c1631252 0x3d41ab80e50012 0x33c0b188e901f2 0x2692004c1630166))))) (q (q (q (q (w 0x41e384150c96 0x7e4113827301ea 0xd2420282c10626 0x33e07a8009044e) (w 0x5b2072c3390a91 0x121c06741f9882a 0xb0606b88ea819f 0x1a4432e82770662)) (q (w 0x6b41a4825101ea 0xa9400482cf0256 0x33e11380cf04e6 0x26b431e812f0c19) (w 0x33c1368742825f 0xe1c42140cf844e 0x9de35786610c7a 0x1e5c33589170c8d))) (q (q (w 0xce41ab837d0fce 0x57c3f7427784ee 0x7c40d6833082bf 0xa9607a834904a2) (w 0x19ac32383830581 0x3d41ab87e7054a 0x33c1eb834904a2 0xd24004815f025e)) (q (w 0x9dc1e840cf844e 0xa7c25f834904a2 0x2411380f50cc2 0x106c0c486a8825f) (w 0x6b434881e90002 0x133c2658a210d5a 0xd2407a812f0d5e 0x33c004822704e6)))) (q (q (q (w 0x6b41e381e8825f 0x133c004834901ea 0x1aa004c227019e 0x19141d280d70706) (w 0x3d426580090cd2 0x89c067834904a2 0x57c4d64009825e 0x3e419880b911d6)) (q (w 0x4bc00487e7035a 0xd2412880f506ae 0x2611380cf058a 0xc4c4bc84570efd) (w 0x1d22004c009044e 0x1ae00480f5000e 0x1d1c32a84870d35 0x2ce0b180b2819f))) (q (q (w 0x1b0c07a81f91251 0x2403580cf0166 0x25340b686968167 0x1d1c07a8929082a) (w 0x76c22c40cf8012 0x3d406786550d7e 0x12fc03581630012 0x12fc22c40cf8166)) (q (w 0x1ae035868a825f 0x198c0afc5350d25 0x243a380f50872 0x2cc0358101091a) (w 0x4cc1c5406b819e 0x191432a84930d86 0x1d407a800f0d5a 0x2ce1b380090152)))))) (q (q (q (q (q (w 0x51a067c41b0001 0x123407241018b3a 0x70c03580090152 0x5d43b1406b81ea) (w 0x1054359834d009a 0x3d4345800d0002 0xffc004809d015a 0x183a035c06b0386)) (q (w 0x202410187190202 0x18fc353893306fe 0x2a403a8189031a 0x9fc00383390012) (w 0x107435980f5009a 0x274056800d0d12 0x196a04ec4150012 0x233c3418331122e))) (q (q (w 0x243a380a901ce 0x27422d80b30672 0x5b434580f5000e 0x1574004874901ea) (w 0x1cc32d400980d6 0x147c31f406b8c6e 0x190a039c6410c8e 0x19041988647097a)) (q (w 0xd1409581550e4e 0x15840ef8320813b 0xc9c4b387190dbe 0x201c1b882eb0bfa) (w 0x12a41be83390c02 0x2ce2bf80930746 0x122419582010c21 0xd7409184c481cb)))) (q (q (q (w 0x27ec2cd86db0df2 0x2cc332803301ca 0x12a41d1857f00ea 0x1a341be83390912) (w 0x1ac26a809d0012 0x1a0c1b38489090e 0x160a019c06b09ae 0xcc04882670672)) (q (w 0xd4357406b8012 0x1ae243806b0123 0x1d7c2fa87850d19 0x24019806b0f5a) (w 0x1a32019c4870672 0x173c24380090166 0xd9c01984870912 0x1ac243809080d7))) (q (q (w 0x1ac29a803280d7 0xccc4e740338e9e 0xcc33f406b872a 0x182c12c813c8067) (w 0xd4c07f836f00aa 0x1e1431b81550156 0x17f430186df0b42 0xcc00483a31302)) (q (w 0x1563a7844308b6 0x210c1b7830507b9 0x16bc055807304ce 0x135c246885d0f6a) (w 0x2424486a702c6 0x1a0422d8033090e 0x1a0a039c42d0916 0x154039876d09ae))))) (q (q (q (q (w 0x1ce1a9803280ab 0xdbc03980ab0c6d 0x17b425c84b704ce 0x1982019c0330012) (w 0xedc3a740738932 0x15401986f9125e 0x12ec48440338952 0x157202ac7590dbe)) (q (w 0x121c34683670066 0x24624c865a8067 0x18dc3c28715126d 0x24400484910d1a) (w 0x38407d80750b76 0x38452280fc813b 0xc64281409d813a 0x4fc09b86248167))) (q (q (w 0x3d6098837a81cb 0x4ec006804f0c11 0x23a407f80db0262 0x3d2027c12b01f2) (w 0x13c3a38499091a 0x13c05480f8809f 0xef4006404f8256 0x4ac02780df01b6)) (q (w 0x3d609f88e4809f 0x36c00680ad08ad 0x2a449140ad81be 0x4c409f80f50c7a) (w 0x187c095804f015a 0xc440d3404f826e 0xf4c11040ad871a 0x3d60ac812881bf)))) (q (q (q (w 0x199a07dc25f08a1 0xa341a340ff889e 0x48e049816a8203 0xf2a094c2e9062d) (w 0x97c0e341338836 0xaec45789428277 0x4f614680c3026e 0x51e39d88af056d)) (q (w 0x12842f385570279 0x5ae1b985f0827b 0x21c0778013043d 0x18a401986768027) (w 0xae436140ef8912 0xdc0cb849303c6 0x1344346416d8316 0x6242bd865a8313))) (q (q (w 0x27c07c41898d02 0x63602989e2813f 0x1b60368a3f01f9 0xf6204fc0db013d) (w 0x196a04fc09f031a 0x1a1c2bd80fd892e 0xedc20d839a834f 0xa4c22f41a7834e)) (q (w 0x24bc17d81e0835b 0x177436f8443127a 0x12a424f85db0df2 0x276026809c8387) (w 0xf9a0e3c25b1411 0x174443a41db82e6 0x179c2ed85450df2 0x1ba20efc49f053e))))))) (q (q (q (q (q (q (w 0x78637c87411126 0x3e2036c0af00d9 0x75c0ce409b8136 0x113c39840af8342) (w 0xe8c42b41d78522 0x6ac0b781a083d3 0xfe20b7c1870072 0x9ba0d5c42302ea)) (q (w 0x58c16841f982ca 0x2b417e82f68403 0x25fc1aa824d042a 0x240b181270402) (w 0x61c02b40ad840a 0x5be0b7819880af 0xbda04fc163013d 0x58c1df83db00d6))) (q (q (w 0x806000868080d7 0x197a10fc8810cdd 0xbd2110c65d0002 0x97c43f424d905e) (w 0x966521866d0d66 0x97c0e680cd0a25 0xa2c0bf86f3038e 0x1aa433986ab0bde)) (q (w 0x177410482590d22 0x179c27c85450aae 0x71e52186b30946 0x65c0cf81750851) (w 0x1204443874c832f 0x65c0bd8233048a 0xfac0f181eb0aa6 0x24ac1458985106a)))) (q (q (q (w 0x15142ab849b027e 0x16842ed876f0bce 0x194c35984a50bca 0x1a2434386b305e2) (w 0x19b452181c70cfe 0x30c0a341978d06 0x155c0a781478516 0x187c35984a50bce)) (q (w 0x71e3368a43032e 0x155c33981470c49 0x394359849d0bce 0x290c0cb81c70ce6) (w 0x226c147868681cb 0x39422d837d03ca 0x12842ee86df0e32 0x8ac16982a8832f))) (q (q (w 0x71e211817507f6 0x6ae21582d30355 0xd3a0cbc13f032d 0x71c03a84e90356) (w 0x10541a6837d048e 0x12842ee8719032e 0x6140d040e581ca 0x88c0ca81f502de)) (q (w 0x5d419484230152 0x19b4072867e832b 0xa2c0bf828281cb 0x394341417f8bde) (w 0x394003843a81cb 0x51e09b814681cb 0x11e4460809900fd 0x1a0203fc08f08fa))))) (q (q (q (q (w 0x39433f408f8122 0x37e06f822a8133 0x802072c1550f19 0x290a0cbc4910d66) (w 0x1a0c093863700fa 0x1a0a093c4cf040a 0x12842ee87190dee 0x1a04093861f0116)) (q (w 0x19fc2488099032e 0x22c13c86808117 0x5d4209408b8922 0x1a040008415069a) (w 0x22e33f808b0922 0x1f2204cc3251189 0xe1c426826300fe 0x49e21583f680ff))) (q (q (w 0xd2a0cbc15708ed 0xdf438c86df0f8e 0x177416984aa8357 0x98c0e3c4a10a1a) (w 0x1aa4067869c83c7 0x7d6101850683cb 0x2272100c0070d01 0x7ce0ae82cf03e6)) (q (w 0x18c0e08307066d 0x60a031c05900ca 0x71415b80310362 0x17bc09f828b1256) (w 0x9418584b280cb 0x107c0ba83f707f6 0x10ac16984f4804b 0x107c0ba83f707f6)))) (q (q (q (w 0x60e247808a827f 0x7061be84c909d1 0x186a0e2c38110e1 0xad2119c6590012) (w 0x24313424584be 0x14400642478cea 0x2264126404b8096 0x155c0a3865a80a3)) (q (w 0x96633684a10bce 0x3c403c80c101d1 0x18da060c13901e6 0xdf434d40e980be) (w 0x9be1d589a881e7 0x1d3213bc4910d19 0x139a13fc815098e 0x1be43984283819a))) (q (q (w 0xa961be8672851f 0x110c28542a98cde 0xae61be8696856b 0x46a15dc37d0c41) (w 0x164025811900de 0x7d4153817100c6 0x1dea025c1590406 0x214a02cc0f900a6)) (q (w 0xeea031c09d031a 0x1364035406f89b2 0x27622382ec80d7 0x46612b82650a41) (w 0x3743bd88a301c9 0x34c141409b8136 0x3764a6866c81a7 0x1dbc3ff81810821)))))) (q (q (q (q (q (w 0x15b428c80e30bda 0x17fc3c789d681c7 0x1382072c3b7125e 0x46e25482e90766) (w 0x1fdc2ff85b91109 0x12a41d1898101c6 0xf7c20b842d0886 0xce407240e38236)) (q (w 0x53c09d80ec81cb 0x1ebc07b84b881db 0xcbc36140f78952 0x40c1b5413b86fa) (w 0xc7c1a84103875e 0x25220acc1630622 0x228a0b8c8770f12 0x4c425740db81b6))) (q (q (w 0x18dc38e868c8303 0x1a3408b86810746 0x7d40a2861e83eb 0x7d2141c6830c6e) (w 0x1a0c31b866d0292 0x52634582830066 0x5260a484870d15 0xce33680330c3d)) (q (w 0x5260a480350d15 0x1e420fac55d0d15 0x32c3c980130462 0xa0e1d188590412) (w 0x3ac2128043033d 0x10443d3868502f6 0x26423f82f501c6 0x12b41ae82310272)))) (q (q (q (w 0xa0c0f485b901ce 0x12a42fe86df05c6 0x1e3c30185a10746 0x181428784f90bfe) (w 0x12a071c4431302 0x118c34284b904a2 0xdd440f841706de 0xa0c32d80e30272)) (q (w 0xb8c49a860b0406 0x13e436f878f0b42 0x17f42ff86030a1e 0xe8c33689810c0a) (w 0x7d434184430952 0x12e3a881490d16 0x1452071c3a50ea1 0xb72025c68b0096))) (q (q (w 0x16942cd850f0db6 0x3ae12f814f04e2 0x7742aa80510579 0xc9425680ed00f2) (w 0xe9c0fa80eb079e 0x39c3a8827101c6 0x1a0c025814f04be 0xc7428a404b8d12)) (q (w 0x1a2c24480330d0e 0x1a2c01a86890096 0x1a0c020867e8067 0x1a2c06e8032806b) (w 0x1462bd86648097 0x29e1e680a70791 0x12c34584870a99 0xcc34584270d06))))) (q (q (q (q (w 0x42a025c3970067 0x48412540dd892a 0x95c10588730532 0x12a42ed86f90bce) (w 0x197c248866a81c7 0x1af424886a081d7 0x6440e9870c81db 0xb8c39086c906e6)) (q (w 0x12a41d5889f103e 0x176c37c85dd0dbe 0xcc25085e50b42 0x48605986c88217) (w 0x52633e84910ce1 0x5ee34e84910d5d 0x64622782a111fd 0x251a0cfc00b093d))) (q (q (w 0xca0d7c25b035e 0x124434f419f833e 0x45401941dd8d6e 0x7140b5874c822b) (w 0x111404c886d0fda 0x1b7c254810b0272 0x16842ed86f90bba 0x26601984a10bca)) (q (w 0x18ea085c2770d01 0x42a0e2c6470922 0x60c34d40998132 0xcc16c809883d3) (w 0x7d62fc80328133 0x15dc0db80450f4d 0x24bc13f80c105ea 0x207c222816b0702)))) (q (q (q (w 0x143c09c81a50756 0x177436f85e709f2 0x1be44f385e50b42 0x12a401984a10bb6) (w 0xca022c10b0132 0x1bc4009409985b2 0x11604c80448027 0x196a04cc0fd0d0d)) (q (w 0x222a060c66d00ba 0x18da0b5c2ff0866 0x696336868d08ca 0x201a025c04b0131) (w 0x1b7c37c87ed007a 0x127c2ee85db05f6 0xcc221841b127a 0xe5c060403d8952))) (q (q (w 0x12c01e86830066 0x114a025c10b008a 0x171c27682eb034e 0x844292852302ee) (w 0xa6415082cd0026 0x219c1db84830682 0x13e406284a913ae 0x143c37c85dd0dbe)) (q (w 0x12842ed86db0bce 0x102c0d240138066 0xcc25085e70a1e 0x11402580130d06) (w 0xed430388cc8027 0x124017836106be 0xadc0f3828509fa 0x1eec00889f30722)))))))) (q (q (q (q (q (q (q (w 0x4dc44c8575018a 0x1b6c27c850f1376 0x52c2ee86df0bb6 0xcc25085e70aae) (w 0xe44064401184be 0x155c12f81371132 0x1b7c2f384f90a1e 0x21c01984a10bba)) (q (w 0x15d4009801100f2 0xcc25085e70a1e 0x97c08a40118026 0x46008810b0026) (w 0x4e1d988f1144d 0x145a008c0110c3d 0x1a02017c40d08f6 0xcc1a68045892a))) (q (q (w 0xc400180948093 0x8742a8853f035e 0xa3412f846100aa 0xe25480330412) (w 0xc33b816300dd 0x19da001c01107c6 0x128431b81bf00d6 0x44001869509ee)) (q (w 0x1a8435c86650066 0x12402286a901da 0x114359400382c2 0xe019800308b6) (w 0xc01981ad093d 0x1dec07c404981da 0x12e0b18063031a 0x1772031c09b0021)))) (q (q (q (w 0x75424f869500aa 0x12a4320826701ba 0x12433b816300c6 0x1a040018033008a) (w 0x125407640038022 0xe34186810006 0x116001857d01f9 0x196a024c57d0a09)) (q (w 0x123c346406b8782 0x2b2022c04500df 0x4203cc68d09a2 0x24dc31a40878e72) (w 0x25600880750156 0x194022c0450d0d 0x12842f385570a8a 0x19601980fd07fe))) (q (q (w 0x4407380d9012d 0x5c2ed86db0a8a 0x13e4104821d0436 0x25e01984a10bce) (w 0x125c32d857b00dd 0xffc2fc80448137 0x18a055c06f0066 0x73c386406382aa)) (q (w 0x19c424c8658815b 0x36604d86808193 0x126437f80630c65 0x1bc1ff804501b2) (w 0x19404d80ab0192 0x47c01940658022 0x8242b9866c80df 0xcc25085e70a8a))))) (q (q (q (q (w 0x2ae03286868137 0x32601983a50cad 0x256c118829b005d 0x35c37a80c91062) (w 0x179c2a28295074a 0x1acc344835b0db6 0x1a3403e86370556 0x12842ed80650022)) (q (w 0x11aa017c0330156 0x99404b879b078a 0x1acc344802f12d6 0x1f434686370556) (w 0x8241a280650022 0x17342f384f90bba 0x26c01984a10bc6 0x1a340ac8684805f))) (q (q (w 0x72c4b5816906de 0x1e6c1208067002e 0x7ec12882151146 0x7cc4bf82cb1342) (w 0x1bcc0d4828100ea 0x179c2ee854509f2 0x58c04380b90412 0x1e435940178022)) (q (w 0x19e03280110066 0x6240338017093d 0x26c01780450d06 0x5e0858033045a) (w 0x4403680db010d 0x5e00b806a805f 0x19e00b857d0cb5 0x1ae01983350cd9)))) (q (q (q (w 0x13ac09584af0cd9 0x1a0c008802f02ae 0x1ae033801700d6 0x1bfc31b8155005d) (w 0x1ac04f86830022 0x1a040088067002e 0xbe18d85da802f 0xcf433587a90d05)) (q (w 0x19400b808b0d36 0x14d434a40678066 0x19c032805080d7 0xce4017800080a3) (w 0xc6c48c402f8942 0x1974110806d8672 0xcc1d180510af6 0xcc0248067002e))) (q (q (w 0x1a32024c067002e 0xcc03280170116 0x19e037869480a3 0xcc337806d043d) (w 0x19403389c30746 0x1a0a036c051002e 0x5c019806d04f2 0x194033804480db)) (q (w 0x19fa022c051002e 0xcc1d1802f002e 0x4ca00bc04500a2 0x144024805d076e) (w 0x5c341804500da 0x4744a540178066 0x155c2a284c112a2 0x179c2ed8385089a)))))) (q (q (q (q (q (w 0x12840cd878111fe 0xcc25485410412 0x1a02017c28d04be 0x6cc2924017802e) (w 0xa4c2e184cd01c6 0x155c12f80330952 0x1162ee86df0bce 0xca024c277002d)) (q (w 0x6e432c804904de 0x1460248033093e 0xd4c02a839309d5 0x13e42ee84a9012a) (w 0x15632c86730bce 0xc0c1498045106d 0x75c12f88cd1052 0xc2ee86df0952))) (q (q (w 0xd5c24f85db0df2 0x154022c033002e 0x124019849f00a2 0x59c21183f680ab) (w 0x48c3a2842b0cea 0x1d5406988d70b12 0x10244af82570232 0x1cc41dc8679019a)) (q (w 0xf411a87a50062 0x13e42a2829f1352 0x1b7c2ed86f90bce 0x127c00582090bba) (w 0x196425480330a82 0xc02a80450cde 0x2e00b835700a2 0x7343cf80d30a55)))) (q (q (q (w 0x5fc11a8951048a 0x1b7c36985570516 0x824460825f0bba 0xfc404980810a8a) (w 0xcc24f85e709f2 0x2c34d80eb0292 0xd5c02a80510006 0x19fa005c0170922)) (q (w 0x18dc341871f005e 0x4400b83570006 0x153c201828e805f 0x97c017825d08e6) (w 0x5c1ab8003051a 0x19b432d800b1386 0x2e00b84910d1a 0xbe00b80630021))) (q (q (w 0x71201ec1f50091 0x11634d802f09ee 0xe1417f8093069d 0x46423380d30686) (w 0x3342b4895f04ae 0xc41dc83b10812 0x26a445687a5046a 0x1c6427c8357053e)) (q (w 0x5f437c85dd0dbe 0x151410485db0ede 0x12a424f85e30bce 0xc0198017033e) (w 0x19fa018c01706ae 0x58c26c81d50776 0x106c34486830c6e 0xcc0018031005e))))) (q (q (q (q (w 0x12a4008801706ae 0x5ec02580448007 0xd5c008803d0006 0x196c00580170922) (w 0xf1a001c0170932 0x402005c0030e8e 0x32c39e828d115e 0x110c0ef4011829e)) (q (w 0xbcc05c81e0802f 0x1294221828d0bb6 0x6840b28056805f 0xeec0bc8199031e) (w 0x1254211820509b2 0xc6001800b02ea 0xce31682e50c39 0x40a005c00b0c3d))) (q (q (w 0x1a0a01ec33f06f2 0x176c37c810b0dba 0xc11d40458942 0x2c16c80448093) (w 0x12e03a8228808b 0x8140d080431326 0x10e00181750846 0x138a022c0450d05)) (q (w 0x24e4201854f0a7a 0x21940a181090aa6 0x12a414686870c6e 0x1a04085849505f2) (w 0xc433640518006 0x8b434480510d02 0x962018c0450016 0x179c287822d0086)))) (q (q (q (w 0x12021c6890942 0x17c002c1370516 0x2c021803080a3 0x1acc0e186868063) (w 0xd14340810b092a 0x12021c45b0786 0x10a002c4a1068a 0x12c37340558af6)) (q (w 0x7e431b860b0282 0x1a3433684d10092 0x13440fc40498006 0x2f402a80488097) (w 0x10c25085e70a1e 0x5d400580450062 0xc05240318006 0xc6018868a8087))) (q (q (w 0xc31b82f90d05 0x10bc1c48588808b 0x12e001804a80ab 0x18da018c0310cb5) (w 0xda02bc681026a 0x62c0cc819d037a 0x2d403a8056806f 0x10540018499078e)) (q (w 0x10c05b800d006e 0x15e00181750432 0xf443682990041 0x1b7c02a84a910ce) (w 0x2c02b80308043 0x11bc0c7400b8d16 0x2d416f803f087a 0x129c11483fb07ee))))))) (q (q (q (q (q (q (w 0x12240ba8425044a 0x5ba018c0030016 0x129c11282c304da 0xc17c403d8006) (w 0x3401e8030807f 0x10940bc81750086 0x32018c0030016 0x5d410c8043006e)) (q (w 0x2c2128003016e 0x21940e3400b8062 0xc6005867f0d16 0xf60068053015d) (w 0x104a021c1e30c8d 0xc21181750016 0x15e093827c80ab 0x18ba031c1830d15))) (q (q (w 0x1963168183066a 0x3b4360807f0c8d 0xcc4018406781d6 0x1340ce81870446) (w 0x940ba8329007a 0xae2018c0030016 0x42c41484f30f72 0x2c054822b04a2)) (q (w 0x177436f85e70aae 0xc24e85db0df2 0x1b64328828807b 0xcc403680670d35) (w 0x151436f876f007a 0x12742f385dd0bb6 0xc420a868b0016 0x1540ba800b004a)))) (q (q (q (w 0x2c03140318006 0x2c0328031007b 0x2c15480568063 0x2433640658786) (w 0x2433840678006 0x19a036c0030c46 0x19ea018c61f0062 0x832037c62d0012)) (q (w 0x1e61d182e50952 0xcc403c80430d35 0x60c0ba8423032a 0x10e00180310016) (w 0x1af203cc2e50cb5 0x1b041be80cf027e 0x2c0c180790d36 0x10e01880430006))) (q (q (w 0x10c30d82e50c5d 0x10e018800b0306 0x2c34c85010cd1 0x192021c0430062) (w 0xd5c10f841502ea 0x2c00481830cfa 0x60c3b240658006 0xc4032800b0c42)) (q (w 0x1bc00180430466 0x1a6a018c0030086 0x3ca008c1830022 0x60c008801909e2) (w 0x128412485e48023 0x4432e866b017e 0x1dac34d40118306 0x3aa00cc00b0306))))) (q (q (q (q (w 0x2c00880bd066a 0xd2406f40118062 0x15c00183310706 0x8140cc81a10072) (w 0x60c34d81750846 0x2c33780030016 0x15e3b580308087 0x5d411580750381)) (q (w 0x177438c80658006 0x5432383490942 0x19f4001800b0306 0x60c018804300ae) (w 0x32021c0110016 0xc1a48437003a 0x740dd87be803b 0x8140cc81a10072))) (q (q (w 0xc407381750846 0x12a400584f30cba 0x19640c1866b0006 0x7600580430022) (w 0x19da00cc0190061 0x10c414b893d027e 0x19e400a81f704fa 0x60c1e1867d054a)) (q (w 0x191a01cc0030016 0x15c00a806504ea 0xe425085dd0e32 0x60c008801d0032) (w 0x4632d80310016 0xa7415182490c31 0x32c2a1813b0a62 0x5600184a9097e)))) (q (q (q (w 0x19fa008c0110d15 0x147424240198016 0x92413084070522 0x13ec377896500f6) (w 0x12a41d1838b03e2 0x760018339029e 0xc008800b0871 0xc600182248023)) (q (w 0x9ca01cc003044d 0xc11540438006 0x19600180b480af 0xc22037c0030a39) (w 0xc01140798006 0x1ee00183d48047 0xfd203ec00307e5 0xc1fe407f8006))) (q (q (w 0x21e00180a08103 0x9aa045c0030801 0xc20940938006 0x25e0018436812b) (w 0x193a04dc003052d 0xc22a409f8006 0x29600188ce8143 0x2c2055c0030545)) (q (w 0xc03840af8006 0x2a600180a880e3 0xd22058c0030e8d 0xc0ba40b58006) (w 0x260018008816f 0x5ca05cc00305c1 0xc02740bf8006 0x9e0018026809f)))))) (q (q (q (q (q (w 0x862064c0030651 0xc1e340cd8006 0x35e001819681a7 0x9206cc00303b5) (w 0xc12340258006 0xe001823281b7 0x2c04ac4250129 0x15434440dd816e)) (q (w 0x37e008868280ab 0x22b412a82610165 0x1e2a059c213106e 0x38e1c382630262) (w 0x23fc18c80ad09c5 0x16a056c4a9098a 0xba073c6770912 0x15422d86950d66))) (q (q (w 0xbe005848b0d32 0xd8c07080810019 0xe6423c840f05ce 0x1be422187410986) (w 0xa3449e40e18ede 0x944054805681d7 0x1be442687b90c82 0x17742ed85570dbe)) (q (w 0xbc075849f0bce 0xbe25480b700aa 0x12742ed829f01c1 0x24064802f0cee) (w 0x15422d86b3016e 0xbc16a8628805f 0x45c02a845b0d66 0x15422d800b004a)))) (q (q (q (w 0x116c3598016805f 0x1a2c343802f00aa 0x116c00580250916 0x2bc345401780aa) (w 0x2c23640258c3e 0xbe00b80df0402 0x2c00b84bf0645 0x2c05b8095005e)) (q (w 0xbe0f48698802f 0x1aba04ac0170215 0x2543458183000e 0x2c00b802f0022) (w 0x55c02c80d68023 0x4202cc0a9002f 0x60c317401181ba 0x60c19e40958c5a))) (q (q (w 0x46008865a815f 0x2dc04080c90019 0x32624c80108103 0xe2c01b80810129) (w 0x1c0008683082a 0x33405b800b0936 0x1a0400880d300ea 0x7940d58728806f)) (q (w 0x1d40668251092e 0x154064801101a6 0x31c35640dd8032 0x34c03a80dd0d46) (w 0x640648011009e 0x8fc18080ae818f 0x94424b800b006e 0x440278055019a))))) (q (q (q (q (w 0xde06380190192 0x1340c581d902d9 0x33412880b70102 0x125c35d804f00aa) (w 0x32401b86a30022 0x6407280548103 0x1a8c00884970d76 0xdc040862d0192)) (q (w 0x12340088037020a 0x124c33e40378022 0x1a0c2bf80950012 0x44069807500da) (w 0x2c064803700aa 0x104361406d8032 0x1af2040c0cf0d5a 0x1a0404086a90afe))) (q (q (w 0x34c03a849700da 0x6406480550022 0x1cfc3224055807a 0x2d435186c30c5a) (w 0x15402d82010012 0x334128800b007a 0x123400c80c9006e 0x24310400b8022)) (q (w 0x8c00640118cde 0xcd434140198142 0xde36989ec8047 0x8e33680230d15) (w 0xf600680bf00ad 0xe0c24c823d0005 0x188403886170952 0xf202ac009055e)))) (q (q (q (w 0x1dac32d403d810e 0x1a0c01180550932 0x16e004861e80ab 0x1b8c2ce83e90fa5) (w 0x16c011406d879a 0xa8405540818ed6 0xeac47788b10dc6 0x126427984a90272)) (q (w 0x1b2043c2af021a 0x12a408381390756 0x2400786630376 0x1b600583450662) (w 0x14a424e830f0cc5 0xcc4036845b0346 0x2c02d8345010e 0x1b601180550102))) (q (q (w 0x81c20e84190159 0x12042ee86cf0e9a 0xec41dc8875041e 0x30c4dc81cf0bf6) (w 0x138c14f85db0df2 0x20625085e70a8a 0x2c00486250d4e 0x1cc011806d00aa)) (q (w 0x1a6202ac68100da 0x1bbc1b7837d00f6 0x18b409c83ab053e 0x1ab41cf86ad0012) (w 0x1264334406d845a 0x154351806d00e7 0x2c34240238046 0x1a04245802280ab))))))))) (q (q (q (q (q (q (q (w 0x1ad417286748047 0xb94336406d8016 0x29a03dc0230d16 0xb8c50880a30aca) (w 0x113436f82070b42 0x23842ee85e5050e 0x10641ef849d106e 0x21e02a84a90746)) (q (w 0x2c35884970cc5 0x28624b8640812b 0x21e33680870131 0x2c05880d90b5d) (w 0x10d403785688133 0x236c034859d089e 0x22cc4b289610dde 0x1a6419c837d0716))) (q (q (w 0x12a41d183df0132 0x19a402786b50c5a 0x1aea034c00b0cf6 0x19a4034806f892e) (w 0x1a603d8023010e 0xf3c0a883730aed 0x168417188910f66 0x176c2f286df0df2)) (q (w 0xe8c0a784a10bba 0x1a433684a90046 0x9443f181f0810f 0x26601180650072) (w 0x1a641be801d00dd 0x53c46986450132 0x12a4043867b0cd2 0x8c1d1807b00d2)))) (q (q (q (w 0x1a62bd8022803b 0x7603481130039 0x2ec12182690dd5 0x23ac37286ef0e22) (w 0xe8c0a2838305b6 0x1c432240698952 0x32c4d386b500d2 0x2c00e802300b6)) (q (w 0x18b4007800280f7 0x72043c009055e 0x1a204cc65b001e 0x26435a8645018a) (w 0x7403d808700e2 0xb5a03dc00b0046 0x243168621001e 0x1a41be8014810f))) (q (q (w 0x32c4d386b50d32 0x3c1b440158016 0x3c27f8698801f 0x8c03d8087002a) (w 0x741b3801d055e 0x5620e89aa801f 0x1854026815303f9 0x168412881250032)) (q (w 0x234c301836d0c8a 0x5433d8735051a 0xe8c019806d085a 0xdc04d40158952) (w 0x20c419d85dd08fe 0x10b4294841d106e 0x32c33a867b00d2 0x8c1d18015049e))))) (q (q (q (q (w 0x198a00ac00b001e 0xe8c35a80950266 0x28b433640198016 0x14b43eb82e30e9a) (w 0x1be42d081d310ee 0x274441b88e10dbe 0x10742ee85db0bca 0x10b425483a30a52)) (q (w 0x13c04f86e2803b 0x7433d862d0cd2 0x8c1d18019085a 0x6600a84a9001e) (w 0x81a00ec00b1079 0x1f5c171874d04f6 0x16840e988770a5a 0x238436f86db0df2))) (q (q (w 0x176c2f289d1106e 0xe8c294841d0bba 0x1ba019c42d0952 0x19401c825105de) (w 0x19ec33488d30c8a 0x5400c801d0066 0x12a400780230746 0x19bc1728698802b)) (q (w 0x33c04a40198a6a 0x7600586b50d26 0x88447084971071 0xe8c1ab841d0002) (w 0x13c4b0403788b6 0xdc33d86990cd2 0x641d1801d085a 0x560078023002a)))) (q (q (q (w 0x19b200cc0270c3d 0x540118019049e 0x12fc007845b09be 0x19fa00cc0150226) (w 0x64011801d8a6a 0xa00ac0150226 0x6c40f740199036 0x1fdc2f6832b0472)) (q (w 0x105c07f83a10e96 0x1c431b402785de 0xe8c02a842d11a2 0x8c004861f0952) (w 0x3ba01bc015001e 0x22c37c862d1262 0x15fc03080750bda 0xabc06d86210576))) (q (q (w 0x2026c00b0012 0x1ad43498663061e 0x3d40a6404f8016 0x1a64334864512c2) (w 0x13c216803311a2 0xe8c25f84db003a 0xdc02684a908b6 0x76011800f002a)) (q (w 0x2c34980410d61 0x14d401386948067 0x10b425483a30196 0xd402640278066) (w 0x8c0078015006e 0x742448027055a 0x541578037009a 0x3e3418023001e)))))) (q (q (q (q (q (w 0x1c7c31f82630301 0x2c313800f01b6 0x5600780070d26 0x3da00ec41902d5) (w 0x25dc1d884cd03a2 0x1b7c41b800f0786 0x1b7c00e849f0bba 0x22b42ee844d0da6)) (q (w 0xd1420c80ff093e 0x18ea011c4a9051a 0x8c02f8641092a 0x23c02a800f007e) (w 0xec03f81848047 0x9e054815701ae 0x38c05280170c6d 0x8c048800f0cfe))) (q (q (w 0x8e00e874c802f 0x21ec18c83b10166 0xa4c2b788ad106e 0x22542ed86f90da6) (w 0x1b7c51685e70aae 0x154254849f0bba 0x187c00b86808067 0x1e2c1b7807c802f)) (q (w 0x38c13181310d32 0xd600780590c8a 0x122c03940378916 0x109c3164037806e) (w 0x5c34080370c56 0xea200bc067001e 0xfc30b40378086 0x23cc1c283890c42)))) (q (q (q (w 0x187a01dc00f0866 0x4dc0194017802e 0x6cc0904033802e 0x217c47f81c91132) (w 0x155c25481370526 0x1be42ee86df0bce 0x106400b84a10bb6 0x140a019c0550066)) (q (w 0x120410782070046 0xb41dc83b1039e 0x15140ef89a909c6 0x177436f86d30bce) (w 0x8e2548055093e 0xb6337803f0c69 0x10fa00bc023002d 0x136410280370882))) (q (q (w 0x8b400784bf0cda 0xcc00b800b082a 0xcc060800e802f 0x109c3458689002e) (w 0x19fa00bc689001e 0x60431b40238e3e 0x3c003802301f6 0x5c30f80090cda)) (q (w 0xce012800e8047 0x15ec32c40238046 0x20a020c0170e0a 0x1c1400b404382ce) (w 0x13e2bd8016809b 0xedc0c888730e99 0xf7c00e8129040e 0x1be42ee86df0da6))))) (q (q (q (q (w 0x176c36d884f0952 0x16600b80550942 0x19944da8421071d 0x1be436d80590af6) (w 0x5c06284a10bb6 0x81400784d9006e 0x16600584bf0082 0x16420a8377087d)) (q (w 0x10426c8205006e 0x1be436d800f097e 0x2c00b84a10bb6 0x1eec439827e806f) (w 0x176c37c86db076e 0x4a410380170942 0x1b7c36983df003a 0x12842ed84a90bba))) (q (q (w 0x85a00ec01700aa 0x26d4166887306ca 0x81a020c017076e 0x744eb804108fe) (w 0x176c37c86db0bba 0x5e02a80170942 0x106402e84970ced 0x1540078037002e)) (q (w 0x5e3458023009a 0x2630b80090c69 0x1a2400b804f0225 0x760328038802f) (w 0x20dc41484750aa5 0x12544314023801e 0x20dc1cc800f004e 0x5c07585d90046)))) (q (q (q (w 0x137401a800b051a 0x12fc157801708b6 0x9844f240238d02 0x20dc225844904aa) (w 0x23cc22e833b0076 0x189c316842d083a 0x5c32d828d0046 0x92011c1610016)) (q (w 0x8e00780230936 0xa344ee86fb1099 0x198c31f86b10d26 0x9600584a9002e) (w 0x8a013c1470045 0x23432e4023827a 0x112c12a8261007e 0xcec4e885dd0c66))) (q (q (w 0x1ed424f83e108ba 0x116c00786630bae 0x8c00584a9002e 0x19fa011c4990d16) (w 0xc3404e4035808a 0x8e2458022806f 0x127c2f38557004d 0x1a7c00b86a3083a)) (q (w 0xda013c00b0046 0x235415a81eb04aa 0xf7c25a82b10ee2 0x12243508443082e) (w 0x5c254842d004e 0x2c14680230d3e 0x1a3a013c0230cbe 0x98415f808d003a))))))) (q (q (q (q (q (q (w 0x2744225825104aa 0x127c22e833b0bba 0x10b425482af083a 0x2c011869f002e) (w 0x7424686a2803b 0x15a00ec0270046 0x56c054807f003e 0x20431a800f0c3a)) (q (w 0xcec1f08251005a 0x215432c842d093e 0x7422d800f0cea 0xd200ec00b002e) (w 0x127c00783c307c2 0x20402a8017083a 0x7402a805b003f 0x1a0424c81170cb6))) (q (q (w 0x1c140058015003b 0x1fec00e4015803a 0x107424f85db0df2 0x198a00ac017002a) (w 0x8e005801d0af6 0x176c37c80190039 0x88403886328033 0x641f0801f0cb2)) (q (w 0x5c011841d093e 0x6600a801d06ae 0x1b6c37c80130041 0x127c31f85dd0bb6) (w 0x19d4349830f00e2 0x1c00b845b0786 0x6400a801d001e 0x19405040078016)))) (q (q (q (w 0x125c11f40138072 0xf8422e84430026 0x107419d849f04a2 0xd5c00b8007085a) (w 0x1e00c801d001e 0x1b2a009c25112a9 0x7400b810f0222 0x15e400d84e4802b)) (q (w 0xcb4068859707de 0x7b41f685450da6 0x1dc415a86050bfa 0x3c1e1828d146a) (w 0x110c08d842d0952 0x5c25a82eb07be 0x1c0194019803a 0x19a42bd801c8037))) (q (q (w 0xfc007401f800e 0x218c0a1870a8043 0x105c00c40238c82 0xa3406580230033) (w 0x8e00b842d003a 0x11a425a831511a9 0x8c4308665102e 0x6c00f84890042)) (q (w 0x6e02a801d002e 0x1a6400e812f001d 0x72013c01b000e 0x2e2016c00b02be) (w 0x23a4029800d0026 0x3c054815701ae 0x18a2006c01d002e 0x5c016800d0032))))) (q (q (q (q (w 0x3430d40138912 0x9c00d80130cc6 0x6400b400d8016 0x1a5442586408027) (w 0x66244801d0026 0xa4414381eb10d1 0x12d446a8469102e 0x9400c866510c2)) (q (w 0x5c0138489001a 0x394358400d8036 0x7424480170d26 0x276c48040198016) (w 0x35401485ff0f1e 0x9442978097007a 0x4c14684a9002e 0x742e483ad0766))) (q (q (w 0x5c4107824c8053 0xecc1d680290ac6 0x1a5441d85c9058e 0xd5c06580190026) (w 0x12a42448017003a 0x6607286648027 0x7400b80130cba 0x6c0138489001a)) (q (w 0x197415986328027 0x122400980250046 0x6c00e800d004e 0x1dbc1ac856a801b) (w 0x205c2f685f3045e 0x4e43b88d505de 0x5c1db801505dd 0x840048015803a)))) (q (q (q (w 0x2600580db01de 0x110c25480130039 0x4e1ef8017082e 0x19d401080150c69) (w 0x16aa00dc00b001a 0x64c47b82c90112 0x4c128803102ce 0x135c4948055085a)) (q (w 0x7c00780170036 0x5c096810e8037 0x1ac40108641003a 0x122400680090036) (w 0x2632d800b003e 0x4600e85350021 0x24c0d881b50da9 0x110c07f84b1010a))) (q (q (w 0x105c1ef80130672 0x19d433780e7085a 0x12a400e8357001e 0x1a4a009c00b002e) (w 0x2c00e801701ca 0x57400a86368037 0x5c007801b0a3e 0x4400984d700d6)) (q (w 0x3e244801d001e 0x3c32e80190005 0x5c00f84890012 0x1a2a001c00d003a) (w 0xe001848d000e 0x1a9c38f805f0c7d 0x77435b81830ab6 0x2c35a80030016)))))) (q (q (q (q (w 0x198c05e800b0c4e 0x42a003c00b0d6a 0x156c34140098006 0x4017861f0e3e) (w 0xc00480070832 0x142006c65b01d2 0x196c20c849f0002 0x1a2c0048007001a)) (q (w 0x400183c08003 0x1e001868c8003 0x18da004c55b0011 0x60c00486830e3e) (w 0x17c32d861f000e 0x197c05e80098cb6 0x60a006c0070922 0x94c4804005800a))) (q (q (w 0xac28d82370906 0x3c4144888900ee 0x1a007c1431026 0x3c004800d000a) (w 0x143c2a280010196 0x12842ed86db0bce 0x1a2c32d8009001a 0x140008a38800b)) (q (w 0x121c00340018006 0x1633680018002 0x1a0400282d900b5 0x2634580070922) (w 0x13bc02485610085 0x177403b850f0da6 0x4d4023802b0bce 0x1a1c31b860b0942)))) (q (q (q (w 0x594062893f069a 0x196c247812b02ba 0x1e402d86830d0a 0x1a040048689000a) (w 0xbc00080070922 0x2e345800b0006 0x1d82004c0090d05 0x7fc1f2888d0056)) (q (w 0x5040b3893f1242 0x1b4c31b860b0092 0x12842f385dd0a1e 0x10b420e805b0196) (w 0x4025843b00aa 0x1c4004865b0006 0x1c005802f000a 0x1c249868b0006))) (q (w 0x41a280628003 0x18515000e 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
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
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h20 h28 h36 h44 h58 h59 h62 h64 h79 h92 h100 h108 h123
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u84 := (R (R (R Z4022 u20 20) u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have good : Claims4 f s2722680 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1223,Z2600,Z3884⟩,⟨Z469,Z1553,(R u57 Z2927 57),(R (R Z4104 u36 36) u100 100)⟩,⟨(R u15 Z621 15),(R u37 Z1911 37),Z3359,(R u15 Z621 15)⟩,⟨(R (R Z957 u17 17) u20 20),(R u62 Z2343 62),Z3708,(R (R Z957 u17 17) u20 20)⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1314 u28 28) u58 58),(R u84 Z2680 84),Z3929⟩,⟨Z491,(R u15 Z1573 15),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4126⟩,⟨(R u15 Z728 15),(R u101 Z1988 101),Z3521,(R u15 Z728 15)⟩,⟨(R (R u84 Z1041 84) u92 92),Z2387,Z3762,(R (R u84 Z1041 84) u92 92)⟩⟩,⟨⟨(R u65 Z130 65),Z1447,Z2806,Z3954⟩,⟨(R u15 Z517 15),Z1646,(R (R Z3232 u59 59) u64 64),Z4164⟩,⟨Z788,(R u57 Z2080 57),Z3575,Z788⟩,⟨Z1128,Z2416,Z3820,Z1128⟩⟩,⟨⟨(R (R Z347 u69 69) u79 79),(R u62 Z1515 62),Z2866,Z4056⟩,⟨Z547,Z1758,Z3317,Z547⟩,⟨Z821,(R (R Z2195 u44 44) u59 59),Z3641,Z821⟩,⟨(R u85 Z1170 85),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3861,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u57 Z1239 57),Z2607,Z3896⟩,⟨Z474,Z1558,(R u123 (R u121 Z3027 121) 123),(R (R Z4110 u36 36) u100 100)⟩,⟨Z654,(R u101 Z1936 101),Z3432,Z654⟩,⟨(R u84 Z969 84),(R u62 Z2349 62),Z3716,(R u84 Z969 84)⟩⟩,⟨⟨Z88,(R (R (R Z1338 u89 89) u92 92) u122 122),(R Z2694 u100 100),Z3933⟩,⟨Z497,Z1586,(R u62 (R u57 Z3106 57) 62),Z4134⟩,⟨(R u15 Z749 15),Z2026,Z3546,(R u15 Z749 15)⟩,⟨(R u85 Z1066 85),(R u15 Z2391 15),Z3774,(R u85 Z1066 85)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R u21 Z1458 21),Z2814,Z4034⟩,⟨Z521,(R Z1654 u92 92),(R Z3261 u125 125),Z521⟩,⟨Z793,(R (R Z2138 u44 44) u58 58),Z3596,Z793⟩,⟨(R u21 Z1133 21),(R (R Z2456 u44 44) u64 64),Z3826,(R u21 Z1133 21)⟩⟩,⟨⟨(R u1 Z408 1),(R u62 Z1520 62),(R Z2884 u64 64),Z4062⟩,⟨Z566,Z1782,Z3322,Z566⟩,⟨Z901,(R u37 Z2290 37),Z3661,Z901⟩,⟨Z1196,Z2553,Z3866,Z1196⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u57 Z1251 57),(R Z2616 u59 59),Z3911⟩,⟨Z478,Z1562,(R u123 (R u121 Z3037 121) 123),Z4115⟩,⟨Z687,(R u37 Z1961 37),Z3467,Z687⟩,⟨(R u84 Z1016 84),Z2366,Z3724,(R u84 Z1016 84)⟩⟩,⟨⟨(R u1 Z102 1),Z1353,(R u62 Z2768 62),Z3944⟩,⟨Z501,Z1608,(R u57 Z3118 57),Z4141⟩,⟨(R u15 Z780 15),Z2045,Z3560,(R u15 Z780 15)⟩,⟨(R u21 Z1078 21),(R u15 Z2398 15),Z3780,(R u21 Z1078 21)⟩⟩,⟨⟨(R u84 Z179 84),Z1500,Z2826,Z4041⟩,⟨Z528,(R Z1658 u92 92),Z3300,Z528⟩,⟨Z797,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3615,Z797⟩,⟨(R u21 Z1143 21),(R (R Z2461 u44 44) u64 64),Z3833,(R u21 Z1143 21)⟩⟩,⟨⟨(R u65 Z443 65),Z1532,Z2906,Z4069⟩,⟨(R (R Z590 u28 28) u44 44),(R (R Z1815 u97 97) u100 100),Z3328,(R (R Z590 u28 28) u44 44)⟩,⟨(R u84 Z922 84),Z2330,Z3668,(R u84 Z922 84)⟩,⟨(R Z1205 u20 20),(R Z2565 u58 58),Z3875,(R Z1205 u20 20)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1305,Z2649,Z3923⟩,⟨Z484,(R u15 Z1569 15),(R u123 (R u121 Z3041 121) 123),Z4121⟩,⟨Z721,(R u37 Z1972 37),Z3501,Z721⟩,⟨(R (R u84 Z1037 84) u92 92),Z2382,Z3756,(R (R u84 Z1037 84) u92 92)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1366 u28 28) u59 59),Z2791,Z3950⟩,⟨Z512,(R Z1630 u64 64),(R (R u62 (R Z3180 u58 58) 62) u64 64),Z4150⟩,⟨(R u15 Z784 15),(R u57 Z2067 57),Z3569,(R u15 Z784 15)⟩,⟨(R u21 Z1085 21),(R u15 Z2402 15),Z3787,(R u21 Z1085 21)⟩⟩,⟨⟨Z287,(R u62 Z1510 62),Z2841,Z4050⟩,⟨Z532,Z1732,Z3310,Z532⟩,⟨Z817,Z2181,Z3620,Z817⟩,⟨(R u85 Z1157 85),Z2485,Z3854,(R u85 Z1157 85)⟩⟩,⟨⟨Z462,Z1543,(R u57 Z2923 57),Z4075⟩,⟨(R (R Z614 u92 92) u108 108),(R u37 Z1906 37),Z3339,(R (R Z614 u92 92) u108 108)⟩,⟨Z929,(R u62 Z2339 62),Z3690,Z929⟩,⟨Z1217,(R Z2590 u113 113),Z3880,Z1217⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u84 Z1225 84),Z2601,Z3885⟩,⟨Z471,Z1554,(R u57 Z2928 57),(R (R Z4105 u36 36) u100 100)⟩,⟨(R u15 Z622 15),(R u37 Z1913 37),Z3412,(R u15 Z622 15)⟩,⟨(R (R Z959 u17 17) u20 20),(R u62 Z2345 62),Z3710,(R (R Z959 u17 17) u20 20)⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1335 u89 89) u92 92),(R u84 Z2686 84),Z3930⟩,⟨Z492,Z1580,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z4130⟩,⟨(R u15 Z730 15),Z2009,Z3524,(R u15 Z730 15)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2388,Z3763,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z141,(R u21 Z1449 21),Z2811,Z3957⟩,⟨(R u15 Z518 15),Z1647,(R (R Z3233 u59 59) u64 64),Z4166⟩,⟨Z789,(R Z2086 u33 33),Z3578,Z789⟩,⟨Z1129,Z2435,Z3823,Z1129⟩⟩,⟨⟨Z400,(R u62 Z1516 62),Z2871,Z4057⟩,⟨Z548,(R (R Z1760 u97 97) u100 100),Z3318,Z548⟩,⟨Z822,(R (R Z2218 u105 105) u108 108),Z3644,Z822⟩,⟨Z1182,Z2541,Z3862,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 Z1242 57),Z2610,(R (R Z3906 u36 36) u100 100)⟩,⟨Z475,(R u15 Z1559 15),(R u123 (R u121 Z3028 121) 123),(R (R Z4111 u36 36) u100 100)⟩,⟨(R (R Z665 u69 69) u79 79),(R u101 Z1937 101),Z3433,(R (R Z665 u69 69) u79 79)⟩,⟨(R u84 Z970 84),Z2351,Z3719,(R u84 Z970 84)⟩⟩,⟨⟨(R u1 Z90 1),(R (R Z1339 u89 89) u122 122),Z2753,Z3936⟩,⟨Z498,Z1588,(R u62 (R u57 Z3111 57) 62),Z4137⟩,⟨Z777,Z2031,Z3547,Z777⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u15 Z2392 15),Z3775,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u84 Z173 84),Z1470,Z2815,Z4035⟩,⟨Z522,(R Z1655 u92 92),Z3297,Z522⟩,⟨Z794,(R (R Z2140 u44 44) u58 58),Z3598,Z794⟩,⟨(R u21 Z1140 21),(R Z2457 u44 44),Z3827,(R u21 Z1140 21)⟩⟩,⟨⟨(R u1 Z414 1),Z1521,(R Z2885 u64 64),Z4064⟩,⟨(R Z587 u44 44),Z1785,Z3323,(R Z587 u44 44)⟩,⟨Z903,Z2299,Z3663,Z903⟩,⟨Z1197,Z2560,Z3868,Z1197⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1256 u17 17),(R Z2618 u59 59),Z3914⟩,⟨Z479,(R u15 Z1563 15),(R u123 (R u121 Z3038 121) 123),Z4116⟩,⟨Z709,(R u37 Z1969 37),Z3488,Z709⟩,⟨(R u84 Z1028 84),Z2368,Z3735,(R u84 Z1028 84)⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1363 u28 28) u59 59),(R u62 Z2770 62),Z3945⟩,⟨Z502,Z1609,(R u62 Z3166 62),Z4144⟩,⟨(R u15 Z781 15),Z2051,Z3563,(R u15 Z781 15)⟩,⟨(R u21 Z1080 21),Z2399,Z3783,(R u21 Z1080 21)⟩⟩,⟨⟨(R u84 Z181 84),Z1501,(R Z2829 u53 53),Z4042⟩,⟨(R u15 Z529 15),Z1712,Z3307,(R u15 Z529 15)⟩,⟨Z814,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3616,Z814⟩,⟨(R u21 Z1144 21),Z2476,Z3835,(R u21 Z1144 21)⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z1537,Z2907,Z4070⟩,⟨(R (R Z591 u28 28) u44 44),(R u37 Z1875 37),Z3331,(R (R Z591 u28 28) u44 44)⟩,⟨(R u84 Z923 84),(R u62 Z2332 62),Z3670,(R u84 Z923 84)⟩,⟨(R u84 Z1213 84),(R Z2567 u58 58),Z3876,(R u84 Z1213 84)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1310 u28 28) u58 58),Z2652,Z3924⟩,⟨Z486,(R u15 Z1570 15),Z3052,Z4123⟩,⟨Z723,(R u37 Z1974 37),Z3505,Z723⟩,⟨(R u84 Z1038 84),Z2383,Z3758,(R u84 Z1038 84)⟩⟩,⟨⟨(R u65 Z118 65),Z1384,Z2792,Z3951⟩,⟨(R u15 Z513 15),(R (R Z1631 u28 28) u64 64),(R (R u62 (R Z3181 u58 58) 62) u64 64),Z4151⟩,⟨(R u15 Z785 15),(R u57 Z2070 57),Z3570,(R u15 Z785 15)⟩,⟨(R u85 Z1103 85),Z2409,Z3789,(R u85 Z1103 85)⟩⟩,⟨⟨(R Z296 u69 69),Z1511,Z2859,(R (R Z4053 u36 36) u100 100)⟩,⟨Z541,(R (R Z1734 u33 33) u36 36),(R Z3311 u126 126),Z541⟩,⟨Z818,(R (R Z2191 u44 44) u59 59),Z3632,Z818⟩,⟨(R u85 Z1159 85),(R Z2486 u108 108),Z3858,(R u85 Z1159 85)⟩⟩,⟨⟨Z463,(R Z1548 u126 126),(R u57 Z2924 57),Z4076⟩,⟨(R (R Z615 u92 92) u108 108),(R u37 Z1907 37),Z3341,(R (R Z615 u92 92) u108 108)⟩,⟨Z936,Z2340,Z3694,Z936⟩,⟨(R u84 Z1219 84),(R (R Z2591 u113 113) u122 122),Z3881,(R u84 Z1219 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u84 Z1226 84),Z2604,Z3886⟩,⟨Z472,(R u15 Z1556 15),(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R Z4106 u36 36) u100 100)⟩,⟨Z650,(R u101 Z1932 101),Z3417,Z650⟩,⟨(R u84 Z967 84),(R u62 Z2346 62),Z3713,(R u84 Z967 84)⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R Z1336 u89 89) u92 92) u122 122),(R u84 Z2688 84),Z3931⟩,⟨Z495,Z1583,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z4132⟩,⟨(R u15 Z734 15),Z2019,Z3525,(R u15 Z734 15)⟩,⟨(R u85 Z1060 85),(R u15 Z2389 15),Z3764,(R u85 Z1060 85)⟩⟩,⟨⟨Z146,(R u21 Z1452 21),Z2812,Z3958⟩,⟨(R u15 Z519 15),Z1648,(R (R Z3234 u59 59) u64 64),(R u15 Z519 15)⟩,⟨Z790,Z2117,Z3579,Z790⟩,⟨(R u21 Z1130 21),Z2437,Z3824,(R u21 Z1130 21)⟩⟩,⟨⟨Z405,(R u62 Z1518 62),(R Z2880 u64 64),Z4058⟩,⟨(R Z564 u79 79),(R (R Z1761 u97 97) u100 100),Z3319,(R Z564 u79 79)⟩,⟨Z823,(R u37 Z2278 37),Z3645,Z823⟩,⟨Z1190,Z2547,Z3863,Z1190⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u57 Z1245 57),Z2613,Z3909⟩,⟨Z476,Z1560,(R u123 (R u121 Z3029 121) 123),(R (R Z4113 u36 36) u100 100)⟩,⟨Z671,(R u37 Z1959 37),Z3437,Z671⟩,⟨(R u84 Z972 84),Z2356,Z3721,(R u84 Z972 84)⟩⟩,⟨⟨(R u1 Z91 1),Z1341,(R u62 Z2764 62),Z3937⟩,⟨Z499,(R Z1605 u79 79),(R u62 (R u57 Z3112 57) 62),Z4138⟩,⟨(R u15 Z778 15),(R Z2033 u36 36),Z3551,(R u15 Z778 15)⟩,⟨Z1076,Z2394,Z3776,Z1076⟩⟩,⟨⟨(R u84 Z175 84),(R u85 Z1475 85),Z2823,(R (R Z4038 u36 36) u100 100)⟩,⟨(R u15 Z524 15),Z1656,Z3298,(R u15 Z524 15)⟩,⟨Z795,(R (R Z2141 u44 44) u58 58),Z3613,Z795⟩,⟨(R u21 Z1141 21),(R (R Z2458 u44 44) u64 64),Z3829,(R u21 Z1141 21)⟩⟩,⟨⟨(R u65 Z434 65),Z1527,Z2889,(R (R Z4067 u36 36) u100 100)⟩,⟨(R (R Z588 u28 28) u44 44),(R (R Z1787 u33 33) u36 36),Z3325,(R (R Z588 u28 28) u44 44)⟩,⟨(R (R Z906 u17 17) u20 20),(R (R Z2325 u105 105) u125 125),Z3665,(R (R Z906 u17 17) u20 20)⟩,⟨Z1202,(R Z2562 u58 58),Z3873,Z1202⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1288,Z2647,Z3915⟩,⟨Z480,(R u15 Z1565 15),(R u123 (R u121 Z3039 121) 123),Z4117⟩,⟨Z718,(R u37 Z1970 37),Z3491,Z718⟩,⟨(R u84 Z1031 84),Z2370,Z3742,(R u84 Z1031 84)⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1364 u28 28) u59 59),(R u62 Z2771 62),Z3946⟩,⟨Z504,(R (R Z1628 u28 28) u64 64),(R u62 Z3178 62),Z4145⟩,⟨(R u15 Z782 15),Z2057,Z3564,(R u15 Z782 15)⟩,⟨(R u21 Z1081 21),(R u15 Z2400 15),Z3784,(R u21 Z1081 21)⟩⟩,⟨⟨(R u84 Z184 84),(R u62 Z1504 62),Z2837,Z4047⟩,⟨(R u15 Z530 15),Z1729,Z3308,(R u15 Z530 15)⟩,⟨Z815,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3618,Z815⟩,⟨Z1154,(R Z2482 u108 108),Z3837,Z1154⟩⟩,⟨⟨Z459,Z1538,Z2910,Z4071⟩,⟨(R Z612 u92 92),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3333,(R Z612 u92 92)⟩,⟨(R u84 Z924 84),Z2333,Z3680,(R u84 Z924 84)⟩,⟨(R u84 Z1215 84),Z2583,Z3878,(R u84 Z1215 84)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1311 u28 28) u58 58),Z2658,Z3925⟩,⟨Z488,Z1571,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4124⟩,⟨(R u15 Z725 15),Z1983,Z3517,(R u15 Z725 15)⟩,⟨(R (R u84 Z1039 84) u92 92),Z2385,Z3759,(R (R u84 Z1039 84) u92 92)⟩⟩,⟨⟨(R u65 Z126 65),(R u123 Z1387 123),(R (R Z2803 u117 117) u126 126),Z3952⟩,⟨Z515,(R (R Z1632 u28 28) u64 64),(R (R u62 (R Z3184 u58 58) 62) u64 64),Z4153⟩,⟨(R u15 Z786 15),(R u57 Z2074 57),Z3572,(R u15 Z786 15)⟩,⟨(R u85 Z1104 85),Z2411,Z3810,(R u85 Z1104 85)⟩⟩,⟨⟨(R u15 Z308 15),Z1512,Z2862,Z4054⟩,⟨Z542,(R (R Z1735 u33 33) u36 36),(R Z3312 u126 126),Z542⟩,⟨Z819,(R (R Z2193 u44 44) u59 59),Z3635,Z819⟩,⟨(R u85 Z1166 85),(R Z2487 u108 108),Z3859,(R u85 Z1166 85)⟩⟩,⟨⟨Z465,(R Z1550 u126 126),(R u57 Z2925 57),Z4078⟩,⟨(R (R Z616 u92 92) u108 108),(R u37 Z1908 37),Z3351,(R (R Z616 u92 92) u108 108)⟩,⟨Z954,(R u62 Z2341 62),Z3701,Z954⟩,⟨(R u84 Z1221 84),(R (R Z2592 u113 113) u122 122),Z3882,(R u84 Z1221 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u84 Z1227 84),Z2606,Z3895⟩,⟨Z473,Z1557,(R u123 (R u121 Z3026 121) 123),(R (R Z4107 u36 36) u100 100)⟩,⟨Z651,(R u101 Z1934 101),Z3420,Z651⟩,⟨(R u84 Z968 84),(R u62 Z2348 62),Z3715,(R u84 Z968 84)⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1337 u89 89) u92 92) u122 122),(R u84 Z2691 84),Z3932⟩,⟨Z496,Z1584,(R (R (R Z3104 u92 92) u108 108) u122 122),Z4133⟩,⟨(R u15 Z747 15),Z2025,Z3540,(R u15 Z747 15)⟩,⟨(R u85 Z1062 85),Z2390,Z3773,(R u85 Z1062 85)⟩⟩,⟨⟨Z152,(R u21 Z1456 21),Z2813,Z3960⟩,⟨Z520,(R Z1653 u92 92),(R (R Z3236 u59 59) u64 64),Z520⟩,⟨Z792,Z2135,Z3589,Z792⟩,⟨(R u21 Z1131 21),Z2439,Z3825,(R u21 Z1131 21)⟩⟩,⟨⟨Z406,(R u62 Z1519 62),(R Z2881 u64 64),Z4061⟩,⟨Z565,Z1765,Z3321,Z565⟩,⟨Z883,(R u37 Z2287 37),Z3651,Z883⟩,⟨Z1191,Z2548,Z3864,Z1191⟩⟩⟩,⟨⟨⟨Z35,(R u57 Z1248 57),(R Z2615 u59 59),Z3910⟩,⟨Z477,(R u15 Z1561 15),(R u123 (R u121 Z3036 121) 123),Z4114⟩,⟨Z681,(R u37 Z1960 37),Z3439,Z681⟩,⟨(R Z988 u81 81),Z2359,Z3722,(R Z988 u81 81)⟩⟩,⟨⟨(R u1 Z92 1),Z1352,(R u62 Z2767 62),Z3939⟩,⟨Z500,Z1606,(R u57 Z3117 57),Z4140⟩,⟨(R u15 Z779 15),(R Z2034 u36 36),Z3557,(R u15 Z779 15)⟩,⟨(R u21 Z1077 21),(R u15 Z2395 15),Z3778,(R u21 Z1077 21)⟩⟩,⟨⟨Z178,(R u85 Z1487 85),Z2824,Z4039⟩,⟨(R u15 Z525 15),(R Z1657 u92 92),Z3299,(R u15 Z525 15)⟩,⟨Z796,(R (R Z2143 u44 44) u58 58),Z3614,Z796⟩,⟨(R u21 Z1142 21),(R (R Z2460 u44 44) u64 64),Z3830,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z437 65),Z1529,Z2900,Z4068⟩,⟨(R (R Z589 u28 28) u44 44),(R (R Z1788 u33 33) u36 36),Z3327,(R (R Z589 u28 28) u44 44)⟩,⟨(R u84 Z920 84),Z2329,Z3666,(R u84 Z920 84)⟩,⟨(R Z1203 u20 20),(R Z2563 u58 58),Z3874,(R Z1203 u20 20)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1296,Z2648,Z3918⟩,⟨Z481,Z1566,(R u123 (R u121 Z3040 121) 123),Z4120⟩,⟨Z720,(R u37 Z1971 37),Z3500,Z720⟩,⟨(R (R u84 Z1036 84) u92 92),(R Z2380 u126 126),Z3746,(R (R u84 Z1036 84) u92 92)⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1365 u28 28) u59 59),(R Z2776 u53 53),(R (R Z3949 u36 36) u100 100)⟩,⟨Z505,(R (R Z1629 u28 28) u64 64),(R (R u62 (R Z3179 u58 58) 62) u64 64),Z4147⟩,⟨(R u15 Z783 15),(R Z2058 u100 100),Z3566,(R u15 Z783 15)⟩,⟨(R u21 Z1083 21),(R u15 Z2401 15),Z3786,(R u21 Z1083 21)⟩⟩,⟨⟨(R Z189 u100 100),(R u62 Z1507 62),Z2840,Z4049⟩,⟨(R u15 Z531 15),Z1730,Z3309,(R u15 Z531 15)⟩,⟨Z816,Z2170,Z3619,Z816⟩,⟨(R u85 Z1156 85),(R Z2484 u108 108),Z3840,(R u85 Z1156 85)⟩⟩,⟨⟨Z460,Z1540,Z2911,Z4072⟩,⟨(R Z613 u108 108),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3337,(R Z613 u108 108)⟩,⟨(R u84 Z925 84),(R u62 Z2335 62),Z3689,(R u84 Z925 84)⟩,⟨Z1216,(R (R Z2589 u113 113) u122 122),Z3879,Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z1312 u28 28) u58 58),(R u84 Z2677 84),(R (R Z3928 u36 36) u100 100)⟩,⟨Z489,(R u15 Z1572 15),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),Z4125⟩,⟨(R u15 Z727 15),(R u101 Z1986 101),Z3519,(R u15 Z727 15)⟩,⟨(R (R u84 Z1040 84) u92 92),(R u15 Z2386 15),Z3760,(R (R u84 Z1040 84) u92 92)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1388 u89 89) u92 92),(R (R Z2804 u117 117) u126 126),Z3953⟩,⟨Z516,Z1641,Z3211,Z4162⟩,⟨(R u15 Z787 15),(R u57 Z2076 57),Z3574,(R u15 Z787 15)⟩,⟨(R u85 Z1111 85),Z2413,Z3816,(R u85 Z1111 85)⟩⟩,⟨⟨(R u15 Z309 15),(R u62 Z1513 62),Z2863,Z4055⟩,⟨Z546,Z1755,(R Z3314 u126 126),Z546⟩,⟨Z820,(R (R Z2194 u44 44) u59 59),Z3639,Z820⟩,⟨(R u85 Z1169 85),(R u57 Z2490 57),Z3860,(R u85 Z1169 85)⟩⟩,⟨⟨Z466,(R Z1551 u126 126),(R u57 Z2926 57),(R (R Z4103 u36 36) u100 100)⟩,⟨(R (R Z617 u92 92) u108 108),(R u37 Z1910 37),Z3353,(R (R Z617 u92 92) u108 108)⟩,⟨Z956,Z2342,Z3707,Z956⟩,⟨Z1222,Z2594,Z3883,Z1222⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
