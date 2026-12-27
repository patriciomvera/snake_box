import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s2755209 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14362632278) (lf 57349) (lf 57349)) (lf 1532067) (lf 16040714383) (lf 16980484301)) (node (node (lf 95118293082253) (lf 1925315) (lf 95118293082253) (lf 95118293082253)) (lf 33538661720085) (lf 9076798001593970114710) (lf 16980549813)) (node (lf 5838659603) (lf 139100905971885) (lf 6510338139) (lf 17249067257)) (node (lf 1368227) (lf 127007486173319) (lf 128108474179749) (lf 3293515))) (node (node (node (lf 1409392645) (lf 116559507521576) (lf 1409392645) (lf 1409392645)) (lf 15906349229) (lf 15101206673) (lf 17114718415)) (node (node (lf 7674566190327676371080) (lf 123159664394326) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12819161239) (lf 14967087323) (lf 17249018101)) (node (lf 2147663880) (lf 1144019871287689390) (lf 123710025162959) (lf 3227907)) (node (lf 125905424130181) (lf 647235) (lf 495453140528185382) (lf 3162479))) (node (node (node (lf 2617319431) (lf 125356405981236) (lf 2617319431) (lf 2617319431)) (lf 16040452263) (lf 1744981) (lf 1071986469257216176)) (node (node (lf 12013723795) (lf 15301697636) (lf 12013723795) (lf 12013723795)) (lf 4501284810151336230938) (lf 53332555767885) (lf 9372081034554964132026)) (node (lf 8117288054694580748428) (lf 1630403) (lf 53332622835744) (lf 3211559)) (node (lf 127005338443943) (lf 7315529805) (lf 66527500754985) (lf 117657408552976))) (node (node (node (lf 2751537159) (lf 16644571256) (lf 2751537159) (lf 2751537159)) (lf 12953460905) (lf 1761367) (lf 2056439)) (node (node (lf 46732801187861) (lf 138555109113976) (lf 46732801187861) (lf 46732801187861)) (lf 68723570745373) (lf 139103053766813) (lf 9445872510601273245884)) (node (lf 6509830161) (lf 125908377182341) (lf 1859683) (lf 3227955)) (node (lf 15637749925) (lf 6376005711) (lf 893035) (lf 125354795368476)))) (node (node (node (node (lf 1204357) (lf 15436374118) (lf 1204357) (lf 1204357)) (lf 3288703013) (lf 53331750412305) (lf 139104127590573)) (node (node (lf 112711552835717) (lf 16913031292) (lf 112711552835717) (lf 112711552835717)) (lf 32988905898004) (lf 136904298930389) (lf 17114800375)) (node (lf 5838659603) (lf 9298023808194401697964) (lf 69825498701903) (lf 17249050873)) (node (lf 29140078370853) (lf 1035945575395639430) (lf 8707908163813707907236) (lf 3162451))) (node (node (node (lf 9463472261) (lf 126455112319016) (lf 9463472261) (lf 9463472261)) (lf 3288719399) (lf 6107603027) (lf 140203773452463)) (node (node (lf 7674638256168252833928) (lf 15772336214) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 2039989) (lf 16846151899) (lf 2056315)) (node (lf 120407060603027) (lf 12953559201) (lf 140202699579599) (lf 3326211)) (node (lf 125906229436549) (lf 1679555) (lf 131407143297191) (lf 3309935))) (node (node (node (lf 4764917767) (lf 136351522422836) (lf 4764917767) (lf 4764917767)) (lf 26941189333009) (lf 50583239802900) (lf 1007715)) (node (node (lf 1220629) (lf 139653278580836) (lf 1220629) (lf 1220629)) (lf 12819325083) (lf 53332555702301) (lf 68727664902236)) (node (lf 8117414157133615890572) (lf 5704884293) (lf 123710025113761) (lf 3162411)) (node (lf 15503581351) (lf 14027432133) (lf 7047258153) (lf 136349106503696))) (node (node (node (lf 139273) (lf 14228676692) (lf 139273) (lf 139273)) (lf 1466419) (lf 47834259308566) (lf 2056419)) (node (lf 117108525670547) (lf 106115557187741) (lf 139103322218701) (lf 69827176415294)) (node (lf 6509830161) (lf 1026937276495052932) (lf 8634112179769926238370) (lf 3277117)) (node (lf 876589) (lf 5302181903) (lf 1941739) (lf 136349911810076)))) (node (node (node (node (lf 1335431) (lf 16644333688) (lf 1335431) (lf 1335431)) (lf 7315234853) (lf 6510223377) (lf 1957999)) (node (node (lf 918828892453707908) (lf 123159530176596) (lf 918828892453707908) (lf 918828892453707908)) (lf 16443154597) (lf 136354476007636) (lf 17114783975)) (node (lf 117657878806662) (lf 8523341871) (lf 6376087639) (lf 17249050817)) (node (lf 55528088969221) (lf 7047012361) (lf 1892455) (lf 3318163))) (node (node (node (lf 11074117765) (lf 138549740404776) (lf 11074117765) (lf 11074117765)) (lf 7449468967) (lf 102157552558725185994768402) (lf 16040960209)) (node (node (lf 3422724115) (lf 125359358771296) (lf 3422724115) (lf 3422724115)) (lf 12953493673) (lf 9224371956933029675162) (lf 8523833435)) (node (lf 119859250946194) (lf 17248559265) (lf 1843297) (lf 3178773)) (node (lf 8412526037914533249156) (lf 1794255) (lf 9076843046387410583718) (lf 3219847))) (node (node (node (lf 11208351879) (lf 1597632) (lf 11208351879) (lf 11208351879)) (lf 106114751783057) (lf 121510599237781) (lf 811059)) (node (node (lf 46732801122323) (lf 138553901154406) (lf 46732801122323) (lf 46732801122323)) (lf 9224227824150620029082) (lf 68725718491165) (lf 68726725247036)) (node (lf 6375858209) (lf 5704818693) (lf 141302345474257) (lf 3309867)) (node (lf 22542605918217) (lf 14832738501) (lf 128108608659625) (lf 92369446043676))) (node (node (node (lf 79174032212100) (lf 15033983072) (lf 79174032212100) (lf 79174032212100)) (lf 1482931) (lf 122610110881943) (lf 1859763)) (node (lf 117110136348821) (lf 139100906021021) (lf 121510330736797) (lf 9445881521099733975230)) (node (lf 123708011454609) (lf 5302181895) (lf 57731139018789) (lf 3293509)) (node (lf 10994736881380318609442) (lf 14027448519) (lf 1941613) (lf 11275624488)))) (node (node (node (node (lf 873787397950718084) (lf 98967321215016) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906250925) (lf 14027448465) (lf 13503584176538449985582)) (node (node (lf 113261375774854) (lf 15772319828) (lf 113261375774854) (lf 113261375774854)) (lf 1564839) (lf 6376087635) (lf 2023655)) (node (lf 17593662603272) (lf 17114341567) (lf 8523604055) (lf 17248821441)) (node (lf 88255274378863047984037892) (lf 57179302821896) (lf 495453140528414790) (lf 3195245))) (node (node (node (lf 13221798021) (lf 13087703092) (lf 13221798021) (lf 13221798021)) (lf 11879702671) (lf 14698602707) (lf 15906709681)) (node (node (lf 10134659219) (lf 136354475212896) (lf 10134659219) (lf 10134659219)) (lf 1531963) (lf 53332555816989) (lf 16980598971)) (node (lf 3394471143134332141580) (lf 581699) (lf 53332555735073) (lf 3227941)) (node (lf 56627600613383) (lf 1053962173398220994) (lf 66527500755045) (lf 98965710602256))) (node (node (node (lf 13356032135) (lf 15302393956) (lf 13356032135) (lf 13356032135)) (lf 106114751766673) (lf 9003002018649834406036) (lf 2056437)) (node (node (lf 3556941829) (lf 16912449643) (lf 3556941829) (lf 3556941829)) (lf 68723570860061) (lf 139103322218715) (lf 9445872513900345131196)) (node (lf 270365) (lf 97926681115943859833552900) (lf 9445746397716005191840) (lf 3244337)) (node (lf 468396903785332744) (lf 15906480269) (lf 15638241449) (lf 13087506460))) (node (node (node (lf 9887797121270329483268) (lf 15436636262) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12550824083) (lf 8191327264458147414166) (lf 16712114405)) (node (lf 954862087049461892) (lf 106115557073053) (lf 8265136760400524181660) (lf 141304359002361)) (node (lf 319523) (lf 56630687948871) (lf 468429893160960036) (lf 3162443)) (node (lf 1925293) (lf 16040714439) (lf 13429788191944845393964) (lf 1335363))))) (node (node (node (node (node (lf 548871) (lf 15033720928) (lf 548871) (lf 548871)) (lf 1925307) (lf 1712209) (lf 16980484269)) (node (node (lf 112710479126669) (lf 16643981379) (lf 112710479126669) (lf 112710479126669)) (lf 32988906012708) (lf 123709622509781) (lf 16443547861)) (node (lf 188423) (lf 139100905971869) (lf 53332690001999) (lf 17249067233)) (node (lf 1466531) (lf 127008023044231) (lf 130307497435301) (lf 3342667))) (node (node (node (lf 2483200005) (lf 117659019165736) (lf 2483200005) (lf 2483200005)) (lf 15906218125) (lf 1008921229322190992) (lf 17114718383)) (node (node (lf 7674638247921714299016) (lf 125358687682646) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1107989973884518550) (lf 14832853203) (lf 17249018073)) (node (lf 2147647496) (lf 12953575613) (lf 140202833862871) (lf 3252619)) (node (lf 99517413499013) (lf 876635) (lf 495452590436827174) (lf 3211631))) (node (node (node (lf 4764803079) (lf 126455917625396) (lf 4764803079) (lf 4764803079)) (lf 16040583343) (lf 51132995624981) (lf 1153052362329948336)) (node (node (lf 12013756563) (lf 15772450916) (lf 12013756563) (lf 12013756563)) (lf 12819341499) (lf 68725987057749) (lf 2072701)) (node (lf 8117414157133615939732) (lf 1728707) (lf 53332488618016) (lf 3227943)) (node (lf 15503532199) (lf 6241755205) (lf 7047274537) (lf 123154966773776))) (node (node (node (lf 2751537157) (lf 16913006716) (lf 2751537157) (lf 2751537157)) (lf 11879653521) (lf 52232641372183) (lf 2023651)) (node (node (lf 46732801122309) (lf 139654620758136) (lf 46732801122309) (lf 46732801122309)) (lf 11658617006051033448476) (lf 123709890928845) (lf 2089087)) (node (lf 2214830097) (lf 1026937276964839618) (lf 6913040483) (lf 3277107)) (node (lf 15637749897) (lf 7449747535) (lf 909419) (lf 126454307012636)))) (node (node (node (node (lf 1335429) (lf 1335403) (lf 1335429) (lf 1335429)) (lf 4094042157) (lf 6510223437) (lf 130307497500845)) (node (node (lf 112711552966797) (lf 17046683715) (lf 112711552966797) (lf 112711552966797)) (lf 12685058213) (lf 123159866687700) (lf 16712130791)) (node (lf 5838659591) (lf 9298010295745849426076) (lf 6510338127) (lf 141304224751841)) (node (lf 55528357437477) (lf 7047012421) (lf 9003056068993060733092) (lf 3277139))) (node (node (node (lf 10000343173) (lf 11275165736) (lf 10000343173) (lf 10000343173)) (lf 4228259887) (lf 5704933395) (lf 131407143362735)) (node (node (lf 1204243) (lf 136353804124246) (lf 1204243) (lf 1204243)) (lf 1581225) (lf 14967070875) (lf 8523849851)) (node (lf 120409073885339) (lf 17248559293) (lf 1008928926708973774) (lf 3350935)) (node (lf 6641602578041397330052) (lf 1794253) (lf 9076870068535266394310) (lf 3342703))) (node (node (node (lf 4765048839) (lf 138550545711156) (lf 4765048839) (lf 4765048839)) (lf 26941055115281) (lf 46734747664404) (lf 1007699)) (node (node (lf 1946329107) (lf 15435915366) (lf 1946329107) (lf 1946329107)) (lf 16845889723) (lf 68725987057693) (lf 68727664902204)) (node (lf 4228128795) (lf 6778626117) (lf 141302345490593) (lf 3195179)) (node (lf 15503515783) (lf 14832771277) (lf 8121032745) (lf 139647641436176))) (node (node (node (lf 2751602697) (lf 14362001475) (lf 2751602697) (lf 2751602697)) (lf 3959857203) (lf 51682885550102) (lf 2056403)) (node (lf 117110136283283) (lf 139101174472891) (lf 123709890863261) (lf 69826371108926)) (node (lf 106113677893777) (lf 1630279) (lf 1876069) (lf 3350935)) (node (lf 385059) (lf 7449862223) (lf 1958123) (lf 138548935098396)))) (node (node (node (node (lf 1597575) (lf 16912449571) (lf 1597575) (lf 1597575)) (lf 7315365933) (lf 12396644407632502292496) (lf 69826438291535)) (node (node (lf 1171471) (lf 125358553464916) (lf 1171471) (lf 1171471)) (lf 103915996881045) (lf 1794139) (lf 17114783959)) (node (lf 2214780949) (lf 12953575611) (lf 8523604059) (lf 141304224555201)) (node (lf 55528894341157) (lf 5436383241) (lf 61029808365639) (lf 3309923))) (node (node (node (lf 13221601413) (lf 139649252048936) (lf 13221601413) (lf 13221601413)) (lf 7449600047) (lf 14430150867) (lf 16040960177)) (node (node (lf 5570207763) (lf 126458870415456) (lf 5570207763) (lf 5570207763)) (lf 16711688373) (lf 1810525) (lf 8523833403)) (node (lf 1286173) (lf 9445602264933595480224) (lf 53332690051153) (lf 3227925)) (node (lf 8412526040113556504708) (lf 1925327) (lf 9076870068535266164902) (lf 85771570872336))) (node (node (node (lf 13355835527) (lf 14228652116) (lf 13355835527) (lf 13355835527)) (lf 12953460911) (lf 121510330671253) (lf 679987)) (node (node (lf 1946329093) (lf 139653412798566) (lf 1946329093) (lf 1946329093)) (lf 1548349) (lf 105180088500219139439820828) (lf 139105067180221)) (node (lf 6375858199) (lf 6778560517) (lf 123709890896033) (lf 3326251)) (node (lf 26940786663433) (lf 15906480325) (lf 16712016103) (lf 98966515908636))) (node (node (node (lf 92368171745412) (lf 15301640259) (lf 92368171745412) (lf 92368171745412)) (lf 12148170899) (lf 119311441649815) (lf 1728691)) (node (lf 117110136283269) (lf 106115557138605) (lf 139103053717661) (lf 9445881521099197104318)) (node (lf 105563922071696) (lf 6912925767) (lf 59930162274341) (lf 3342661)) (node (lf 1433773) (lf 14966989007) (lf 68726792429645) (lf 12080930868)))) (node (node (node (node (lf 1089541) (lf 12886278184) (lf 1089541) (lf 1089541)) (lf 12684992677) (lf 15101206733) (lf 17114718439)) (node (node (lf 1187857) (lf 136353669906516) (lf 1187857) (lf 1187857)) (lf 1564823) (lf 8255168603) (lf 2023639)) (node (lf 17593662603272) (lf 140200686117039) (lf 8523604047) (lf 3162371)) (node (lf 88255274414894044026257412) (lf 57179973926920) (lf 495453140528414758) (lf 3244397))) (node (node (node (lf 7231862348606289805445) (lf 116560312827956) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040468655) (lf 14430134419) (lf 15906513073)) (node (node (lf 10403094675) (lf 138553498501216) (lf 10403094675) (lf 10403094675)) (lf 4228358203) (lf 68725718605909) (lf 17114816731)) (node (lf 103914654638235) (lf 680003) (lf 53332622934096) (lf 3260709)) (node (lf 10846892702916925472774) (lf 1679437) (lf 7047274597) (lf 12886081552))) (node (node (node (lf 1122313) (lf 15436611686) (lf 1122313) (lf 1122313)) (lf 12953460909) (lf 9002984002601856041108) (lf 2007267)) (node (node (lf 5704425477) (lf 16913358972) (lf 5704425477) (lf 5704425477)) (lf 33538661785629) (lf 123709890977949) (lf 9445872513900345000124)) (node (lf 6509830173) (lf 125908377247941) (lf 9445746397716005126304) (lf 3260721)) (node (lf 468400752277372936) (lf 8707854109071898083468) (lf 16712016041) (lf 116558702215196))) (node (node (node (lf 9887797121271134789636) (lf 876611) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1482805) (lf 9076798002144061571222) (lf 16712114389)) (node (lf 954862087519248516) (lf 139101174472877) (lf 1826911) (lf 17249067261)) (node (lf 417827) (lf 56630687883271) (lf 486445941139210276) (lf 3195211)) (node (lf 1433763) (lf 13893165199) (lf 16980484325) (lf 1597603))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15301640227) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1053944579064430754) (lf 6510223439) (lf 15906480301)) (node (node (lf 112711552868493) (lf 16644595832) (lf 112711552868493) (lf 112711552868493)) (lf 32988906012692) (lf 136903762043093) (lf 16443547829)) (node (lf 712727) (lf 139100905906333) (lf 69825498701911) (lf 17249067201)) (node (lf 1859747) (lf 963883583311200390) (lf 9003074085041039229124) (lf 3178833))) (node (node (node (lf 4630683653) (lf 123156577386536) (lf 4630683653) (lf 4630683653)) (lf 8707709976289488437388) (lf 1728595) (lf 16040714415)) (node (node (lf 7674638256168252850316) (lf 126458199326806) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1581237) (lf 16846135515) (lf 16712016089)) (node (lf 1269787) (lf 12953575601) (lf 140202833862863) (lf 3260675)) (node (lf 125906229502117) (lf 12175328519692063703106) (lf 128108608413863) (lf 3244399))) (node (node (node (lf 1543626759) (lf 12080472116) (lf 1543626759) (lf 1543626759)) (lf 16040452239) (lf 51132995510293) (lf 1153052362061512880)) (node (node (lf 14161240211) (lf 136354743648356) (lf 14161240211) (lf 14161240211)) (lf 12685107355) (lf 53332555767837) (lf 68727732019293)) (node (lf 8117414157133615939724) (lf 1859779) (lf 123710025212121) (lf 3309863)) (node (lf 127004935774343) (lf 7315497029) (lf 8121032805) (lf 126453501706256))) (node (node (node (lf 73733) (lf 17047224446) (lf 73733) (lf 73733)) (lf 12953460881) (lf 51682885648454) (lf 2023635)) (node (node (lf 83418980840616371454885892) (lf 139654889193596) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 11658900734477227884572) (lf 139103322218709) (lf 69827176546398)) (node (lf 6509830173) (lf 954875284410613892) (lf 106993846205060452603936802) (lf 3178813)) (node (lf 8560081976655523119240) (lf 6375989319) (lf 876643) (lf 10469859356)))) (node (node (node (node (lf 1597573) (lf 1925283) (lf 1597573) (lf 1597573)) (lf 7315267629) (lf 5436448785) (lf 139104127393965)) (node (node (lf 918828891648401540) (lf 17047249022) (lf 918828891648401540) (lf 918828891648401540)) (lf 12685058197) (lf 136354006221012) (lf 16712130775)) (node (lf 14429642899) (lf 1564735) (lf 8523620447) (lf 141304224751809)) (node (lf 29139809902597) (lf 4765294601) (lf 9003074083391570215076) (lf 3178845))) (node (node (node (lf 13221568645) (lf 15771959336) (lf 13221568645) (lf 13221568645)) (lf 7449485359) (lf 6107619411) (lf 9372022478413690945710)) (node (node (lf 1543675923) (lf 138552827412566) (lf 1543675923) (lf 1543675923)) (lf 2040001) (lf 14698569883) (lf 8389615707)) (node (lf 120409073868947) (lf 12953460897) (lf 1144037465621479630) (lf 3244301)) (node (lf 8412526040113757855906) (lf 1925325) (lf 9076870068535266394278) (lf 3252619))) (node (node (node (lf 9597689991) (lf 139650057355316) (lf 9597689991) (lf 9597689991)) (lf 1369121227842879504) (lf 50583239688212) (lf 1007667)) (node (node (lf 3556941843) (lf 15772467302) (lf 3556941843) (lf 3556941843)) (lf 12550824091) (lf 68725718556749) (lf 68727664771132)) (node (lf 4228128791) (lf 5167947781) (lf 123709890961617) (lf 3244331)) (node (lf 8486285992611741450374) (lf 15906513101) (lf 15638257893) (lf 10469269532))) (node (node (node (lf 335881) (lf 14362894422) (lf 335881) (lf 335881)) (lf 3557187603) (lf 119311441748167) (lf 2056371)) (node (lf 99516339626117) (lf 103916399665309) (lf 139103322218653) (lf 9445881521099734106334)) (node (lf 123705863938193) (lf 5839118407) (lf 59930162520101) (lf 3178821)) (node (lf 876591) (lf 7449731087) (lf 1925347) (lf 139648446742556)))) (node (node (node (node (lf 1335443) (lf 16912769148) (lf 1335443) (lf 1335443)) (lf 11879686309) (lf 15101206735) (lf 69826438291503)) (node (node (lf 5301739535) (lf 126458065109076) (lf 5301739535) (lf 5301739535)) (lf 9002857884217955877012) (lf 6376104027) (lf 2089207)) (node (lf 1543675913) (lf 140200686117051) (lf 69825364418639) (lf 17249018081)) (node (lf 55528894275589) (lf 7046995977) (lf 56631493189671) (lf 3342691))) (node (node (node (lf 11074183301) (lf 12886376500) (lf 11074183301) (lf 11074183301)) (lf 11879702695) (lf 14698586323) (lf 16040927409)) (node (node (lf 3422740499) (lf 15033262176) (lf 3422740499) (lf 3422740499)) (lf 16711688361) (lf 53332555817045) (lf 17114833147)) (node (lf 33537319477269) (lf 1597507) (lf 53332690051105) (lf 3277077)) (node (lf 1368103) (lf 1794243) (lf 9076870067985174806694) (lf 10939924496))) (node (node (node (lf 11208417415) (lf 14362869846) (lf 11208417415) (lf 11208417415)) (lf 11879702673) (lf 9003002018649834406084) (lf 67076786634802)) (node (node (lf 3557007381) (lf 16643981419) (lf 3557007381) (lf 3557007381)) (lf 33539064504349) (lf 105181121517887267174711324) (lf 139104127525053)) (node (lf 423355958903881742) (lf 55531042086981) (lf 9445746397716005191888) (lf 3178801)) (node (lf 26940786647049) (lf 13758931085) (lf 15638257833) (lf 12886179868))) (node (node (node (lf 92368641532038) (lf 15302418532) (lf 92368641532038) (lf 92368641532038)) (lf 1532083) (lf 122609976533143) (lf 9224480056518695862450)) (node (lf 810733704834072708) (lf 106115557138589) (lf 139103053652125) (lf 9445881518900173848766)) (node (lf 123156108116112) (lf 5839052807) (lf 486445941139456068) (lf 3211591)) (node (lf 1417379) (lf 16040730831) (lf 68726792429613) (lf 1572899)))) (node (node (node (node (lf 1409359877) (lf 11274838056) (lf 1409359877) (lf 1409359877)) (lf 11611185293) (lf 123709085556881) (lf 16040911055)) (node (node (lf 44533509529617) (lf 138552693194836) (lf 44533509529617) (lf 44533509529617)) (lf 1368215) (lf 6376087579) (lf 2039929)) (node (lf 2147663892) (lf 17114325179) (lf 123710025195735) (lf 3187075)) (node (lf 125905692598437) (lf 57179973910536) (lf 4058752127208773959718) (lf 3309933))) (node (node (node (lf 1105927) (lf 117659824472116) (lf 1105927) (lf 1105927)) (lf 12819226791) (lf 14698569875) (lf 1153052362330144976)) (node (node (lf 12013707411) (lf 139653010145376) (lf 12013707411) (lf 12013707411)) (lf 4094124083) (lf 51133398294557) (lf 17114816699)) (node (lf 103914654638229) (lf 811075) (lf 436900847076114464) (lf 3309861)) (node (lf 10847144907794593103878) (lf 5436448837) (lf 57731273498665) (lf 13087408144))) (node (node (node (lf 2751537159) (lf 1572971) (lf 2751537159) (lf 2751537159)) (lf 11879686289) (lf 9003002017000365523092) (lf 2007251)) (node (node (lf 5704687637) (lf 17046683755) (lf 5704687637) (lf 5704687637)) (lf 68723570810925) (lf 139103053766869) (lf 9445872513899808129212)) (node (lf 270353) (lf 117111747289221) (lf 9445746397715736690848) (lf 3326257)) (node (lf 468400752277356552) (lf 1695823) (lf 1117020816129425576) (lf 117658213859356))) (node (node (node (lf 86321394720901) (lf 1925187) (lf 86321394720901) (lf 86321394720901)) (lf 33538661834773) (lf 9076770979996205891734) (lf 16980549861)) (node (lf 1237015) (lf 139101174472861) (lf 53332690034775) (lf 141304359002337)) (node (lf 811043) (lf 98531217821735768159698950) (lf 128108474425541) (lf 3244363)) (node (lf 1532079) (lf 16040845519) (lf 15906676941) (lf 14227767331))))) (node (node (node (node (node (lf 1106053) (lf 15302156388) (lf 1106053) (lf 1106053)) (lf 1417261) (lf 5436465169) (lf 139104127590605)) (node (node (lf 112710479093893) (lf 16912449603) (lf 112710479093893) (lf 112710479093893)) (lf 29140413874196) (lf 136904298930391) (lf 16443416757)) (node (lf 5838659591) (lf 7084401006900703232156) (lf 6510338135) (lf 141304358772929)) (node (lf 1351717) (lf 1035941177349128326) (lf 9003074085041039229092) (lf 3293521))) (node (node (node (lf 4630814725) (lf 125355600674856) (lf 4630814725) (lf 4630814725)) (lf 1433647) (lf 5839167571) (lf 140203773452495)) (node (node (lf 7674638256168252850312) (lf 14362173526) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1482921) (lf 14967070931) (lf 9445854497302812360920)) (node (lf 102814874558611) (lf 12953559217) (lf 140202699612375) (lf 3293443)) (node (lf 125905692565637) (lf 1695949) (lf 127008828350631) (lf 3285391))) (node (node (node (lf 2617434119) (lf 15772057652) (lf 2617434119) (lf 2617434119)) (lf 1450033) (lf 50583239802948) (lf 1153051262549885104)) (node (node (lf 7748434236364146507923) (lf 138553766936676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16845873339) (lf 68725987057741) (lf 68726792364093)) (node (lf 8117414155484147122316) (lf 1613893) (lf 123710025179345) (lf 3326247)) (node (lf 11745419399) (lf 7315628109) (lf 66527500738601) (lf 15771762704))) (node (node (node (lf 2751602697) (lf 14227767363) (lf 2751602697) (lf 2751602697)) (lf 7084346957107568115856) (lf 51682885648406) (lf 2023603)) (node (lf 99516339626131) (lf 106115557187765) (lf 123709890928797) (lf 69827176546366)) (node (lf 53328528777233) (lf 1026932878448541828) (lf 15504023779) (lf 3244349)) (node (lf 483373) (lf 7449731143) (lf 1007723) (lf 15771861020)))) (node (node (node (node (lf 1204359) (lf 16643981347) (lf 1204359) (lf 1204359)) (lf 4094009381) (lf 53331750395921) (lf 9298226494919463764140)) (node (node (lf 918828892453732493) (lf 117661971955796) (lf 918828892453732493) (lf 918828892453732493)) (lf 12148056213) (lf 136354476007638) (lf 2040055)) (node (lf 14429642887) (lf 8523341883) (lf 69825364451415) (lf 17249050849)) (node (lf 55528894308389) (lf 5436399625) (lf 9003074085041038983332) (lf 3277149))) (node (node (node (lf 10000375941) (lf 136350717116456) (lf 10000375941) (lf 10000375941)) (lf 4228243495) (lf 5839151123) (lf 17248936173)) (node (node (lf 1812111379) (lf 139652339056726) (lf 1812111379) (lf 1812111379)) (lf 2039977) (lf 16846119067) (lf 8389615675)) (node (lf 102265051635858) (lf 17248559281) (lf 1144036915530088654) (lf 3260685)) (node (lf 8412490009117514285188) (lf 1695939) (lf 8781695141208057757862) (lf 3187075))) (node (node (node (lf 13355786375) (lf 1572931) (lf 13355786375) (lf 13355786375)) (lf 11879702697) (lf 121510599237829) (lf 811091)) (node (node (lf 5704425491) (lf 136354877866086) (lf 5704425491) (lf 5704425491)) (lf 16845856923) (lf 68725718556701) (lf 563017030879117372)) (node (lf 6375612439) (lf 6778691653) (lf 123709890961569) (lf 3260715)) (node (lf 1384489) (lf 14027432077) (lf 136904835916005) (lf 10940022812))) (node (node (node (lf 92918464454789) (lf 15033172035) (lf 92918464454789) (lf 92918464454789)) (lf 11289668610479358230546) (lf 122610110881991) (lf 1859795)) (node (lf 117108525670533) (lf 139100906021045) (lf 139103053717709) (lf 9445881521099734106302)) (node (lf 123708011454621) (lf 6912860231) (lf 55531981545509) (lf 3227973)) (node (lf 876603) (lf 4058707078566841466894) (lf 2056427) (lf 11274616867)))) (node (node (node (node (lf 1597587) (lf 17046986878) (lf 1597587) (lf 1597587)) (lf 12685025453) (lf 123709085573265) (lf 13503516619794991923246)) (node (node (lf 113809185431687) (lf 14227955796) (lf 113809185431687) (lf 113809185431687)) (lf 1466535) (lf 6241869907) (lf 16577781975)) (node (lf 2214764553) (lf 12953575599) (lf 6376054863) (lf 17249018049)) (node (lf 88253503491431971867082756) (lf 57179973926980) (lf 61029808136231) (lf 3178861))) (node (node (node (lf 13221666949) (lf 12080144436) (lf 13221666949) (lf 13221666949)) (lf 12819243183) (lf 14295916691) (lf 15906709713)) (node (node (lf 5570224147) (lf 15772418144) (lf 5570224147) (lf 5570224147)) (lf 136352328220840) (lf 68725987057755) (lf 16980599003)) (node (lf 51131384602653) (lf 565315) (lf 53332689952801) (lf 3178789)) (node (lf 56628003282983) (lf 1925339) (lf 1908841) (lf 92368640737296))) (node (node (node (lf 13355901063) (lf 15033958496) (lf 13355901063) (lf 13355901063)) (lf 11879686313) (lf 8117540287063797563540) (lf 2023669)) (node (node (lf 5704491029) (lf 16644923512) (lf 5704491029) (lf 5704491029)) (lf 68723570860085) (lf 123709890978005) (lf 9445872513900345131228)) (node (lf 1318945) (lf 55531042021381) (lf 8302034753247350751392) (lf 3211569)) (node (lf 468400752277372964) (lf 15906611405) (lf 16712016101) (lf 10469531676))) (node (node (node (lf 92368641532036) (lf 15435874371) (lf 92368641532036) (lf 92368641532036)) (lf 1466515) (lf 9076798002144061571270) (lf 16980582645)) (node (lf 954862087519248530) (lf 139101174472885) (lf 9298167940976811344076) (lf 9408965512754617893054)) (node (lf 303139) (lf 6912794631) (lf 486445941139456036) (lf 3227975)) (node (lf 1532077) (lf 14966972615) (lf 13429720636300764741676) (lf 1573027)))) (node (node (node (node (lf 4630585349) (lf 13087604776) (lf 4630585349) (lf 4630585349)) (lf 15906218149) (lf 14027432081) (lf 16040911023)) (node (node (lf 2951623176328392572936) (lf 139652204838996) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 2023591) (lf 4501428942933745877018) (lf 16712130777)) (node (lf 1476558856) (lf 17114325167) (lf 140202833862875) (lf 3195139)) (node (lf 125906229469349) (lf 745549) (lf 468430992672604198) (lf 3342701))) (node (node (node (lf 1543577607) (lf 123157382692916) (lf 1543577607) (lf 1543577607)) (lf 11745419407) (lf 8043744303020015894674) (lf 1153052362330144944)) (node (node (lf 10403111059) (lf 126459138850916) (lf 10403111059) (lf 10403111059)) (lf 4228341811) (lf 68725718605853) (lf 16846119099)) (node (lf 6936696433977169445004) (lf 1614019) (lf 53332622934048) (lf 3326245)) (node (lf 11745435815) (lf 6241787981) (lf 8121032807) (lf 116557896908816))) (node (node (node (lf 73735) (lf 1925312) (lf 73735) (lf 73735)) (lf 106114751733905) (lf 9003002018649834291348) (lf 2007219)) (node (node (lf 29139004465157) (lf 17047576702) (lf 29139004465157) (lf 29139004465157)) (lf 68723570810909) (lf 121510733455517) (lf 9335178535360133824700)) (node (lf 794657) (lf 125907840311429) (lf 9445746396616225063072) (lf 3162419)) (node (lf 11879653543) (lf 5436465223) (lf 1925227) (lf 123155772080156))) (node (node (node (lf 95117487743109) (lf 1597547) (lf 95117487743109) (lf 95117487743109)) (lf 29140480991253) (lf 9076798002144061472918) (lf 16980549845)) (node (lf 188435) (lf 103915996946589) (lf 69825498701915) (lf 141304359002305)) (node (lf 1351843) (lf 127008023109831) (lf 130307497681093) (lf 3260747)) (node (lf 1925295) (lf 14966972559) (lf 15906676909) (lf 14228414548))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ba2473c37308c9 0x109c23348e98d56 0x1b24325844691d7 0xc5418d820491db) (w 0x23c632586e891df 0x1b72479c3d50119 0x11aa36ec6e10cb2 0x37414246e18a0e)) (q (w 0x1a4c294847691eb 0x23e62e1839891ef 0x51a47dc4c70a7d 0x163a47ec3d507a2) (w 0x16b22c4c5890cb6 0x1bb22c7c6670ce2 0x19ac37646678d2a 0xdc1b348ff8cca))) (q (q (w 0x1b5c22a84590bf6 0x240621a867f0d6e 0x5040a482c50261 0x241632984669207) (w 0x116401b80e90031 0x197422b490788aa 0x19ac22c445788be 0x242633f86d708bf)) (q (w 0x19fc485c6b50dad 0x243e2138448921b 0xe1a488c69308f5 0x244e23c847b0d2e) (w 0x11fa48ac6ab0d99 0xa1223cc4790cca 0x414370447f81aa 0x19dc37c890a8dc3)))) (q (q (q (w 0x212c2fd88409217 0x22742fd8892922f 0x1c3438588569233 0x246e2b185988e1b) (w 0x247635a86ff0db5 0x219442c85fb1219 0x1dea48fc85310c6 0x1ad436d49218f62)) (q (w 0x249633d86a69247 0x1b92493c64f0af1 0x24ae23289298c96 0x248a496c6b50db1) (w 0x17ec36e49238dfa 0x197c33686d8925f 0x19dc33f889a9263 0x1b7433f89189267))) (q (q (w 0x19fc41d49358db6 0x1e443c049378d02 0x24e60f883a50ea2 0xfa61f483ed1255) (w 0x1b6a1f6c67f0db5 0x1d4a495c68105ee 0x11623a9c1f10e56 0x19442bc493b8866)) (q (w 0xc0c34086da927b 0xc7c3018204927f 0x1ae41024941863a 0x13cc33f84589287) (w 0x137c27883b8928b 0x20444428018928f 0x252632e86da910b 0x13d44a5c6010db9))))) (q (q (q (q (w 0x253e35a893e929b 0x8124a8c6990b65 0x17c436e4953863a 0x255e213844a92ab) (w 0x18f24acc6b10dd1 0x1adc258495b8bf6 0x257e274855492bb 0x7c24b0c6530895)) (q (w 0x197c36b47518ea2 0x10f409484b092c7 0x132c16f86cc92cb 0x241e4a3890692cf) (w 0x1b324a3c6bf0ce9 0x194c14249698c9a 0x25b6282846492d7 0x1e8a4b7c7090d4d))) (q (q (w 0x248630b83a51242 0xd041c28433120d 0x1a9a4b8c0590302 0xa6437a49738e02) (w 0x25de35a86ec92eb 0x1d344bcc7ad0e41 0xc04102497b800a 0x25fe259845c92fb)) (q (w 0x1df2177c2ef12f9 0x25e61d2800512f2 0x15da4bec5f10d95 0xd3c22349818c92) (w 0x2616213896c9307 0x8124c3c0830141 0x15e24c4c2f1060a 0x14342a0498b831e)))) (q (q (q (w 0x1ca63958728931b 0x15d2139c273018d 0x263e223872b8c9e 0x1afc4c8c2750ce9) (w 0x38422449938872 0x100c3224995898a 0x26660c38286932f 0x266e0c785c90af1)) (q (w 0x267632c82990ddd 0x2674353846f12e9 0x267e1a78858933b 0xee24d0c5fd0b09) (w 0x191431f83f10c0a 0x86431e49a38682 0xfdc4ba49a58c8a 0x267402c8341070a))) (q (q (w 0x19ec24286a692eb 0x269e35e8204933b 0x16a42d2868b12e9 0x26a6156885492eb) (w 0xe144d5c3f10c89 0x41409049ad8682 0x26c6036815f135f 0x1b44d749b39036)) (q (w 0x26a415689b2935f 0x26d40ef89ac936b 0x26d62d285a900b2 0x214a4dbc0c9028d) (w 0x26d44ce89b9855a 0x4824cec5a50d16 0x17240ec49b581fa 0x26f606b87d29377)))))) (q (q (q (q (q (w 0x1b224dfc4030a85 0x124e0c5870be2 0x2702390c7230e42 0x19e42c247238cf2) (w 0x25d415688649387 0x130c48789a8938b 0x11324e3c99d01ba 0x1afc10249c9869e)) (q (w 0x18fc1e685ff0772 0xf5c2c249cb8c8a 0xd401881470772 0x6ac16786bf0072) (w 0x19d44e58215040a 0xab414b885f0faa 0x11b40e486790302 0xd0433c86a71382))) (q (q (w 0x169c2d485a50d16 0x272442c43d786fe 0xb4c13d83d7055a 0x130c35586cd05be) (w 0x26740e180dd138a 0x194c22443d7938e 0x8d419949c7850e 0x57c091423d847a)) (q (w 0x18f24e6c06d1397 0xab440d49cf8806 0x274e154881893a3 0x21024eac5c90731) (w 0x1b44ea49d78552 0x275c1a789d313ab 0xeac0fb86c093a7 0xd9433a88470356)))) (q (q (q (w 0x161401c82970552 0x1aac36485f10b0e 0x21324ebc6c30302 0x130c22089d70552) (w 0x2766286853e93af 0x1a9c245846d13ad 0xdac4e985310882 0x25d44ce81c307ae)) (q (w 0xd0434585a50b4e 0x70c1b589d30cf2 0x4821ebc3d7133a 0x10e44a3497580ce) (w 0x26761a78840928f 0x1b224e9c0fd0239 0x70410249d7878a 0x277638b883493b7))) (q (q (w 0x7c24efc71710b1 0x3744e4497b92f6 0x277c26183d713ba 0x61c4e349df87ae) (w 0x277435580dd0e46 0xf5c2d385a513be 0x162a391c2a90986 0x19d24efc187068e)) (q (w 0x21924f0c6bd04f2 0xf5c39187170e02 0x1d363a681f08e47 0x278e224864b0d91) (w 0xe624f2c6490ae9 0x1df41d249e780da 0xb9e17382048efb 0xbb617f82ed0409))))) (q (q (q (q (w 0x111c4f4c64b0d99 0x1c0438488e493d7 0x81435c899093db 0x60432289a5046a) (w 0x27c62fd858693df 0xa1a4f9c3cb0c79 0x37414349f592c2 0x27e6384864493ef)) (q (w 0x8924dec0dd1379 0x1a43db49fb8102 0x18242c349fd80da 0x268c10b86dc93ff) (w 0x81430689ef0796 0x183635b86b90772 0x1a8c14b86750bde 0x244c33b81810682))) (q (q (w 0x169402c868b0682 0x7241bf85a70b52 0x19dc236896e9227 0x280633b896e93df) (w 0x280423784731225 0x11be2d2868b13de 0x1ba2489c1650fa9 0x1c6c00249ef8c9a)) (q (w 0x374091471b8e3a 0x280615688628e3b 0x1122237c72308de 0x27b437a4a03898a) (w 0x11944b684fb11ca 0x28162d4868b06d6 0x2812503c1050239 0x11bc45684270532)))) (q (q (q (w 0x2826262853e940b 0x281a505c1650a7d 0xc643774a0d82be 0x284607e846a941f) (w 0x14fa4d3c5ef134d 0x1c8c5024a1389f6 0x281613a82d08e47 0x1bba50ac7090e45)) (q (w 0x122c3534a178d6a 0x1a2c3918677142a 0x14c4220846f0b4a 0x1c8e0ab8a0688df) (w 0xc1a1c2c3410709 0x11844d64a078442 0x16a402c89b303be 0x183433a41df8b4a))) (q (q (w 0x2264245837f08da 0x16a42d285310682 0xa5e0c082970b4e 0x77c14b848510a9) (w 0x1a2c353846f0392 0x26ea0efc6770b4a 0xab40ef4297831e 0xd842c541df8e12)) (q (w 0x169e036812088db 0x214a306c0d90245 0x77c44e83d70e2e 0x241c3ea446f88de) (w 0x1641c2490790be 0x26ce04080a4935b 0x25c24ddc9690509 0x25c633d89ad090a))))))) (q (q (q (q (q (q (w 0x259a4d6c0cd0239 0x26bc40d49678d56 0x57c38b88550386 0x286606a8122942b) (w 0x241c0368a1b9226 0xdfc242843312e2 0x1c5c42f881b142a 0x19ec02c81810682)) (q (w 0x115a237c1c308de 0x28643f5490786c2 0x1b4091497180da 0x287628688e8942b) (w 0x287e14280c908b9 0x19d2510c06d052d 0x2772511c43704ee 0x206a237c2a908de))) (q (q (w 0xf5c50049dd8386 0x11ea0efc1df08de 0xb3433a43d78866 0xb1418442cf859e) (w 0xb9e17982e688df 0xa22179c34f13a9 0xf4c2c34a25830e 0xd1c22b4a278b16)) (q (w 0x77c38a88bc9453 0x10cc22d4a2b938a 0x27143808a2a945b 0x28ae3288576938b) (w 0x133c4874a2f850e 0xf3431f490f81c2 0x8fc04c4a318c8a 0x28ce03681da847f)))) (q (q (q (w 0x28d600a80110221 0x28de1b9851908d5 0x28e6234864f0b31 0xc8251dc4cf0891) (w 0x44251ec1f303ee 0x812088c009000e 0x148423b4a3f8c52 0x4c417c81469483)) (q (w 0x11da044c1f70112 0x11f2521c4390a3a 0x291634d810d0876 0x522523c10d1109) (w 0x3f408d4a4982de 0xc6429186f09497 0x236c1734a4d8d36 0xbe410242e785ee))) (q (q (w 0xd1c2c64a4f85d2 0x294e4cf844a94a3 0x295630986151271 0x155252bc64f0b3d) (w 0x159c2d64a598966 0x1054290855c94b7 0x147426d855894bb 0x22b428c88e494bf)) (q (w 0x298e1b9846a94c3 0x16aa532c48307ad 0x1c1c5264a678c22 0x29a62fd86d8949b) (w 0x1bba535c51911d5 0x29b634885b50cd2 0x12537c61b0dd9 0x1a442d647298e52))))) (q (q (q (q (w 0x173434b85b094e3 0x195c5074a738ace 0xc7c4a94a758cb2 0x29de2f8864292a7) (w 0x244253cc5630b35 0x17ec2c649118a46 0x29f6387886294f7 0x2a253fc2c70ce9)) (q (w 0x158c2cf4a818842 0x1bba542c3731507 0x139422c4a87934e 0xbec17582049513) (w 0x299e1b58a669517 0xc2e0f981fd0615 0x16d2546c5670b55 0x1aac3734a8f8c22))) (q (q (w 0x1bc431189a69523 0x19a42c64a938dea 0x1bd254bc6d7152b 0x23a2379c6f30cc2) (w 0xcc47946f58a32 0x146028823e91e7 0x18b211fc5ef0d81 0xd041c3462d8bd6)) (q (w 0x15a61a28568870f 0x10fa1b1c33f06c5 0xcfc1b2443f8686 0xd9e19f836686cb) (w 0x7321b4c33f06d1 0xd041c441cd8302 0x183e2f4860e8713 0x6aa0d7c17f035d)))) (q (q (q (w 0x5fc0d841ab82fe 0x6ce0bf81b28363 0x17e20d6c17f0359 0x17842fb45f98bc2) (w 0x6ee0bc81ba8bef 0x9ba0dec1790379 0xcec218417b82f6 0xd6619b835884df)) (q (w 0x65a1bec33906f9 0x178c30c419782ee 0x185e2f186168863 0x6622b2c5e50ac9) (w 0x5dc0cd419982ee 0x186633e89fe8337 0x2a12236c68308d9 0x41451b46c18b76))) (q (q (w 0x28de33e8a9693ff 0x268a49ac6c31269 0xed448049a383f2 0xfa628a83e89203) (w 0x222542c4cb1415 0x178c52a40898756 0x1c9e393800494ab 0x1238fc71f0009)) (q (w 0x1d240f840058e4a 0x1d263a581f08e4b 0x5ea0f8c74f03e1 0x1d8c0bd474b8ec2) (w 0x5ee3af817a8e9f 0xe923afc7790749 0x1dfc1d247618ef6 0x1de63c083a48ec7)))))) (q (q (q (q (q (w 0x9ba1d2c7830749 0x1e24137477b8f16 0x1dfe3ca856484df 0x1e822b2c7930ac9) (w 0x1ebc39247818f5e 0x5ee3d7817a8e4b 0x9ba3afc7af0ebd 0x1ec43cc426f8f5e)) (q (w 0x1c7e3d8871e8f07 0x1d823a4c7b10e91 0x1eb439947618f62 0x1ce63d687388e67) (w 0x1dba3a1c7ad0e85 0x1eb43bb476f8f5a 0x1d2e3d6874a8eef 0x1cba39dc7a70e75))) (q (q (w 0x1e9c3ad472f8f4e 0x163d380048eb7 0x1d8a0f8c7a703e1 0x1e443b847638f4e) (w 0x1e1e3c887868ee3 0x1de2393c7910e4d 0x1dac39f47798f22 0x1d1e3b587468e7f)) (q (w 0x623aec76b0eb9 0xebc00c476b9102 0xd0e1a18018875f 0x6219fc33f0031) (w 0xcd400c478990fe 0xd061a08018866b 0x621a2c3450031 0xed400c43a98752)))) (q (q (q (w 0x1e2e40f8018876b 0x623c8c8750031 0x214400c479390d2 0x1e6644480188f2b) (w 0x623d0c88d0031 0x21e400c47a790da 0x1ebe43880188f5b 0x623d8c8390031)) (q (w 0x1f6400c47bd8f7a 0x5e00b83b88033 0xee23ecc7fb0771 0x4c1dc400d801a) (w 0xee640687d88027 0x15a23b5c80d0ed5 0x202c3c44569830a 0xcd63fc83348f13))) (q (q (w 0x1dfa1a2c1850689 0x5f42b2477f82fa 0x1e2e3f8878a8acb 0x1e4a3c8c8070f21) (w 0x1fdc3ca47938ffe 0x1e6640a87988f2b 0x1e9a3d0c8170f41 0x20243d647a79002)) (q (w 0x1ebe40187ae8f5b 0x1ef23d8c7f30f61 0x1f3c00c47b58f6a 0x1ef61d589008033) (w 0x28ba044c0090111 0x63c2bd47d9831e 0x1fee49e82828ff3 0x9ac4bd480d831e))))) (q (q (q (q (w 0xa24142818d04da 0x4c00b8884903f 0x16c241cc8d7001a 0x21a60e188518d32) (w 0x191c35c8257060d 0x19f42fd86dd0dae 0x106c31e486d8bb2 0x149400948718bfa)) (q (w 0x88436d48758a3e 0x21fe1b9884290f3 0x22062ea861b0c7d 0x11ac21783750e41) (w 0x1714464488988ce 0x24062e28892911b 0x1494517c4150aa9 0x2a662e28840952f))) (q (q (w 0x16b254dc5c5118d 0x2a7e30d8a9d8386 0x2a8634a85d90ace 0x25e2551c34708b9) (w 0x1132552c42b0852 0x35c0914aa781ae 0x25864b082849553 0x1b7436d82191285)) (q (w 0x6dc0dc897a9287 0x2aae35a86f092f7 0x96612c82510409 0x48a4acc4ff12b1) (w 0x140429f4aad81a6 0x5e40bb81d6955f 0x2ace25a84469563 0x12d455ac4ff0a7d)))) (q (q (q (w 0x2ae63498aaa956f 0x47255dc4b5155d 0x20e255ec0cf01fe 0x61c14a4abf8a4e) (w 0x1b6a560c2710192 0x1439a4ac38d72 0x2ad625c8ab4958b 0x1e52048c3d50121)) (q (w 0x2b1e0068013002e 0x1b4564c34f0739 0x3400987a09597 0x1bfc5554acd91be) (w 0x2b462598448959f 0x482569c30f0dd1 0x2b5e02e8ad58206 0x5dc0be85771009))) (q (q (w 0x25fe064897e900b 0x236256cc4c30a85 0x2b6e2f085e70d96 0x1b22171c76505c5) (w 0x1abc36647658bce 0x291a56fc2d915bb 0x8b43734a47821e 0xcdc2234ae18456)) (q (w 0x8b43754ae38676 0x1bfc496422b8456 0x7a40f6824c95cb 0x2b9e081897883db) (w 0xa52574c0c90245 0x11c0ec4aeb84e2 0x1d5a576c05d0242 0xf0412685f90f06)))))))) (q (q (q (q (q (q (q (w 0x1e5c2fc4783841a 0x8341e08aef8ebe 0x10a44c14af18bc2 0x14fc1f08ae315e2) (w 0xd3c4c74af18a86 0x2bc60af8af115e7 0x762577c5e115dd 0x1c943aa4af5830e)) (q (w 0x1d7c3c24af7849a 0x2bee10685f895f3 0x48a57ec6fb12ed 0xcdc4ea4aff804a) (w 0x17942bb4b018672 0x19d430d85689607 0x1a4c37d897704e2 0x2ae2582c4330d6a))) (q (q (w 0x2c144324ab98df6 0x2c16340885310be 0xafe15f874b0e99 0xa9428684fb1609) (w 0x1d2e0af853f15e2 0x27541a9850115cd 0x2b407e848106d6 0x1b420581230242)) (q (w 0x221c40988d907c2 0x13ec47286930866 0x14fc3a5889d0a1a 0x1d2e578815f0a86) (w 0x7623b2c5e10ec9 0x1b420bcc17902ee 0x263a409c5f50416 0x5e2578c5f306aa)))) (q (q (q (w 0x14043b0417980da 0x1abc36485f31602 0x1d941268af70eae 0x204e2a183e11026) (w 0x3fc08181910e41 0x1df4036812103b2 0x17c430d8642960b 0x16742ba870510ee)) (q (w 0xcdc19e884f1116 0x1404582459d8672 0x100c2ce83e10eca 0x2794364459d8a86) (w 0x16724f2c5f3077a 0x91c409822d0452 0x5e40af854313ca 0x15b62b686548b3b))) (q (q (w 0x1672409cac501c9 0x57c2a1850d0822 0x57c29f459d8e96 0x167a2cec59d0e97) (w 0x36c0914ac58092 0x158c2bb4b0580c6 0x11341aa8aa4960f 0x1662584cae30892)) (q (w 0x2c361f28b0b87d6 0x2b1257fc06315fd 0x1e0c4024ac5808e 0x186c32241eb83d6) (w 0x2c3e2b18574900b 0x6f4588c06d03b1 0x1a0417782949627 0xa9443187f710be))))) (q (q (q (q (w 0x10143be4b1584e2 0x2c66152885c962f 0x2194311831f142d 0x2c5658a82a510c6) (w 0x217c43289411259 0xa94145829110c6 0xa460bf82710546 0x15ea4a0c3c715dd)) (q (w 0x135258dc3c3078e 0x1c843c780cf0196 0x213a58ec77d0ec6 0x9ba58fc8870e22) (w 0x2ce22184970166 0xf8c32a85630c2d 0x2cc37486e5057e 0x1d5435980ad0f02))) (q (q (w 0x93457b81210246 0x9ec10481d51632 0x1d1c58940b38456 0x1b941f186170f56) (w 0x2bb458385770c92 0x8ac3c181eb0166 0x57c2a084110a82 0x1b6a059c59d0a1a)) (q (w 0x9be14a81eb8cda 0x1b9215fc68105ee 0x2192221c5e70bc6 0x23923aac6fb0e22) (w 0x1e063aa88630e0a 0x1a0435a828d0db5 0x2c54152886310ca 0x15d23c1c7810d36)))) (q (q (q (w 0x12cc3c14b13878e 0x9be340826e962b 0x2c52590c61b0de5 0x1a1c44e4b15830e) (w 0x2c960da8b109647 0x1a6c25987830522 0x2c542d3878101fa 0x2ce2ce80b302be)) (q (w 0x1172148c5631589 0x1b41cd47838866 0x15041f186e4962b 0x17845814b278a12) (w 0x17d410586ca9607 0x10cc0788aa29653 0x1ff43e685790d0e 0xe720bec17702fa))) (q (q (w 0x104404f47cd8ae6 0x15b6362856c8ffb 0x7b43af84050735 0x1cbc3ad807b0ffa) (w 0x1cc439a8049008a 0x48c05680e51026 0x131c13d815f0242 0x132c580817d096e)) (q (w 0x75410484b30986 0x2b440940458322 0x75601c833e80f7 0x5f413d807b1429) (w 0x9343a1875883db 0x8a42b1820d037a 0x2bfc0ec85790af6 0x27a0f6c1ed00c6)))))) (q (q (q (q (q (w 0x1d043b08409012a 0x2bfc2bc8563037a 0x48c05688130042 0x7b4033824903b2) (w 0x169c581817d04f6 0xe72010c15f15da 0x260459440958822 0x114010409f8bea)) (q (w 0x131c25b84cb1602 0x167425980b30986 0x1160e482a28043 0x8601082a510b1) (w 0x762059c0fd0b4d 0x2dc224417d8046 0x4c3c840b7819e 0x1b220f6c00d002e))) (q (q (w 0x18c0ee459d8bee 0x1b40ee46c58322 0x1cc60648a148e5f 0x1a0435a86fb0db5) (w 0x48c023807a8e6b 0x1d6655881db0242 0x132c3628b0100da 0x1a04591475b84f6)) (q (w 0x2bac0c381dc8ffb 0x214c3ea830301e2 0x1b415287fd10c6 0x10141a3839c9303) (w 0x11c0648b1d0f06 0x76c25981210246 0x21743fa884f0d8a 0x1d6c3fe885300da)))) (q (q (q (w 0xbdc40a82e695db 0x13241528aec85cf 0x843ad89810972 0x260638283328eb7) (w 0x218c3c0894f10c9 0x166418881bc929f 0xf8c1ef86490dd6 0x1c7c3be8741164e)) (q (w 0x26342998abd0e42 0x1304575818703ae 0x21743fa884f096a 0x13143ea83030d02) (w 0x17403184c310c6 0x216c0e582a283af 0x19243758599061a 0x150459383e307be))) (q (q (w 0x3fc390850d0efa 0x39c08e879501fa 0x1740eb80c901da 0x213c25a84c100c6) (w 0x9c434d885d0fea 0x130c26287d5129e 0x2b040ee40e78966 0xc0c07381d78246)) (q (w 0x8443187d50d02 0x1d6c15284c50986 0x51c004813081cf 0x253e18686e88eb7) (w 0x752073c15f01cd 0x54c08e41d582fe 0xa8c02c8480931b 0x127403c81389583))))) (q (q (q (q (w 0x1c8439483a50e5a 0x62c20584050822 0x150c29f8047015a 0x48c36281dd03b6) (w 0x2b1a03cc06d0242 0x61c2bd413990be 0xef41e0898e893b 0x17840238aa48e5b)) (q (w 0x4840ed8ae3088e 0xe743968405131e 0x7740bb812301b6 0x185a0bbc06d069e) (w 0x9943e54ac78f4a 0x14044278ae695db 0x2ac40908123015a 0x1d9429f83e10d8a))) (q (q (w 0x84036854313ca 0x1d0c0de49e581ce 0xb4c42e807895cf 0x1b458081d70eb2) (w 0x39c13d89e50ffa 0x1e601086c51562 0x75e2f085e50ae9 0x1e2362c6b30dcd)) (q (w 0x18844bb4079854a 0x1ff6301892c8eb3 0x5da4f2c6810602 0x57c03c80e70042) (w 0x3f40da82a28043 0x86010885880f3 0x39e1de83c111d9 0x5de3bc879d0bed)))) (q (q (q (w 0x1eac30b4ab18426 0x86152802095ff 0x14fa580c5f10c8d 0x172c0104b238986) (w 0x7242d6402190aa 0x1bec4f24b298c3e 0x3400987a69657 0x82596c8a9002e)) (q (w 0x2640514021854a 0x860108860965f 0x1bc2598c5c91189 0x1ad437d89e512a6) (w 0x2cce219848093cb 0x111a59ac3470731 0x1ae436f4b378852 0x1c144778a929673))) (q (q (w 0x8615280209677 0x96c12988ef150d 0xdfc2da4a878e0a 0x2cfe1a98398967b) (w 0x2925a0c6110dc9 0xf441b34b4380fa 0x1b625a2c45908b6 0xaa40104b478d72)) (q (w 0x16ce30f85b28043 0x2b5c55e8b050e41 0x2d26006836695af 0x2d2e22c845b07a2) (w 0x2d3628484ff0ef1 0x2d3e28484ff0ef9 0x2b32559c4291565 0x1162566c8df002e))))))) (q (q (q (q (q (q (w 0x27525a8c433090a 0x1be44964b5386d6 0x2d5e0a9812096ab 0x150a5acc3f90ded) (w 0x94c102440f881e 0xdac2404b5b84b6 0x625afc0fd16bb 0x1f1a5b0c0f101e6)) (q (w 0x3ac1a04b6384ca 0x2d860758b6096cb 0x8fa2b4c5ed0ad1 0x10ec1a14b67894a) (w 0x2dae35586e496d3 0x24325b6c6230ddd 0x2cb25b7c60109de 0x1a244b94b7187ba))) (q (q (w 0x114e229829492e7 0x150204ac0690129 0x65a5b9c39707ca 0x10145b94b758e7e) (w 0x2dde06b8a3a96e7 0x2de61a585f30ae9 0x15025bdc3d306cd 0x23b25bec4050a16)) (q (w 0x1662476c5f306aa 0x10c25bfc3e307be 0xa40524b818f46 0x149c23b4029814e) (w 0x2a7e2ea8a9e9707 0x1b8c2d589c50b59 0x11d41c249c58d12 0x4c25c2c05707ee)))) (q (q (q (w 0xb2c11f4b87817e 0x2e2e20885409713 0x1a5450b4b8d82d2 0x2e4638786d6971f) (w 0x1b5a5c9c4e508ad 0x1adc5cac67d0bf6 0x1a4430d8a86972f 0x2e6e1a783989733)) (q (w 0x1b725cec5f10ae9 0x1bfc50b4b9f8c06 0x2e8e1b6877c9743 0x2e9623d83f7070d) (w 0x20a25d3c36f0b31 0x1c4440d4ba98b7e 0x2eb61b585aa9757 0x1b7a5d7c2fd0fa1))) (q (q (w 0x141c29d4bb18c12 0x295e52b88e69767 0x2ed62ff81a50b0d 0x16b25dbc403014d) (w 0x161a5dcc5ab03be 0x159c4e14bbb8ace 0x10cc23e4bbd8b9e 0x2a9e1a78aa6977f)) (q (w 0x2f0617e84f31239 0x1a2c2e785671771 0x2f1606e84489787 0x1ca25e3c21115dd) (w 0xe944448101020e 0xfa41f74bc98efa 0xfbe39c877c87d3 0x1b7249dc4831275))))) (q (q (q (q (w 0x43c5df4bcb89ca 0x2f3e395844a979b 0x2f4624a84990891 0xcdc19d80dd0895) (w 0x2f4c152883697a7 0x2f5e2b3867497ab 0xdc22c4bd98cf2 0x2f7633d8bdb88aa)) (q (w 0x2b8a554c1651551 0x35408e4ae38986 0x2f8638a855497bf 0x11625f1c6230de5) (w 0x156a5f2c47b0cae 0x2fa63878be78842 0x29ba5f5c5c70af1 0x21c4814a6f8d22))) (q (q (w 0xcec19c846897db 0x188429286f297df 0x29a633e8a6897e3 0xce45f9c5cb0731) (w 0x1a5c23e4bf5866e 0xcdc0c78bea97ef 0xbf436e4beb867a 0x2fee31385b497f3)) (q (w 0x2fd25fec2fd0db5 0x160c22e4bf580da 0x19fc27986de8b07 0x300617d86d897ff) (w 0x1572601c67f1511 0x121423d4c05882e 0xfdc2964c078d1a 0x1a2c3534c0988fa)))) (q (q (q (w 0x11641e8845a9817 0x303e2948c06981b 0x1662608c6210de5 0x174c3534c138c22) (w 0x173c6054c158d16 0x305e0b7855a9817 0x306623b805708f5 0x306e3468433090a)) (q (w 0x307602d826303c9 0x25be33b868d12dd 0x1a3424387150d4d 0x30861b2858a983f) (w 0x157a611c05508f9 0x186c4e24c258836 0x17ec3008366938b 0x30a60348120984f))) (q (q (w 0x29ca4a4c66b1291 0x191a615c383038a 0x10dc22c4c2d84c2 0x30c62fd8b46985f) (w 0x2572619c2370c85 0xce41cc495d8a3a 0x19fc5e04c35866e 0x147c35d84b09783)) (q (w 0xfcc1fa86f2986f 0x30ee60c83409873 0x115461ec66b0dad 0x30fe33f83c9079a) (w 0x2a2620c4391831 0x311620f8c438106 0x2762623c303125d 0xfd431f4c4982ca)))))) (q (q (q (q (q (w 0x1622626c6471897 0x189431f4c4f830e 0x314e0e785dc98a3 0x14fa62ac6210c89) (w 0xe1c23b4c578a0e 0x316e61c864298b3 0x11ea62ec30d0545 0x1ad45264c5f8872)) (q (w 0x318e2ff858898c3 0xa8a632c70f125d 0x1bec36b4c678d36 0x31a633e86b50bf6) (w 0x167a635c2310861 0x9fc32a4c6d836a 0x139433f845484ff 0x139437e890c98df))) (q (q (w 0xf5e34d83d698e3 0x6aa3acc5250eb1 0x4a40634c73843a 0x16fc2cc4129887a) (w 0x31d62ff8586887b 0x207263bc3030529 0x31e64278bf50556 0x4c00680170f25)) (q (w 0xe0c5b44c7b9132 0x2da634b847908f6 0x262430f824f0c7d 0x109c2344c7d8dba) (w 0x320634885aa98ff 0x16b42d786970709 0x264634c89909907 0x6aa492c4891249)))) (q (q (q (w 0x270c10d8c858072 0x24bc36b86690b0e 0x1f52643c7090bf6 0x8c40dd4c898606) (w 0x21a2645c5990b3e 0x1c4436e4c8d8ace 0x262459c4c8f85fa 0x38c3944b39840a)) (q (w 0x130c4f54c9181a2 0x136421c895c93d7 0x2e3e4a98b8e92bb 0x1b5c11082c30409) (w 0x5645ef4c938db6 0x1a4c21c8b82992b 0x325e16e86cc9707 0x109c64cc10508cd))) (q (q (w 0x32362e88c8c9937 0xb7414182110da1 0x7cc0fe8308993b 0x46e082811a8613) (w 0x296a64fc34f0af1 0x17c42bb4a5b8392 0x24a649484669943 0x24b2651c0670245)) (q (w 0x69430c4ca58c02 0x186c3488a16994f 0x32ae1e283969953 0xd92656c7630ef5) (w 0x14143724caf87a6 0x10442a14cb18d56 0x7060e085b29967 0x16be2d783f11905))))) (q (q (q (q (w 0xe122d9c1630245 0x32d62d68c8387f2 0x172c0bc486990d2 0x57c62b4179901e) (w 0x32de15687f4901f 0x1b6a65cc2d312a9 0x113c5de4cbb89da 0x32fe335845c997b)) (q (w 0x2a2a514c0c91451 0xfcc2af4cc18c46 0x33161df84d49987 0x25b2663c15f0a81) (w 0x332659383df0c96 0x2e8252dc69914b5 0x2712665c6950632 0x130c36649c58ba6))) (q (q (w 0x333e01c8364999b 0x3346300841b0c8d 0x2a22669c4210ab9 0x2a26219867f0906) (w 0x5e266ac2fd1299 0x55c4ec4179996e 0x1fd615587f493b3 0x5e63fa81790fdd)) (q (w 0x1dfa2b2c33d0ac9 0x19dc5aa477f867a 0x1fd633d8b508fdf 0x32a25a8c433180d) (w 0x1c4466a4b558df6 0x2a5e3818a96980f 0x29e2541c5b91505 0x16e41484ca98b72)))) (q (q (q (w 0x2ee63458bb88523 0x303a54fc691153d 0xf2c61f4c0f8866 0x30c633e8c30987f) (w 0x2f325ecc68b17b1 0x17540e04bcd8d36 0x1ef626e87bc8383 0x23b265bc5b9160d)) (q (w 0x1e0448f48ed899a 0x2b2e2e48aca923f 0x321a4f2c69513c9 0x82404f4c878cf2) (w 0x31f62ea8c7c813f 0x1d603a800700ed 0x1de07b800901f5 0x1cb207bc4cd15e1))) (q (q (w 0x175c64340fb877e 0x39e26680e68e5b 0x2bc62e085c7117d 0x321e25a84c10749) (w 0x2bda4c5c5631315 0x33560bc82d705ba 0x160a623c4ed188d 0x1b6c36e826f0cd6)) (q (w 0x3c418184f30b07 0x117401c8b7a99af 0x24fc13786dd0cd6 0x19fc27980f10606) (w 0x2ea62e58ba899b3 0x10c266dc5b91315 0x6541434cdd8f4a 0x6e402e81d899bf))))))))) (q (q (q (q (q (q (q (q (w 0x338e37e897699c3 0x1eea5f3c70317cd 0x13b43ea4ce584aa 0x1adc270893e99cf) (w 0xf4e1e986dc99d3 0x333a675c611132d 0x33be2c38ced87a2 0x33c6217810108d1)) (q (w 0x12342ac4cf386e6 0xe42c0836699eb 0xdcc2cc4581981a 0x7b267cc56319ef) (w 0x1a5433a41ed9186 0xc0436e4cfb8d6a 0x193c22443018c06 0x33fe080846699fb))) (q (q (w 0x1194080837912f1 0x11a24bcc17911d6 0x3cc5b24d0186e6 0x1a4c21c848096cb) (w 0x13344eb84469a07 0x341e104819a9a0b 0x132c20881670a85 0x143428388ae9a13)) (q (w 0x56c0b087b29a17 0x16d42f58a3e82c3 0x8442fc47b38d22 0x28fe32785790aea) (w 0x4c00680170f69 0x330c2ac4d0d8f8e 0x1a4c29184809987 0x106c275855a9a1f)))) (q (q (q (w 0x344e2418c6e9a23 0x11e224cc4990ef5 0x24a202ac05500b2 0x119a68ac1050a32) (w 0xe5a288c1050a22 0x9ac47a4d178b8a 0x196c337845c9a33 0x15041df853e9a37)) (q (w 0x29560bc8a549a3b 0x25ea40fc179103d 0x5e438d497b82f2 0x160bc80048e37) (w 0x2a9238fc1790e3d 0x5e43944aa582f2 0x1c860bc87208e53 0x1d42393c1790e4d))) (q (q (w 0x5e43a9475182f2 0x1d360bc874c8ea7 0x1d22392c1790e49 0x5e40f8474982f2) (w 0x22260bc888883e3 0x24e2584c1791611 0x5e457b493982f2 0x2b5e0bc8ad695ef)) (q (w 0x204a58ec1791639 0x5e403d481382f2 0x2f260bc8bc880f7 0x24e20bcc1791921) (w 0x3a43c54c91880a 0x1e3e3b1878e9a3f 0x1c9c3a84cc5998a 0x348e39087a49a43))))) (q (q (q (q (w 0x25b41f383750c2e 0x17442d64d2591ce 0x208a693c5670386 0x28a694c8a3031e) (w 0x4c40a34d2b8802 0x51e00480350062 0x34b610f82150c81 0x34be3a687430375)) (q (w 0x5c00680130f5d 0x1ca41d24d31916e 0x34d60b583329a67 0x10ec34d810d08f5) (w 0xf4e1e883d29a6f 0x2e8269cc18f050d 0x19b44b14cc19982 0x34ee06a87da92c7))) (q (q (w 0x8840a44d3d81ba 0x6044ed4d3f8446 0x134a6a0c95113b7 0x11e2269c75f0f1a) (w 0xcca3c6cb69070e 0xc1a6a1c2210432 0x1c826a2c1f303fa 0xe0c2d84d478206)) (q (w 0x1df26a4c697038a 0x26ea6a5c50309fa 0x1bda6a6c4cf01c2 0xd246994d4f92a6) (w 0x326628c8c989aa3 0x354e14386511335 0x271a6aac2611059 0x19f436c4d57831e)))) (q (q (q (w 0x16d26acc5e90bde 0x172c6aa4d5b836a 0x349e34c8d269abb 0x2a726afc04f0709) (w 0x1ac0ee4a9d8d32 0x358e2e685ac9ac3 0x1b626b2c18f03b9 0x359e2f485ef0d02)) (q (w 0x48a6aac5c11aa9 0x19c5b14d6982ba 0x161c1598c8496c7 0x7e433c85d71386) (w 0x150a6b5c5ed0bd2 0x61c5284d6d82d2 0x17b42f481dd073a 0x35be035841114a3))) (q (q (w 0x211a6b8c15d0241 0x2a94152844b01ba 0x101c20681db0372 0xd94035801b14a2) (w 0x20b443e85df068e 0xeb41db83b31a1a 0x61c6b04d739132 0x17a46b98d618b1a)) (q (w 0xecc686882d0bda 0x35826b9c3ad076e 0x34342f685e9048e 0xeb41db83b304ca) (w 0x2f34522876a9ac3 0xdac1b98b2d0906 0xedc1d983ad0732 0x35bc1b088b700d6)))))) (q (q (q (q (q (w 0x91c6b98d61068e 0xecc1328d0d105a 0x235c6aa83ad076e 0x37408f476b9ad6) (w 0x6d415180fd1ac3 0x14ea6b7c06b03b6 0x35bc44c4d738a1a 0x197c3428683108e)) (q (w 0x235c6aa876b0cae 0x91c1328d0d1ad6 0xc941db83b3075a 0x211a192c8c3105a) (w 0x34360c7876b854a 0x91c0c78b6303b9 0x1dac192882d0b7a 0xa1406a87e6864b))) (q (q (w 0x10cc34d867496c7 0x9c46aac5ed0bde 0x5744c64d6b8d0e 0xc9613083249adf) (w 0x1bba6bac1710abd 0xdac4a84d778d22 0x1a412f87c69af3 0x357458a839b105a)) (q (w 0x16aa12fc2ad11ae 0xc9446685ed0d32 0x273c12f4d5d8bd6 0x35741b585eb0bd2) (w 0x273e35586c884bf 0x284257fc75315fd 0x16d4508c2a306d6 0x34340ee4d5d8d32)))) (q (q (q (w 0x20b42e681ed00da 0xedc19288cd048e 0x97c2db83ad0766 0x359a12fc32f04c2) (w 0x7fe46d81ff05ce 0xb9e2c38c850b09 0xc962f685e903f2 0x217a197c6911741)) (q (w 0x139c2ad425f84be 0x17b42f58a9c9a1b 0x344e2198d12953b 0x139433f843317b5) (w 0x35ee140844c9acf 0x65a6bec0fd18b9 0x84c2bb4d7f8046 0x9b44bd4d81841e))) (q (q (w 0x306462c4d8384d6 0x361e34185869b0b 0x1b2252bc37314ad 0x2e526c4c6ad0976) (w 0x13ec64d4d8b89ca 0x363e03e80a09b1b 0xe1a611c0591845 0x1aac3654d9180b2)) (q (w 0x322c39387449b27 0x3656282853a8e8b 0xa0a6cbc0dd12c1 0xab442f4d99831e) (w 0x367602983869b37 0x2d8e16982fd16c5 0x283a6cfc34f0895 0x1c142f585ef0d2a))))) (q (q (q (q (w 0x6d414b876a941f 0x2c541b586990b6a 0x1754461882d00da 0x16dc42f85ed0b9a) (w 0x17ac32184030c7e 0x28723b5c25f0bd2 0x9a46aa4da1861a 0x2e5417e8b6309f2)) (q (w 0xeb42f7867d1ab2 0x13e61528847076e 0x1e5c528820d0bed 0xf0c44c875f0d06) (w 0x245436584b70986 0x5ac6d0833305a6 0x236c35589670fce 0x22a4152884709f2))) (q (q (w 0x15ac1ce837306de 0x20b42ee806d162a 0xeb445b84230556 0x237c43e85df0766) (w 0x16dc42f8d9b141e 0x17ac32184030c7e 0x13e6466825f0bd2 0x92c222879b0b39)) (q (w 0x20b4528812315ae 0xd2446185d90d0a 0x5746b58899069e 0xe6c1ce83731152) (w 0x237c43e81ff0d56 0x100c31f85b7141e 0x190c21087c700d2 0x7fe12f85e90bd6)))) (q (q (q (w 0x116c528c0350355 0x1a0c24184330b1a 0x2d8e2f685e903f2 0x2d8c44c80dd1ad1) (w 0xd1c45482ab0bba 0x211c1cd839d06e6 0x10843e3806903fe 0x100c3b588cd09f2)) (q (w 0x17ac31f86430b6e 0x366c42f825f0bd2 0x1df425b853a83ff 0x13e643e85df169e) (w 0x172c036836b0735 0x2a7434c882d0b56 0x366c46b85ed0bd6 0x1c8406682888ed7))) (q (q (w 0x13e466a83530ae6 0xd2c65b81dd036e 0x21f42ef818f052e 0xdbc1bb806d073a) (w 0x217c50788df162a 0x13e66cd88d70b7e 0x1f401a832b0291 0x162434181ab09ee)) (q (w 0x5ac27c88c3064a 0x7e442389670fce 0xe741a3809b076e 0x108c155882d00da) (w 0x23342df83ad0766 0x97c32084030ed6 0x366c46b85e90bd6 0x1c4446d8a0f11be))))))) (q (q (q (q (q (q (w 0xa9442f8719116e 0xb744bd425f90be 0xa0c00d80cd05ae 0x61c0d581d9050e) (w 0x20b443e85df03f2 0x334699401b908e 0xc963418d5483f3 0xc9444c84c31789)) (q (w 0x1122192c2690ca6 0x3741a48351154a 0x163434188990986 0xd1c45483250036) (w 0xe741bb837306de 0x17b42f485df162a 0x211c416806d10fa 0x12dc52a86e48037))) (q (q (w 0x1b92192c6ab0a66 0x1e743928b4d0c2a 0xc9436485f70f2e 0x21f42ef82d705ba) (w 0x288c09843258d56 0x22a434181430d36 0x48c5e488990192 0x14e425b84c30c1a)) (q (w 0xc9448a84b30a66 0xcac00d840b080a 0xedc10185ef0662 0x1b443e85ed0bbe) (w 0x211c4b387e7105a 0x283c46f871111b6 0x17742b58719116e 0xaac6cd85b70b22)))) (q (q (q (w 0x80e13582828037 0xdf2192ccd515ee 0x14145a780490eee 0x2c5459381210696) (w 0x10440b48095171a 0x774570809f064a 0x23342e688c3031e 0x21f42ef88470036)) (q (w 0x1c4446d85b70d56 0x1c6445b8a0f11be 0x97c155882d00da 0x6e42f82a510be) (w 0x97e28486130dc9 0x1ea00dc01b03fd 0xd3c4b041ff804a 0x27c690432581ba))) (q (q (w 0xd3c25d8b368663 0x10b42878464875b 0x1c943cb43b386e6 0x13e657c8412876f) (w 0xd5e0c883570af1 0x177e0dc837b1505 0x102c1ce83c30a85 0x17ae34d8b5c8bd3)) (q (w 0x1ca22f6c06d0739 0x762080c101020e 0xb5c36545ef831a 0xdd439046af8d5e) (w 0x1f1e26085428ed7 0x34123f3c7070de5 0x62440f482d884e 0x1c4c2768bf8908f))))) (q (q (q (q (w 0x21f6077890690bf 0x166a44cc4210c85 0x131c20748a98c92 0x8bc119859a881f) (w 0x230e0ad8a08916f 0x354a466c4750b69 0x24e246bc18f069e 0xd3c49348db8452)) (q (w 0x38e071872091bf 0x241e02e8107023d 0x10c493c04b03b5 0x283e37e8aaa92cf) (w 0x404394837b08d1 0xd545898446953b 0x7bc3a7865486ab 0xde458541ef8bce))) (q (q (w 0xf9c5b5497992f2 0x2c2e28a846515f3 0x1c840f789790ef9 0x11a24bcc427000a) (w 0x259e080872912ce 0x2c720f7c5e503dd 0xdd407d81d7092a 0x109c565834f1306)) (q (w 0xe92589c3e501b6 0x3ec0eb8729075a 0xf94565834f1626 0x32220ebc0cf01b6) (w 0x8a40de4b1385ee 0x4e20dec1d903ba 0x294a59bc4db09d6 0x2d3e2b582a5084e)))) (q (q (q (w 0x2d3c067851112f1 0x158c2ef835706aa 0x367a1aac27b084e 0x12c0ec4357884e) (w 0x25e6083805d08d2 0x11a43a081150379 0x109c4bc81d70e3e 0x2baa0ebc0cf01b6)) (q (w 0xb8a575c6811626 0x1b3c32a82bd02f6 0x126c22385730ade 0xdd4234417b892a) (w 0x36c1d281010e52 0x62c0bd80f710ba 0xd5c06b80cf03ae 0x218c28b842704f6))) (q (q (w 0x61c06b80c915d6 0x326c1aa835703ae 0xa94427417b854a 0xa9440d417b82f6) (w 0x33d20bdc17b03af 0xaf60b7871309da 0x1b921aac5071049 0x311a1abc6df0d52)) (q (w 0x19842d8449b8e1e 0x2bae036811e8d9f 0xef42a14b4f820a 0x25e25b1cc87088e) (w 0x1cfc4b387291a0e 0x140cd897892cf 0x7a60f481ef0e76 0x7a41d283bf0bd9)))))) (q (q (q (q (q (w 0x36c0678bef12ce 0x1254222842704f6 0x41464d846907ca 0x7a6213817b169e) (w 0x259c42e83490749 0x1444223827b17de 0x36c0bd81e9084e 0x11a41f28b4f019e)) (q (w 0x5ee64d8427020a 0x76a0f4c5571169 0x5ea0f7c1d91a0e 0xe3408f417b854a) (w 0xe36213844b08d2 0x2d8c1d2473b820a 0xa940bd881a92f3 0x2d8e363828882f7))) (q (q (w 0x7c617281f10ed1 0x1da614482130bf1 0xf840ab81e90749 0x2c5424681230806) (w 0x1184231810100da 0x11041c6833709f6 0x112c1e184b317a2 0x326c34e84270892)) (q (w 0x118e213851083d3 0x118c1d283750e51 0x3dc082846907ca 0x1a7441a82bd1096) (w 0x13ec21384610882 0x211441b80cf137a 0x20d2231c0dd107e 0x2f460f4817b01ba)))) (q (q (q (w 0xe942668349088d 0xaf442585170a22 0x110423084fb137a 0x109c067846312ce) (w 0x1a7464d8837108a 0x7a406e883f17a2 0x53c08f41e982f6 0x36c0318b0508c7)) (q (w 0x326a0f4cc9b03d2 0xa8a0f4c1e90a0e 0xccc3308943047a 0x6c33e87130db6) (w 0x1cee06e873a8a2f 0x5ee0bd81e91032 0x19520f4c70319e9 0x2b9c3a649678b26))) (q (q (w 0x2f460e585b095cf 0x1b7413785f10939 0x5f600e817c84df 0x127600e802303b9) (w 0x311e2f385e50ca9 0x1d32644c7410379 0x273c46c4cd58492 0x1acc5694cf58bc2)) (q (w 0x83610681dc95a7 0x1da60c787690fb1 0x7ae28b867d03d5 0x145e35982bb0dd1) (w 0x173430d85671901 0x29ee33e8a7a9a0b 0xa8a2b2c7790ac9 0xc643fb4d078d2a))))) (q (q (q (q (w 0x6c34a8a17171e 0xc643fb89529aa7 0x12ec3be4d558036 0x35546834d59899a) (w 0x33561258cd49ad7 0x80a673cce710ad 0xa94420420385ae 0x2104634884a9b37)) (q (w 0xa944264d9f909a 0x28965128a369b43 0x31943878da385a6 0x368c4974da58bf6) (w 0x1c4442b4da38bf6 0xc46394da78e1e 0x1a5418c8ace98e7 0x166a6d4c859159f))) (q (q (w 0xb6c1444dab92f6 0x9b43944dad8312 0x36c630d8d769b5f 0x358a6d9c3c50bed) (w 0x358e34885670c36 0x36d634a83190de1 0xa9441f4db78e0a 0x1c3c45e4db990ae)) (q (w 0x8440ee4dbb8df6 0x20d435a8db49b7b 0x19a42c24dbf909a 0x20d437f8dbe9b83) (w 0x17342c24dbf909a 0x21346b188429b87 0x159c6e14dc59082 0x210c48b867d1b87)))) (q (q (q (w 0x6c4774dc79082 0x81600d820491df 0xbb24c4c01b1311 0x6c52742ed8036) (w 0x254e00d8952949f 0xbba545c01b1515 0x6c00642ef8036 0x250e00d8942801b)) (q (w 0x4a12cc01b04b1 0x6c00b40138036 0x21d600d8874802f 0x2a1a4f2c01b13c9) (w 0x6c5a54a878036 0x2cee00d8b3a9697 0x2d6a5a4c01b1691 0x6c5cc4b5b8036))) (q (q (w 0x324e00d8c929733 0x31f25c7c01b171d 0x6c59c4c7d8036 0x353e00d8d4e9673) (w 0x276a6a0c01b1a81 0x6c66049db8036 0x1d963b288d88037 0x2022660c1cf02f5)) (q (w 0x60440388171ac6 0x372e10985f69b93 0x2a426e6c00d0f61 0xb8a6e7c231045e) (w 0x193436542e38e4a 0x36fe6df884a9ba3 0x1eb26e9c0170f31 0x375600680170026)))))))) (q (q (q (q (q (q (q (w 0x5ea669c17119a5 0xa944324dd7854e 0xaac5e288349bb3 0x5ee213817b1bae) (w 0x5c5e2c0131b99 0x37760ce8c749bb7 0x6746314ddf8bb2 0xa9c40d4c638bb2)) (q (w 0x1a546aa8a929bc3 0x3400b878a9bc7 0x379e5628c8a9bcb 0x374a6f4c64d0505) (w 0x20fa6e9c00d0026 0x37a43664deb81ba 0x37b631182ee9bd3 0x31ae48d8c6b1505))) (q (q (w 0x4726f7c5630af1 0x5bc41a4df182b2 0x1a74230844103d2 0x141c41f84b309f6) (w 0x375c0bd84cf0fa6 0x5ee27d8dd71b7e 0x7a612782570409 0x5ea6ebc1051929)) (q (w 0x4146f8417b8e76 0x322e2b18c8a8e77 0x37ce41982ab10c9 0x20d20bdc17b1982) (w 0x1d046454cc18556 0x37d61fc86ec9917 0x2aac50b83fd0a55 0x37e627081389bef)))) (q (q (q (w 0x626fdc6230c85 0x37f600680170026 0x127a6ffc21b0db9 0x5ec64d449f8d5a) (w 0x186c12b863e82f7 0x4c6f24e018baa 0x380e18982049bcb 0x5ee64d851902f5)) (q (w 0x354264dc3171c05 0x36c3944d5186a2 0x8cc30b4e03819e 0x381e1df839c9c0b) (w 0xa0a704c63112a1 0x10542ad4e0b8422 0x29f2707c70f1c1b 0x19f46e04a7d8e32))) (q (q (w 0x37065ca85d90bf6 0x1b92708c3bf072d 0x32d42d84e138a32 0x385618f8c92996b) (w 0x8cc70bc21305c5 0x32ee3858cba9c33 0x16b270dc19d0c31 0x107441c4e1d8c3e)) (q (w 0x10842af4e1f882e 0x388e31286429c43 0x161a712c70f1729 0x812713c5fb0bb2) (w 0xf441b24e298c12 0x38b627d88e69c57 0x2eb63088bad0731 0x162c2c38037195d))))) (q (q (q (q (w 0x38be00381b2806f 0x38c626d84eb002d 0x38ce3e982fd1069 0x2fa271ac4210f71) (w 0x90c6494e3782da 0x38ee15287f69c73 0x2f1626d8e311789 0x376a71ec5671389)) (q (w 0x254271fc4d909d2 0x198c2c54e418c22 0x12ec49c46638cae 0x15bc2254e43899a) (w 0x39161fd88388adf 0x34021dbc3b70bed 0xde46994e47820a 0x196c4e2437b86f6))) (q (q (w 0x39061b58e409a67 0x20e2724c71110c1 0x100c1cb4e4b87ea 0x393e30182049c9b) (w 0x26244914e518dba 0x38741024e5389da 0xaec10781f09c3b 0x385670a8aaa9cab)) (q (w 0x37e272bc9890db5 0x5fc7134df989ea 0x396e5a08bb89cb3 0x156a65dc2fd1975) (w 0x2a1a72ec3f707e2 0xff455546358c6a 0x20d272fc6b50dde 0x5a44ba4e618552)))) (q (q (q (w 0x398e06e8a0c92eb 0x29aa732c1691945 0xcdc6a84a6b820a 0x399e6d6881e9aa3) (w 0x1f6265dc6771975 0x38e265cc2891972 0x13ec5558ce315a2 0x1fdc33b842711d6)) (q (w 0x398c42b870d01ba 0xab453588650d6a 0x1a3c1568e61020a 0x1c36156885c8d1f) (w 0x254a555c60311dd 0x38e65aa8ad18c06 0x24b2734c2af1035 0xf4a735cb551556))) (q (q (w 0xe4642836505f6 0x17ec2e685850b0e 0x18fa642c5670cfa 0x2e6430d8b551556) (w 0x6a41e983649557 0x20942e388b09cdb 0x27c633e89f09cdf 0x16b2197c629065d)) (q (w 0x171c40c4e718c52 0xbdc7364e739082 0x17ec64285870b0a 0x2ea4413867d0ace) (w 0x109c4ca4e6d8b6e 0xbec477832e932b 0x3634567432f9516 0x36363478a6b11c6)))))) (q (q (q (q (q (w 0x206273ac1570665 0x89c7334e778556 0x39b61558e6c9cf3 0x6a73dcc3116b5) (w 0x39fe18c8e7d8d2a 0x29ac3c085c51cd9 0x36340bd85cb0d86 0x187409c4d8d8882)) (q (w 0xf4c534863f0d6e 0xb9c2c2821b042a 0x19f42fd85670b0e 0x171c2e0885910b6) (w 0x27ba736c5b7039e 0x27dc47582691afa 0x5ec28289570ae2 0x31f4436457181ba))) (q (q (w 0x6841b283c907a2 0x19f42b38e270b0a 0x16fc42c885b0bf6 0x206c2db87f70b8a) (w 0x180c700486d9cda 0x2184436817a9cdb 0x21b66c684410d1e 0x1a4410289db1ce1)) (q (w 0x3a0630086469ce3 0x1a3c43085c502f5 0x16fc42d4e839b1a 0x67c2c385671d0b) (w 0x21642fd85cb1036 0x21840bd85b71d06 0x21b4340868f1b1a 0x277434c857090db)))) (q (q (q (w 0x5ec2dc885b0b8e 0x218436187811b4e 0x363441a886d0d1e 0x21842e5817a8ae3) (w 0x1902741cd8d0d1e 0xf2459c861f049e 0x16140d0836507a2 0x1f542b38e1b1c4e)) (q (w 0x206c2df899510b6 0x11046d385fb1d06 0x21840bd85b70fee 0x19f441a886d0d1e) (w 0x37846c6857110b2 0x1b6a2b8cd8d1d06 0x2ca4728468f89c2 0x21b636d86690d72))) (q (q (w 0x265630182170c7d 0x197432c812b0961 0x2c1e2de8b069673 0xc146c6c623171d) (w 0x9b41434de19312 0x85610a86469ca3 0x175c2b38cef1779 0xb9c10a858699df)) (q (w 0x3a0e5948204842b 0x15d2743c6690d72 0x333a4aac4b312aa 0x19a44e1858707a6) (w 0x17ec384867714d2 0xd1c6d24e898bae 0x17345dd4da58896 0x2e3c31489889777))))) (q (q (q (q (w 0x19a43548e5a9d17 0x18a63148b8e9cb7 0x38a2745c3051d15 0x13d436b4e298d72) (w 0x19a417344f58c0e 0x1740904e8d8dae 0x1b6c71486dc9d1f 0xb0c1834e299312)) (q (w 0x18246ff86189d23 0x37fe10d858c8c33 0x76a714c4ed1c51 0x12ac0984e93836e) (w 0x314256843e9d2b 0x31613a899105a2 0x242030c06103b5 0x149c68140918066))) (q (q (w 0x359e2418d669a07 0x1d62605c6791815 0x16f44c547598dfa 0x335e3428cd69317) (w 0x389a668c70f19a1 0x61472c4e278cfa 0x2ca634c8b289cb3 0x2a9227ac67d09e9)) (q (w 0x10b42884aa58676 0x353e34a8d4e8a23 0x2aaa6e3c6c31b8d 0x1bec6f04aab8e0a) (w 0x38a633e8e289bc3 0x33621bdc33906f5 0x19f472c4cd799ae 0x33e62dd8cf899b3)))) (q (q (q (w 0x393a6a6c2df1a99 0x393e36d86dd0d72 0x1a409149899312 0x198433682a29cb3) (w 0x37b66f68b8e9d2f 0x1f3a74cc18d050d 0x35c3e84e9b81ae 0x324c11b86449d3b)) (q (w 0x174c60a85450a8e 0x1c2c5378b550c36 0x21122a2c6b50cee 0x1c2460a454781ba) (w 0x21d400b8dcc9927 0x20a243ac5250a3e 0x2bc657888270b72 0x37362e585c5104d))) (q (q (w 0x3a7e41985c111a5 0x26542d6865b0db1 0x186c4a982990c06 0x1a6435a86fb16aa) (w 0x3a8e1e483649d43 0x159c5dd821b05cd 0x2d5473689529d4b 0x268c7384e6d8df6)) (q (w 0x61454f4ea783d2 0x16e44214e6d9cda 0x16fc45f4ea99082 0xa8c18686ea9d57) (w 0x16c44a886710c22 0x25b4233836b01fa 0x2962338c5050d32 0x13b463e4a5989f6))))))) (q (q (q (q (q (q (w 0x31f63878cd90bf6 0x812756c5bf1085 0x2b0e34082ef1586 0x3abe40385b91011) (w 0x29c2755c5c51d55 0x6040c288170c36 0x5c006834494e3 0x196c36d4eb18026)) (q (w 0x1724420465b8cd2 0xe3c2a04eb39032 0x3ade03688189d6b 0x32e275cc70f1249) (w 0x3ae44584cb9831e 0x209275dc8c51126 0x3af641788211d72 0x17ec3968cbd0915))) (q (q (w 0x24946774cbd9926 0x1c242fd872d197a 0x3192396c5cf0d16 0x32f62e685fb1d4a) (w 0x33be26e84ef1bc9 0x3afe07484371289 0x397a760c2ad1069 0xab442b4e5f8632)) (q (w 0x2fe62798bf89d87 0x1912762c32f1239 0x9444a14ec78c3e 0x250e18b82518666) (w 0x19fc35a88791219 0x2f24216896c90f3 0x25b60328405071e 0x1e4a73cce791515)))) (q (q (q (w 0x2c00887cf09e6 0x94c1994ec9802a 0xa8a765c2fd1312 0x171c3ec4ecd84d2) (w 0x3b460c681bc9d9f 0x3b4e03e80ef0291 0x31ea76acb4f1035 0x208276bc4d909d2)) (q (w 0x29a76cc571169e 0x2d3c4124edb87e6 0xc341284a0d941a 0x1f4423382fd11e2) (w 0x5740ac85190f6e 0x3b144198105023a 0x139433f8b4f0fe2 0x3b6450687230e26))) (q (q (w 0x13bc41c47239daa 0x8dc1024a0d89ba 0x70c34c8868846f 0x3b162b8885290d3) (w 0x3b5626e84ef1bf9 0x244c29f4ed989e6 0x21b428284b309e6 0x1a643fb885710ca)) (q (w 0x19c2436ce6d1d8a 0x20d442b886512d6 0x70c736886d05a6 0x3b16259880e90db) (w 0x6862b381a108d9 0x18444a8858f1421 0x192c47886e5061a 0x19c634c85050ce2))))) (q (q (q (q (w 0x21b442b81c30eaa 0x19fc42947558e46 0x1d562b8875510db 0x284627284ed0fb5) (w 0x1bf472988790c51 0x35e42354e5389ca 0x219468a85190c22 0x4146eb87d51ca6)) (q (w 0x15c442988350fee 0x21b43aa87230386 0xb6c3a847558ae2 0xd4c49e486d85aa) (w 0xd9a49ec19519be 0x17543aa4cdf8792 0x1c8e39182ab0e46 0x19c23aac01f0af1))) (q (q (w 0xa126bcc1c30baa 0x3a43d84e5384d6 0xcbe1978e6a9dbb 0x395e33f84f31cad) (w 0x18c40f28d5f12a1 0x17542ad8e0f0c76 0x440f48cd08c77 0x117430e83851692)) (q (w 0x1ae435b85ad0b62 0x19fc33086690cd6 0xe12735c5d509ca 0x3824707863b1c5e) (w 0x357231dc5d50ab6 0x19a433686a91682 0x35024a7c6a9129e 0x3454235861106d6)))) (q (q (q (w 0x1b6c18282f1020a 0x1754272867f1cd6 0x70c3ea8c7d08c2 0x215c39180d50192) (w 0x5c19f42f18a32 0xd841ad83b90026 0x5c1a1845c860b 0xee4009800d1692)) (q (w 0x2d260e489889683 0x15c442982f1056d 0x31f60e1867085e3 0x1f82178cd7905e1) (w 0xd1c2f885fb0ff2 0x123c22b89090b96 0x2d260c08b489a83 0x2fba178c2f1056d))) (q (q (w 0xcec2324e09822a 0xf9c56343398672 0x2b1e23589291112 0x482178cda705e1) (w 0x35e415b4e2f82be 0x1c7c64442f185e2 0x146456381071913 0x63c14b81dd0452)) (q (w 0x32f42e587e100da 0x1f443ef87d71422 0x1f5e33f85910ae2 0x2d2436d8519129d) (w 0x3643eb82fd09e6 0xbc4155867f019a 0x4823ebc72301aa 0x11846a04e6b82ae)))))) (q (q (q (q (q (w 0x35e43e88ec50a62 0x19ac24789449a83 0x350417e84f30db6 0x118433f87d70a62) (w 0xbc439180d50192 0x31ec2468cc28faf 0x50c0a484ab07b2 0x28440b7885f057a)) (q (w 0x349215ec7db05fa 0x193c37286e90466 0x63c2e385770c92 0x219c36185f11232) (w 0x323a692c5050ae2 0xaac4108d251d8a 0x1f5c3ed82bd1122 0x354064857108c2))) (q (q (w 0xbc439180cd01b2 0x23cc64d8250857b 0x94617e81491a7e 0x2514128816f091d) (w 0x2fe436d866b08ba 0x226c3f482fd09e6 0x118415e89331022 0x1c8c06a80c90ae2)) (q (w 0x45c1ce42bd85e2 0x1f5e2128466822f 0xaf2479c76d06b1 0xe6215ec2f10e22) (w 0x41c74742f1877a 0x34fe15e88349a4b 0x217c36d8251197d 0x13cc17e871302de)))) (q (q (q (w 0x119c11988f084a3 0x414494cac71252 0x9443e980d30a32 0x1fcc41b883b0192) (w 0x2b1e2b88591126e 0x20646a0c165135d 0x2d244a74d798556 0x1f4c17e84f30db6)) (q (w 0x2b1c41f85071af2 0x20ec49b8d3f0e22 0xaf63918571057a 0xd1c5ce494f855e) (w 0x3a1c2b08d1b0dae 0x3aec0f98b290b92 0x200c39684f31312 0x174c2448ebd0fbe))) (q (q (w 0x15c42308c930e12 0x1a2c33b869d0192 0x253c39180d5057a 0x72472b87d48e5b) (w 0x3543388e5b0302 0x1cb438485d30a0a 0xaf41568723057a 0x1cb615e85711372)) (q (w 0x253e33b84891925 0xaf63968ec10579 0x13cc43c86291cad 0x147c6fe46298d6a) (w 0x31c453787590c02 0x1fb43ef86b50d22 0x944432472d9b76 0x1cb433f80c9102e))))) (q (q (q (q (w 0x2b1e15e872301aa 0x31a4300851f1681 0x31c468dca6f0eb2 0x32456386b50d22) (w 0x1cb4279867f1b76 0x2b1e15e872301aa 0x2b1c40186291179 0x36ec39180d50e5a)) (q (w 0x37844a6472d857a 0x1d6428f8c7b158f 0x224435a869114de 0x1cb43ff889f0fb6) (w 0x35415e85711b76 0xf7c58e472d8e46 0x4842a08d1d0086 0x57c3708511101e))) (q (q (w 0x23744458d0b020a 0xc6415b4d3f88c2 0x1b0c69f8b551cda 0x1cb439180d9057a) (w 0x34fe15788328e5b 0x57c2308d0b0a81 0x95430f89f89a17 0x27b43e585d31312)) (q (w 0x1b0c68584030822 0x1cb44a788bd0cee 0xaf43f684f3102e 0x3a824a7c72301aa) (w 0xaf44a785d314e2 0x1514448494f8e5a 0x2b446fb45458ffe 0x3a2c3f786db09c2)))) (q (q (q (w 0x19dc23085450a62 0x1be435a87ff0d16 0x227c39180d50fb6 0x253c2b8872d057a) (w 0x139437e8d1a8a8b 0x20ec39180c918e2 0x1a4435a8571126e 0x1bf62a282bd109a)) (q (w 0x1fcc41d8879171d 0x213430d86fb0ae2 0x20fc76282bd0a8a 0x222215ec5450dfa) (w 0x2c5a085c7210216 0x151668e8541156a 0x1b6c36b8275140d 0x366237ece970546))) (q (q (w 0x17c4391c18f1456 0x1cb65ca86d71162 0x32e440680c91545 0x28a414447ef8cfe) (w 0x31ba4a7c18f101a 0x19f45dd49ed86ce 0x28a634a8e5e940f 0x6a0d7c1af0529)) (q (w 0x1f5c4a24a2b8632 0x375c08e87d50192 0x2b464778e7c8faf 0x60451aca351ad5) (w 0x37da58bc1f50306 0x180c638c8ef0d2a 0x39fc48e8ae509ba 0x2c5c298867f08c2)))))))))) (q (q (q (q (q (q (w 0xd1c5874b1788c2 0x316c2954d0b8be2 0x1b5637984dd0daa 0x1f5a62dc18f196d) (w 0x2c5c283810502be 0x346e1fb83848faf 0x440c081850b6a 0x36ee6eb87e89af3)) (q (w 0x395e2fd85cd1d49 0x119272dc10517bd 0x35e45374e5f8c9e 0x1a4435a832f0c36) (w 0x14c4230848e865f 0x39b63108b8e9af3 0xbdc17d87f315a1 0x180c15881ae95a3))) (q (q (w 0x60c00587f315ca 0x1374228860318e2 0x2b4448e8ae514d2 0x118433f86b50a62) (w 0x11547548d0a835f 0x19946348d9f121a 0x23bc311801b0daa 0x1fcc4218b5b040a)) (q (w 0x1b0c17b82fb05d6 0x37da228c67f065e 0x247426e86950632 0x19fc23081af08a2) (w 0x114c2c641af8a62 0x114e03487c888a3 0x6141dc84350ce9 0x9d467d46d58306)))) (q (q (q (w 0x180c10b8642921b 0x1172638c3f315a3 0x34009834301ea 0x181c18283b9002e) (w 0x2dec22a4cfb8cfe 0x19fc36b8bdd1a17 0x39f61148af69b3f 0x2ff633f84f317f9)) (q (w 0x1984332869f1b3d 0x370435b83048ccb 0x2e5c182469f972a 0x2f0c5de861d089e) (w 0x113e33f8c930bf6 0x20944588c5b1165 0x3d25cbc83f1172 0x241c7334bbd802e))) (q (q (w 0x1fbc335872c9787 0xd1c3fc472d8cfe 0x1fe633585f108ba 0x1cb416986db0dba) (w 0x1cb633f8cb90192 0x5bc4c483171d95 0x139433f8dd70fa2 0x32845c84c5b8fe2)) (q (w 0x1fbc6cc866b0ca2 0x1fbe0c784e50cfe 0xb4c5e587f90db5 0x19fc65c80c90fde) (w 0x3545e147ef89ca 0xbf454587e1044e 0x21cc40388c105a6 0x48c06a87e08ff3))))) (q (q (q (q (w 0x2d6c199815702de 0x1b6c30186b91936 0x201c03687f91796 0x139433f85cb0fde) (w 0x2d040068bbc9787 0x157c66187bd0836 0x139433f82fd0652 0x33e46758b148653)) (q (w 0x20642ee884310fe 0x2ef64248e731082 0x17ec5fc8dd70fbd 0x3246d14ca1907e) (w 0x190a675c67f08ba 0x367e20a8e0f07fa 0x29462c68a5108b9 0x2a2c6d1cdd70f9d))) (q (q (w 0x370620a86430c4a 0xbac6e08da316b5 0x2a2c5ad8e229b47 0x31c44bb4dc185d6) (w 0x25de3108695171e 0x30dc1628de1060d 0x30de28f8a6e971f 0x279a638c13d1211)) (q (w 0xdcc6758e7f868e 0x2cac4018dec9d17 0x13747368d309bdb 0x2dbc5958ded0e6a) (w 0x2a8c13747359006 0x24ac33582f70cfe 0x1b546c68ac284df 0xc0433f86950eb2)))) (q (q (q (w 0x21945b786b509ca 0x15845ce8b908dab 0x187c34c85b50cd2 0xdcc1b5885b0392) (w 0x19fc22e834713aa 0x109464c475989ca 0x6441a985789547 0x2a2c7274d8d8b92)) (q (w 0x393e4bb87fc9bdb 0x39b626e84ef1a61 0x31441024e8f8d3e 0x19a435c8e1b03d2) (w 0x30a2628c5d90bf6 0x18045a04e1b82c6 0x3a863de867f1212 0x19fc4918435171d))) (q (q (w 0x3d243cc4e510f2 0x345a080171bc2 0x2dbc49188790cfe 0x21e643284e50cfe) (w 0xdac4c486990381 0x27fc23587d510b6 0x13ec0e0c1051bae 0x27fc42d4b418fee)) (q (w 0xc1c0df813b0c76 0x2d0425882c5040a 0x10d45c886db0c06 0x139433f84610d6e) (w 0x216a183c8350fee 0x190c2ea861119f2 0x2e4435c81e919a2 0xc1c09c86010836)))))) (q (q (q (q (w 0x21643fb84e50cfe 0x21944bb8922860f 0x199a31dc4e50cfe 0x205c35a86210a4a) (w 0x2f6c4f6463b8c76 0x702333c4e50cfe 0x19fc41a87f70a32 0x1a7a0e0c63b09ca)) (q (w 0x2e407a463b98a2 0x2476515891c9247 0x1b6c300866b0ccd 0x139433f83291796) (w 0x2dec3358c6e8653 0xa340798bcb0db6 0x199e3168642851b 0x5cc01683ff0145))) (q (q (w 0x18e45bd80910aaa 0x24245c984151986 0xa3231cc4e51d42 0x18e2146c4e50cfe) (w 0x242614686398602 0x27b6244832910b1 0x27b466b82b31211 0x19fc27286650d4e)) (q (w 0x30f463746a78912 0x139433f830519f6 0x27b61dc83429213 0x21f433584f50026) (w 0xc144848c6f1d7e 0x360457744f589ca 0x262c6cc8cb70696 0x21f62b185c5031e)))) (q (q (w 0x3702484c3011585 0x34ec1424ac3882a 0x20925a0c2d305fa 0x2c5c4594b8f962e) (w 0x2e4e230867f065e 0x239c1188b0d19b9 0x943908cf90d82 0x366414486530162)) (q (w 0x15dc2f88ae505a6 0x158c0c785df1316 0x22c2058c6e317d6 0x2e3c5c980b1162e) (w 0x118433f832f1752 0x163 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(13,77078356160925530878091426),(16,1026920227353051177),(20,7674638256168252850309),(27,73753035317191154599231637),(34,9076838520244573429910),(40,13825794191),(42,999917878961823879),(48,468400752277372935),(58,11275468937),(59,116560313417877),(60,1107989973883478039),(61,207993875794555024665588318212),(68,66498484113164671900614789),(72,108313439338637),(74,57181114761233),(79,563007134804353069),(88,348491518001420828869436238205914893180981),(89,10133774368),(91,50583239319571),(98,5071206585475893846513996392792251),(113,119989023840511190087385094),(115,68725181653069),(123,563007134804648013),(125,468429892288651341),(128,1842020080779714564),(133,14647138180723541950468),(136,14362534021),(139,468418346275315733),(141,47830903455752),(148,8080475631340185878675),(156,119860593524928),(163,66498963705999737574629509),(176,85771571437601),(187,269902968788186869195566759980),(188,15089819494550180372486),(189,66527433515093),(190,468396903785209861),(203,10773132750418941878276),(204,10773348923201055662084),(205,10773348927599370608644),(208,8560329707623531487365),(213,810742502202318980),(214,1026919682631073957),(215,42540468506028281408187563112458281012),(216,1026919682362613892),(217,1026919682631049348),(221,1324083581899038726),(222,88859885123832280323784710),(224,5192923324204642629598574695227479),(230,1035923583082487942),(234,108312969494662),(235,12148080680),(239,1121523314164293729),(244,102266461036706),(245,348491185207636623302928506920387826942102),(246,1026940575633997924),(247,722988418703555085364703068164),(248,37480611392548597035008028),(252,2150158270771006118239077111218180),(255,207994783005536658841307095046),(257,68723436593188),(258,102266259734690),(262,4021858607171692167176),(266,5192901044609182572066543083356328),(277,69825296998447),(283,860289795288826018),(286,9445602263833211363488),(287,1144052860663316666),(296,626471412655393117482287079572),(300,869296994543485073),(303,572024229798355023),(311,5192923322693485292023843981688933),(313,7748447747163028619411),(319,4501446951832146714645),(326,633901773084934052332917137557),(328,544992186538844167),(331,454892702174330888),(350,139103724535895),(351,77380587498735597255950484),(359,9076897086833086128283),(369,32038784983802034472189980),(371,604186074354943536044875022504),(374,851279847053607069),(375,1139514621721690274),(376,468418896635412488),(377,55531042029609),(384,1153060607593193645),(386,1031444175731146949),(387,348491185187354211584136276519557645983831),(388,1135012671898681519),(389,1135011022027219100),(402,55531041947701),(404,633901773084934052332917235892),(408,170158797841034064484128716721079984373764),(410,80273342496835),(412,6308945987),(415,887298196832829572),(416,896305396087570564),(417,950348591616016516),(418,124804368744580),(426,1008898681883779112),(427,626471413061253009550160543838),(428,11953940565911115702276),(433,125358554316997),(434,116561924366468),(435,125358017388676),(436,125358554259588),(445,262474421489161483201370275844),(446,12027736550504854511622),(450,117661570228358),(451,126457663250566),(452,126458200121478),(454,47834460241940),(466,15053020595190753755202),(468,923326993851793540),(470,68726255476821),(471,932334193106534532),(473,69825901322327),(474,986377388634980484),(475,32947139744644019507281964),(476,119860593524899),(489,1153060606586691772),(491,999917878962200726),(500,38387453479846891496267846),(502,9445872513898734330044),(503,10810269458237556883522),(519,563003284902903825),(536,1648386740299874350),(542,544996034964373574),(543,981902380739747986),(545,8523702366),(551,77380587629360880392249441),(552,40546241087151246373718810008516706468),(553,136349106503689),(555,990910679573102740),(559,9261364524272049627284),(561,52229017075720),(566,8560320698775009263749),(567,9298023808193998979227),(572,999917878962077846),(575,32988906012701),(588,14757823148216879308818),(589,1139536614907093149),(590,468400752277233669),(591,4612109407376003186714),(617,2150173130585465956269840052797468),(634,5192923325414011220623765154676916),(636,262472305868950137102397882384),(648,745559),(651,69825297096763),(674,980486898419940586668159139869),(675,98963227844629),(690,262474119626695511910847709250),(692,15436906723),(694,37782953708079925550268453),(695,3726688205987186515988),(696,16979255381),(704,604185167070210948325298184340),(705,5192923329947630627136762545610900),(708,1062977070777794724),(711,1071984270166614182),(718,110016861820443818581393452),(723,2751725590),(727,71939646596776409890603142),(729,15944260919304),(751,4464575992130506661895),(756,468427692728123400),(757,999917328870326343),(758,57179973910569),(759,3837161480654375944197),(763,1639370194458083372),(764,1639378441399271468),(774,29139205685253),(775,1135037413527748780),(779,1648378493358686254),(780,77380587552798587014054061),(788,77380661434351572665778333),(790,1144045712428351662),(794,9408947491206262562978),(796,2854839789885634075606420821634492263788937364),(797,633901773933502296321089151138),(813,1153060608063275196),(817,1112516666678870180),(818,77380587629369676418220245),(819,633902075611559374769184178350),(824,8560329672983143260247),(839,77380587633871626173907101),(847,77380587539282839457087657),(851,77380587629359230856372324),(855,68726724976693),(864,56631627538470),(866,69826370846779),(871,9261310487124506099878),(874,77380587521264591247417470),(878,1153060608667254972),(880,6510272582),(889,1153061708313116862),(890,69827377684542),(894,348491185552484628286462855085392068313238),(902,2039915),(909,1751936540138848260),(910,46732801212424),(911,1769950938648330244),(912,1787965337157812228),(913,3984965149811873849385),(914,1751958533056086060),(915,1823994134176776196),(916,1842008532686258180),(917,486445941139333188),(918,42540427869410668184249657636258488361),(919,57177826205732),(920,9999556640),(921,3252501),(922,77380661434347724375236704),(924,3252517),(925,5838708756),(927,3350821),(929,3252519),(930,2109625644049131934415444317880324),(931,3350823),(932,1769972931565568044),(933,6510329948),(934,1783483730447679532),(935,1801471740275482642),(936,1819512527466643500),(937,1842030525603495980),(938,3837377684772436910085),(940,344403144182044414213062550828666933927977),(941,544759510679549845812714504325),(942,3350833),(943,14352044320389790793794),(944,14499618272979467206722),(945,14794766178158820032578),(946,16912310364),(948,901257829137542566309928443924),(949,14647106646730057334788),(951,3252549),(952,3318085),(955,3252551),(956,14942340130748496445506),(957,14757800630218742456338),(958,14610298737421724516418),(959,224307217989731),(960,17248010364),(961,9003002018100078477460),(963,3318097),(964,80273342496875),(965,756685010740740136),(966,549710667369995814319500083332),(967,12876304794493026664514),(968,1026900988382969956),(969,954843394345042004),(970,105562915258500),(972,1134987379439861884),(976,1143994578694602878),(979,963850593599782998),(982,1035908187637710950),(983,1008886589873487968),(984,810728206269186100),(985,631419243840446821342454792354),(986,657604719426961424),(990,1153060607526371541),(995,436895898468458528),(998,4021858637960634998792),(1003,633902378470140529279282896949),(1004,3984965149811403989012),(1011,9408911458013143376062),(1015,633901772974199483114962985001),(1018,1121517267924459668),(1020,626466575771414900724795351081),(1021,3837377668281373466660),(1022,9445881522748866920621),(1026,9445881511203122577584),(1030,3837377668281373466665),(1031,6510313559),(1033,207993875794555023565875363844),(1039,2150098844208105591415721020260358),(1046,563017029469773901),(1052,1117012568181407864),(1059,2150098844208105591414071484383238),(1064,1044962122311188646),(1071,1139540463197888669),(1076,8560329705974331154566),(1078,14905446626656480772125),(1080,9445804950009323200717),(1082,9408852910117267865652),(1084,42540427879315699656266635317328756862),(1086,20605488361274414672629163393726955561),(1087,1035926876180766772),(1088,9445881513402145570985),(1090,1116972980930379896),(1092,14647138180723541983236),(1094,1144039658134380649),(1100,9445804952208077619345),(1108,554003234286264358),(1115,468430992672546863),(1121,53332622876701),(1126,609138438938087863865838977175),(1131,454910295165706260),(1133,2150158270771006118241827769647143),(1135,468429892288667684),(1139,56631157776466),(1140,69827377741886),(1141,51682885672982),(1142,68726255427661),(1143,1148524020670759074),(1144,69825297276990),(1145,14315123807345938309124),(1146,46733271146546),(1147,9408812373322977894598),(1148,463909249089871880),(1149,563003286044123168),(1150,7564052382712138514580),(1151,1153061708313116883),(1152,1026937271394050132),(1153,66498963579883003948712076),(1154,51682885394454),(1155,47831507435527),(1156,9445872497403442348194),(1157,1148557009912430812),(1158,9408979022453182972091),(1159,562997787881807901),(1160,9408852906269715611798),(1161,105563586043937),(1162,69827377725500),(1163,1067452076055625780),(1164,1067469668241670228),(1165,495453140528439366),(1166,77078356160953570437898402),(1167,8117432152838212714580),(1168,274854729019115366590001463342),(1169,810733704968315012),(1170,9445854497302006997205),(1171,3837242549296160636935),(1172,38387158331941711203450884),(1173,9445872513898734166197),(1174,9445881522748867313852),(1175,1153060608197492924),(1176,1153060608666992819),(1177,139104663568468),(1178,77380587633858429953278036),(1179,139104663273524),(1180,262470492037476332793191841836),(1181,9003024538847128756372),(1182,468429890140667909),(1183,9445872513898734067869),(1184,37480722217145821701881900),(1185,42540427918928269018173448738900803729),(1186,9335025395928627650708),(1187,74357940935341591244529842),(1188,1153060607593439420),(1189,1153060607593390268),(1190,1153060606586618013),(1191,544758907138607916221928480809),(1192,1071984270166769830),(1193,140200551743650),(1194,633901771608649527651604340804),(1195,47834460618772),(1196,69825498669118),(1197,9445872507302470000848),(1198,1139534415481462938),(1199,77380587521269540660576461),(1200,382843355748802580),(1201,1153060608667254963),(1202,9224371956933029240979),(1203,4501505510174121058354),(1204,68725651243059),(1205,45633759518740),(1206,2576128492272010149857897312960521),(1207,1139547610493419735),(1208,9297861642864761839648),(1209,1148554810553598168),(1210,53329065590801),(1211,9445881522746383900834),(1212,8275485590897981956027835883208736),(1213,2150190453584585897409895756611588),(1214,130300517498940),(1215,9002970490152766119957),(1216,9408708776786176376992),(1217,55531511914578),(1218,572010484829167686),(1219,62871706505693199774892168),(1220,77380587606836831250038941),(1221,463926291520200745),(1222,52231030439956),(1223,3984965149814021595204),(1224,9224471042172615540923),(1225,9076897086833690337467),(1226,9445872507302469673133),(1227,1153052362061250641),(1228,90713266470932),(1229,454917442998018089),(1230,1026919676791791668),(1231,125357211164741),(1232,9003056068993060806852),(1233,77380034150470326601253037),(1234,1153052362061512877),(1235,1148555905367113890),(1236,16711860310),(1237,9445804950007846592688),(1238,29139205799955),(1239,5838807072),(1240,6510272553),(1241,62870636653085369849487502),(1242,10133700616),(1243,8117414155484147056661),(1244,16711843924),(1245,563000534983155732),(1246,98966516178965),(1247,114905475416096),(1248,604184865318429912086009036892),(1249,9187541525778134745284),(1250,140204444541154),(1251,414377898519330836),(1252,55531511914516),(1253,6509723656),(1254,6509895700),(1255,69827377856604),(1256,16711483432),(1257,10133700628),(1258,55530035380265),(1259,563017029805252677),(1260,88519209656412),(1261,1040433780048076967),(1262,127006479278120),(1263,9003056068993059692581),(1264,77078097897519442973646995),(1265,563009333223923732),(1266,1148557008100040866),(1267,57179302821929),(1268,68725651431484),(1269,563003285440069692),(1270,65894242622850078675615876),(1271,69825297104947),(1272,1139538264443338916),(1273,9445804952208547750093),(1274,382843355278901268),(1275,46732801359908),(1276,9335174028461703037104),(1277,71333560125763489279221905),(1278,11275468809),(1279,8523669591),(1280,16913473660),(1281,436895898602283028),(1282,1126004373065261210),(1283,1139540463600836772),(1284,436900846605959197),(1285,53332622934045),(1286,9335169515514951745656),(1287,9408979023552627589310),(1288,1139534415614607388),(1289,122602056810528),(1290,2751725588),(1291,9445881522749001547966),(1292,29139205857288),(1293,7084252339176208572424),(1294,69827377766462),(1295,604181237950603217833564741682),(1296,55528894308390),(1297,9224480056518695886995),(1298,5192923327529778987898149756379156),(1299,9003056068993060806820),(1300,1153061709319626945),(1301,9408979023550479835298),(1302,9002984003701568995476),(1303,9445746397716005191887),(1304,1153052362061488304),(1305,57177826205734),(1306,9408803345780207567011),(1307,77380587570812985120686244),(1308,4058752127208035762198),(1309,562996688168656916),(1310,139650863194285),(1311,110016824845891427021455428),(1312,74357239914028594649227462),(1313,9076811514592278274246),(1314,118761685827731),(1315,1117010915222388856),(1316,68010194790013415992754316),(1317,83015275544584),(1318,1148555359034204353),(1319,869298643609600157),(1320,332154806985943009991273135773549839351976),(1321,1026926273861664788),(1322,314470321470415540720478142508),(1323,468430992404308006),(1324,9445746394416664010845),(1325,1071984270167023791),(1326,9445746394417134690464),(1327,77379554476576516559077533),(1328,1144052858179518559),(1329,56631157776406),(1330,9076811516241478590614),(1331,9076843046387409870919),(1332,1153060609606852796),(1333,8523538517),(1334,77380661366797577248817318),(1335,1153061709118496990),(1336,127558852305022),(1337,1040457422433992870),(1338,1153061708783009985),(1339,1153052360450637933),(1340,495453140528439334),(1341,1139536614974324900),(1342,17248821372),(1343,74357940935336641697374386),(1344,8301827554674377588872),(1345,544992186539229222),(1346,68725987065885),(1347,9408947493955041632418),(1348,1139534415213011092),(1349,1139516821281816738),(1350,9076870068535266418886),(1351,9076838540037124833391),(1352,69827377872958),(1353,77380661402821425928437922),(1354,9261364533069014925476),(1355,1148541614803321039),(1356,1026919679208005684),(1357,1135032458745421929),(1358,123616465476733269268643844),(1359,140203236540585),(1360,140203236565161),(1361,14161010775),(1362,32039670540121858879045636),(1363,55531511914525),(1364,53332018438152),(1365,9408979015856448610466),(1366,17594132267013),(1367,53332488708128),(1368,269902968788186869195566759997),(1369,53332421550148),(1370,572010485097168925),(1371,572010485097603104),(1372,1148557008100319422),(1373,53332421550112),(1374,5704515603),(1375,77078171589914098054824056),(1376,609133602644441519251971555463),(1377,633901773380081952563125526690),(1378,468430992672219143),(1379,9445881522746249461917),(1380,468429892288643080),(1381,55531042111529),(1382,1144034165945630846),(1383,140204712902849),(1384,9445872507300859060397),(1385,8523595835),(1386,2147549191),(1387,1787975785739788320),(1388,563003285440167968),(1389,16912310332),(1390,68725651243067),(1391,68725651234845),(1392,69827176046639),(1393,68725986992195),(1395,32040297616812779986280454),(1396,9999482888),(1397,2751643668),(1398,1144020420103487504),(1399,37480722203628425615786028),(1400,1035953269896061033),(1401,486445941139406933),(1402,743151115872550920),(1403,3910970979345934680080),(1404,572025878461669447),(1405,1639378441399271473),(1406,1148557009711120606),(1407,33551602663459632861003820),(1408,1153049061915754605),(1409,58830852235300),(1410,46731995906053),(1411,486445391383175204),(1412,262473817100029646078455365636),(1413,572025877991931983),(1415,486445941273698372),(1416,57177356419108),(1417,139100905971740),(1418,57179973926953),(1420,1482859),(1421,468429892825489444),(1422,20605184100368234123130393486312914948),(1423,17247993923),(1424,1153061707843354814),(1425,563003286044188704),(1426,91816200577060),(1427,572024229395554336),(1428,127558852821167),(1429,140204712566957),(1430,981902380337037398),(1431,515045322516465967765447049350),(1432,1117018059967373353),(1433,9076798001594171441302),(1434,108308875231240),(1435,1013431426019229853),(1436,9039904516195933970589),(1437,9408947485158948569250),(1438,74357719596934553157623974),(1439,468429891281420293),(1440,76472380379411185718960178),(1441,62870636594536924620898437),(1442,73752887684684622807072900),(1443,9445872510601272983739),(1444,77380587606842881651040413),(1445,604183655986736918782690312340),(1446,122408425186410819356295234),(1447,5838807060),(1448,1121518367436087446),(1449,109408185516073),(1450,140204712976574),(1451,52231030439944),(1452,77078245480477032680317118),(1453,106115355779234),(1454,9076798001593969721415),(1455,9076798001593969074199),(1456,959366236432547868),(1457,4612176961917619044372),(1458,7859209291242790887558),(1459,1144052860663341242),(1460,69823657410009289765077124),(1461,69827377872990),(1462,9445881521099733713071),(1463,1153061709319676109),(1464,981902380201853007),(1465,468427692862636064),(1466,15089670863666976956420),(1467,68725181661213),(1468,563007134804754509),(1469,130307430326404),(1470,6510207008),(1471,468430992672694351),(1472,1765480330611507246),(1473,1148538315999994054),(1474,14966907031),(1475,119859250946199),(1476,1144052860663316671),(1477,53332622442513),(1478,6510329873),(1479,5192928284427686363813846838861864),(1480,9335178535360133865692),(1482,1153060609606852828),(1483,614087781132900660422919422048),(1484,1148544911525945506),(1485,468429892288561160),(1486,1067410293070250052),(1487,1153060607593250989),(1488,9408979023553499766974),(1489,119687567256963715040862274),(1490,609136020532996765652402487430),(1491,495453140528414799),(1492,126455112474729),(1493,141304224088104),(1494,609136625549358380341975875592),(1495,9334921799940239065116),(1496,76473782561666368001245357),(1497,53332488675408),(1498,9003056068993060610221),(1499,6493974569610265034833),(1500,9187550532977523703905),(1501,1099008066954502308),(1502,5192910946315960331030336620912692),(1503,9076770979996407218326),(1504,1148557007496159389),(1505,42540427879315699656208049483268137001),(1506,68010231742057156204273716),(1507,37480722203628425615786021),(1508,262471701406067351385574752260),(1509,9445872506202488479932),(1510,972895731307823239),(1511,3984965149813551693844),(1512,9076843046387410583687),(1513,5704802357),(1514,12952707139),(1515,75566940623003906559590578),(1516,9224493560170953719986),(1517,9003002018649834406021),(1518,9187469459386929922181),(1519,29139205857302),(1520,9187491980684071469264),(1521,1153061707239112879),(1522,549711876332749477534313398420),(1523,9408852909568585629841),(1524,9335065933273747423377),(1526,544759511306622050728527675525),(1527,5839020054),(1528,1153061707440578750),(1529,544974042382540808),(1530,8120721449),(1531,8523368657784919343254),(1532,9445872506201683009693),(1533,77078097838972647616594086),(1534,9445872513898264404125),(1535,9335178530960543547549),(1536,77380587633871627314798765),(1537,9335065929974743187604),(1538,77379554490087314904318097),(1539,139101979811997),(1540,5152341173534926822957440892027030),(1541,1153058409308528856),(1542,9002984002601856114836),(1543,9408960992110882447510),(1544,1153061707239252158),(1545,1076417492459208774),(1546,1153058410180960472),(1547,77379554490089513994952861),(1548,9076798002144061571207),(1549,1121518367436087431),(1550,8560050449808729710601),(1551,1121530463204942039),(1552,604184865318429938479590047876),(1553,9076770979996205637767),(1554,9445746396616225038496),(1555,139104127328388),(1556,2147663889),(1557,1040457422433755271),(1558,9445795942808658911401),(1559,9003002018649833898131),(1560,1153060608197230779),(1561,9445804952206936891567),(1562,6979870728),(1563,9445881521098727366875),(1564,1153061706366836926),(1565,4990022473165680938140083596443780),(1567,9445872495206566863053),(1568,9076798003793396162695),(1569,62871706577752443885592712),(1570,7563957791726800871560),(1571,7181320242),(1572,69825498677277),(1573,9445795942808726134960),(1574,1153051262549876912),(1575,1062977070777794597),(1577,1117020816129425449),(1578,9445881511201579065520),(1579,53332488675360),(1580,609136020754362200886062203014),(1581,5192923324204642566534979530432552),(1582,1107983376009314367),(1583,9076798003793396162710),(1584,1148557008301646017),(1585,125907236135081),(1586,1139536614907412668),(1587,968378385436033174),(1588,140204712960220),(1589,906210194384796718875747663942),(1590,752158319288533062),(1592,5192923327529446928499778981732509),(1593,98967322140813),(1594,9003056068993060544676),(1595,76473560916982665657426068),(1596,991299),(1597,981901280825409620),(1598,8560329674632410701911),(1599,47834460635158),(1600,9408911461862038323398),(1601,131406002446470),(1602,633901773195632528973318488232),(1603,123314344747336099095494722),(1604,2109623158496576760461501847879684),(1605,118478567708927282362253318),(1606,127008962560169),(1607,1139540462862344349),(1608,2150175605558518084890695901233196),(1609,1139547611298848984),(1610,3557007382),(1611,563017029805056045),(1612,8523538514),(1613,106115691282594),(1614,563000534513369133),(1615,468429893161099300),(1616,5192923325413974304604972999508055),(1617,22542136016913),(1618,9445881522748867059900),(1619,9335097462319832539309),(1620,544996034964398118),(1621,490949539357368390),(1622,2150158273189152981948456065581074),(1623,130306356584580),(1624,572025879535558743),(1625,53332488224785),(1626,74357498236005668575559814),(1627,544994935452770340),(1628,633901772789241148365995319316),(1629,9335178538108174475421),(1630,626471412876826121556918173864),(1631,9261364524271848161428),(1632,12080980020),(1633,9445746396616225054880),(1634,20605184100368234344513846969725632540),(1635,6510329936),(1636,4685909891720273322016),(1637,140204713033921),(1638,563017030140862524),(1639,116561924366501),(1640,1139538264174731440),(1641,9445746397715736567953),(1642,14610298719827592028177),(1643,1153060607123431581),(1644,139103590228131),(1645,4464575992129231691817),(1647,125358352932996),(1648,468430988847120391),(1649,9408979023553500029150),(1650,105564995969040),(1651,1139532214645293084),(1652,1153060607526084765),(1653,633901773121805020832730742837),(1654,121510263562405),(1655,9335047913926496157736),(1656,5839044627),(1657,6912925715),(1658,138546988802140),(1659,495453140528414807),(1660,60480052568151),(1662,54432000286740),(1663,51682885648403),(1664,56630687973398),(1665,1148538315932745878),(1666,140203236565190),(1667,1148522370530853014),(1668,68725986533393),(1669,604186376438783949220502716548),(1670,77379554490085665703985309),(1671,9408852905719624155286),(1672,9445746397714998100125),(1673,1139534415213011140),(1674,8523726935),(1675,544991085618315332),(1676,46733271195701),(1677,122609909424262),(1678,53332622811168),(1679,64381498707634834069553192),(1680,262463237744553761983627837444),(1681,1652857348336697348),(1682,47831507533831),(1683,130857387729065),(1684,8412679160296561352741),(1685,72240992499850645983035528),(1686,1071984268623061157),(1687,32038674249289998237229062),(1688,1008926177124515936),(1689,140204444655847),(1690,77378373754336014173970577),(1691,122060287959187),(1692,454892702778335252),(1693,954848888547090453),(1694,116558701961237),(1695,139654687866920),(1696,53332152754205),(1697,9445800424966601416864),(1698,864795044384989340),(1699,1787965337493454852),(1700,8560329705974398263431),(1701,119687567288493311217205314),(1702,68725181423645),(1703,9408965508355497230498),(1704,32039855016569794759639046),(1705,1153061709319880876),(1706,17114325164),(1707,3726656680787848798228),(1708,119688268305299409180672066),(1709,9076870067985174806567),(1710,589329282504707858800415850583),(1711,117661570228361),(1712,46732801130504),(1713,140203236565158),(1714,3837377660034230853640),(1715,1139534415213011077),(1716,1342316552),(1717,1148515773058433174),(1718,53332488618001),(1719,52231030341649),(1720,1476534280),(1721,69825498677328),(1722,77379554481080115716956305),(1723,9445881521099197178046),(1724,136354005262423),(1725,3394583752918373408805),(1726,1107983376008601623),(1727,10773132750418941878293),(1728,468429893160902701),(1729,2150190453584401461496005454520324),(1730,74357424408491479600349390),(1731,8707908163813708046500),(1732,68726725238869),(1733,9445872513899338408149),(1734,55531914207237),(1735,62870046285209169761992837),(1736,126457663250599),(1737,69827377856572),(1738,572010485164728400),(1739,46733808074805),(1740,454896551270432809),(1741,125357278396468),(1742,126457663250575),(1743,633901773380081959710890524832),(1744,139650929770548),(1745,42540427899122740063413242385165639733),(1746,626466879183601028441276063764),(1747,17249050720),(1748,1148557008503029860),(1749,149741855825782718108185127149784916967428),(1750,238715522013962260),(1751,15089733919010300411908),(1752,1153061709118496958),(1753,1639370194458026028),(1754,1153061709118423233),(1755,140204511576257),(1756,15033172020),(1757,1116978477548625973),(1758,4021858608821228085256),(1759,999898081779482676),(1760,633901773380005391369460228258),(1761,1099008066954502340),(1762,6641575533349660557364),(1763,9334935305786890158132),(1764,89618654216292),(1765,1639370194458083389),(1766,125355600846953),(1767,69827377356839),(1768,68726724984883),(1769,1135026966690889852),(1770,1035947774888738918),(1771,5838905373),(1772,17047134334),(1773,981897982156111924),(1774,9003056068993060544681),(1775,1099004218327802025),(1776,1148557005885292701),(1777,1153061707238965410),(1778,981897982156013608),(1779,88859885128367218314510359),(1780,563000534983155748),(1781,1008905279020638229),(1782,77380587606836832525205666),(1783,468430992873914404),(1784,1946337300),(1785,17046683688),(1786,77380661420849020725223623),(1787,633902378470275643323539177662),(1788,1139532215585603741),(1789,9445881513400602067119),(1790,981897982155915292),(1791,73753182891143743202107565),(1792,9445881513402145546409),(1793,1842018981268070406),(1794,1648378493358686271),(1795,468425493705162760),(1796,47833252274185),(1797,490925348289396781),(1798,9445746397716005118112),(1799,9335065933273747808416),(1800,468425493705179204),(1801,69827176546391),(1802,5192928284428645743152508610248866),(1803,32947139568993738032529436),(1804,274855635860932423614562992156),(1805,1946337297),(1806,609136625549358421578226122914),(1807,9150598490336890331256),(1808,9445746396616224669841),(1809,9445795929614452129967),(1810,1139548160047980764),(1811,1139536614974103716),(1812,77380587539285585618550941),(1813,121510263562372),(1814,122602459422802),(1815,6509740040),(1816,1013431426018943123),(1817,1139514621653581852),(1818,1013424827203485712),(1819,9335065933273747398801),(1820,1148557009107083426),(1821,1482915),(1822,140204444541157),(1823,9335065932723052249140),(1824,1044962118283944007),(1825,2535563671855448907461402672087084),(1826,9150566957442246238328),(1827,6912925778),(1828,141304224743544),(1829,9150661540731674001528),(1830,114905944997956),(1831,77380661434358719088795810),(1832,29139474219027),(1833,32989308690452),(1834,37480611401557445557133340),(1835,76473561142190686250369192),(1836,2147647505),(1837,47832312840221),(1838,9445746396615621009568),(1839,54432134520902),(1840,16711680052),(1841,53332153114677),(1842,53329065574417),(1843,2150098844208105591414070947512326),(1844,16711680040),(1845,10804707336),(1846,9335061429123894853728),(1847,8412724196295184293984),(1848,631419546256495266526410383522),(1849,8412526037911579992116),(1850,9445602264933595480097),(1851,106114952101928),(1852,2821306997007684205135728973020338136725749766),(1853,77380587539267994372153506),(1854,3910970979345800421392),(1855,108308875231273),(1856,9445872504002324308144),(1857,74357498236005666696560802),(1858,126456723087465),(1859,76473819464163364680597666),(1860,1139547610292060348),(1861,348491185207624241787542270734241672634409),(1862,42540427918933106160482617329886527656),(1863,633901773121823035230971568224),(1864,7084410015749225414812),(1865,3837386664484639416328),(1866,122608030015634),(1867,138001461330070),(1868,238718270792957957),(1869,89620667342869),(1870,756690505009790997),(1871,9371981909726180876393),(1873,116562259910788),(1875,348491517697194590451075377167460298203298),(1877,126459139006569),(1878,1035926878462746676),(1879,1035953269560516713),(1880,124809201172684),(1881,1026919682362122292),(1882,436900845666435081),(1883,98967321214985),(1884,9335174032859749687509),(1887,1139529467276009619),(1888,16711581748),(1889,16711942240),(1891,9445777927860393476271),(1892,1139532212699037724),(1893,5192923329947298464133599705956509),(1894,1107989973079081011),(1895,4464598510126361813012),(1896,727940178934488086356751859717),(1897,66498779238544706290983045),(1898,9335047913926496059420),(1899,9335065932723455115348),(1900,1139532216055480348),(1901,67405252188283597323616392),(1902,64381941429492603098791988)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755209,get4 s2755209 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755209 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c40d78735107d 0x26546a940b18dc6 0x17742f88611125a 0x1a742c88cb719f2) (w 0xcbe40d8859031e 0x1ef42958e4f12a5 0x216c5378b551af2 0x118442b87f7065e)) (q (w 0x2c435a869d0cfe 0x123c3de8df6865f 0x1fdc595869512a6 0xcbc0588461106a) (w 0x27fc41940b18d3a 0x10b4309887c865f 0x1cd64738cf90ca6 0x20a2197c9b1065d))) (q (q (w 0xcbc13d89b1057a 0xe946d7887c865f 0x1cd41e283530a1e 0x22cc5cb8cdb0bbe) (w 0x39b445e82bd07ba 0x22d44128e6f0e5a 0x1a74361832f10de 0x1f82197c27b0162)) (q (w 0xc3474b8bfd1bae 0x239c0da80fd11e2 0xd4e2828a5714c6 0x37341a982bd117d) (w 0xcbc45888591192 0x2192197c27b0162 0x3cc68543539b42 0x24ac13786dd0cd6)))) (q (q (q (w 0x2062137c2f70cfe 0xaf45de472d83ae 0x20d45c687b904ca 0x9bc6a087d48e6b) (w 0x123c66b880f0966 0x171c34e84610e6a 0xcbc1a985050e5a 0x56409040b18162)) (q (w 0xcbc0588db884df 0x102c26485428163 0x2c46cd88588993 0x6bc41a40b1865e) (w 0x2e3c419432f86a6 0xdcc72643539036 0xc142db872d9b82 0x29447468829068e))) (q (q (w 0x1adc17d82f71cae 0x2e5449786690cd6 0x1cd63f885fb0cfe 0x141439a84b31415) (w 0x206c5fc87d106a6 0xc121a9c0b10bf6 0x234c74f83470e5a 0xbec17b8e5714a2)) (q (w 0x205c334866b0d6e 0x247c6348b95125e 0x15ac33f85710d86 0x12cc62b472d8bf6) (w 0x35e43eb487d8e5a 0x1fb2478c69d0faf 0x1cb427988f102b6 0x4e2197c32f10fa))))) (q (q (q (q (w 0x6bc49687f712ee 0x17ec6ec827b0cfe 0x1cb426e84ef065e 0xcbe1938642835f) (w 0x100c20c81610a81 0x298a0b0cbf9065e 0x58442d8a5700f2 0x9ec6758e57060a)) (q (w 0x19842fd89630cfe 0x184449786b70cd6 0x1aa4374830d0dca 0x1e60d78505172a) (w 0xd1c321887f1c99 0x395c3f98a5116b6 0x17ec33f82f705f6 0x1ae43358669125e))) (q (q (w 0x10443dd4161972a 0x1504201864304aa 0x20d466b89091226 0x184403c81610fee) (w 0x17ec5ca86a90dca 0x3b5203cc1af0a0a 0x5862798dc102ca 0x13cc0b0815b0f9d)) (q (w 0x1f3c0b387b482c3 0x39ec00a800b0022 0x1b94308864304ca 0x17ec0b08a690d52) (w 0x13cc48984f30a0a 0x1fcc6e08dda82c3 0x100c0b0416785ee 0x1e4259853f0a76)))) (q (q (q (w 0xb9a03cc1af0a0a 0x24bc33482fb05ee 0x1e20b0c5fb172a 0x1e605883530b96) (w 0x19fc51b829308b9 0x2c41528ca0835f 0x95410240b180f2 0x1e4058885684ab)) (q (w 0x2c65898e3280f3 0x2f22149c67f0b05 0x1504664896d155a 0x42a197cab51a3a) (w 0x1352084c8890212 0x594197410b8f1e 0x1444085432f8a0a 0x347429f85411992))) (q (q (w 0x217419785050ae2 0x1c443618b1f0f02 0xcbe0af853100f2 0x2ab21a9c0630201) (w 0x18c30644d580c6 0x160e22188dc80c7 0x1b92396c6110c81 0x1bfc46e478f9c0a)) (q (w 0x12e429f47cf90ba 0x37e06f893c90fb 0x30b2375c3110dd5 0x33e446548898e22) (w 0x8c45c048f18bc6 0x23c467c86c10ec2 0xe5c00f83588d83 0x33439448f18736)))))) (q (q (q (q (q (w 0xa9c197491f81b2 0x1a7437d87d692db 0x33123ebc32f1982 0x375c28886e106f2) (w 0x160c2a0853f1a3a 0x1f5c36185710672 0x20d4155832e8faf 0xaac42d47d78fae)) (q (w 0xcbe3eb82bd065e 0x1d5630681950ea9 0xcba3ebcacf10b9 0xcbe0af896d0a0e) (w 0x25b61e683c90b09 0x25de42d85b910b1 0x16124cac5c510b1 0xc140068013068a))) (q (q (w 0x1ef461f83f5002e 0x98438888890c7e 0x3b1a51bc5fb0cfe 0x234a52bc909049e) (w 0x1fbc41a4aad8b7e 0x1cd440d4ae590b2 0x279e1b989e68e6b 0x1e61978da700f1)) (q (w 0x1c3c40d8c5b1031 0x1fcc5ad8bbc961b 0x2c5c3f787f8962f 0x2b92175c70f05d6) (w 0x2f0c58b47f98e1e 0x1fe417586db0d72 0x1c3c272869d0cfe 0xbae03c8ba9161a)))) (q (q (q (w 0xc1420a8da302cd 0x2fe417d8a5106b6 0x31942fd870f0cfe 0x389435b866b0cd2) (w 0x3a2c41a416789ca 0xbac712866b02ce 0x1e438784e5161a 0x58c67247f99752)) (q (w 0x100c3088a150c8a 0x1b41cd8cf90192 0x1f54551875906e6 0xa9442c881b0daa) (w 0x242466b869d0bba 0x1fe4272870f1c76 0x39fa572cba900f2 0x1cd433581af06e6))) (q (q (w 0x2b942fd8c651c4a 0x1e438784e50ff2 0x59c17541af9752 0xa9403c81af10b6) (w 0x399a0b3c1af10b6 0x4043b941af81aa 0xcbc155885685d7 0xaac0b3473582ce)) (q (w 0x70418388788ff3 0xa9c3fb832f1b4e 0x7063fc873502ce 0xe62183c065167d) (w 0x10bc67f4735804a 0xdcc67987448ff3 0x139431d8e248e8b 0x3a3a31dc70f19b2))))) (q (q (q (q (w 0x369c13088891896 0xcbc42b85d90bf6 0x59e0b381c10c76 0x28120e0c10504dd) (w 0xaf40b3426f8626 0xc4c15380788627 0x1b54551875880f3 0x2424152881b10b2)) (q (w 0xc4c03c84e50e1e 0x5fc15f87f6865f 0x1c3c18984e5065e 0x1cec3ea42bf80f2) (w 0xc4c3878cd7054a 0xafe15f80c900f2 0x7f610081fd1211 0xafe18982a7057d))) (q (q (w 0x792189c2b10fed 0x10544a88d5f0516 0x242452b81e90c3e 0xc040fe89db0baa) (w 0x19842d641e98e1e 0x7a430f86db0cb6 0x171440341e99212 0x7f44ed81e9065f)) (q (w 0x1c3c6e682bd0602 0x13940b3867f08c2 0x7a615f85b700f2 0x7a40b3867f1979) (w 0x1b40e041fd89ca 0xa4c17b8b131036 0x1e40fe81e909ca 0x75a149c0790e1e)))) (q (q (q (w 0x7f414980c9169e 0x7a403c863b00f2 0x75e3848e4880f3 0x20ba0f4c2ad10b5) (w 0xa4e03c81fd93a2 0xa4a15fcec31171 0xa4e03c82bf1362 0x34c080887d0749)) (q (w 0xc063f788c4857f 0x20bc24483291035 0xc0231dc70f00f2 0xc062e1870f00f2) (w 0x170c38787ef0d4d 0xc06149863b0602 0x1c2c244832910b5 0xa4c03c8301119e))) (q (q (w 0x122419488348603 0xa4c18088490e16 0xafc091429380f2 0x1504202840b0242) (w 0x1fa403681650a0e 0x22e444188d5105e 0xaa41498cd700f2 0x26c441742bf8526)) (q (w 0x1e415f87091172 0xc061528860857f 0x3ae231dc0790526 0xacc14686650c72) (w 0xa4c66b863b0912 0xafc38782bf09ca 0xc02149c2bd051b 0xaf2149c29300f2))))))) (q (q (q (q (q (q (w 0xaa415e42b384f6 0x812149c28d0526 0x1af459485ab1346 0x2e646bb86690d76) (w 0xafe18c87050c36 0xc0655085cb1055 0x2c0a31cc16d0ab5 0x173431dc8c1031e)) (q (w 0x1a6c405885d057e 0x199645388dd1196 0x25ca353c2a91089 0x327a36acd330ba6) (w 0x230239dc18f0b92 0x121444b873b1c7a 0x1794157882b0daa 0x1a9e45386a711ba))) (q (q (w 0x21143328a9f1055 0x23042b383011632 0x237446586a711aa 0x202c2ea82be8603) (w 0x232c45388dd0d36 0x1996332882b10ba 0x232c35385c511a9 0x2c6442243018602)) (q (w 0xc0618086650d4f 0x4c00680170f11 0x1b5614089cc8ccb 0x19523acc1571301) (w 0x33413e80050ef6 0x91c3ac81230c1a 0x20ac03686d503ba 0xe8c42e83190556)))) (q (q (q (w 0x179c36582d310f6 0x16fc2cc83770bc2 0x1d9426185e50bc6 0x237438688d511b2) (w 0x24d21d1c6a70602 0x28542598cb701ba 0x2114415853f0daa 0x1f5c15282ab09f6)) (q (w 0x1784169885d0f9e 0x1c3446a83a30d6a 0x29a236ac30111ba 0x20ac39188c11456) (w 0x1f3c15282ab108a 0x1ad440585e110ba 0x1a6c2df86d511ba 0x229c38688d50746))) (q (q (w 0x225a1d1c15f0602 0x3f4241806d1ac2 0x16641b58d0f08ee 0x2114415866b0b82) (w 0xa941558a4d11aa 0x1a6c2f285e3055a 0x1cec46046d58a46 0x22d436a885c8e47)) (q (w 0x10cc24184768dab 0x229c1d186d48e77 0x2112180c30111ba 0x120c4a243a38e46) (w 0x35444b87e50866 0x1f9236ac0c901ba 0x23042fd885f02b2 0x1b436a81231d9e))))) (q (q (q (q (w 0xa9415588451056 0x229c391c85d0bc2 0x175c1d1882a8eb3 0x1794157896f0552) (w 0x1d663ac88d48747 0x13942a788970746 0x1c8c46a43a3914e 0x229c1d18555090e)) (q (w 0x1d621d1c4150e1e 0x1c3c1d18a5d090e 0x18742da43a3914e 0x23040e1856706fe) (w 0x16fc2e2882b1196 0x2a322a7c69b0b96 0x1c6460b47238c3a 0x133c3f2885d0eb3))) (q (q (w 0x166446547658966 0x225c39d836b06fe 0x17942f18cf50eca 0x153c20a88d90d36) (w 0x1d9632e84768a9f 0x1c542aa84b30d91 0x23642f385e1082a 0xe8c2a788d5090e)) (q (w 0x2bd21d1c8a70602 0x20ac2c5806d0b96 0x168c46581c30b4a 0x197433982a3036a) (w 0x178c23c847b06d6 0x5222a7c69b0bca 0x217408e816f0192 0x43c3c48151010e)))) (q (q (q (w 0xd7c3c4408781fa 0x19bc151854f00aa 0x1a6c043847b0ce6 0x151a02ac30d1a6e) (w 0x54442e811d054a 0xbcc415408781fa 0x23042d188cb0386 0x19941518055036a)) (q (w 0x11ec62f836b0ce6 0x133c3f2808708f2 0x33d45b582d30966 0x1784548830d0d96) (w 0x1a6c2f285e30bce 0x15646c870d11aa 0x20ac2d381510885 0x2a42043c85d0556))) (q (q (w 0x299407e80870bc6 0x236434d8055112e 0x21e0a8898c80ab 0x2dac35382f381ba) (w 0x236418085e31522 0xc0402a8483112e 0x160a02ac3a3114e 0x211436a86e7010e)) (q (w 0x1b8c2f185e71632 0x15602a88a70602 0xc0402a84fb0885 0x1b8c286858280ab) (w 0x178c21e43a3916a 0x1541d1443d8bca 0x3744e543018602 0x110e4b584488747)))))) (q (q (q (q (q (w 0x6aa227c709089d 0xf8472f45478bfe 0x4ec097454f96fe 0x2c3a2d1c0bf058a) (w 0x228c2d2c34f0b76 0x389431b896f114a 0x19dc36b85f11926 0x223a2f2c6b709b2)) (q (w 0x179431b896f0f7a 0x1adc26c86770dae 0x806100812e8bcb 0x4bc23c800f070d) (w 0xe1a2f3c2c50b46 0x195c6c246659832 0x1c722f3c5e70db6 0x19ce3e0883d00d2))) (q (q (w 0x16bc59481810409 0x18c423b8c19070e 0x1b7432b86030c6e 0x4ac09d865b0db6) (w 0x15641d8843912ba 0x4ee26c86b70aaa 0x24fc09d85710ce5 0x1adc2ac815702e6)) (q (w 0x16be26c85550842 0x18dc318829d0b59 0x317c2d1865b0dba 0x10e44ae85e70d2e) (w 0x5bc2aa86b70762 0x2b222d1c4d90ab2 0x1f0445180690b8a 0x389421085af0b46)))) (q (q (q (w 0x13642aa84030d6e 0x168c0b945af8ae2 0x13642aa85590842 0x1794455413b8276) (w 0x15c426c85550276 0x41461445a38b5e 0x16be3de87bf111e 0x1796429807910a9)) (q (w 0x55c2aa84210b5d 0x4ec2d184d90ab2 0x4845af839a8277 0x3fc08187288b47) (w 0x179e30685af874a 0x168c203840d0242 0x219c44b848d00d2 0x4ec249869d02ba))) (q (q (w 0x1adc26c893f1076 0x214a206c4ad0f7e 0x1974256c6db05fa 0x1adc26c840d0962) (w 0x103432b84ac881b 0x136471b86b709b2 0x10345ca8900881b 0x1792206c6b709b2)) (q (w 0x1adc206848317fa 0x3894451440d8276 0x19ce07e811e895b 0x2102353cdd70fb5) (w 0x19d236ac99d179e 0x1eea386c183030a 0x1b473b47cf82ba 0x5643f2c1230faf))))) (q (q (q (q (w 0x5410047ef8fa6 0x201e02c82a28403 0xec1da810f1581 0x1b6c33e8363035a) (w 0xb2416282cd011e 0x1adc1d5812f03ee 0xee10084390d36 0x11664d80450409)) (q (w 0x114047c2fb173d 0x4b40618481070e 0x1d401d800f017e 0x1dc10082ab0077) (w 0x24ac1d8817102de 0x1adc34d895d09b2 0x147409d84830872 0xec401d40758e26))) (q (q (w 0x24ac03b84390d36 0x120c4ae8be90d6e 0xaac28e84d90276 0x326c199403b8e26) (w 0x217c0958b5b0c06 0x1c4c4ae803b05fa 0x52471b808c8077 0x2c07c820105fa)) (q (w 0xeac01d81f5002a 0x257435b84d91256 0x1c4c28e813b0906 0x15c441e403b80ea) (w 0x15c449940759076 0x1a9c03a40779156 0x36d205fc57100f2 0x15c43c940c38a3e)))) (q (q (q (w 0x2c008880100f2 0xb4c73c412d802a 0x32e4451867d0db6 0x21ac400812300ba) (w 0x4be495883d01aa 0x4ba0d6c5c70959 0xab445581ad02b2 0x208c35b805509b2)) (q (w 0x1f7401d87130556 0x36ec424412f8076 0x1c4c097892b055a 0x4bc05f86b709b2) (w 0x1adc01d84d91256 0x3b3c411412f8e26 0x15c445182ab01ba 0x1dc49580750be2))) (q (q (w 0xbf436d867d1976 0x217c35b8bfd09b2 0x6b6389803b025e 0x2bc441080c90fb1) (w 0x12ac15e82ab0286 0x6b4206888f1126 0x17c403a867d00ee 0x217c0b78bfd0db6)) (q (w 0xec0978cbb05fa 0x1c4c35b84d91256 0x17c442f87da8077 0x63c65c8cb701aa) (w 0x24ac15e8075112a 0x1e42e384610e26 0x118413d80be80ef 0x3b0403c8848825f)))))))) (q (q (q (q (q (q (q (w 0xab444d41ad9076 0x1dc276812e8403 0xa3441088930402 0xaac15282bd035a) (w 0x29a42fd8ac280ef 0x2e5403b8ed70e26 0x1dc6c5871300ee 0x367c18240778e26)) (q (w 0xbec3698a51064e 0x19a432c82ab0076 0x19ac2728713054a 0x2fa162c4e518ca) (w 0xb1410085fb10be 0x1de03b8461054a 0x32dc2f8885f025d 0x224c44a8201031e))) (q (q (w 0x6b415e82ab1042 0xaf41468077054a 0x1de1558077054a 0x1ffc03c82ad1021) (w 0x1fa472d81ac825f 0x4bc03b815702de 0x6b615282ad00f2 0xa9423080bf0401)) (q (w 0x6b4097807702de 0x359c07a8c0280ef 0xee205fc4330906 0xbf40b783d31986) (w 0x120c68980bf09ca 0x1c4c00a88010ffe 0x1c4c2418328817f 0x35412887dc825f)))) (q (q (q (w 0x32e40d6c67f0192 0x208c45188ab0b8e 0x1c4c272812f107a 0x1484707412f855a) (w 0x5241ec8c7b04a3 0x1f6c17e885f02de 0x1c4c65c80c901aa 0x772146c8930b8e)) (q (w 0x63c03682970452 0x1da43cb8725052f 0x9ac2bc83c501aa 0x3b3c69c8dad0ca2) (w 0x284406a85c7031e 0x224c41d889b051a 0xab4097888f1042 0xa9405f80550d86))) (q (q (w 0x48a097c03b00ee 0x284406a828d82b2 0x5bc69d8122858b 0x11444a42cd82ae) (w 0x47c73380fd158a 0x2d0406a82270ca2 0x1f6c16982fb1516 0x258c42f86dd0d72)) (q (w 0x94463d86070dae 0x172c03682c5059a 0x219c33e803b0e26 0x80434d883b1042) (w 0xa9405f8055111e 0x116097803b00ee 0x148439d8d371875 0x10cc2418d6709ea))))) (q (q (q (q (w 0x250c71442018d36 0x5743ee87c105fa 0x19f4389812302b2 0xb360ab8122858b) (w 0x20f40d684e5058a 0x1b4389803b0402 0x1c4c01d82011046 0xa9405f812f008a)) (q (w 0x11615580770076 0x20f203bc34f161d 0x2fe2b880dd054a 0x4be1938b4704b1) (w 0x2fc1558a151045 0x1f720d6c0450ae2 0x1142b8885f02b2 0x17ec45141ad835a))) (q (q (w 0x20f415588231d9e 0x6b405f85f1054a 0x1f0205fc0450ae2 0xab445541ad82ba) (w 0x1142b880bf0403 0x13b42d987e8817f 0x24ba12cc0dd00ce 0x32e4462828505a6)) (q (w 0x3692162c71301ba 0x32e446282c50ca6 0x212412c871301ba 0x1f2402282ad054a) (w 0x37465c4259855a 0x3a5c1208642858b 0x4bc36b8a8b0646 0x231433e86070dba)))) (q (q (q (w 0x14842388839058a 0x114389855b0abe 0x212401d8e1f02e2 0xab44088259054a) (w 0x1b438e412f817e 0x13b43f481590483 0x1141528849025e 0xab4155882f055a)) (q (w 0x1c4c1528c84825f 0x11422085c3119e 0xab4155882f025e 0xaac417812f1662) (w 0x35c146412f855a 0x26f422642598fc2 0xb146ab899c858b 0x1b412c42c5937a))) (q (q (w 0x2a9c4134259858a 0x11415282590fa2 0x96627684b30556 0xa944de8cb90fdd) (w 0x4bc0228dcd04b2 0xa32162c7130556 0xb143f0828d80da 0xb1602282a5137a)) (q (w 0x1b7422585f10e55 0xd3c17dcd9705a6 0xc8e6e68819104e 0x11438989bd058a) (w 0xaac12c82a5025e 0x9444a681ec858b 0xb1417e816f0076 0xca638980bf04b2)))))) (q (q (q (q (q (w 0xc8c1948cb90da9 0x4bc6e680450e26 0x17c41558259054a 0x376a097c2c510be) (w 0x5241ec825101ba 0x217c0b7812f0192 0x96415282c505fa 0x4be05f80450076)) (q (w 0x3e40f58b870285 0xee400b800d1936 0x11415284410076 0x217c304860702de) (w 0x1c4c17e86db0d72 0xbc04641eb8cfa 0x12045c381450286 0x14842ad841707e2))) (q (q (w 0x182433586b903d6 0x217c0b786db0c0e 0x1a6c01d871305fa 0x48a017c67d017e) (w 0x5c40ab808d93fa 0x365c1a38a24817f 0x5162fd86dd05a6 0xa940178713137a)) (q (w 0x26f43f78045025e 0x11409782a5005e 0x13b44de87ee805f 0x7ae02282a5005e) (w 0xa1439c82db0331 0xd2432984290efa 0x271c226844906a2 0x37943e8881d07ba)))) (q (q (q (w 0x13a40f58a1504a3 0x12cc01d80550ad6 0xa9401784ed137a 0x1142b882ab025e) (w 0x37f41ee8d5084b3 0x10a412c81590206 0x2bac2268449016e 0x15ac02a803b04a2)) (q (w 0x13b44de84e90966 0xaac09782a5005e 0xbe0f580450ae2 0x35c201dc2a51379) (w 0x1a4c671404580ce 0xfc4009838680ab 0x4be20d8dda816f 0x4ea0f5c5211809))) (q (q (w 0x195c3b2413b8a3a 0x189c1bf8c8084a3 0x43c086833e84b3 0x341468d86f2858b) (w 0x390423243238e06 0x7408e432996d6 0x148c50743638242 0x5c4053440d8d26)) (q (w 0x341402c8d62895b 0x104021859e89eb 0x24ea148c2910242 0x31a303c68701e2) (w 0x182621d8277021a 0x189e1a0834308ed 0x2242353c17b10a9 0x17b2369c57100f2))))) (q (q (q (q (w 0x20ec4ce88191d66 0x6040c285b08dab 0x14a42938dda8e27 0x20f403c80748e57) (w 0x1d9638a8c1480eb 0x1c323b4c5fb140d 0x32d23f7c4330cfe 0x202e0c281810022)) (q (w 0x134a42fc3c31c21 0x1ad43f74879878e 0x15629180548fdf 0x21ee0c2817f1b0d) (w 0x21f65bf836f072d 0x1c323f7c6930fdd 0x29a2386c6a90d26 0x29ea480c6b50df6))) (q (q (w 0x292495c18502fe 0xf9449c49338132 0x34606880e2926b 0x1cea071c42b0891) (w 0xe1c240493b870e 0x1bcc3358621127f 0xe1a4a1c6930de2 0x27a4224494587e2)) (q (w 0x6140bf8a2692c7 0x25ae06e88d6830b 0x37474d8c770fe5 0x26060bf81830192) (w 0x3744c086810fe5 0x26362918a649303 0x268e28e84d70ab1 0x24ee1d8851d1275)))) (q (q (q (w 0xe12303c4e70c0d 0x135c1dc49cb9cba 0xc6437949db89c6 0x148c1c383f913d3) (w 0x1b42314a058e0e 0xaac186878b11d2 0x60c0c0869b0546 0x118e00580150022)) (q (w 0x281e06780db0e4d 0x283e241868308b5 0x1b32508c06d1ac1 0x147460c4135826a) (w 0x1af47538c80944b 0x186c2ea86690d76 0x48a513c70314de 0x35d20ffc12103fe))) (q (q (w 0x1b2a528c7190842 0x295e170824b1b7a 0x17342b386630b61 0x1c7e066871e94f7) (w 0x3662546c3f90c81 0x237c2234a9f92d2 0x19402f874491bf 0x102c26385428e8b)) (q (w 0x2a8e1bf87229543 0x319a2c0c58108b5 0x288c0e182050596 0x1a5c0868b2904ee) (w 0x12841fb83049447 0x1a5c2198b6908fa 0x2b0e34d8a649583 0x2b522f5c5eb0731))))))) (q (q (q (q (q (q (w 0x482564c72100be 0x22f256ac05f008e 0x1b42d14ae582be 0x2bd60368e2e95e3) (w 0x2c0e27884df0019 0x290634b837f1481 0x32ca586c16517bd 0x135c5f24b1382d2)) (q (w 0x11ea58bc4330a3a 0x2c661d383ab0a5a 0x309258fc2ab0641 0x21a44194b3189c6) (w 0x2d062b38850967f 0x2d1e06a82df0511 0x20ca5a7c0671ad1 0x172c3974b5f8b96))) (q (q (w 0x504237814896d3 0x2e061de835888df 0x2f825c3c51d18bd 0x3ac22c4b8f882a) (w 0x12c25c9c687086e 0x2e1c28e80bb0cc2 0xa2205dc433162e 0x2012258c20b0412)) (q (w 0x2ec07a4b978e06 0x120c22c8bdb1246 0x2ee21c868309ae 0x150a5dec5a71031) (w 0x191a5e1c4c301ce 0x376a5e7c5fd0bb2 0x2f8625083f30796 0x2fb25f2c4d71bb5)))) (q (q (q (w 0x2625f4c3ab09d6 0x1b45544beb848a 0x282e50587d29553 0x3d25f6c41f1d01) (w 0x248c5a24c05800e 0x30b6286884c982f 0x297471f8c251bb5 0x10540974c258276)) (q (w 0x30ee0ae87b8825f 0x156261ec4eb1bb5 0x2f1652e8d11178a 0x15642af851d025d) (w 0x312c28e8c3c9897 0x30f60b78a5d178a 0x2f92628c9ff1085 0x120c6258a5d1662))) (q (q (w 0x2dac0a9804497cb 0x2064017884b1522 0x1c645f281710f72 0x1c6427281609897) (w 0x12fc52a4c578d06 0x2d6c36482b909a2 0x18f43228a570be2 0x212c3558c4b0c22)) (q (w 0x1ee4097806718ae 0x1f4c5f281710176 0x20dc3f98483187a 0x2ee38c88190b82) (w 0x295439288b71521 0x10a46d983c50f2e 0x113456f82e10c9e 0x133c4b18a3b0d92))))) (q (q (q (q (w 0x211441b87d3137a 0x91c74944bf8d56 0xaec109833305c6 0xc3436686c905a6) (w 0x1ee42228d6e89a3 0x156c20184210bda 0x2dac27d84d10966 0x1aac38c88451522)) (q (w 0x134640c806d0b82 0x1b450a814d023d 0xddc1cc4a579032 0x11162228e03187b) (w 0x295c625c14f11d1 0xe942228a15023e 0x211441b84bb099a 0x111640c806d0b82))) (q (q (w 0x18fc17182b916b5 0x1b3436485f10426 0x184430a8613088a 0x12fc099816f09a2) (w 0x1aac38c88450fe6 0x20ec2b588190b82 0x210c628883d0176 0x191a05dc2ad1092)) (q (w 0x38fc20a8dc11cf6 0x212c48b867d02c2 0x1fcc2b587190176 0x134c1878e428177) (w 0x89c18583e50266 0x124c5488b6b1236 0x105409786110c5a 0x17cc2fa86470c7e)))) (q (q (q (w 0xb4c36686cb0be2 0x14c43718845106e 0x586421884b0d56 0x5bc3dc89bd1945) (w 0x1da171c15702e2 0x2a44308863f0be2 0x1c641718333061a 0x310449d430b8b82)) (q (w 0x1116241812f0a92 0x18443648a5916d5 0x111432386450be2 0x20ec2418be50d36) (w 0x1c6442081610616 0x20f4017884b0d56 0x20642e080bb18a2 0x58615688491086))) (q (q (w 0xa8c3a88a070ce5 0x6d40db81b90316 0x9d403381db03ba 0x20dc3f9869b1936) (w 0x210c40c85c1108a 0xcb45f2883b0572 0x99412d8b5b0f72 0x1fcc38c8161048e)) (q (w 0x2ec4208c51107a 0x2f3205dc2ad1092 0x293c19941618706 0xc2e15688488317) (w 0xb3c33a84af047d 0x2dac5338464888b 0xafc42684af8a32 0x16dc21387f30d32)))))) (q (q (q (q (q (w 0x210c2b385711096 0x73c0bd8e730b82 0xdac68144bf8616 0x14f65bf853c89a3) (w 0x12cc02e864f154a 0x1b743e981231406 0x6c3008c070076 0x57c5828b231096)) (q (w 0x148c395883f0776 0x1a4c3f9884509f6 0xc2c2e084bf107a 0x1df200dc84d0632) (w 0x2b641f0850115ae 0xb4c19981571646 0x211441b84c30d9a 0xf446ff85dc8077))) (q (q (w 0x156c199805d8c8e 0xec41f82e30836 0x18846ed83bb0c0a 0x196433486a90d76) (w 0x378c6da8dbf0de6 0x21343f983190036 0xc2c421869d039e 0x96c00d8b3a8077)) (q (w 0x1a4c3f988430076 0x6e25f883d109a 0x1f4c6038b231095 0x1cac41f815f1552) (w 0x20f442684fb0a46 0x6c30d89e9097e 0x54c5b5401b909a 0x2a2c73d403b9522)))) (q (q (q (w 0x9e406342e384a6 0x11ec2548674818f 0x19d205ec0b9017a 0x116c2528ac10182) (w 0x1a0c21980bd08b2 0x2a8a05ec5670d2e 0x17f46e140c18d2e 0x7dc58f4279860a)) (q (w 0x2ca413b8a230546 0x1b8c34b87f30386 0x1a0c6a481a10f62 0x6843d8810d0ace) (w 0x172c40c85b71a92 0x12a654c8ead0ace 0x213225fc9e11ce1 0x1ec46ee84bf0952))) (q (q (w 0x1a0c40c8d490342 0x2a642e586970ace 0x16dc21987f31d5a 0x12fe00480bc8953) (w 0x35240d08a230f61 0x159c34185cd1bba 0x2eb45b541a18fe6 0x1b4241883f0a1a)) (q (w 0x162c6ed8347097e 0xb9c0d585fd122e 0x1a0c2b584a90fe6 0x173406085670d2e) (w 0x152600481a11032 0x774569822b1271 0x57c2868b730bd2 0x12fc0368483107e))))) (q (q (q (q (w 0xd1c18281870926 0x81c2ff85851776 0x1fcc42288370a92 0x3042b386830952) (w 0x12fe0d088190b9a 0x1b40ec89df0731 0x371468281b506d6 0x159c2c8856b109a)) (q (w 0xd422e45498b9a 0x17fc4e781ab0966 0x370c2c5884b0be2 0x1644341856b1b8e) (w 0x29ca01ac5cd0ace 0x1ec4339c3830396 0x12fc219803506c2 0x1a0c0d088190a92))) (q (q (w 0x57c39840358952 0x2e0c62083868343 0x15263f982c4897f 0x5f4104822b1a41) (w 0x11e2115c1d903b6 0x12a41cc836b0a92 0x2faa23cc06d068e 0x17c39045498802)) (q (w 0x2f8457e473180ca 0x100c29d8c2d07ea 0x309248bc83f0966 0x1d42a8854d0aa6) (w 0x12cc2018d7293bf 0x280e4ef89e1907e 0x280c4268693122d 0x150a48bc07513be)))) (q (q (q (w 0x1f4c259840302b6 0x20fc1e58ddb09c2 0x26fa48bc9171c7e 0x20fc0af883f0966) (w 0x341427a8384937f 0x280e7568a9913bf 0x26f40b180690235 0x1ee409784db0fa6)) (q (w 0x20ec41e89bf0842 0x1f4c07e8e1a8237 0x1a5c0978bc518be 0x3ab421087b90236) (w 0x26fc2a8854d0aa6 0x135c097411b97c2 0x349a511c11b137f 0x20641e58ddb07ea))) (q (q (w 0x295e54c8ead0b96 0xec45018d951099 0x20fc259840314ae 0x46c254883d1446) (w 0x280e34a8b3a8237 0x288e1b580690735 0x5ec41e869708ee 0x1ee426b84a31076)) (q (w 0x100c2a68421025e 0x29ba52bc11b17c2 0x57c2a14a598e0a 0x278652b89e094cf) (w 0x27844268a591069 0xf2c52b84f7094a 0x1f4a252cbe1122e 0x1ee227bc4df02ca))))))))) (q (q (q (q (q (q (q (q (w 0x12cc20184191ada 0x150a48bca57107e 0x129448b8ddb09ee 0x20fc1e584b30806) (w 0x100c53344a594ae 0xdbc6a844f78966 0x11341cd842b06ee 0x20ec4de80690892)) (q (w 0x2f945e287b90926 0x15342a98421025e 0x211427b883f0aa2 0x46c5f084b30806) (w 0x23da252c4a51086 0x2ecc41f44f791fe 0x20ec2598403137e 0x46c252883d02f6))) (q (q (w 0x46c76088488237 0xfd41f884f68237 0x12142198476894b 0x18bc36d44778d1a) (w 0x1c4417144f78dbe 0x1536286883e85c7 0x16622a8c50d198d 0x1a4c57e455386d6)) (q (w 0x23de51f844a8db7 0x34d248bc0fb1ae5 0x14a436d49bf84ca 0x173406046db8c42) (w 0x1e3e3c786e88183 0x101437283e7072d 0x14e409049e18a12 0x10c1be4a578092)))) (q (q (q (w 0x14cc533c397073a 0x1ddc3d186170dca 0x2a8e4f0877d0ec2 0x2b0628484050a75) (w 0xaec3648e1916d5 0x2b6635588e9122a 0x2bf62ae811b0ab1 0x111e06d8aa5088d)) (q (w 0x190432387050c59 0x2c7e3498b3a960b 0x1a4c58f8a2b0ff9 0x7fc04a47fd8e22) (w 0x3424034803d106e 0xe0c5fb4b738882 0x172c615881896ff 0x20d254ccead1532))) (q (q (w 0x151251bc5d9146e 0x2eb62868b838e42 0x1aac5b5896706f9 0x34c0128cc50732) (w 0x2b43bd874f0e52 0xe9409181211c06 0x1d3e3be87770ec6 0xf442288370fae)) (q (w 0x24dc765476395a6 0x212c186816b0e22 0x12dc25a89590fa6 0x57c3f987630972) (w 0x101441a84b30a1a 0x57c68e853f1532 0x15442868b8d0f72 0x24dc6f644b988c2))))) (q (q (q (q (w 0x1314265884b0e22 0x203a3b1c4b30fe6 0x1c6444c477b8986 0xdac1cc47d784ca) (w 0x115c32b834708fa 0x2bf244cc43308b2 0x24e254cc5230e0e 0x3bc76e4bb38a02)) (q (w 0x2d4405c8340978b 0x282a23bc4771836 0x1d2a505c4b309e2 0x2f862598b5189f6) (w 0x14845f5c4e31bb5 0x12862508be1107e 0x22646c881c31d6d 0xc34162847d18ce))) (q (q (w 0x14846ed835d11d2 0x13ec25487f30a3a 0x212c32f865708ae 0x10cc25084590cfe) (w 0x15ea44ccec11092 0x17d4365820f841e 0x23ec59384b71272 0x8cc0af830f0a7e)) (q (w 0x226441f88e916d6 0xd1c42588410d56 0x116422b867f0d06 0x211441b84fb0942) (w 0x3b0442484a90866 0x17d45878aa28943 0x2c9c29f84b71272 0x23a447d8311061e)))) (q (q (q (w 0xd1c42588410d56 0x116422b867f0d06 0x10cc2308845106e 0x143476088490952) (w 0x28dc425489982be 0x18442868b6a91f7 0x20fc13185d90c82 0x1ee447d89cf0be2)) (q (w 0xd8423c80951032 0xd1c76088490952 0x11e641f811b0966 0x276405482651069) (w 0xd9c3dc802d0066 0x46c23c8347012a 0x128441f84a90966 0x20fc44c8ec11092))) (q (q (w 0x22660b28ad888f3 0x12cc3a5c50d0e95 0x20fc23c845711f7 0xd841628ac288f3) (w 0x10cc25087f3141e 0x24e445b86e693b3 0x21042b185f314aa 0x1aac422883713b2)) (q (w 0x12a42198c031096 0x190a4eccec11092 0x184438c8be5065a 0x17c44ec851316d6) (w 0xb641708835139e 0x1f4c601884b122a 0x10cc520884307ba 0x46c27384d71bb6)))))) (q (q (q (q (q (w 0x20d208dc4790966 0x100c3dc855702e2 0xdac1cc839700d2 0x116422b8251068e) (w 0x12a421984790236 0x46e2508ec11092 0x1fcc22b835d0589 0x3034250865708f6)) (q (w 0x282a196c4330236 0xcb4271883f0a1a 0x226429f411b8236 0x10cc34d8b18865b) (w 0x1f9441a44798dc6 0x46c064815908f7 0x1f9638c8b308943 0x11e441a889982de))) (q (q (w 0x20d223cc4a10fa6 0x55c08e49d98fca 0x11e407e80c913b2 0x132c19649d98236) (w 0x20fc0af811c9417 0x32423c80fd13b2 0x12e45e244798236 0x276676088490236)) (q (w 0xf5a51bc00f1809 0x46c064811d01fa 0xf5e4ec87d302ca 0x13ec07f80651705) (w 0x474091803f07ae 0x20dc4ec87d302ca 0xfe08d80c9108a 0xf5e28e85211bb5)))) (q (q (q (w 0x55c08e80fd1585 0x38d24ecc4e70aae 0x2764201839d00d2 0x306432b8455068e) (w 0x12843e984e7178a 0x11e401f883f07ae 0x2124254811b0192 0x20d201fc4331d82)) (q (w 0x57c23d411b9cee 0x11e601f8483107e 0x3f40af85a70235 0x11ee0b48c288237) (w 0xfc241811b107d 0x100c0498d8e8237 0x12e42a881550f62 0x2ac3e9805b0a1a))) (q (q (w 0x110441b8813015e 0x57c1b1812100be 0x120c41f847b0f72 0x11e401f84851092) (w 0x24c0b588348127 0x20fc23d87b90fa6 0x2eb2049c03f0906 0x48402f80930196)) (q (w 0x211441b815f06c6 0xfc241883f08f2 0xfc241854c8127 0x12459a8782815f) (w 0x12cc42587210cfe 0x20dc29f8a0b0a8a 0x120c41f84a9108a 0x2bc01f84851092))))) (q (q (q (q (w 0x45405680c901a6 0x2be23c80930226 0x2bc08181ff0bd5 0x46c04981150226) (w 0x10cc220883708f2 0xfc24288490952 0x23a43b18cc48127 0x20dc186831712b2)) (q (w 0x2ba43c140af908a 0x1d3a069c3470726 0x2ff208dc1210206 0x2ad40da87d31d2e) (w 0x40c056874f0456 0x20640368a150b4e 0x2bc56987110556 0x101441b8845106a))) (q (q (w 0x15443a5815f1a3a 0x1f43d840af8882 0x16c39880a90156 0x1f4c3be811b02d6) (w 0x2bc4258a0b096e 0x994201874b15a6 0x34742a88405106a 0x2e343dc8837108a)) (q (w 0x11c423084b902be 0x2124254809309f6 0xfc2428483107e 0x21342418a98807f) (w 0x57c41f4093807e 0x2472049c1570126 0x1fcc265884b0cfe 0x12cc01f884d0d26)))) (q (q (q (w 0x100c51140af8fa6 0x2bf42aa81710f72 0x120c29187070e76 0x12a401f884d0d26) (w 0xd843c1411b8616 0x36dc42641558d06 0x1c1460841ff807e 0x213435d8ddb0632)) (q (w 0x2ef20ffc1ff007e 0x261a115c0fd0556 0x168c3dc840302d6 0xaac40c806d16e6) (w 0x8ac2408053009e 0x212c25486930866 0xc2c01f884d1782 0x34c32c8a588457))) (q (q (w 0xfc4268b1513aa 0xd442080930952 0x181470040358616 0xd440c87051676) (w 0xfc42686930fe6 0x34e3828b20806b 0xe9c1b58035070d 0x1ec40448a02806b)) (q (w 0x2f1401a8481021a 0x10cc3f981ff0456 0xfc42680930d26 0x240a01ac11b107e) (w 0x1345e280730012 0x99415580a50152 0x100c3dc816b0106 0x20fc0498541171a))))))) (q (q (q (q (q (q (w 0x149c39584fb0236 0x2bc01a803f109a 0xd6259811b107e 0x3852057c6fb16dd) (w 0x11dc3fa41ff8d6a 0x8ae219848517ba 0x1df218bc16d0aad 0x3fc081872116fa)) (q (w 0x19fc37d81fe88ef 0x11ee398877c88f3 0x46e08d84d717d5 0x128601983d506c9) (w 0x153a254c0d90e3d 0x85c11b44b987be 0x2e1415142378586 0x17540e1858f12a2))) (q (q (w 0x27f408f42c38d32 0x153606a87dc8a8b 0x2d622a7c5910d81 0x351a2c7c38507ee) (w 0x1e443345eb81fe 0xa7413946c1910e 0x296c12182a284e7 0x2142121c6990392)) (q (w 0x10ec00785671906 0x162c65785868e3f 0x1a142b380c50516 0x10ec21b866b0012) (w 0xa6438f85ac818b 0x3162b38699018a 0xa8c1fc810d0709 0xb2c00788510b5a)))) (q (q (q (w 0x159c13880c50cea 0xda145c6850d32 0xa2c13980eb051e 0x159c34c80c5059e) (w 0x2ed410240c58d0a 0x5434285670392 0xa3c63a40eb818a 0x9c405c8243040a)) (q (w 0x159c06280150d0a 0x161c110829484e7 0x3874145c685034a 0x5406280eb04e6) (w 0x31613885670d32 0x1e9c3d089850f5d 0x2aa445040eb8f26 0x11a4411888f0fba))) (q (q (w 0xbb435f8675084a 0x17fc14a800d040a 0x162c2c3803706be 0x1c8c0e580eb0352) (w 0x1a1413886990b62 0xa9c2b38b29018a 0x81421f8a7e84e7 0xdc2ff83b1052a)) (q (w 0x1c0d48587070a 0x31fc456428f8d0a 0x2a4445742cf913a 0xb2c33a842508d2) (w 0x72c151830d0642 0x9cc14780eb00ae 0x31434282710d32 0x9ce16785671652))))) (q (q (q (q (w 0x9cc005801101d5 0x38ac2c240eb818a 0xbbc2fd8e8709ee 0x21442d680570486) (w 0x1a1413886990396 0x1e9a139c567194e 0x31413987930ae2 0x90c177829484e7)) (q (w 0x9cc0d48111006e 0x44634282710ace 0x444139c17f0ed1 0xb3e08288548223) (w 0xc860bd85cb1035 0x3ae08882cf01d5 0xb3e44f832111c5 0x214c42b87cf1645))) (q (q (w 0x28c43182cf0a32 0xcc42a86330c62 0x6a42c58587005a 0x16ac0e585490f2a) (w 0x3ac1b585b1191a 0x31434285670d32 0x2052075c2a50222 0xa3c1a0427384e6)) (q (w 0x16ac52d81810396 0x9c42b386990b5a 0xb3e30d828f818a 0x159c0d280370515) (w 0x1552145c68504e2 0x1614190c62f0c62 0x129c25183ab06ca 0x3ac1658675087e)))) (q (q (q (w 0x15c15482a3091a 0x159c34c81cb10a2 0x1844062868504e2 0x1aac709443f851e) (w 0x10fc3d387a10f32 0x4441478611018a 0x44614582cf040a 0x3425384a30aa9)) (q (w 0x187431786310cea 0xa54075848d058e 0x161c01b82a906be 0xb3c08881a90b16) (w 0x9c42b38699040a 0xa2c14786110d0a 0x214402b8384806f 0xdc0e4862b0486))) (q (q (w 0xde14782710ace 0xdac5488d7d18fd 0x20043ff871304e6 0x184401b81811b92) (w 0x1a642c8856b051e 0x1a145da403784e2 0xc144d0801281d7 0xa8c1658675086a)) (q (w 0x9c42d4838500ae 0x2ca407582050d0a 0x1a6401b880b0ace 0x172c58840eb8c3a) (w 0x6a4088c78b110a 0x90e0e581b5030e 0xa3e2c5846d067d 0xa3c64682a90485)))))) (q (q (q (q (q (w 0x31407585b10396 0xdc40585670d0a 0x6a414740eb8d32 0x16b42d581cb0682) (w 0x202c06286850ace 0xde0758699006e 0xaa444285cb03b1 0xd0453981b500da)) (q (w 0x61c0cf81a90f16 0x159c01b80c5051e 0x1b45f940eb8d0a 0x90c153878a8487) (w 0xdac1a382a91022 0x2c0bf87130b16 0x1a642b380c501d6 0xe0c5e840eb8d0a))) (q (q (w 0x1874006428f8d32 0x442165c33f06be 0x162c0c381a90552 0xa2c10289470596) (w 0x16ac38981b50392 0x9c434c85b1191a 0xa3c07580c50d0a 0x3a0a088c567006e)) (q (w 0x162c1af800d128e 0x1a6414583410352 0x3ac062868504e2 0x4441bf8567051e) (w 0x61461040c5806e 0x3ac062800b02fe 0x1a142b38037051e 0x15c441140378b9a)))) (q (q (q (w 0xc142c240c59042 0x21240bd883c81d7 0x1a0c07541119076 0x226c2b888aa81d7) (w 0x1a641c08bfa8353 0x12ec24f428b8396 0x138c6f242cb8852 0xaec70b42cf89ae)) (q (w 0x7ae0b881ea8703 0x1da21c2c0d50b65 0x10fe2fd8dc319da 0x1fdc42b8a271035) (w 0x17142df8dc888db 0x128e2108638893f 0x2f5a253c16d17cd 0x1a4c4c644f78d06))) (q (q (w 0x150425b8c908c57 0x1132318cd1d0a7e 0x304c37b4447888e 0x32aa319c6a90c92) (w 0x18e642f89cf0782 0x23a437bc23316d5 0x135c27188388e27 0x1c8e37f8a288e3f)) (q (w 0x30a0b3c59102cd 0x10e451240c38d76 0x1d3e2198a0e8e57 0x12923b1c483162d) (w 0x19f472b44a58a52 0x202e3888dec8f63 0xafa428c5c51735 0x245f442bf8d2a))))) (q (q (q (q (w 0x24762e189e690bf 0x2bfa1c0c5e10701 0x198474349858bc6 0x237e1a788de930f) (w 0x3942228c68508a1 0x1c44765498d819a 0x42619c81089343 0xc8a19cc3bf1989)) (q (w 0x1b43a2432389ea 0xe265028388877f 0xbea148c5b90521 0x8e404c42fb81ba) (w 0x2342050c0a90142 0x41463f42398b7e 0x9ba3a2cc8d06d6 0x4ae35f8a4f0256))) (q (q (w 0x195c33185471b85 0x341a08d0484df 0x151e56680170026 0x198e38186bb186d) (w 0x2e5a094c2770251 0x8d42d649d99732 0x8d63488669134e 0x106c2a385c503d9)) (q (w 0x186c33189a5082a 0x7d438186e30b6e 0xa6414f86f083db 0xb435d851f03ca) (w 0x105420d8365001a 0x17fc631819d0c8e 0x7b45d48eab04ae 0x216a0f6c7030b6e)))) (q (q (q (w 0x375420d8bcf04c2 0x373214fcba91d56 0xc8e30d82c30646 0x147c19185bf053d) (w 0x11846f18d550a4a 0x7b438186e3093e 0x37520f6c44102f6 0x16fc3f1429f8b7e)) (q (w 0x311c2b286548647 0xca628c8328893f 0x20622a3c5cb1061 0x12ba2b2c5cb006e) (w 0x16dc4ab834704de 0x15c42a38567000e 0x5ec2b2827b084e 0x9f456d83a484df))) (q (q (w 0x1dfc3c786550a1e 0x9bc5e981790f56 0x1aac4168b0b0aca 0x15ac01e8591084e) (w 0x5ec2b887450a8e 0x7b40bd874516be 0x22340e2832882f3 0x15c40bc8dcd1536)) (q (w 0x7b40bd85b7084e 0x127c05a8d5082f3 0x11241c584bb18fe 0x1714416842712ae) (w 0x143c3c741c582f6 0x712137c7ab074a 0x2304439826f1c06 0x20b42138b0b0b8a)))))))) (q (q (q (q (q (q (w 0x22342b88a9b0d56 0x9be0f6859102f6 0x9f61ba810718fd 0x21a4415426f84de) (w 0x255c19b81c48653 0x7162138b0b0d56 0x71406e88690ac9 0x16442db84610652)) (q (w 0x5e40bd85cb0ace 0x172c59f827d04de 0x7b40bd85b708c2 0x9f6137856702f2) (w 0x159c23088690a8d 0x5e40bd85b704de 0x7120bcc57104fa 0x3ab406e838d020e))) (q (q (w 0x2ea42df88cb054e 0x5e455685710472 0x1b320bcc1ed02f6 0x38820e2c6ad092a) (w 0x102c3e341ed8e2a 0x22c30283da84df 0x3c086893e84fb 0x3c03943298d36)) (q (w 0x5e442a438b8012 0x11fa1c6c86110a6 0x148c60c447f85be 0x1c3c5e5449f8d26) (w 0x151e0748c2e895f 0x22523a2c5d7183d 0x2e3a3bfc57100f2 0x148451747c78a42)))) (q (q (q (w 0x21a6017885a905b 0x1de2439c3e515f1 0x24a43d4842d069a 0xcde19b878f08ce) (w 0xd361f183e116d5 0xa7a1f1c10f18cd 0xfd434f84ef09ba 0x17ec44487110c7e)) (q (w 0x2ea41308eab0b6e 0x1f6c0b387ea853f 0x20c403c882082cf 0x8bc11985a087eb) (w 0xe6c5c08398845f 0x15641e5855c8d3f 0x199633282509113 0x3b02446c5c91ac9))) (q (q (w 0x109c68048c18552 0x266a4f3c105127f 0x5e4470499b868e 0xe540914a039402) (w 0xe56470817b12ae 0x1241ef84b51639 0x34742a088eb0a7e 0x109c44388d908ca)) (q (w 0x119606d8a031176 0x404090839118fd 0x140c27e897902f6 0x23641ca80db08ca) (w 0x280c45d8427110e 0x280c45d815f11c2 0x2012080c863055a 0x10ac6a843918e0a))))) (q (q (q (q (w 0xe5622684490852 0x2c3a213c50b0ef9 0x2bbc2ba44658b72 0x12ec26684f8896b) (w 0x20f4152885489fb 0x48a402c96b0a07 0x183a1a9c11d06a6 0x364a111c22307b2)) (q (w 0x1c4a475c5f51b02 0xc6406949578a0a 0x15ac0f085dc92f3 0x1b241698177044a) (w 0x181404286470d9a 0x1aa435d86211bb6 0xc6406986f10de6 0x1a7441b88450a02))) (q (q (w 0x81c13287050616 0x10443dc87f31676 0x21345a886930816 0x100c29f83e1007e) (w 0x21601a80930a86 0xd43f98b510ff9 0x110449b803f109a 0x1b8201ac0851096)) (q (w 0xbc41cd408586e6 0x1e8c3d287610e62 0x21d457e40938862 0x2b5a0f0c7031662) (w 0x1df427c82f182ba 0x78407e8e6a8617 0x10cc241884d1222 0x33e442141e1807e)))) (q (q (q (w 0x4d2280c6110c36 0x34342ad87d30966 0x41408f812102ae 0x363209ac6ed0d52) (w 0xeec2338bc90c9e 0x14946ed81050a22 0x1a44097813509f6 0x1c0c41b88450cc6)) (q (w 0x1b40f0883d0a02 0x31ac1838d22825f 0x210c43f8cf30bbe 0x172441b884d025e) (w 0x4be03681e1107a 0x76209ac10508d5 0x36340c885611ab6 0x143c09741918b92))) (q (q (w 0xf846a5877d107e 0x44441b8845026a 0xe6c03a884b0d3a 0x17244ea834b00da) (w 0x10b427c407588c2 0x11a40b2816307c2 0x349408380e508d6 0x1d43998721120e)) (q (w 0x2754183839b0696 0x20dc422817b19e2 0x115a03ac06d0b92 0x97412a40e586ba) (w 0x58e716855a825f 0x199212ac6790e89 0x175c4b9425d8cba 0x1844658434b8cf2)))))) (q (q (q (q (w 0xe942fb8d8887c3 0x1ea43c744698f3e 0xe0436645018ef2 0x2eea1c0c6ab139e) (w 0x172c58a450f8d06 0x212c43981348bbf 0x2482332c515057a 0x1c4c19b83811c0e)) (q (w 0x144437a8d150382 0x20dc42281050a32 0x16442e5806d0d56 0x212415e884b1032) (w 0x21343328cc11d82 0xec0a88120857b 0x371c4258a9116d6 0xdac0368399068e))) (q (q (w 0x21242c88b410aca 0x21042e68ec11032 0x35c6ac8380866f 0x544043831115ae) (w 0x20dc4228b6b0a36 0x21e40c803f1076 0x75463284911489 0x371c3b487b1087e)) (q (w 0xa3c2c88ec10cfa 0xe0642085670b9a 0xe0442580871521 0x184401f83370b52) (w 0x330442682bd107a 0x1cfc1a68468810f 0xd443b4819b1096 0xe640c382090692)))) (q (q (q (w 0xdac0ec81db0bbe 0x17342d685ab036a 0x159c043856500da 0x1a6441b88451082) (w 0xaf441e803f1076 0x330440c8849109a 0x27420940879d82 0x12c09081db0a6e)) (q (w 0x1e143c7837d0092 0x1df43af87a90eee 0xeb44ea83df0ef2 0x1aac1a7806d1596) (w 0x20dc42285c711da 0x20f401f883b0b22 0x260a04ecec11092 0x1ddc51f837d14ae))) (q (q (w 0x2acc3bc877d0f3a 0x20d20cdc0fb07be 0x27540cd883f005e 0x212c4ce86d500da) (w 0x21c2b585c7013a 0xfc41d8cc11032 0x20dc42282bd107a 0x3b04424884d0b22)) (w 0x10f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(13,77378373709265926932037673),(16,1026920227353051177),(20,7674638256168252850309),(23,16980385985),(26,7933059324530689581108),(27,15504023733),(29,69827377872919),(31,968391029953650740),(34,2751643665),(40,13825794191),(42,1148557009174143191),(46,23386791821853871494753927649498107849892255080616),(48,468400752277372935),(49,29139809861637),(58,54406126449635546391543849),(59,486445941273698389),(60,139102516093015),(61,207993875794555024665588318212),(66,6913007703),(67,139653480349748),(68,66498484113164671900614789),(70,92368640671764),(71,1153060607593291949),(72,108313439338637),(73,20937592543553154054227870507455594514),(74,57181114761233),(79,563007134804353069),(80,62871743399174749788635270),(87,140204712829133),(88,139100904914972),(89,10133774368),(91,1035947775090065607),(93,574473699764948415595441807412),(94,4685803661178187157829537433280644),(95,1013416030306050068),(96,127008962699471),(97,1153061707440677057),(98,1139528367697362984),(99,7748474768760792842387),(104,14647097636781151133702),(105,1148544913472233662),(111,468429890140741637),(113,50583239294995),(114,8117540287063461625989),(115,68725181653069),(117,71335183677961896652873934),(123,563007134804648013),(125,468429892288651341),(128,138546787311701),(132,218259367059460),(133,2515281262251981731506388558430236),(136,9150548947440507879476),(139,468418346275315733),(141,68010010412654569465479220),(148,986374640124461203),(149,8080543201828881580189),(150,139102583545977),(151,102266460979345),(154,6308945990),(156,119860593524928),(157,9445872500154771898583),(162,77380587539282830865899540),(163,66498963705999737574629509),(170,8449599695888791535749),(176,1040450275608535175),(177,633893310308972252761967747154),(179,47152682302493003382161436),(187,269902968788186869195566759980),(188,123703179010133),(189,66527433515093),(190,468396903785209861),(194,1099005867796832419),(197,633883637795466583818462560413),(200,609138438937961695994385072133),(203,10773132750418941878276),(204,10773348923201055662084),(208,10000015401),(212,1139547059529613432),(213,810742502202318980),(214,117657408552993),(215,262463237818372264576912957446),(216,1026919682362613892),(217,1026919682631049348),(221,1324083581899038726),(222,88859885123832280323784710),(224,5838708744),(226,68725852823612),(230,1035923583082487942),(234,108312969494662),(235,17249050744),(239,1121523314164293729),(240,8302003224199251263496),(244,16711991398),(245,77379554463065167384551569),(246,9187491979584290947217),(247,722988418703555085364703068164),(248,37480611392548597035008028),(252,2150158270771006118239077111218180),(254,11275272232),(255,633902378470275654318923940002),(256,117660697165910),(257,68723436593188),(258,102266259734690),(262,4021858607171692167176),(263,3984965149812410785837),(266,5192901044609182572066543083356328),(273,138554371768461),(277,9187478468785342161058),(279,468430990793498671),(282,631425288912419899384035377314),(283,105016045478050),(284,1135033558257049705),(286,9445602263833211363488),(287,1144052860663316666),(288,46732801286176),(289,66525151658025),(296,1103503968993730758),(298,136904567431383),(300,9408884439714182652111),(302,74357977846845786507894990),(303,572024229798355023),(311,53332018831392),(313,127008962273404),(316,73752998423698609201070285),(318,8117504253867792375965),(319,4501446951832146714645),(325,1148544913740783751),(326,2751701012),(327,1044962122311327879),(328,4464575992131244785671),(329,1139536064345866327),(331,468429890140889129),(335,9335088446322269692009),(345,139103723774005),(351,1148545463832027298),(353,1071983719874019497),(354,968382232652865668),(357,563001636575420442),(358,10804690952),(359,8302030245798761267240),(369,1139536612759576738),(371,604186074354943536044875022504),(373,1463717712080592900),(374,851279847053607069),(375,1139514621721690274),(376,1787975785739788305),(377,52232507088949),(381,633901772789241148368143024181),(384,876630),(386,1031444175731146949),(387,57181383213061),(388,1135012671898681519),(389,2150173129678587110607332194140201),(393,12148088995),(395,68010268698602297355378833),(400,8818611144054810575064),(401,1035913684323213340),(402,55531041947701),(404,8486502191235264528531),(406,38388006936217796809031732),(407,125355265302633),(408,170158797841034064484128716721079984373764),(410,80273342496835),(412,2515281262251981731508037960089628),(415,887298196832829572),(416,896305396087570564),(417,950348591616016516),(418,124804368744580),(421,140204444524760),(422,69827377635407),(425,15089828501748629897236),(426,1008898681883779112),(427,626471413061253009550160543838),(428,11953940565911115702276),(433,2147663877),(434,116561924366468),(435,125358017388676),(436,125358554259588),(445,262474421489161483201370275844),(446,12027736550504854511622),(450,29139004432392),(451,126457663250566),(452,9408875429214580908166),(453,11275493513),(454,1117016417009041600),(456,9408884439712974512304),(458,3911124121526621863942),(465,53332018634760),(466,15053020595190753755202),(468,923326993851793540),(470,68726255476821),(471,932334193106534532),(473,69825901322327),(474,986377388634980484),(475,32947139744644019507281964),(476,119860593524899),(479,3837386691975114670089),(489,1153060606586691772),(491,8302039254097393516596),(496,1076430138319315031),(497,968378385436033159),(500,38387453479846891496267846),(502,9445872513898734330044),(503,10810269458237556883522),(506,6198664521646495924264),(518,1148557008301646014),(519,563003284902903825),(531,119687567288493311418531906),(536,1648386740299874350),(542,66527634972742),(543,9335151506615074267348),(545,414377898989232148),(546,628949711360505988119847649435),(547,32039928803546090068017158),(551,9335174024613211054177),(552,4787215711312250152694669966196900),(553,136349106503689),(555,990910679573102740),(559,9261364524272049627284),(561,532372553577824101865099632660),(562,544994935452770372),(564,8275532635339926829490472726577196),(566,9408879931164470280232),(567,5111711971772587458231506138464396),(571,262472608100382516161531797508),(572,77078356160941475810156706),(573,32039854985043497655091209),(575,68723033915421),(588,14757823148216879308818),(589,1139536614907093149),(590,468400752277233669),(591,9408852906269715611783),(592,14228693133),(593,9445746397716004708497),(594,9445881502405955821775),(595,9408852909568585605265),(596,1769950940997263366),(598,68009752068149049088393352),(599,1139540463198052540),(600,29140346839060),(602,20605143555358485742725729717542469676),(604,468430991934496847),(607,631423777459952433327488295118),(612,53331481591837),(616,1148538315932352583),(617,2150173130585465956269840052797468),(618,22542136090629),(634,140203236565127),(635,75566940564456010818404530),(636,262472305868950137102397882384),(638,2535563672762438451610998977085456),(640,2576168109073645555594934409068610),(641,14362001460),(647,1062976521022120100),(648,745559),(651,69825297096763),(670,257522661627212913174414745632),(674,92368640589844),(675,9003002018649833971859),(676,16040190086),(678,963856087936049173),(679,311992023466418580665611681858),(680,8523620432),(681,896276805966422114),(690,8523427178735578456116),(692,15436906723),(694,37782953708079925550268453),(695,3726688205987186515988),(696,16979255381),(704,73753072152125359902728340),(705,17046528094),(708,1062977070777794724),(711,77078245480472634096861318),(718,110016861820443818581393452),(721,609133602644441471966393925640),(722,59380540940373),(723,2751725590),(727,32039854985043497655132164),(729,15944260919304),(751,66525822763049),(754,1139528366354800724),(755,2150158270771006118239077849554952),(756,468427692728123400),(757,218257487486980),(758,57179973910569),(759,3837161480654375944197),(763,1639370194458083372),(764,1639378441399271468),(771,1013428127954018461),(772,118207835963539),(774,29139205685253),(775,1135037413527748780),(779,1648378493358686254),(780,77380587552798587014054061),(787,609133602681357510002217107588),(788,77380661434351572665778333),(789,1148541614467752086),(790,1144045712428351662),(792,2535563673064706714421764238442528),(793,631423777164660360175984369734),(794,9408947491206262562978),(796,572025879132741702),(797,1026879545892315177),(813,1153060608063275196),(817,140203236532443),(819,633902075611559374769184178350),(824,8560329672983143260247),(825,127008962699399),(839,77380587633871626173907101),(847,97926828761958441661038596),(851,963875881494577237),(855,68726724976693),(864,558512880086581315),(866,69826370846779),(871,9261310487124506099878),(873,1139533859148005463),(877,140204712845519),(878,1153060608667254972),(880,6510272582),(885,69826371108911),(889,1153061708313116862),(890,69827377684542),(891,572025878461538351),(894,348491185552484628286462855085392068313238),(902,9408938474112543907963),(905,69827377741871),(909,1751936540138848260),(910,46732801212424),(911,9150598491986426708088),(912,1787965337157812228),(913,140204712779969),(914,1751958533056086060),(915,1823994134176776196),(916,1842008532686258180),(917,9076811514592278274183),(918,1062977069368344687),(919,57177826205732),(920,218257487446025),(922,468412845562855429),(924,3252517),(925,9076811516241478590662),(927,3350821),(929,3252519),(931,3350823),(932,1769972931565568044),(933,8523620444),(934,1783483730447679532),(935,8449622213886928781460),(936,1819512527466643500),(937,1842030525603495980),(938,3837377684773577949189),(940,8302034753246813757597),(941,544759510679549845812714504325),(942,3350833),(943,14352044320389790793794),(944,14499618272979467206722),(945,8302021239699487768724),(946,1121530463137833176),(948,139103724937380),(949,14647106646730057334788),(951,3252549),(952,3318085),(957,68725987008597),(958,14610298737421724516418),(959,1139537157682937943),(960,17248010364),(961,9003002018100078477460),(963,3318097),(964,80273342496875),(965,756685010740740136),(966,549710667369995814319500083332),(968,1026900988382969956),(969,954843394345042004),(970,105562915258500),(972,1134987379439861884),(976,1143994578694602878),(979,963850593599782998),(982,1035908187637710950),(983,1008886589873487968),(984,9335092958717722132648),(985,631419243840446821342454792354),(986,657604719426961424),(990,1153060607526371541),(995,9187491979584291397839),(998,4021858637960634998792),(999,12886081569),(1003,1071986468787331217),(1004,3984965149811403989012),(1010,8302007727800557510816),(1011,9408911458013143376062),(1015,1148557007630540963),(1018,1121517267924459668),(1020,6308945939),(1021,3837377668281373466660),(1026,963825851366547497),(1027,9076694405056497369223),(1029,9335151500565344010402),(1030,3837377668281373466665),(1031,6510313559),(1033,207993875794555023565875363844),(1039,2150098844208105591415721020260358),(1046,9445746396616225120463),(1052,1117012568181407864),(1059,2150098844208105591414071484383238),(1064,544991085953859592),(1071,8301958159064376705157),(1076,139103657795686),(1078,14905446626656480772125),(1080,9445804950009323200717),(1081,69827377619015),(1084,2211045119104011747347490360803356),(1085,1062977070777933987),(1086,468430992672677956),(1087,1035926876180766772),(1088,9445881513402145570985),(1090,1116972980930379896),(1092,9445746397715736666272),(1094,454892702644117512),(1100,8302007727800557510813),(1108,554003234286264358),(1115,468430992672546863),(1120,2039860),(1121,53332622876701),(1126,609138438938087863865838977175),(1131,454910295165706260),(1133,2150158270771006118241827769647143),(1135,468429892758446116),(1139,56631157776466),(1140,69827377741886),(1141,4686036001857030864941),(1143,1148524020670759074),(1144,97926828761958442332684358),(1145,14315123807345938309124),(1146,46733271146546),(1147,901257829137542571259274493972),(1148,463909249089871880),(1149,14832099425),(1150,7564052382712138514580),(1151,1153061708313116883),(1152,140204712960188),(1153,66498963579883003948712076),(1154,51682885394454),(1156,9445872497403442348194),(1157,1148557009912430812),(1158,9408979022453182972091),(1159,562997787881807901),(1160,9408852906269715611798),(1161,105563586043937),(1162,69827377725500),(1163,38387232150448702736736333),(1164,1067469668241670228),(1165,495453140528439366),(1166,56630687858729),(1167,1842008535035191302),(1168,274854729019115366590001463342),(1169,810733704968315012),(1170,9445854497302006997205),(1171,3837242549296160636935),(1172,38387158331941711203450884),(1173,139103590449315),(1174,9445881522748867313852),(1175,1153060608197492924),(1176,1153060608666992819),(1177,515045322516465976012119834758),(1178,2150170653798176453410861072367660),(1180,262470492037476332793191841836),(1181,74357424422003927749927046),(1182,468429890140667909),(1183,56630687997974),(1184,37480722217145821701881900),(1185,633902377621617324592161013894),(1186,126457864577158),(1187,74357940935341591244529842),(1188,1153060607593439420),(1189,1153060607593390268),(1190,1153060606586618013),(1191,544758907138607916221928480809),(1192,1071984270166769830),(1193,140200551743650),(1194,633901771608649527651604340804),(1195,572025878663061551),(1196,69825498669118),(1197,9445872507302470000848),(1198,1139534415481462938),(1199,77380587521269540660576461),(1200,382843355748802580),(1201,563000536660934676),(1202,9224371956933029240979),(1203,4501505510174121058354),(1204,68725651243059),(1205,55531041890345),(1206,9003056068993060839629),(1207,1139547610493419735),(1208,9297861642864761839648),(1210,53329065590801),(1211,1035953271506673769),(1212,140203236507841),(1213,2150190453584585897409895756611588),(1214,130300517498940),(1215,9002970490152766119957),(1216,139099160354837),(1217,55531511914578),(1218,4095636594410358423596),(1219,9335183032362355490978),(1220,77380587606836831250038941),(1221,463926291520200745),(1222,3557064723),(1223,3984965149814021595204),(1224,9224471042172615540923),(1225,9076897086833690337467),(1226,125357211459689),(1227,1153052362061250641),(1228,90713266470932),(1229,887264658506293289),(1231,125357211164741),(1232,626471412470835603103376736413),(1233,77379554476576516559511712),(1234,1153052362061512877),(1235,1148555905367113890),(1236,16711860310),(1237,9445804950007846592688),(1238,29139205799955),(1239,5838807072),(1240,6510272553),(1241,62870636653085369849487502),(1242,10133700616),(1243,8117414155484147056661),(1244,16711843924),(1245,563000534983155732),(1246,98966516178965),(1247,9445602264933595324561),(1248,604184865318429912086009036892),(1249,9187541525778134745284),(1250,140204444541154),(1251,414377898519330836),(1252,55531511914516),(1253,77379554481079015601078406),(1254,6509895700),(1255,69827377856604),(1256,16711483432),(1257,10133700628),(1259,563017029805252677),(1260,77077581330138034060402850),(1261,1013431426489106595),(1262,127006479278120),(1263,1148544913942167758),(1264,4686022491057880162372),(1265,563009333223923732),(1266,1148557008100040866),(1267,6912925781),(1268,1153061708313116865),(1269,563003285440069692),(1270,65894242622850078675615876),(1271,69825297104947),(1272,1139538264443338916),(1273,9445804952208547750093),(1274,382843355278901268),(1275,46732801359908),(1276,9335174028461703037104),(1277,71333560125763489279221905),(1278,11275468809),(1279,8523669591),(1280,16913473660),(1283,1824004582758588422),(1284,436900846605959197),(1286,9335169515514951745656),(1288,46732801286166),(1289,122602056810528),(1290,2751725588),(1291,9445881522749001547966),(1292,29139205857288),(1293,7084252339176208572424),(1294,69827377766462),(1295,604181237950603217833564741682),(1296,55528894308390),(1301,9408979023550479835298),(1302,9002984003701568995476),(1304,1153052362061488304),(1305,57177826205734),(1306,9408803345780207567011),(1307,98966516703367),(1308,4058752127208035762198),(1309,562996688168656916),(1310,139650863194285),(1312,8523409190731657134287),(1313,9076811514592278274246),(1315,1117010915222388856),(1316,68010194790013415992754316),(1317,83015275544584),(1318,1148555359034204353),(1319,869298643609600157),(1320,1013430876934512785),(1321,1026926273861664788),(1322,314470321470415540720478142508),(1324,1148555359436914881),(1325,1071984270167023791),(1326,9445746394417134690464),(1327,77379554476576516559077533),(1328,1144052858179518559),(1329,56631157776406),(1330,9076811516241478590614),(1331,98531291680774055686422596),(1332,1153060609606852796),(1333,8523538517),(1334,77380661366797577248817318),(1335,1153061709118496990),(1336,127558852305022),(1337,1040457422433992870),(1338,1153061708783009985),(1339,1153052360450637933),(1340,495453140528439334),(1341,8523427195233286537380),(1342,17248821372),(1344,8301827554674377588872),(1345,544992186539229222),(1346,68725987065885),(1347,9408947493955041632418),(1348,1139534415213011092),(1349,1139516821281816738),(1350,8707908152267560771760),(1351,9076838540037124833391),(1352,69827377872958),(1353,77380661402821425928437922),(1354,9261364533069014925476),(1355,1148541614803321039),(1358,123616465476733269268643844),(1359,4612140932571314167849),(1360,68725986926624),(1362,32039670540121858879045636),(1363,55531511914525),(1364,53332018536477),(1365,9408979015856448610466),(1367,53332488708128),(1368,269902968788186869195566759997),(1369,53332421550148),(1370,572010485097168925),(1371,572010485097603104),(1372,1148557008100319422),(1373,53332421550112),(1374,5704515603),(1375,77078171589914098054824056),(1376,69825498677327),(1377,1013431976379195542),(1378,468430992672219143),(1379,9445881522746249461917),(1380,1787965338097434628),(1381,55531042111529),(1383,140204712902849),(1384,9445872507300859060397),(1385,8523595835),(1386,2617507847),(1387,1787975785739788320),(1388,38388006936216147407044636),(1390,68725651243067),(1391,68725651234845),(1392,69827176046639),(1393,68725986992195),(1394,139653010145313),(1395,32040297616812779986280454),(1396,9999482888),(1397,2751643668),(1398,1144020420103487504),(1399,37480722203628425615786028),(1400,609133602644441471966393999392),(1401,486445941139406933),(1402,6509895702),(1403,3910970979345934680080),(1405,1639378441399271473),(1408,1153049061915754605),(1409,995412629462950021),(1410,584377824726676274136057512110),(1411,486445391383175204),(1412,262473817100029646078455365636),(1414,53329870954518),(1417,6510313489),(1418,57179973926953),(1421,468429892825489444),(1423,9408839394919600980130),(1425,563003286044188704),(1426,91816200577060),(1427,572024229395554336),(1428,127558852821167),(1429,140204712566957),(1430,981902380337037398),(1431,515045322516465967765447049350),(1432,9445746394417000456352),(1433,9076798001594171441302),(1435,1013431426019229853),(1436,9039904516195933970589),(1437,9408947485158948569250),(1438,74357719596934553157623974),(1440,1044962122512515238),(1441,62870636594536924620898437),(1442,73752887684684622807072900),(1443,68723033800733),(1444,77380587606842881651040413),(1445,604183655986736918782690312340),(1446,122408425186410819356295234),(1447,2751627281),(1449,109408185516073),(1450,140204712976574),(1451,52231030439944),(1453,106115355779234),(1454,9076798001593969721415),(1456,959366236432547868),(1457,4612176961917619044372),(1458,7859209291242790887558),(1459,1144052860663341242),(1460,66523675041828),(1461,69827377872990),(1462,9445881521099733713071),(1464,981902380201853007),(1466,15089670863666976956420),(1467,68725181661213),(1468,563007134804754509),(1469,130307430326404),(1470,6510207008),(1471,8523368657784918950023),(1473,21103644608692306372651941468485763076),(1474,14966907031),(1475,9076811514592278274198),(1476,1144052860663316671),(1477,53332622442513),(1478,6510329873),(1480,9335178535360133865692),(1481,990910679572979859),(1482,1153060609606852828),(1483,9408884439714115485872),(1484,1148544911525945506),(1486,1067410293070250052),(1487,1153060607593250989),(1488,9408979023553499766974),(1489,119687567256963715040862274),(1490,609136020532996765652402487430),(1491,495453140528414799),(1492,126455112474729),(1493,141304224088104),(1495,9334921799940239065116),(1496,76473782561666368001245357),(1497,2150175607069564678944540112306220),(1499,6493974569610265034833),(1500,9187550532977523703905),(1503,9076770979996407218326),(1504,1148557007496159389),(1505,563003285440143392),(1507,37480722203628425615786021),(1508,262471701406067351385574752260),(1509,9445872506202488479932),(1510,972895731307823239),(1513,5704802357),(1514,12952707139),(1516,9224493560170953719986),(1517,9003002018649834406021),(1518,9187469459386929922181),(1519,29139205857302),(1521,1153061707239112879),(1523,9408852909568585629841),(1526,9445872504002122743953),(1527,5839020054),(1528,1153061707440578750),(1530,8120721449),(1532,9445872506201683009693),(1534,9445872513898264404125),(1535,9335178530960543547549),(1536,77380587633871627314798765),(1539,139101979811997),(1540,5152341173534926822957440892027030),(1541,1153058409308528856),(1543,9408960992110882447510),(1544,1153061707239252158),(1546,1153058410180960472),(1547,4949472509238775234868747282079876),(1548,9076798002144061571207),(1549,1121518367436087431),(1550,8560050449808729710601),(1553,9076770979996205637767),(1555,139104127328388),(1560,1153060608197230779),(1561,9445804952206936891567),(1562,6979870728),(1564,1153061706366836926),(1565,98965710602273),(1566,468430990658830343),(1567,9445872495206566863053),(1569,62871706577752443885592712),(1570,7563957791726800871560),(1572,69825498677277),(1573,572025876313808919),(1574,1153051262549876912),(1575,1062977070777794597),(1577,1117020816129425449),(1578,9445881511201579065520),(1580,609136020754362200886062203014),(1582,1107983376009314367),(1584,1148557008301646017),(1586,1139536614907412668),(1588,140204712960220),(1589,906210194384796718875747663942),(1590,752158319288533062),(1592,5192923327529446928499778981732509),(1593,98967322140813),(1596,991299),(1598,8560329674632410701911),(1603,123314344747336099095494722),(1604,2109623158496576760461501847879684),(1605,118478567708927282362253318),(1607,1139540462862344349),(1610,3557007382),(1611,563017029805056045),(1612,8523538514),(1613,106115691282594),(1614,563000534513369133),(1618,9445881522748867059900),(1620,544996034964398118),(1622,2150158273189152981948456065581074),(1624,572025879535558743),(1627,544994935452770340),(1628,633901772789241148365995319316),(1631,9261364524271848161428),(1632,12080980020),(1635,6510329936),(1637,140204713033921),(1638,563017030140862524),(1639,116561924366501),(1640,1139538264174731440),(1641,9445746397715736567953),(1642,14610298719827592028177),(1643,1153060607123431581),(1645,4464575992129231691817),(1647,125358352932996),(1648,468430988847120391),(1651,1139532214645293084),(1652,1153060607526084765),(1655,9335047913926496157736),(1657,6912925715),(1659,495453140528414807),(1662,54432000286740),(1664,56630687973398),(1665,1148538315932745878),(1666,140203236565190),(1667,1148522370530853014),(1670,77379554490085665703985309),(1671,9408852905719624155286),(1672,9445746397714998100125),(1673,1139534415213011140),(1674,8523726935),(1675,544991085618315332),(1676,46733271195701),(1678,53332622811168),(1679,64381498707634834069553192),(1680,262463237744553761983627837444),(1682,47831507533831),(1683,130857387729065),(1684,8412679160296561352741),(1685,72240992499850645983035528),(1686,1071984268623061157),(1687,32038674249289998237229062),(1688,1008926177124515936),(1692,454892702778335252),(1694,116558701961237),(1695,139654687866920),(1697,9445800424966601416864),(1698,864795044384989340),(1702,68725181423645),(1703,9408965508355497230498),(1704,32039855016569794759639046),(1705,1153061709319880876),(1706,17114325164),(1708,119688268305299409180672066),(1710,589329282504707858800415850583),(1712,46732801130504),(1713,140203236565158),(1715,1139534415213011077),(1716,1342316552),(1717,1148515773058433174),(1719,52231030341649),(1720,1476534280),(1723,9445881521099197178046),(1725,3394583752918373408805),(1727,10773132750418941878293),(1729,2150190453584401461496005454520324),(1734,55531914207237),(1737,69827377856572),(1739,46733808074805),(1740,454896551270432809),(1742,126457663250575),(1748,1148557008503029860),(1749,149741855825782718108185127149784916967428),(1750,238715522013962260),(1752,1153061709118496958),(1754,1153061709118423233),(1756,15033172020),(1761,1099008066954502340),(1765,1639370194458083389),(1766,125355600846953),(1767,69827377356839),(1768,68726724984883),(1769,1135026966690889852),(1770,1035947774888738918),(1771,5838905373),(1775,1099004218327802025),(1776,1148557005885292701),(1777,1153061707238965410),(1778,981897982156013608),(1779,88859885128367218314510359),(1780,563000534983155748),(1781,1008905279020638229),(1783,468430992873914404),(1784,1946337300),(1785,17046683688),(1786,77380661420849020725223623),(1788,1139532215585603741),(1789,9445881513400602067119),(1793,1842018981268070406),(1796,47833252274185),(1797,490925348289396781),(1798,9445746397716005118112),(1805,1946337297),(1809,9445795929614452129967),(1810,1139548160047980764),(1811,1139536614974103716),(1816,1013431426018943123),(1820,1148557009107083426),(1825,2535563671855448907461402672087084),(1826,9150566957442246238328),(1827,6912925778),(1829,9150661540731674001528),(1833,32989308690452),(1834,37480611401557445557133340),(1836,2147647505),(1840,16711680052),(1841,53332153114677),(1842,53329065574417),(1844,16711680040),(1845,10804707336),(1850,9445602264933595480097),(1851,106114952101928),(1854,3910970979345800421392),(1858,126456723087465),(1860,1139547610292060348),(1864,7084410015749225414812),(1866,122608030015634),(1867,138001461330070),(1868,238718270792957957),(1870,756690505009790997),(1873,116562259910788),(1877,126459139006569),(1879,1035953269560516713),(1880,124809201172684),(1882,436900845666435081),(1887,1139529467276009619),(1888,16711581748),(1889,16711942240),(1891,9445777927860393476271),(1892,1139532212699037724),(1894,1107989973079081011),(1896,727940178934488086356751859717),(1897,66498779238544706290983045),(1900,1139532216055480348),(1901,67405252188283597323616392)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755209 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ec204ec4210aad 0x39d4091419b8cfa 0x1fcc3e98813149e 0x6443fc81c1106e) (w 0xdac1ba85b50392 0x13ec334806d00ea 0x1c1454380d30dde 0x171c0bd861b106a)) (q (w 0x206404386990fe6 0x3b04424883d1982 0x6462e682be80eb 0x2642104c7070185) (w 0x161a15ec205134e 0xfc44d385ff1a5a 0x34144ef81c90b1e 0x1a646b184f50b9a))) (q (q (w 0x1a0c04387f30ace 0x330442485650222 0x186c03a88411d82 0xd441a4075810e) (w 0x206403681e1107e 0x1b8c382801a8223 0x21c088883b106a 0x1d603a8cc11032)) (q (w 0x21c03a83191069 0x4840818e0280eb 0xe943be87310246 0x9bc5be8087957a) (w 0x8b42d041119576 0xd8c1bd41e18452 0xdee2128e46866f 0x131c29d83c10d91)))) (q (q (q (w 0x4143fc83368703 0xcde283815f0dc2 0xfc641a89b11ced 0x1d442185c11ced) (w 0x13d67608849106a 0x2114088c15f0221 0x20f401a883b106e 0x13e201ac83507e2)) (q (w 0xef40828511008a 0x21fc2ef82430972 0x1d44218837108a 0x3b04424803509ea) (w 0x11a21f8ccc11032 0x2b6455382e10ea6 0x1aac41b88450d9a 0x1ee42fe87d688d3))) (q (q (w 0x21c155815d0bba 0x21141dd84690976 0x20f401f883b106e 0x23a41888ad307e2) (w 0x212c5b586130c22 0x20d401a883f005e 0x11a603a88431d82 0x156c04384211875)) (q (w 0x211425984cd0976 0x1f5c0464087906e 0x17c406b81590556 0xf5c04386c915b2) (w 0x2dac308861308d2 0x210c3558719108a 0x20fc017884b00ea 0x20f401f883b106a))))) (q (q (q (q (w 0x17b21ebc03507e2 0x15ac0bb80e70692 0x84c15588190bba 0x144c04386cd0d92) (w 0x21141eb84fb0a36 0x1d43558719106e 0x20fc017884b09ea 0xfc41d8ec1106a)) (q (w 0x21e01a83f1107a 0x5c44de8e590f71 0x20d4043815702de 0xfc41d8035107e) (w 0x2ea01fc3f1107a 0xd441f80750556 0x39da01fc03f106a 0x6e41a87190036))) (q (q (w 0x188400d811b1075 0x213418c85230de6 0x1c641f8883d007e 0x6e41a8035107e) (w 0x7e00f802703b9 0xd613085d50721 0x35c201fc7b1125d 0x139c18b407580d2)) (q (w 0x2ee552844a810f 0x256a073c3fb1b39 0x1494706411b8e1e 0x19fc65f8bfc862f) (w 0xbde17b801a87af 0x2cb21e1c3c313ad 0x223a1f8c51f0a4a 0x120c4d143fb900a)))) (q (q (q (w 0x13d6387895e88d3 0x23a437383eb02ed 0x16862948abe8b1f 0x4e22d4c5671bbd) (w 0x26422eec68304f2 0x8142ee84350d7e 0x1a0c2d485670fee 0xfe42e885671652)) (q (w 0x138c07245a99a4e 0x2e4c5ed87948ccb 0x40444e46bf8d0e 0xd1c4c546d5915a) (w 0x1d160c78b468e67 0x15623bbc2d715b9 0xb423bcc16f09ce 0xb461028319134e))) (q (q (w 0x11fc16f84cb12d1 0x1e3e152801a8f0b 0x271a3d2c5231bc5 0x5e444f47a981ba) (w 0x1c7400d47b9915e 0x17c41a38c4e8fa7 0x1f740bc87da8fe7 0x12b613284ac8ff3)) (q (w 0x5da158c2b10035 0x112422683c30852 0x1b344e38213031e 0x258a3fec6ab13c6) (w 0xcc3ad480585be 0x1ae435b85fb16f6 0x1a0c3c1475b87ae 0x20d610882889033)))))) (q (q (q (q (q (w 0x229241bc2dd1b26 0x1b4c450477f8efe 0x228c6948b069077 0x3640fc483d9046) (w 0xabc3d88e8883f3 0x251c006483f806e 0x8140d585fd04ea 0x3a8c10a484185ce)) (q (w 0x21042ff81a71386 0x1a2c605848b1382 0x173c59480370cf2 0x20fc43186ab0fee) (w 0xab42b389c510ca 0x9dc21d8bd8842b 0x173c2b3828f03aa 0x210665888548917))) (q (q (w 0x7dc1d5823f0916 0x161c173803906ca 0x19e410a862f1386 0x2ee430e86110a62) (w 0x159c4e288650b9e 0x20fc43184c3006e 0x210210ac2ad10a6 0x173c5dc8611090a)) (q (w 0x2714432844f10c6 0x2f40ea423f8ace 0xd8465889a9051e 0x302c31789c30b0e) (w 0x113c2ee8863047e 0x219430e8611042a 0xabc33c87f7138a 0xab42e785671772)))) (q (q (q (w 0x85614e847c817b 0x8fe38584870275 0x113e156848910ad 0x214c4328a6b10a9) (w 0x27141568857090e 0x215a227c44f0ace 0x19e4156844f0eca 0x10742af40bd817a)) (q (w 0x21644b58852889f 0x253c2598a9e8917 0x13cc3fa45cf8b92 0x1d964b587e08c5f) (w 0x32010c0210035 0x39a241fc4eb09b6 0x25ac4644841855a 0x2116245881a9087))) (q (q (w 0xabc15682a90036 0x1a2c2e98715124a 0x522424cec3017a 0x77c10a484b85da) (w 0x21120efc8490d16 0xaa400d80bd055a 0x211210ac67b055e 0x2b54644468b890a)) (q (w 0x2f434589a8908b 0x8541568c15055e 0x210210ac2a90036 0x85642482151362) (w 0x2542345cb0317b5 0x2d12426c61d06fe 0x1a2e345879501d2 0x26a243aca1b0fa9))))) (q (q (q (q (w 0x1a2c0e581610ce2 0x122c35086a30ba6 0xaa400d80bd10ea 0x212410a871700da) (w 0x2ee41f089a88ce3 0x218c2e9866f0866 0x6c24588490e12 0x2f410a87170552)) (q (w 0x26a40ef884c817b 0x1a8c05e86711362 0x39a442482150ba6 0x261205ec2150e2e) (w 0xaa611981df87ce 0x1c5c38080bd10c9 0x88430740bd842a 0x10cc2428454842b))) (q (q (w 0x2c0c07243e18cf6 0xd3c41040e5801a 0x7fe37c81fe8ba7 0x27b2122c2450149) (w 0xfec451466f801a 0x113e0b6844e87f7 0x19c642b848710a9 0x13da337c0130cdd)) (q (w 0x1cc227bc4350d6e 0x1f52350c121019a 0x1d7c47946a389ce 0xb7470586ca8df3) (w 0x9446fa825c8e2f 0x1a3452142518cb2 0x2f44f388289093 0xfb667783ec90eb)))) (q (q (q (w 0x379217ac2f50035 0x1b74418487f8a4e 0xb4c25985f10d8e 0x16ec192844d00ee) (w 0x207408848ed81ba 0xc1422a48f39056 0x13145d786dc920f 0x28ac1f649258966)) (q (w 0x5ac1328c42926f 0x25462f589ac928f 0x142c1d2877d0e52 0x16dc15f8ba892b7) (w 0x19402f895a92bf 0x141c41184330b46 0x131c41082a50036 0x125456788310986))) (q (q (w 0x207427d85330a6a 0x20bc4af86951056 0x1b2a29ac7f1055a 0x190c37785f10d52) (w 0x26fc1698a4f0c46 0x1c143f884cb0fa2 0x1c8c49b495f84ca 0x20844af88310d6a)) (q (w 0x150420187050222 0x20745c687b702be 0x14d418c86951056 0x21fc06245358fe2) (w 0x28ac36e83ed0c02 0x31635a86ff0fe2 0x378c3db82f9137d 0x14fc20884fb0e0a))))))) (q (q (q (q (q (q (w 0xc643f8815f0a86 0x282441043ed8a6a 0x3794062815b09de 0x1c8c56784fb0a4e) (w 0x1e143c740c58d2a 0xfb43e880c51062 0x208c29a880e818b 0x19ac22d40c5818a)) (q (w 0x31441943ed8cb2 0x19406c811e818b 0x14d629282ce89df 0x1bfe411810500e9) (w 0x3143db88250906 0x4fc0e087d08e47 0x23bc18a82210262 0x196465f413f8fe2))) (q (q (w 0x2fc46bb82cf0443 0x1cc015802d027e 0x29402d838b009a 0x1f5c2e682230152) (w 0x1c1c331861b13b2 0x9940b8842100f2 0x208c3f888330e46 0x20bc06288250906)) (q (w 0x13ec09a402b855a 0xc645f882cf0ab6 0x5c4015882906e6 0x120c41187230842) (w 0x20cc06288250e0e 0x294429a855c8057 0x2094383842102e2 0x1eda016c833018a)))) (q (q (q (w 0x4fe015802d0dfe 0x18ac111c0fd00e9 0xac01687b7027e 0xae41980c5104a) (w 0x1a40ae82a50fa5 0x3792016c02b1042 0x350c32c866900ba 0x29345f880d30666)) (q (w 0x96c38380c30632 0x2f9c21087f1163e 0x20840bc88230a46 0x5c4156882f0056) (w 0x1edc41980c5104a 0xb2c49c402b805a 0x84c188814b069a 0x1b3429f853b0702))) (q (q (w 0x130c35589cf11d2 0x27da016c50d15a6 0x374328864f0ade 0x2ea40608dcc80bb) (w 0x29c0148072818b 0x20840bd88228053 0x333455889ce827f 0x13fc35584c30c72)) (q (w 0x14cc280414b8a12 0x3bc68f42a5880a 0x11e4057887e8597 0xc5634987f10db6) (w 0x140641480bd105d 0x6a299c6070035 0x106c27a453581e2 0x188c61986ee89eb))))) (q (q (q (q (w 0xec429384be8adf 0x181e25b853e897f 0x3e2078c0f11095 0x1bfe273883f1c62) (w 0x9e2391c6591529 0x27f41c242798d06 0x1f4440d8a510f6e 0x1e444b47d3859e)) (q (w 0x1c44047484b91b2 0xbfe17f801a811f 0x6a0d1c1a30035 0x9ec07a4295852a) (w 0x3e613d80f881eb 0x6a076c0ed0035 0x1a0400d40f381e6 0x1a1e343801a8d03))) (q (q (w 0x6a342c6850035 0x9c400d42a7854e 0x67e0cf801a84e3 0xada0d2c1a50035) (w 0x9ec0d542b784f6 0x6c613d81b08357 0x6a0d9c27b0365 0xbb400d43038606)) (q (w 0xbbe177801a85db 0x6a43fc9e50035 0x2d8400d49379656 0xc2613d830892bf) (w 0x6a24dc49b0035 0x335c00d496399d2 0x25ce5b2801a92d3 0x37aa4c2c27b1a89)))) (q (q (q (w 0x9ec4de499d84f6 0xb9e13d82e69347 0x1ec2228c4510035 0x9ec37e47b184f6) (w 0x26f613d8e908dfb 0x6a189c3130035 0x9ec49149099212 0x11be13d846e9247)) (q (w 0x305a4e0c27b18e5 0xdc00d49c584f6 0x275613d8a36806f 0x6a01fc27b007d) (w 0x3c400d46bf8d7e 0x3c613d86fe8037 0x9ee44d80bd1129 0x1bfe1a688730735))) (q (q (w 0x1ff20d6ca510359 0x12cc27584db16e2 0x12344118a15035a 0x21ac453869d0556) (w 0xbc36a8d4d0ff2 0x2cb23fec88f01ba 0xc640618bf109d6 0x1ff409187b9035a)) (q (w 0x1234411806d01ba 0x1e3c6a687f90556 0x223c01786d50e32 0x89c42341ad8d3a) (w 0x26fc1698a4f0512 0x47c0ae81030f82 0x21ac40088a7142a 0xc9c6fd47f980da)))))) (q (q (q (q (q (w 0x162469447fd949e 0xccc12386350e5e 0xf541ec89c10ffa 0x11721ecc8231002) (w 0x188c2fe8b7b14ea 0x240c52787fd086e 0x32442f83d90292 0xc5c596841b0ff2)) (q (w 0x139c18c80c30d2a 0x5bc1558823035a 0x364a061c8010e32 0xc9e169832714ee) (w 0xe9c1d5852f1a21 0x1a7a1ecc71902de 0x1dcc3d586170b2e 0x624596875307ba))) (q (q (w 0x223415c812b031a 0x2d6c129872f03b6 0x18441938333048e 0x23a45b5830d0466) (w 0x1104453875909f6 0x1b4273802f115a 0x1c640b782ab1046 0x200406183d9115e)) (q (w 0xa5c49c412b835a 0x1b3464b82d702ee 0xf0c24984d3139e 0x177c2f68b2d10e6) (w 0xf640958403082a 0x208c06188af0d56 0x229c29881330556 0x22b40d6844110d6)))) (q (q (q (w 0x1a41c240c3805e 0xaac14688228257 0x30e06187dd0a9a 0x30c2e582ab1045) (w 0xf242c440c38f1e 0x3a620d6c5fd0c8e 0x28c4758432781b2 0x15c445243d98b5a)) (q (w 0x1a0c483452f84f6 0x2cca30bc4830866 0x148438f46358d26 0x147c26d84a68e3f) (w 0x7ae38c81ea894f 0x1a4c35d85270dd9 0x359c6138d128ff3 0x34743be44af895e))) (q (q (w 0x44e06c81130e42 0x5ca080c5710201 0x15542ae812f107e 0x4e4302841b0c86) (w 0x19a42da847306fe 0x29bc37982a103ee 0x186c38186630f4a 0x43c3ca85230fee)) (q (w 0xdc01042a1821a 0x1f54210808688e7 0x120c03a87bb192a 0x15c634b8a6501fa) (w 0x324161838b1205 0x2dac08f830d0c22 0x28453e805b11d2 0x1eec0b68083089e))))) (q (q (q (q (w 0x106c64a80750faa 0xada161c4fb0272 0x3174474438b817a 0x344c22a88630cbe) (w 0x148c43284fb0d2e 0x290428e813909c6 0x218a227c4330906 0x5b447489bd1796)) (q (w 0x2841868a3d0a96 0x1a413b87bb0546 0xf541cc834100b6 0xd1c1ae8b7b19be) (w 0x16a442c85c5089e 0x2dfc1b5838b0386 0x1a5c3fb80fd08fa 0x290428e813909f6))) (q (q (w 0x148c43284330906 0xb0a050c0bd10c2 0x138c291886502c2 0x120c520851d0272) (w 0x2162050c0a10866 0x2f443085c50bba 0x3f40648df082c3 0x14cc5bf84590faa)) (q (w 0x138c05086bf0d0e 0x120c520851d0272 0x135c09c40a18866 0x15c435f42c389c6) (w 0x29040508c190586 0x28634b84330906 0x1cba106c1890419 0xb0e41185c7031e)))) (q (q (q (w 0x8de50b82370c7d 0xe2e27d8403198d 0x1ca43b983590129 0x2404456840f0206) (w 0x153406e80cd149e 0x5a473289750c1a 0x15ac435880100ce 0x22b43c287dc881f)) (q (w 0x1c1448089bf089f 0x2a2c527844e8a97 0x152c3e0444f9002 0x256a207c44f081e) (w 0x10445c68543092a 0x1d5443588a70f82 0x20f41e285c10ac6 0x125641188a319b6))) (q (q (w 0x153409181d30585 0x29e41488495137e 0x55c20788a30ac6 0x1e3c2e0844f0666) (w 0x1c14308861b114a 0x25d20e9c8230632 0x102425b80670bce 0xe042a0853f0f82)) (q (w 0xccc3ee8157137e 0x229c3c7844f0f0a 0x208c18c870510d6 0x1bbc27d88ad0d52) (w 0x1c140e986f31742 0x14aa0e9c6950632 0x188422782d10956 0x2a1c13a878f1bc6)))))))) (q (q (q (q (q (q (q (w 0x20040e98b5b04b6 0x74e45086950e0a 0x1ff2161cb8d0f81 0x26fc1c582d312fa) (w 0x1f7418c87051002 0x228416184fb150a 0x1bbc3548be309f6 0x1c1406181d30c46)) (q (w 0x354c45686950632 0x1c140e981f30c46 0x215415588550186 0x1f0a0e9c8550402) (w 0x26ea100c7df070a 0xb0e16f80d50966 0x1bba168ce650f91 0x10d4337438b92a6))) (q (q (w 0x15c4034409886e 0x103e3828b6c80af 0x247a21ac78f10c1 0xcda1a9c3531a4a) (w 0x360c14343378a22 0x4041fa41d183a2 0x31413c8de487eb 0x189a21bcba91b9a)) (q (w 0x14745ed84590172 0x1a0c1678b870e56 0x373406284370d2e 0x120c21987f11752) (w 0x15140ab809c8173 0x1994162409d823a 0x1fc404e80c908ae 0x206a062c0fd0906)))) (q (q (q (w 0x1d43db843794a2 0x120c2198a41059e 0x3bc3e9444f81fa 0x4343c5866501e6) (w 0x120c2908de5021e 0x1edc0f5881a892b 0x1eda0f5c4831c36 0x7ac3e8808700ea)) (q (w 0x21e24180fd082a 0x21c16780c51bc9 0x195c12e4087892a 0x2740648459018b) (w 0x21c1d884d70a3a 0x120c21980fd089e 0x1f4a04ecac3010f 0x1164343881b1132))) (q (q (w 0x379416784830866 0x7ae04e85210a3a 0x3bc07480570f15 0x20c447487d3061a) (w 0x197c343867f177e 0x18ac41984830cae 0x27429084fb010e 0x10dc4fe41eb83d6)) (q (w 0x1a6c23e425d8732 0x11541a3825d06d6 0x27429082cf03d6 0x2e42418433010e) (w 0x2763818bf0810f 0x1e3c16e84ef1a41 0xc3c217813506ea 0x41464c85190622))))) (q (q (q (q (w 0xfd440e882b0dea 0x206c01580871046 0x4d41b689208173 0x27fc68a85190622) (w 0xf1c0f5c6f50a22 0x1aac05c8d930d9a 0x208c1fa881b0056 0x21e40e882b010e)) (q (w 0x20ac1b985111241 0xe044ab8cb1103a 0xfd443985050d56 0x20943708087104a) (w 0xac40d40b9810e 0x1ca205cc0b904bb 0x68c14a42cf8086 0x69414a41a385fe))) (q (q (w 0x1d4c1888a1c878f 0x2c9c26383f5874a 0x20ac25b881d0d56 0x3640668ac8885f) (w 0x12dc3be842f106e 0x20ac40e86cd098e 0x21c41286ab164e 0x20ac1fa442f84ba)) (q (w 0x20943558b27103a 0x181a1fac2dd010e 0x2a841fa443789fe 0x209412e842f086e) (w 0x1bdc4ac43f5810e 0x1e740bb8725169a 0x1b1c2fb8ac10f2e 0x20940af83f4885f)))) (q (q (q (w 0x143456943f5810e 0x21c412825d086f 0xfd640d878f07ea 0xfd441884f30629) (w 0x3b4a18ac0b91046 0x206c27982fd02d6 0x37341a380950f6e 0x10cc077815508ba)) (q (w 0x13cc04388250cfe 0x2e441183f51062 0xc340e383e2889f 0x14341eb86e90596) (w 0x2ff45bd866d0d52 0x2eac4058c8f125e 0x20cc227881b05fa 0x20943f884f3062a))) (q (q (w 0x19fc05c8823010e 0x17aa05cc3f51062 0x1df43c78b0d01be 0x132440e882b16fa) (w 0x37340158165156a 0x209405c87d1104e 0x388c10240df810e 0x33bc2a181a50806)) (q (w 0x19a433684b308a2 0xb8c5348c31125e 0x20943f88bab0bf6 0xfd441882f7010e) (w 0x132455a8476834b 0x354091811d00ca 0x20ac01580df034a 0x2e43e88165103a)))))) (q (q (q (q (q (w 0x7f440d8087104a 0x2e634481fe810f 0x193416988f50605 0x2fa06fc6e506ae) (w 0x10543ac855b1d3a 0x20bc09f88210a42 0x2fe38c8087055a 0x1d642ad8e9d0599)) (q (w 0x69638c80871042 0x195470180b50a89 0x164c55283a51aa2 0xe6c1a8834906ee) (w 0x37944fe8493073a 0x20ac201841b0842 0x2d60438821103a 0x156c0d2817113f9))) (q (q (w 0x37404641a58e32 0x1f5c3db878f02ba 0x69428e8de50bfa 0x184430980bf016a) (w 0xbc41886ab16d6 0x20842c88ba9027e 0x206c156882f010e 0x249462487d0811b)) (q (w 0x20c42fd8bab191e 0x206c40e882b005a 0x10ba0fec0871042 0x273c1c082bb0426) (w 0x1aac4748ccd0986 0x2340fe882483ff 0x8ec484408d84ba 0x1c3c668811b007e)))) (q (q (q (w 0x19f42b385cd12da 0xfc0888824807f 0x1da46e1803906ca 0x1fc4415867d0bf6) (w 0x20a40438821103a 0x7fc015403f811a 0x15ac40e882b1036 0x18f208dc0871042)) (q (w 0x2dac308881b0e32 0x379441985fd0836 0x5e4411851d0a46 0x15920ffc0871042) (w 0xdac1cd815d0e3a 0x27f45b586110b56 0x156c20184210f6e 0x1a5c2b3802b0e32))) (q (q (w 0x5e441180c103fe 0xfc418811b104a 0x20bc04388210b9a 0x2360468829017a) (w 0x5bc4fe8e9d0245 0x206c046815702e2 0xfc418811b104a 0x20ca01fc0871042)) (q (w 0x1434015408d8c36 0x81208dc03f1036 0x1a5c2b38a5b1326 0x1fc42ff85fd1bca) (w 0x1a5c2b385ab06fe 0xdc69682e682e3 0x16142c380391d46 0x5c62b3808702e2))))) (q (q (q (q (w 0x7fe06e8b630f51 0x37941998b3916b5 0x5bc52788710532 0x1fc452d881b0e32) (w 0x46c412803f09f6 0x159c2d5837f0b5a 0x20c46a687d10d2e 0x20840b886850cfa)) (q (w 0x2360468171810e 0xfc04682f31521 0x5c430880871042 0x5c63d88c64811b) (w 0x161c1a3818713e9 0x20c211dc0dd0b0a 0x46c412808d02e2 0x46e3548e24811b))) (q (q (w 0x299a046c08d006d 0x173404641718eea 0x21243958386811b 0x20c214cc68d090e) (w 0x46e54886e70236 0xb2e1a4840b072d 0x206a166c0e10885 0x7f441282e7805e)) (q (w 0x46c0678d6e83fb 0xf941bb80b51aa2 0x27f4249839b073a 0x106c2108de50f6e) (w 0x206c05f81a50806 0x16fc01f84fb1056 0x23441489d1105e 0x20c435580871042)))) (q (q (q (w 0x45c13740b583fa 0xe540bb83490816 0x52c4e783770426 0x13fc28484c3199a) (w 0x209205fc6ab0b7e 0x7f441880bf016a 0x207441589d1105e 0xfc2b580871042)) (q (w 0xe92046c08d1052 0x22a205ac5130a36 0x97205fcae10452 0x5e41aa408d811a) (w 0x20840468823007e 0x21d4411403f810e 0x23401f882f1042 0xec414c403f810e))) (q (q (w 0x243c460408d817a 0x208412a88230202 0x22da08dc7d1010e 0x370c1db88291752) (w 0x163c2f8856b1056 0x193c21483470692 0xb8416c8a3b089a 0x206c01586ab0d9a)) (q (w 0x15ac40e882b13c6 0x3534342803f0966 0x208408d882f0fa2 0x21c4108e9d010e) (w 0x46c17388308237 0x10a41a483ee8237 0x112422680270332 0x1e3c0a5c0dd0f52))))))) (q (q (q (q (q (q (w 0x84c2b5881d1056 0x12cc4e786ab0d9a 0x21c410802b007e 0x20c46f283dd1036) (w 0x46c27684eb09b6 0x23cc412403f807e 0xfe0438821007e 0x5c208dc0c90529)) (q (w 0x1b8c12e41718ec2 0x8c1408b74834b 0x237c559844d074a 0x2b046e685f30bea) (w 0x130c41789cf122a 0x2074415883113a2 0x208401f88270ba6 0x10c38d41fd810e))) (q (q (w 0x3ec1658737073a 0x8c2158aef032e 0x237c4c182130047 0x65e559898f1582) (w 0x2bbc39f8d7f0af5 0x1b7a114c4c1190e 0x9763548649173a 0x23da107c213041d)) (q (w 0x27843af82290f2e 0x1b0c25984c104ba 0x1a0410782d31566 0x8a40cb844c8453) (w 0x35ec46f41978d86 0x2bbc32489e08453 0x12d214cc57b0af2 0x112c325864f13c2)))) (q (q (q (w 0x8a426082990502 0x2acc361820f032e 0x19241528a66832f 0x1d8403b85750eea) (w 0x1e6a114c4c115de 0x15d41b885f901a2 0x27842028649072e 0x2bba068c4c10452)) (q (w 0x3444c78ac1122e 0x20ac4b087fb0326 0x209c5598461103a 0x3460438821007e) (w 0x2b0422680231305 0x2782011cab3131e 0x8c259822904ba 0x8a63408ab30d86))) (q (q (w 0x5c64f082a502e1 0x15d457986490982 0x8a203bcab300ee 0x19240b842298422) (w 0x15e46f788df1636 0x34418180770452 0x20ac6e68ab3032e 0x209c2e98461103a)) (q (w 0x1b0c0438821007e 0x3460d2883303fa 0x5c606888c1105d 0x209c04388ed1041) (w 0x2f44148709007e 0x7f404385d302e2 0x344417803f104e 0x1202068c1a51066))))) (q (q (q (q (w 0x14020b8c5b5053a 0xfc4138dcd0b76 0xe741ef8850834b 0x1c3c18186dc8453) (w 0xa66363844c84bb 0x17406e83250aea 0x208401788310f1e 0xfc41380870ba6)) (q (w 0x209414ec81b034a 0x373409f40d181a2 0xfc06889d1105e 0x69409f40d1810e) (w 0x21c40d82ad105e 0x148c43f413f88c2 0x8440708022854b 0x1dc36188df1392))) (q (q (w 0xac2e981a503fa 0xa7441284c51036 0x21c410881d1056 0x3443e8803f104e) (w 0x172c0304023827e 0xfe274894a8057 0x18600583651255 0x1de41c80bd1ba9)) (q (w 0x22aa043c51d1071 0x12c42840d18186 0x14541f440418082 0x8a09fc34d0c26) (w 0x2df45d941a5854e 0x7416741fd8c62 0x278a00ec39d072e 0xbc42a42118986)))) (q (q (q (w 0xa9e0e988ae853b 0x8a165c2610045 0x141c448419f833e 0xb662e0817a859f) (w 0x190a170c5db0045 0x2e644d542e78bfe 0x1c14682861b13be 0x28c469842f38b9a)) (q (w 0x190a186c0c10b9a 0x19a452c43158796 0x34c41a4c52904b2 0x220401a85d5079a) (w 0x1c143fc88031732 0x14a44bc40358c36 0x80617c820086ab 0x8940d8814702e9))) (q (q (w 0x1f0c03582010666 0x190c1e583cf083e 0x341a0a3c0230c0a 0x51c15e81c9119a) (w 0x19ac33686bd0f1e 0x1a4437786590cd2 0xd546988b99061a 0x186c38287f9006a)) (q (w 0xd618c89791006 0x51e01a880305e5 0x28c41c88c391a61 0x1bbc35d88031732) (w 0x1c1430d86910632 0x6d4510878e82eb 0xc6406983f714da 0x8c45887050c36)))))) (q (q (q (q (q (w 0x1aec069852b028e 0x186c34883190dde 0x5d42ea80350e0a 0x1b120a3c857006b) (w 0x180469841758576 0x89612d82248403 0x81215dc6031801 0x188c2b48409121a)) (q (w 0xaf633f8b550c02 0xc362f983c308c9 0x103429380210401 0x1bec55c8901125a) (w 0x1a0449b86db1aaa 0xdfc0b8420188c2 0x5c634d85210c3a 0xee201fc70f007d))) (q (q (w 0x276a1aac51d0a42 0x1f5c6698a5107fa 0x1a41ce43718e32 0x29442aa87b50806) (w 0x1b2425987950e32 0xd94241887b0be2 0x1aac19f834706aa 0x18f438c879486ff)) (q (w 0xe9c2fe83c90c5a 0xcfc0fd87a106fe 0x95444287ad0b7e 0x55c06e89d286ff) (w 0x1e4c32e86850902 0xd6c0c283870ab6 0xcfc1d383d10792 0xe1e29187030d26)))) (q (q (q (w 0xd9439d83890fed 0xcfc3498523070e 0x16b42598320870f 0x1e841bf89cf0d2e) (w 0x17c44f887990302 0xd540ea83450b0e 0xcfc0c283650906 0x6046b183868643)) (q (w 0x29243ca437f867e 0xb7c1e882d30032 0xd9406e80f912c2 0x1a0c34287930942) (w 0x1e641a3837f0642 0x3e61a281d513e2 0x90c1b5869b0e75 0x8c1a3835b06aa))) (q (q (w 0x221419f80f90bb2 0xbc46ac432184aa 0x1e54017879909fa 0xe641ef8377088e) (w 0x1e4c1b283bb0bda 0x8c3d6806d0642 0x3e42db85d90b9a 0x14c41a383350f12)) (q (w 0x1a41c2878e81f3 0xdc40b787b50032 0xcfc3fb84830fca 0x3e41b4836716f6) (w 0xa4c157881081f3 0x1e240f542f180f2 0xbc43cc83bb066a 0xcfc07c87a706b6))))) (q (q (q (q (w 0xbc63fb833e83d7 0x7d40f58a35102d 0x3e419f81810306 0x1eb41b9824283d7) (w 0x17642e688850046 0x2022190c3470bae 0x90c1b583731682 0xd1c01182ad110a)) (q (w 0x1e9c190833f0302 0x7ac1b382ab01f2 0x6141b241eb85e2 0x5e440885d70cf2) (w 0x3e43d381eb0f26 0x3e60f58369067e 0x1fda0c2c98b0041 0x199a0f5c33f04c2))) (q (q (w 0x7ac1b38cdf074e 0x1eb423285f103f6 0x7ae3c88347067e 0x20540f587110fed) (w 0x1eb40c28023067e 0xda43f78791068e 0x205407c87af0f4e 0x203401141eb867e)) (q (w 0x2fb416982f70baa 0xd1c388826507a6 0xd9c04a87b50fee 0x1ebc3c8834703d6) (w 0xcbc19f881501f2 0x30741cc41eb867e 0xdac3da82430046 0xd1c1a285b1012a)))) (q (q (q (w 0x1ebc19f818103aa 0x84c57b426181f2 0x2da42bd8203052e 0x8404a818f101a) (w 0x1a5c13085d50046 0x1e443d383470f12 0xcbc07c87af03d6 0x5ac49942f1867e)) (q (w 0x7ec15887850032 0xf5407c87af067e 0x337c3ca8263074e 0xd1c04a87b506ce) (w 0x61401180f90f5e 0x7ac19782f10f5a 0x3e43d7833f068e 0x61401141eb8f22))) (q (q (w 0x3e43d78347055e 0x204405e87ad0f22 0x21020c2c33f03d6 0x99459741eb8b7a) (w 0xf5404a87b50fee 0xd9c66f8073074e 0xcfc0fd8347039e 0x2f22157c0f90f5e)) (q (w 0x414283851106c6 0xaac01142f182be 0xcfc3fb82af0643 0x29c42dd87ac855f) (w 0x1eb21b1c5b70f22 0xabc3c880bd03d6 0x171c63e802283d7 0xd8c0f588851d5e))))))))) (q (q (q (q (q (q (q (q (w 0x1e440c282af0b6e 0x61607c87af067e 0x7ae01182ab0f29 0x170c42042af8b96) (w 0xabc40880bd0f5a 0x37434242af867e 0xab43fb4363889a 0xb4c08d4369867e)) (q (w 0x46e26189eb089a 0x130c08d80dd0899 0x323c3ca411b8306 0x8c1e88aa90032) (w 0x205471385fb00c2 0x3e43d781d5068a 0x1863c9833f030a 0x18426183630235))) (q (q (w 0x1ebc0ea83470f26 0x18619f818501f2 0xabc2e6869904c1 0x46e1b48885030a) (w 0x3643988c3d0e51 0xe943be8295019a 0x364c26384b705a6 0x324355825f139e)) (q (w 0x1c1418c89be84c3 0x4821b1c2d30f2a 0x1ca43988539158a 0x12dc1d2877d003a) (w 0x1924368887d098e 0x36400c83630d96 0x2543da80cd01aa 0x1eb42f88261102e)))) (q (q (q (w 0x61403086830236 0x60c07c87af055e 0x1e2419a834703aa 0xbd43fb401d867e) (w 0x1b44130c4cb0032 0x17c400e829505a6 0x18406486830306 0xcfc07c87af030a)) (q (w 0x1a6c62e401d83aa 0x3e413087ae85eb 0x1c3440b4261867e 0xb4c13089150d9a) (w 0x1a0c0c181d5052a 0x1842198185067e 0x1ab464b859c84c3 0x1ca43cf83a5096e))) (q (q (w 0x102c13080cd01b2 0x17b43d3836f06ee 0x1764011891d0486 0x46c3d6801d10f6) (w 0xd1c19a87890192 0x221407c87af00c2 0xcfc0c2856b06d2 0x17b4011401d855e)) (q (w 0x10bc43d83c10bb2 0xb5c3d089cf0be2 0x1e244dd82dd06c6 0x2543da856b066a) (w 0xabc0c2833f00c2 0x1ebc3c28019068e 0x14e450a429581f2 0x14e41ce43638bda))))) (q (q (q (q (w 0x98c0f2805b0246 0xa541b180230bb2 0x2543da818103aa 0xd1c1578185067e) (w 0x98214ac0f90f5e 0x28543d3816512be 0xa541898023123a 0x1841a3811b0f5a)) (q (w 0x7407c87af067e 0x244695862c803b 0x1c441328bf90c86 0x17b43da84030fee) (w 0x8c3f78073012a 0x9cc71385fb025a 0xd1c1a2801d102a 0xabc0fd81f503aa))) (q (q (w 0x1ebc0c2833f00c2 0x761b4888501f2 0x2862030c2ab0fed 0x84011809180da) (w 0x8c00e892b0526 0x25601787af02ca 0xa620c84010051 0xa432285b70fb1)) (q (w 0x17c406483b90832 0x2fe40b583d70d6e 0x3b246038bfd12d2 0x1e4413280950032) (w 0x1ffc388801d1256 0x13cc1eb40298046 0x25400c8ae901f3 0x1c4400e816900ce)))) (q (q (q (w 0x8c3ff802f0f5e 0x1e6403080290f6a 0x235c01040298fee 0x65c19240619302) (w 0xad4442832f069e 0x40403080230626 0x1e4419a87890052 0xbc3d7801d1256)) (q (w 0x35aa014c7990fee 0x6040c181f513a6 0xbc3d7815f1302 0x1e643fb8029102e) (w 0x204415a809480c3 0x1fbc5e0812d0032 0xa440b80610ffe 0x24b2014c7990fee))) (q (q (w 0x28ac50b8901057a 0x221403c87a70d26 0x1ad415d88ef055a 0x1c4433f8029075e) (w 0x23ec22e40618f32 0x1e3c1a1801d01ea 0xbc3d7867f0052 0x2563cc80610f42)) (q (w 0x3240af89d30901 0x2ff407c852d0cc2 0x7403c87a7012a 0xed41d783430682) (w 0xbc3d787110052 0x20e2030c0610f32 0xebc1da8061055a 0x1863ca80290752)))))) (q (q (q (q (q (w 0x32406a8ed908b9 0xcd408840958cfe 0x18603087930f12 0x1e5207cc34f05f5) (w 0x1e6403087af005e 0x46e15a802280c3 0x212a096c1010d81 0x5401441858202)) (q (w 0x65e29183f08053 0x59a0fdc77f0a5d 0x1c0c18b41678202 0x39607780e484c3) (w 0x9e2139c4210959 0x1a4c25f4279874e 0xa5620f89468527 0x97205cc6770171))) (q (q (w 0xc6c207425d89da 0xa5e2e482968557 0xca2157c67d087d 0x1c0c3d242b58876) (w 0xaf634a838a8577 0x5da17dc5e31241 0x195c12841778bc2 0x2fe11680be84a3)) (q (w 0x8da189c5b918d5 0x171411442378df6 0x4fe1bc813e8453 0x8a148c5630521) (w 0x1764011425784ae 0xc6e2e88022862f 0x8a194c5d50045 0x98c01142b18562)))) (q (q (q (w 0x93e127802284c7 0x8a037c06f0045 0x6fc01141e383c6 0x70e0e18022837f) (w 0x8a0cec19d0045 0x73c0e6402383ca 0x6ae0e781aa839b 0x99a0d8c1cf0361)) (q (w 0x73c03941e5839e 0x73e0e782b680e7 0x1e52049c5e30125 0x3f46b082678f1e) (w 0x1a6c23e82b780da 0x1e4a197c3430682 0x53447442b7856e 0x37468781230f42))) (q (q (w 0x1e3c248806d1422 0xadc24084fb0f2a 0xcbc03083430682 0x1a6c18b85d70f26) (w 0x3d40788454856f 0x3c6341874f0906 0xcbe16e820d1b25 0x1df419fc4b7155d)) (q (w 0x4842f48b7d0bd6 0x3c4698815f00c6 0xcd43c4806d04ce 0xed41d48343003a) (w 0x18418b85b7075e 0x87c0d542b7856e 0x19e44e1858b043f 0x57c591879286c7))))) (q (q (q (q (w 0x162c27d8d310d06 0x1840d58b3b0576 0xadc1d783b50752 0xda63498345003a) (w 0x133425d836f11b5 0x80c39781d90f52 0x100c0c38793162a 0x17fc582858901d6)) (q (w 0x1e240f9820704b6 0x16441d783b5066a 0x1841a2801d00da 0x358452a803a81d7) (w 0x1abc16e84cd0976 0x17c44e78d930f26 0x162c2c487a10d06 0x1b407581ab06d2))) (q (q (w 0xadc1338061066a 0x1612075c345003a 0x1e5210fc58b043e 0x54c50840eb81d6) (w 0x1e843088a9116d6 0x3ac3d68d050b56 0x87c32b86830f26 0x18400e834504ce)) (q (w 0x16c2075c2b70682 0x54e3d686970386 0x1cc2075c0eb03d5 0x46c3ca41eb81fe) (w 0x172c2df815286d3 0xadc1a0834501d6 0x3ac2e1836882a7 0xea41d783b500ee)))) (q (q (q (w 0xa2203bc153110a 0x287a075cde912fe 0x1b4436584b30c9a 0x3ac0c3858d0be2) (w 0xa044e440eb8d06 0xd3c26188df13d6 0x22140ff8cb682a7 0x1840c78795055a)) (q (w 0x118c6b587a0856f 0x18450a8a1101fa 0x6040c181f501ba 0x175c1b141838f2a) (w 0x1e440c1807683eb 0x1f6215bc2b70307 0x1840c785c703fe 0x1eb405e888501ba))) (q (q (w 0x1c20c1c183056e 0x8c38c83550946 0x12cc26182cb0f5e 0x60406e89e30f2a) (w 0x17c46a680190bfa 0x7403b817f0b12 0x1c60308183062e 0xc9203bc5c50f21)) (q (w 0x3741a785a50532 0x15cc14c8d96856f 0x15d20ffc0dd03fe 0x1dc02e81ff069e) (w 0x1c6038879100c2 0x210203bc2ad0f29 0x1c603888850306 0x223410180470661))))))) (q (q (q (q (q (q (w 0x1b40c78a21052e 0x7644bd87ac8307 0xb7416b82810b9a 0x1e4434180eb043e) (w 0x28542d380cd0306 0x743c4833500da 0x172c0318433068a 0x221403080710f26)) (q (w 0x39f2075c32100ee 0x27e0ee81d9013e 0x3ae3ca815f01d5 0x100c03487cd0511) (w 0x115c32387b50192 0x17c4165832914a2 0x24546c985cf0966 0x1e442e287950e32))) (q (q (w 0x10cc2418a4101e2 0x1e4c07587af003a 0x1dc442806100e2 0x1a4154839a83ff) (w 0x1ed42018b6b11d2 0x1de4528855f09f6 0xb5c00c84e702de 0x1840ff82df05ba)) (q (w 0x17142c887950e32 0x120c52080f10f22 0x3ac3d7801d0866 0x1dc44280710f26) (w 0x1de449183ec81e3 0x1e84291891114b2 0x120c219801d01e2 0x1e5438c80710f26)))) (q (q (q (w 0x115a078c0eb0f5e 0x7407a80190586 0x1e4c07587af0906 0x11f207ac06100e2) (w 0x2dc3da86570446 0x294422a87e50abe 0x3d4273816f14be 0x120c3ca871901e2)) (q (w 0x1e4c21980eb0f5e 0x35a2038c01d00e2 0x115c3da80c900d2 0x2de00e84e714a2) (w 0x640388dd70f4d 0x183a05bc795016e 0x2043228643062e 0x108413980a90a92))) (q (q (w 0x1b43da82950596 0x640ab815d00b6 0x4146eb811d023e 0x18436187950e32) (w 0x2f22075c0710f4e 0x4d4327836d16f2 0x1ed425184fb08ce 0xcd4082851100ea)) (q (w 0x1c43d380610f12 0x1c6406c87910b8a 0x221407580d50032 0x1eb205bc0b70912) (w 0x163453d863702c6 0xd0c0bf81810b16 0x2dc341845d084a 0x7438c816f1396))))) (q (q (q (q (w 0x32403887a7068a 0x1e5407580d50032 0x139c6eb8018816f 0x6603887a7016e) (w 0x1ebc038880f0f4d 0x57c5be40b78032 0x3c626380eb85e2 0x1843c48335016e)) (q (w 0x643d780710f4e 0x5e473187ae8033 0x643c980710f4e 0x7d44b5879080c3) (w 0x1e4c03088851082 0x661a2801d0032 0x7600c88c11109 0x1eaa030c01904cd))) (q (q (w 0x153c189842d153a 0x2a02038ccf306e6 0x1f413180b782da 0x70c194802281eb) (w 0x218a0b1c2630047 0x6062e5817f8642 0x68a0fac0d70b65 0x3b6336865901da)) (q (w 0x68e50380e30e4d 0x1a3a0ffc3170c81 0x812111c6b705fa 0x24ba127c257049e) (w 0x1484043426783ae 0x9ce37d8ac6810f 0x10cc1ae80ef08b9 0xa6624387c6852f)))) (q (q (q (w 0xaa62fe835b0b11 0x13ec30888ef0fcd 0x27fc09a8a3911c6 0xb0e1b98811020a) (w 0x2a6054804d0149 0xf6c10e80310355 0xc620d85fd0b1a 0x1184159807903f5)) (q (w 0x876050885a83f7 0x9b46c180471911 0x63c69c893d023e 0x47a136ca2100da) (w 0x31a021c0430092 0x2e945df40c7824e 0xace5ed8922824f 0x306a178c3611459))) (q (q (w 0x10cc346810f1812 0x72198c7090f7a 0xcd63178ebf01de 0x13e2093c433024d) (w 0xb5c7294341877a 0xd1667987308687 0x246c5b588b71269 0x1aac2b18a550dce)) (q (w 0xd762df88b286ab 0x7d21b0c0fd1d99 0x1a4c515436380ce 0x89c1f38e4286d3) (w 0x293c0c4859f0b36 0xa8c3ef8321036a 0xa241348651099e 0x37468c82850886)))))) (q (q (q (q (q (w 0xb4c40188b510de 0x8b451943718632 0x167c2cd8043103e 0xa8c19081b50312) (w 0xa1414482690ca2 0xd445988b510de 0xd6c62940438632 0x34c451884f10f06)) (q (w 0x1aec74b8529037e 0xaac3118be30cb2 0x3543ef8a4f04a6 0xdc444880430192) (w 0x1a4c01a88b31006 0x1f0a0dfc31905a6 0x55c0ae805b188a 0x224406e811d1ac2))) (q (q (w 0x14a42388d3101ca 0x94c1558be30d76 0x1ebc64a87df149e 0x6fc07e810d021e) (w 0xc6434988030d3a 0x1f0a072c8bb0f1e 0x2f7c02287df137e 0x13c41828782837f)) (q (w 0x26740c788911162 0x19c09181d90192 0x8b669889bf0f86 0x8b43ef82df035d) (w 0x14a40ab81bf0206 0x2f8c11e86590d76 0x6d40e682270556 0xd434988b510de)))) (q (q (q (w 0x2f7c1b0847e835f 0x34c45818088847b 0x814293852900c2 0xaac6da827704ea) (w 0xc643498e970546 0x3f402240899006 0x3244ce88910112 0x26fc3e180670246)) (q (w 0xc840d7823d0fbe 0x22618c86930f1e 0xccc132815d0f85 0xae466a41af82ae) (w 0x6d40e381db040a 0x9d41558204838f 0x1a4c0e383e31d2e 0x1e0a0e3c10f0632))) (q (q (w 0x3a5469888fd09e2 0x197c6da85270a52 0x3c18c83e31d2e 0x1a0c116400f821e) (w 0x340c0c785291162 0x6d402c81d90c6a 0x22440e381f7001e 0x48c3ef80c9133a)) (q (w 0x43c45a8067070a 0x6bc03181bf0bd6 0x21bc3c783210632 0x354021400f9006) (w 0x3c3e1404385be 0x43c02187df137e 0xc643c781af0112 0x3e45d869301ca))))) (q (q (q (q (w 0x15ba021c5271bc5 0x329436b82ef0796 0x16634086b50c02 0xbbc09c86230ff1) (w 0xda436d869300b2 0x226166885280cf 0x1f5416984b309ba 0xda436d8c691bf2)) (q (w 0x222072c90100ce 0x12cc0728139015e 0x31a46fc87d505a6 0x240403383690db6) (w 0x2c00880288113 0x39624882928053 0x35c4e985531a05 0x18440d7c8531226))) (q (q (w 0x37e43ea87f909ba 0x214c07089c8837f 0x6fc09c80af00b2 0x216434985b90ac6) (w 0x1f5425980290112 0x27ca0e3c6db1bf2 0xca43fc81390c02 0x1b6c0e3885b0c36)) (q (w 0x180411b86dc838f 0x186c19487f90272 0x365a0fbc6db0d26 0x214c36e82d3133e) (w 0x1a4c057860100b2 0x18440d787d4845b 0x149c3fc896508f2 0x16e42b1822d0272)))) (q (q (q (w 0x1ad40e381f710b6 0x216403086db0d26 0x271a0d7c0290112 0x71e0c780e1098a) (w 0x11e448487d510a6 0x216c2b181bf12ca 0x149c3fc8a6f0c46 0x171c36d86930d6a)) (q (w 0x1f520dfc08910b2 0x16442981c704e6 0x6bc0df8139015e 0x22436d869310b2) (w 0x2bba0d7c0610052 0x263c559819310fa 0x64e1a7856311be 0x16946f7887d178d))) (q (q (w 0x134448d41bf8ac6 0x57c06e811d01fa 0x214c26e847883ef 0x184442d897703ee) (w 0x149c3fc8db51b52 0x64a0fbc6930d6a 0x25dc42987d5098a 0xeec427885910b6)) (q (w 0x7dc0068273015e 0xf620c9c0290db6 0x71c19489dd049e 0x186c18e82730faa) (w 0x2bc429805916aa 0x186c3fc86db10b2 0xc5436e40598d26 0x180402c83691732)))))))) (q (q (q (q (q (q (w 0x1b6c30d87f90026 0x2c24285853c838f 0x56c2b189c7032a 0x268c262844282b7) (w 0x1b741698de10faa 0x10c00941958052 0xa40ca86030c02 0x3840ad40438db6)) (q (w 0x10c2598df90faa 0x216c4bb885d007a 0x1b6c0448859038e 0xa2c29540438052) (w 0x35dc06986690d76 0x29b2070c61b0632 0x3841c181cb0632 0x26c40e940e18c36))) (q (q (w 0xc14278881882b7 0x340c31a85290026 0x1fac3b9869f06d6 0x36406a80fd0e52) (w 0x285409080c9015a 0x231c44e803d110e 0x17040af878f00da 0x38607088d102b6)) (q (w 0x1ca45b4879f15f5 0x32dc1e28063131a 0x840af8cdb031e 0x15ac01e888708c2) (w 0xd6c66d88c682b7 0x7341514195868e 0x1e0c110865f0556 0x1fac6e984f1032a)))) (q (q (q (w 0x250c06a85290a4e 0x48c07e80c90f1e 0x2344349815f15ea 0x2c920cac06d0632) (w 0x172c3c78e97031e 0x35dc0148191118e 0x28820e3c61b0632 0x11d45368473036a)) (q (w 0x64406988c7038e 0x186c23080290632 0x65644e8195038f 0x72e3c7806d0745) (w 0x73631084a50c89 0xbf45fc84f30eb5 0x32406a87ed17fa 0x1a0417b86d883ef))) (q (q (w 0x4c00b80608443 0x13a426c800d801a 0x27c46688cce8027 0xb1c334824f0b0a) (w 0x1b0c014892f172a 0x5e18b867d0bf6 0x18b456881e50c85 0x7963278ac48053)) (q (w 0x52c22483951422 0x8f60178852845b 0x512145cb9f1bc5 0x83c4a0414581ba) (w 0x1694226842910fa 0x267c5298563064a 0x1b0c06e814510b2 0x8b20a2c5bf109e))))) (q (q (q (q (w 0x16fc22182db154e 0x7941ca420f81ae 0x16fc036811f0892 0x8b601c81aa83cb) (w 0xc5c2ff82570c8d 0x148c24f8c588547 0x7940a542c78d26 0xadc3ea8b3707ba)) (q (w 0x37422182df05ba 0x52e42e884f0966 0x111c02083771505 0x21642b180f710fa) (w 0x1062df885d133e 0xc1c1cd84b900e1 0x16fc1b983bf16f2 0x269411a40718ac6))) (q (q (w 0x1c8a11ac61b172e 0x69e30581a706be 0x1cec37983f9058d 0xade29184330906) (w 0x314a166c16f1a21 0x1054310864505ce 0x62e0b7818a85b7 0x32177c0750f89)) (q (w 0xb2c1c88a31082a 0xc1e30d86630652 0xc5620d86050c85 0xc9600580110031) (w 0x43c1afc0571a1d 0x2c1462981a70032 0x19b419282bb0c0a 0x29345f182b50cd6)))) (q (q (q (w 0x3420d86950a46 0x661048319013a 0x1964271835b0061 0x5419240318cd2) (w 0x28c40188c52834f 0x11a4598800c8063 0x2f22192c48314ba 0x239c329842d064e)) (q (w 0x6742ff850e864f 0x21ac088888e86c3 0xdc6353885286d3 0x6fc1dd80e50271) (w 0x2244cf88591566 0x1a7436186fb0db6 0x16fc1b887f7109e 0x1132072c85310b6))) (q (q (w 0x3743d482110fe6 0x10418b81a50986 0x216c07288630986 0x32020c85710a6) (w 0x4c36e40e58c02 0x6fe38186db0c06 0x3410282c912b9 0x1b6c01f81bf0c46)) (q (w 0x315202ac40d00aa 0x67c0d6800d082a 0x34ba0cfc703062e 0x4c0a241ad8462) (w 0x1fdc38186db054a 0x6fe429869d071a 0x128c3dd87cf1cb1 0x353406e814b0faa)))))) (q (q (q (w 0x148c38181a50297 0x216c0df886310b6 0x1a740208853071a 0x64c0d740418642) (w 0x218c3c080890086 0xa2a021c1a70dc6 0x3784006852709c2 0x64e37d86db04e6)) (q (w 0x1820d3c6db0025 0x2e00a800b0022 0xb3c0af8d1d066d 0x1522008c891112e) (w 0x1442d685b10706 0x38e411b892c802b 0x14630d86910df6 0x6be02089dd1ac5))) (q (w 0x1b6c02c87f90271 0x186c37188630f02 0x21642e2815300b3 0x1040058857035e) (w 0x273 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1805979735667294212),(5,163),(6,14631420108),(7,5192928284125454917917385645949024),(8,1008922871676461140),(9,139103322218702),(10,74357498236005668642996367),(11,77380587539285588705968168),(12,42540468493654020131059603209426739241),(13,544757999005658408721193205812),(14,80273342496888),(15,468412297619251205),(16,1026874047126208553),(17,1040428281952796712),(20,2854841154338334020475166817121331364936941609),(21,544961945942671367),(22,4686036002956273950786),(23,16980385985),(24,348490853286035649007858683160196473593897),(26,1148544913606451296),(27,15504023604),(29,69827377872919),(31,139103322087612),(32,1148544363044741160),(33,5172583966336094145556506041032757),(34,2751643665),(40,9408979022453585797282),(42,9408979012007084130466),(43,1107994922492248199),(44,631419243914310362128821747809),(46,55531981676597),(48,9798992004),(49,29139809861637),(51,77380661434342774962143284),(55,79723788017704),(56,38085775548871432930517058),(57,75325540171817),(58,180241),(59,136898996650116),(60,139102516093015),(61,207993875794555024665588318212),(66,6913007703),(67,9150598493086072537208),(68,9445881522747860508834),(70,136904298946775),(71,139102986444973),(72,29139809861661),(73,2555858464184223903071265800699922),(74,76472417349469880168390677),(78,140202833731774),(79,2535563675180585117126253688782856),(80,1040455223410860224),(84,7674638256168252833927),(87,140204712829133),(88,139100904914972),(89,10133774368),(90,15053115179580162408514),(91,8301827553025110147208),(92,9408979025201693687970),(93,262468980880201815603684622340),(94,2040039),(95,572014334193311791),(96,127008962699471),(97,1013427576855535702),(98,9039940546092263465166),(99,7748474770410060284051),(104,1117016417008885846),(105,1148544913472233662),(111,5132053815797784514623326726635605),(112,2854842515301404724211033537549757922140651561),(113,50583239294995),(114,139104127500494),(115,15436669071),(117,477434892654313538),(118,1130498624762978356),(120,4612163453320444960834),(121,117107988668468),(122,8301741978034516303912),(123,563007134804648013),(124,77380587498686663619158069),(125,468429892288651341),(128,8322211925),(132,218259367059460),(133,2515281262251981731506388558430236),(136,58280626528322),(137,144295842370696156140246871918623695454214),(139,468418346275315733),(141,16711688232),(147,74357424381469331945603206),(148,986374640124461203),(149,3557007377),(150,68177841807427),(151,102266460979345),(154,6308945990),(156,5172569111056360897000929489231912),(157,9445872500154771898583),(159,572025879065714767),(162,633901772789637476131676004405),(163,140203236524128),(165,5192853998654973151006905386836021),(170,8449599695888791535749),(173,5111699575142935409869115102076969),(176,8523377663884393971817),(177,1040421683607961640),(179,5755942663878540451868),(184,8523413699279086829775),(186,69826370838587),(187,32946918338680239438708780),(188,123703179010133),(189,66527433515093),(190,468396903785209861),(191,16912449576),(192,138546787590249),(193,20771337627079353574700221342639341572),(194,68177841971287),(197,633893309312767016789217656989),(200,1148544913941995682),(201,1148557007630123165),(202,348491517981106223452673149543583629082665),(203,1148541615004549206),(204,10773348923201055662084),(205,9335178527112722612397),(206,125905692565544),(207,77077470622648143599534120),(208,10000015401),(209,14942277077604128309252),(210,426024),(211,1148557008301695191),(212,1139547059529613432),(213,774709854475821097),(214,33551602465282556351012870),(216,1026911433608568873),(217,1026915284114505781),(221,1324083581899038726),(222,88859885123832280323784710),(224,5838708744),(225,15503515688),(226,68725852823612),(227,42540468503557842307763550463078441001),(229,106109382336553),(230,77380661339767734288375984),(231,136352327180329),(232,17614360195763416514307347751828004868),(233,17114513494),(234,108312969494662),(235,17249050744),(239,4095636590562067726380),(240,468430990793383983),(241,15637487656),(242,299613529841725471283082502164),(244,16711991398),(245,218257487486985),(246,9187491979584290947217),(247,722988418703555085364703068164),(248,37480611392548597035008028),(250,46731190476808),(251,633902076238672103829936709653),(252,262470492037476332792856092678),(253,1139477233024032821),(254,2535563673064042631635110694584352),(255,8781713154505847472168),(256,9408979006507712938025),(257,68723436593188),(258,102266259734690),(260,140202833830081),(262,4021858611570007154696),(263,2454434036463415060751013535719453),(266,1135037413527748797),(270,1013428127954108518),(271,604184865318429929678664278057),(272,9445872513899807907892),(273,9445872510600132173981),(274,8707732500884695056524),(276,4464566976134622248968),(277,9187478468785342161058),(278,887303695665373225),(279,468430990793498671),(282,633902378396425620482678194338),(284,1135033558257049705),(285,73753182904656193364074549),(286,139103322144852),(287,1139547610023682263),(288,46732801286176),(289,66525151658025),(290,72240992360238508785410188),(295,102266460979240),(296,77380661398322226495422679),(298,136904567431383),(299,11879686184),(300,9408884439714182652111),(302,1139540463197593652),(303,572024229798355023),(304,1148541614803247264),(305,11879456808),(307,1139536614571606136),(310,262474724126350168241903837204),(311,53332018831392),(312,1466420),(316,1040457422635442381),(317,116556286443604),(318,8117504253867792375965),(319,4501446951832146714645),(326,2751701012),(327,1044962122311327879),(328,544992186538917895),(329,1148544363515281623),(330,923344037020311688),(331,73752592532275843491405957),(332,1121520017039089871),(334,139103322161238),(335,9335088446322269692009),(336,77078097838972098397601943),(337,1153047412648288296),(339,14362329174),(340,1044961021927202980),(341,1148555360443310255),(343,1139537714687484116),(344,12952436776),(345,4949452702198146668771154420998197),(346,1035949974515990675),(347,633902378211949169247122006206),(349,1148541614467416226),(350,9445881521099196694690),(351,1148545463832027298),(353,614086268684119836806515318871),(354,968382232652865668),(355,77077507516135194125549774),(357,12953460776),(358,9445746397714998370461),(360,9150233644883486515220),(364,544992185599828009),(365,5192928282916750504275337532514345),(368,16712015912),(369,1139536612759576738),(371,9445804948358646071469),(373,1463717712080592900),(374,851275997957562420),(375,126453501706262),(376,73752924578173869939130501),(377,9408879935014238167202),(378,968371787560828991),(379,139101174472756),(381,33551455035463848864268334),(383,103915459944500),(384,876630),(385,139100905775156),(386,1031444175731146949),(387,9445881510652963987496),(388,1135012671898640437),(389,2150173129678587110607332194140201),(390,4612235524109293625421),(393,110621361619237330831917126),(394,9445804946159421489325),(395,15638241320),(397,128108608659496),(400,1581096),(401,1035913684323213340),(402,1153045214095122592),(403,2150190462048136699010205729857577),(404,15638257704),(406,38388006936217796809031732),(407,38388006927186405009727496),(408,628950013702551278729628917895),(410,626472923480635260636018819192),(412,2515281262251981731508037960089628),(415,68725987041312),(416,262472305868950137101928120336),(417,68723436593172),(418,1787985682753929225),(420,9408884439713444389057),(421,140204444524760),(422,69827377635407),(425,15089828501749435277344),(426,172884213733463819398723349341585698930732),(427,626471413061253009550160543838),(428,11953940565911115702276),(430,1035951067718557792),(431,5172623583440514764336772930519175),(432,1040457422299570216),(433,46731995881489),(434,116561924366468),(435,125358017388676),(436,963886875604164694),(445,14160814167),(446,12027736550504854511622),(448,563017030140936269),(450,29139004432392),(454,1117016417009041600),(456,9408884439712974512304),(465,53332018634760),(466,15053020595190753755202),(470,68726255476821),(473,69825901322327),(481,68727664648261),(483,73752924452052736723288116),(496,1121517267924459716),(497,968378385436033159),(509,1026938377012428841),(516,117112150016204),(531,119687567288493311418531906),(536,1648386740299874350),(538,16643981364),(539,8523620411),(542,66527634972742),(545,414377898989232148),(546,628949711360505988119847649435),(552,4787215711312250152694669764755508),(553,136349106503689),(555,990910679573102740),(559,9261364524272049627284),(566,9408879931164470280232),(567,5111711971772292256281481385705525),(569,1040384846008320041),(572,77078356160941475810156706),(573,32039854985043497655091209),(581,1026937276158353449),(588,14757823148216879308818),(589,1139536614906896436),(590,468400752277233669),(591,9408852906269715611783),(593,9445746397716004708497),(595,1148541614735728785),(596,1769950940997263366),(599,1139534415213011132),(600,29140346839060),(604,468430991934496847),(617,2150173130585465956269840052797468),(618,22542136090629),(631,3556950021),(634,1139534415682797773),(635,76473634929166983102111922),(636,262472305868950137102397882384),(641,14362001460),(648,745559),(651,69825297096763),(665,1013428127953821748),(666,117108525670452),(675,9003002018649833971859),(680,8523620432),(692,15436906723),(694,37782953708079925550268453),(704,73753072152125359902728340),(705,17046528094),(720,9408956492909435781240),(721,609133602644441471966393925640),(722,59380540940373),(723,2751725590),(727,32039854985043497655132164),(751,66525822763049),(754,1139528366354800724),(757,218257487486980),(758,57179973910569),(759,3837161480654375944197),(772,118207835963539),(779,69219305198682468769243342),(780,77380587552798587014054061),(788,77380661434351572665778333),(789,1148541614467752086),(790,1144045712428351662),(793,631423777164660360175984369734),(794,9408839394920943370390),(796,572025879132741702),(797,1026879545892315177),(813,1153060608063275196),(817,140203236532443),(824,1121515617112555606),(825,127008962699399),(834,16443547700),(835,16443416628),(837,4949472509238775234883043349209222),(847,97926828761958441661038596),(848,14647012061239996235797),(849,1013431426488991772),(855,68726724976693),(866,69826370846779),(871,9261310487124506099878),(873,1139533859148005463),(874,138552828133500),(877,140204712845519),(878,1153060608667254972),(880,6510272582),(885,69826371108911),(889,1153061708313116862),(892,2150183033198864486649485104529412),(894,348491185552484628286462855077694815780917),(895,572025879132758024),(905,69827377741871),(907,563017027187785773),(909,1751936540138848260),(911,74961702855364405498650744),(912,1787965337157812228),(913,1130533264211607716),(915,1823994134176776196),(916,1842008532686258180),(918,1062977069368344687),(919,57177826205732),(920,218257487446025),(921,887265758219247657),(922,468412845562855429),(924,3252517),(925,9076811516241478590662),(927,3350821),(929,3252519),(930,563005482315620381),(931,3350823),(932,1769972931565568044),(933,8523620444),(934,1783483730447679532),(936,1819512527466643500),(937,1842030525603495980),(938,3837377684773577949189),(942,3350833),(944,14499618272979467206722),(945,8302021239699487768724),(946,8412417905886226620444),(948,139103724937380),(949,14647106646730057334788),(951,3252549),(952,3318085),(955,68725651234869),(957,68725987008597),(958,14610298737421724516418),(959,1139537163924217958),(960,17248010364),(961,9003002018100078477460),(962,68725986730013),(963,3318097),(966,549710667369995814319500083332),(967,1581108),(985,631419243840446821342454792354),(988,9371959417022582866041),(990,1153060607526371541),(999,12886081569),(1003,1071986468787331217),(1018,1121517267924459668),(1020,1153061708313092311),(1026,4612100396325907177492),(1029,9335151500565344010402),(1031,6510313559),(1033,207993875794555023565875363844),(1036,8449599695888791928980),(1039,2150098844208105591415721020260358),(1046,9445746396616225120463),(1050,490925348289355796),(1051,572025875709927444),(1052,1117012568181407864),(1053,1139533865389334624),(1056,2039848),(1057,9371972879434429931561),(1058,17282032914403956932462165568325222404),(1062,1044962121573064870),(1076,139103657795686),(1078,14905446626656480772125),(1081,69827377619015),(1084,2211045119104011747347490360803356),(1092,9445746397715736666272),(1094,454892702644117512),(1108,554003234286264358),(1120,2039860),(1121,53332622876701),(1140,69827377741886),(1141,4686036001857030864941),(1144,97926828761958442332684358),(1148,463909249089871880),(1151,1153061708313116883),(1152,140204712960188),(1153,66498963579883003948712076),(1154,51682885394454),(1157,1148557009912430812),(1164,1067469668241670228),(1166,56630687858729),(1167,1842008535035191302),(1169,702644564997996597),(1171,3837242549296160636935),(1172,38387158331941711203450884),(1176,1153060608666992819),(1180,262470492037476332793191841836),(1181,74357424422003927749927046),(1183,56630687997974),(1185,633902377621617324592161013894),(1186,126457864577158),(1188,1153060607593439420),(1190,1153060606586618013),(1191,544758907138607916221928480809),(1192,14647012061239996211204),(1193,140200551743650),(1194,633901771608649527651604340804),(1196,69825498669118),(1201,1153060607525888052),(1203,4501505510174121058354),(1205,55531041890345),(1206,9003056068993060839629),(1207,1139547610493419735),(1208,9297861642864761839648),(1209,7859209280796557885492),(1213,2150190453584585897409895756611588),(1218,864795044049289269),(1219,9335183032362355490978),(1220,77380587606836831250038941),(1221,463926291520200745),(1222,3557064723),(1224,9224471042172615540923),(1226,125357211459689),(1227,1153052362061250641),(1228,90713266470932),(1229,887264658506293289),(1231,125357211164741),(1232,626471412470835603103376736413),(1233,85767611654165),(1234,1153052362061512877),(1235,1148555905367113890),(1236,16711860310),(1238,29139205799955),(1239,5838807072),(1240,6510272553),(1241,62870636653085369849487502),(1242,10133700616),(1243,8117414155484147056661),(1244,16711843924),(1246,7084410015748688412725),(1247,9445602264933595324561),(1250,4949472509238775234855552806846517),(1251,414377898519330836),(1254,6509895700),(1255,69827377856604),(1258,85771907293237),(1262,127006479278120),(1267,6912925781),(1268,1153061708313116865),(1271,69825297104947),(1272,1139538264443338916),(1274,382843355278901268),(1275,46732801359908),(1276,9335174028461703037104),(1277,71333560125763489279221905),(1279,8523669591),(1280,16913473660),(1284,436900846605959197),(1286,9335169515514951745656),(1288,46732801286166),(1289,122602056810528),(1290,2751725588),(1296,55528894308390),(1301,9408979023550479835298),(1302,9002984003701568995476),(1304,1153052362061488304),(1305,57177826205734),(1308,4058752127208035762198),(1310,139650863194285),(1312,8523409190731657134287),(1315,1117010915222388856),(1317,83015275544584),(1319,869298643609600157),(1322,314470321470415540720478142508),(1324,1148555359436914881),(1328,1144052858179518559),(1329,56631157776406),(1330,9076811516241478590614),(1333,8523538517),(1335,1153061709118496990),(1337,1040457422433992870),(1342,17248821372),(1348,1139534415213011092),(1350,8707908152267560771760),(1351,9076838540037124833391),(1352,69827377872958),(1353,77380661402821425928437922),(1355,1148541614803321039),(1358,123616465476733269268643844),(1360,68725986926624),(1363,55531511914525),(1365,9408979015856448610466),(1370,572010485097168925),(1371,572010485097603104),(1372,1148557008100319422),(1374,5704515603),(1378,468430992672219143),(1381,55531042111529),(1385,8523595835),(1387,1787975785739788320),(1391,68725651234845),(1392,69827176046639),(1393,68725986992195),(1394,139653010145313),(1395,32040297616812779986280454),(1397,2751643668),(1398,1144020420103487504),(1400,609133602644441471966393999392),(1403,3910970979345934680080),(1408,1153049061915754605),(1411,486445391383175204),(1414,53329870954518),(1417,6510313489),(1423,9408839394919600980130),(1425,563003286044188704),(1428,127558852821167),(1435,1013431426019229853),(1437,9408947485158948569250),(1438,74357719596934553157623974),(1441,62870636594536924620898437),(1443,68723033800733),(1444,77380587606842881651040413),(1445,604183655986736918782690312340),(1447,2751627281),(1449,109408185516073),(1450,140204712976574),(1451,52231030439944),(1453,106115355779234),(1454,9076798001593969721415),(1459,1144052860663341242),(1460,66523675041828),(1461,69827377872990),(1467,68725181661213),(1468,563007134804754509),(1469,130307430326404),(1470,6510207008),(1473,21103644608692306372651941468485763076),(1474,14966907031),(1475,9076811514592278274198),(1476,1144052860663316671),(1477,53332622442513),(1478,6510329873),(1480,9335178535360133865692),(1482,1153060609606852828),(1484,1148544911525945506),(1488,9408979023553499766974),(1489,119687567256963715040862274),(1491,495453140528414799),(1499,6493974569610265034833),(1503,9076770979996407218326),(1504,1148557007496159389),(1505,563003285440143392),(1508,262471701406067351385574752260),(1510,972895731307823239),(1513,5704802357),(1514,12952707139),(1517,9003002018649834406021),(1518,9187469459386929922181),(1521,1153061707239112879),(1527,5839020054),(1530,8120721449),(1532,9445872506201683009693),(1535,9335178530960543547549),(1539,139101979811997),(1543,9408960992110882447510),(1544,1153061707239252158),(1553,9076770979996205637767),(1562,6979870728),(1567,9445872495206566863053),(1570,7563957791726800871560),(1573,572025876313808919),(1574,1153051262549876912),(1577,1117020816129425449),(1584,1148557008301646017),(1588,140204712960220),(1590,752158319288533062),(1592,5192923327529446928499778981732509),(1596,991299),(1604,2109623158496576760461501847879684),(1605,118478567708927282362253318),(1607,1139540462862344349),(1611,563017029805056045),(1612,8523538514),(1613,106115691282594),(1614,563000534513369133),(1620,544996034964398118),(1622,2150158273189152981948456065581074),(1628,633901772789241148365995319316),(1635,6510329936),(1637,140204713033921),(1645,4464575992129231691817),(1647,125358352932996),(1648,468430988847120391),(1651,1139532214645293084),(1657,6912925715),(1659,495453140528414807),(1662,54432000286740),(1664,56630687973398),(1665,1148538315932745878),(1670,77379554490085665703985309),(1671,9408852905719624155286),(1672,9445746397714998100125),(1673,1139534415213011140),(1674,8523726935),(1675,544991085618315332),(1676,46733271195701),(1678,53332622811168),(1687,32038674249289998237229062),(1692,454892702778335252),(1694,116558701961237),(1695,139654687866920),(1702,68725181423645),(1703,9408965508355497230498),(1704,32039855016569794759639046),(1706,17114325164),(1708,119688268305299409180672066),(1710,589329282504707858800415850583),(1712,46732801130504),(1713,140203236565158),(1715,1139534415213011077),(1716,1342316552),(1717,1148515773058433174),(1723,9445881521099197178046),(1734,55531914207237),(1737,69827377856572),(1739,46733808074805),(1740,454896551270432809),(1749,149741855825782718108185127149784916967428),(1750,238715522013962260),(1752,1153061709118496958),(1754,1153061709118423233),(1756,15033172020),(1761,1099008066954502340),(1765,1639370194458083389),(1767,69827377356839),(1768,68726724984883),(1771,5838905373),(1779,88859885128367218314510359),(1783,468430992873914404),(1785,17046683688),(1796,47833252274185),(1826,9150566957442246238328),(1829,9150661540731674001528),(1834,37480611401557445557133340),(1840,16711680052),(1841,53332153114677),(1845,10804707336),(1858,126456723087465),(1866,122608030015634),(1877,126459139006569),(1882,436900845666435081),(1891,9445777927860393476271),(1896,727940178934488086356751859717),(1897,66498779238544706290983045),(1901,67405252188283597323616392)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755209 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4e442b8e6310a9 0x96420d800c8273 0x148c5378669046a 0xc520a9c6630e06) (w 0x1bb415e819704ae 0x1a440e185ad0cd2 0x65e38183290c36 0x2c020813902f2)) (q (w 0x1fe41a4800c8273 0x29620d7c61b0e0a 0x1b2429d86a909f6 0x17c40d786d50986) (w 0x18fc5188aab0806 0x186c19480350722 0x10400582cb0e0a 0x1c1c18340358272))) (q (q (w 0x6940208139006a 0xca451881ae806b 0x4e616587050c36 0xca400582bf10a5) (w 0xaa01ac0350082 0x2904006402b8372 0x1a1417f83c68083 0x6fe06b828c835f)) (q (w 0xd20fecaa103f9 0x10c0e942118b96 0x72c43142358202 0x1e0401080890397) (w 0x2c08081d30dc6 0x19c1004237806a 0xd400582371176 0x1b8c3c0810103a6)))) (q (q (q (w 0x2f0c19f84268403 0x2b8c0af8ad71646 0x118411bc301006a 0x7c24e844c84b3) (w 0xa2e382800e84e7 0x1e3c00cc25b0031 0x1c0c01a869d10c6 0x1a4c2918a92854b)) (q (w 0x72c45d42bd8e06 0x10c42b41cb806a 0x22c446187e08087 0x268c25989c7031e) (w 0x10c51589010dba 0x149c00686010326 0x2d5455c86db09f6 0x1b8c3c082010396))) (q (q (w 0x10e34980350016 0x72e021825910ad 0x72c3828259001d 0x215a007c0430d86) (w 0xc6443140438516 0x2c02c82348397 0x2c04483190402 0x1660e586e30f02)) (q (w 0x3c02c831910ad 0x17fc0408224801f 0x10c0bd823680b3 0x5ec0e9800f0d86) (w 0x1b3410986c8801f 0x1bc435d800c8403 0x148c3498703013a 0x1bcc30d82a48427))))) (q (q (q (q (w 0x1c0c0058ab9057a 0x122c03342358a46 0x31840d3805518d2 0x8d202ac7030016) (w 0x15601a80550396 0x186c033c14b10b5 0x6429187030de6 0xaf402a80350d3a)) (q (w 0x1c0c379861b0016 0xb141af414b8a46 0x3b415a827d00c2 0x186c15e809d166e) (w 0x19ac109841b0de6 0x1c0c29186f10cda 0x193c6d541a78d26 0x2b7c06b827301c6))) (q (q (w 0x69c3ea84cf16ee 0x154180884f10b6 0x184400582bd040e 0x1c0c379861b0296) (w 0xd40bd81d30a46 0x74c0a5878f001e 0x19a071c00f02f6 0x15418c85230e06)) (q (w 0x173418c848a80cf 0xd4005806702a6 0x90c2038d5080cf 0x1f3c1b58af1157a) (w 0x124c21c8d030f76 0x1c0c59b800d0946 0x74c01a85230d26 0xd9439141a782f6)))) (q (q (q (w 0x1bb410c8c5301da 0x105431082db134a 0x1c0c01a869d034e 0x5ec0e985230d26) (w 0x4c44db8a1481db 0x22c27582b502ae 0x3b41d383ab1a22 0x2da401581870536)) (q (w 0xc04291870305da 0xaec01a806710b6 0x2c0bd81d3001e 0x3b6071831d063e) (w 0xd407681bf0fa9 0x343a076c0e30632 0xa844cf885916a6 0x1c0c30d88ff0d26))) (q (q (w 0x54c2e683190a46 0x74c01a800b01da 0x844071800f02f6 0xd42e5800e81c7) (w 0x16946298b00801f 0x1540e940ed8ad6 0x52a02ac00f02f2 0x106c076406780ce)) (q (w 0x40c0d781a710b2 0x2d3c02280c901fa 0xb6c42d81f50faa 0x1a7415d82710f1e) (w 0x1c0c07182470016 0xd4033806d0602 0x4c6007817903a6 0x128a0a5c78f0f75)))))) (q (q (q (q (q (w 0x33f45d341a7966e 0x1f5426780d703ca 0x21641738611034e 0x1e3c16d885b01da) (w 0x4c40a584210576 0x38c123800b0d3a 0xc0429180550e06 0x5e40e9803500ce)) (q (w 0x186c4f44055801e 0x90a033c7030a46 0x1a4c01a82a116ba 0x148c381861b11fe) (w 0x54c2e68067133e 0x2c007817903a6 0x3c2e58054801f 0x36b40e8400f806a))) (q (q (w 0x32a40af84d50246 0x224c30887db1a7a 0x2c0448ba10326 0x22443828867112e) (w 0x214c18c8695006a 0x2a842d74055801e 0x57c19f85a716fa 0x35e0af80630113)) (q (w 0x225c02a80e3913a 0xd4007889110ce 0x3c42988950f1e 0x154008888e80ab) (w 0x11ca008c00f112a 0x225c2308ccb01c6 0x224401a885310ce 0x156008861b001e)))) (q (q (q (w 0x13ec354838101d5 0x332c0698d77113a 0x186c02a888f0632 0x219c44b88910022) (w 0x4600788530e0a 0x1c143c780190575 0x55c69e8a148033 0xc9c27d8889059a)) (q (w 0x12341b985df0972 0xeec3c78019111e 0xc64104809d001a 0x2c34e88950b82) (w 0x214c3828867112e 0x660078011006a 0xc546ae81c9134d 0x3427d86690cda))) (q (q (w 0xc6404e80d31aee 0x2e643318067111e 0x2c00880190c36 0x3e00788530e0a) (w 0xdac1c789b50c69 0x11e426e800c8023 0x6634980af0db6 0x168c03d80110e69)) (q (w 0x1a4c22081210246 0xe6201ac00f0866 0x26b439840558e62 0x4424085a301fa) (w 0x293c4fd401186d6 0x188421187850646 0x674151863f0552 0x8e42db8eab0bfe))))) (q (q (q (q (w 0xb2c007835d0032 0x1a4c59d81f30e0a 0x3bc0aa40678016 0x38e2b0859880f7) (w 0x2c007801902fd 0x79c0bb86ae81d7 0x4c6328871681db 0x4c20a5c6330b32)) (q (w 0xddc0dd859b1152 0x10c41038d550296 0x1df43a186e303fa 0x2a845be87610f46) (w 0x1a4c0084131867e 0x38a008c00f0866 0x353c33a80e38c22 0x2c10289a704ea))) (q (q (w 0x190407185868297 0x52c12b85ff033a 0x89c00888f10806 0x1df43b780ed0262) (w 0x11043498b7d067e 0x15ac23083010866 0x2a8418b800f0d06 0xc4c190885881c7)) (q (w 0x1df437180e30022 0xc045be87610f46 0x57c19f8aa108c2 0x38e190885a8023) (w 0x3ac0718c790021 0x2c00780190086 0x17ac350811c8023 0xcfc3aa8b7d0efa)))) (q (q (q (w 0x213c42c8b7902be 0x16b42b08863028e 0xca409c81c31ac6 0x6434980110c36) (w 0x2c2308301001e 0x440338e848023 0x70c6b1899480cf 0x69400880670272)) (q (w 0x2c19481528023 0x1fc03780a280cf 0x93c1518173138a 0x18ac18e89530632) (w 0x1c0c15b8251064a 0x1cec24f894501ce 0xb1c54b84e70d26 0x2c241843300ce))) (q (q (w 0xd9c01980a280df 0x5cc0cf81cd03c6 0x1af44b9824f145a 0x1bb4273806f0562) (w 0x25141d38621152e 0xb1c49d825101ce 0x127c39d832500ce 0x1a4c00887030906)) (q (w 0x46005800f0866 0x382019c68305e1 0x71c0ca88d102b6 0x1104431870500cf) (w 0x2c00780190022 0x1fe18080d680df 0x440378bf508c2 0x442e5804280df))))))) (q (q (q (q (q (q (w 0x2c007801900de 0x3c00c88628087 0x66021878f0016 0x22400084d50069) (w 0x442e5806d02be 0x445fa84610602 0x36e200cc0430032 0x1f5200cc0190086)) (q (w 0x1c1c273868701aa 0x100c2ae855708b6 0x47c2ef81570192 0x90c03683470242) (w 0x3f424180110866 0x1a4c39d836b0c56 0x3a008c019001e 0x14a4293800d015e))) (q (q (w 0xc1440c40198022 0x6600c817e806b 0x48406681030225 0x1cc2021c15f0246) (w 0x1df4021806512a2 0x57c5be833f109e 0x149c27d800d0776 0xc0400c80110a52)) (q (w 0x44291885708c2 0x19a00cc1a50642 0x148c22088630f02 0x14a4293800d015e) (w 0x1fc371800f0022 0x10e00c8bf508c2 0x32425980350041 0x57c50a853f0086)))) (q (q (q (w 0x14a427d800f08c2 0x10e00c80110a4e 0x22ec66d83470129 0x22c40c78183037a) (w 0x12a42788741006a 0x35406681030fbe 0x285409080630192 0x149c006800f0866)) (q (w 0x1b443788b50a52 0x148c02180190b96 0x2f0414540678022 0x19c0ac88570fbe) (w 0x10c00c85cb001e 0x36e2033c0110a46 0x19c00885230086 0x10141c980ba8023))) (q (q (w 0x237408840438a82 0x10a033cbd30022 0x17c033850d0b06 0x374137812300ca) (w 0xbf44df40438022 0xc8442940678e22 0x145c68c40438086 0x10e0af804280df)) (q (w 0x1fe13482f513dd 0xc040218bf50221 0x624172409588c2 0x295437589388147) (w 0xa140518286815f 0xa1472a82868147 0x7c454781748177 0x6d4124824b06d6))))) (q (q (q (q (w 0x7640ee839b0506 0x1ac20888950ca2 0x63c3df8b070aee 0x17c448c865b00ce) (w 0x323c38882fd1936 0x4cc44b86c3011e 0x35a035c00b10a6 0x2540218bf5112e)) (q (w 0x227c021806b113a 0x12cc04a869b0022 0x18944b6800c80d7 0x386323863f0cd2) (w 0x1dd2075cb8b0f91 0x7fa088c37d0952 0x149c07241138bf6 0x2c36d890b0172))) (q (q (w 0x396170896e8173 0x49e49189d5024d 0x4c606082791071 0x8ea09cc5c9118a) (w 0x52e2b385cd0bf6 0x54e44e80b9113d 0x19a44f8822d0b09 0x1ccc1f0415b972a)) (q (w 0x1214198833482e7 0x60e2eb896e82eb 0x12143fa8bdd024d 0x64e34680bd0866) (w 0x19dc2eb85fb02b5 0x25ac458415b8e12 0x1074006419582b6 0x19a430c419d882e)))) (q (q (q (w 0x180c45886d70bae 0x19dc384819512d6 0x18b40978314832b 0x261401486b9040a) (w 0x180420d803f1722 0x19dc05e8299001a 0x2c11f870b0172 0x1c3c09e83248053)) (q (w 0x26f2097ca89095e 0x20b4006413d947a 0x4ee38784f50276 0x214a0cfc2b308b1) (w 0x1f6a0bac2ad02ea 0x5d625981750326 0x11040d3c2ad0915 0x175c07286e302ea))) (q (q (w 0x64c0d3417592de 0x25bc2eb81750266 0x23e20bac4b301ca 0x216c1b5884100da) (w 0xd1c05e82ad179a 0x64c2a3807707c2 0x10cc2598bdd0cf6 0x130c43140779372)) (q (w 0x1dc156819390ae 0x56c245407782ea 0x1f544c481f31082 0x12cc42b8853098a) (w 0x27e20bac00b0cee 0x341f983fd0d4a 0x202c1298c070446 0x1d920d3c00b0cee)))))) (q (q (q (q (q (w 0x170c65c41af898a 0x9ec44987db01aa 0x12140ad81a7035e 0x69e259808f03ae) (w 0x46c0d381951121 0x121425981d702ea 0x64c429411b80ee 0x46c0cac2ad0327)) (q (w 0x38203bc077090a 0x5d2070cb950bf6 0x1dc11581d7055a 0x8ac0ca800b0966) (w 0x1de00584b300ee 0x23244b5817302a5 0x2194469808f02b6 0x12cc36180bd0172))) (q (q (w 0x46c05c8d3e8237 0x262c42040b98966 0x14a41a3830510b2 0x64c11583e10a4e) (w 0x2f4259886510b6 0xddc0fc411b8016 0xab408d415386de 0x99a03bc0770172)) (q (w 0x2e6259886105fa 0x2c1c4678b491679 0x202c60388390c4a 0x196c33f82230d36) (w 0x23145fc85f105fa 0x2e4462818f0016 0x24205cc8610966 0x2e43f4809182ca)))) (q (q (q (w 0x2e60eb80771172 0x38208dc32110c1 0xb2c5ca83170d6e 0x38600581d71016) (w 0xc820adc02706b1 0x2e603b88610172 0xc8464d806705a1 0x1fa406e84b3011e)) (q (w 0x22e405c889b098a 0x19e005807710c2 0x2514075816b1685 0x2eda003c00701ce) (w 0x3ac2a0816b04ca 0x2a32027c053009e 0xd42be857f128a 0x20642228b5b0262))) (q (q (w 0x9dc30480c70252 0x1204027801d01d2 0x10cc341807b148e 0x190a029c00b0d36) (w 0x150430f84030656 0x293c34d8481000e 0xeac10a80b30016 0x994769807d1206)) (q (w 0x12cc5c687c902d6 0x240af843310c2 0x1fa4261889b01de 0x29a003c8e10996) (w 0x3a409482951c8a 0x1cc0b582650806 0x13c0758541003a 0x14c0038a470902))))) (q (q (q (q (w 0x132c3f488610966 0x1b8c261889b0866 0x1a6c0af811b0a1a 0x1dc03388e11172) (w 0xe9448f8122800f 0x1b40af86ab04be 0x13c33988ce809f 0x14e44188d5007a)) (q (w 0x15fc1fe83f30c81 0x11145ad80350afa 0x182406381291032 0x14c00e80e904ee) (w 0x10cc341807b148e 0x2c470869b0dc6 0xba474a814080a7 0x240b58ed300fa))) (q (q (w 0x2e343e4400981de 0x334644407d8012 0xf4027812301b2 0x63c0af888311aa) (w 0x3b6a01ec5c900da 0x3a4094852d07fe 0x99401e801d00e6 0x1b8c5c687c902d6)) (q (w 0x231403e88b9148e 0x2184259800700a6 0x132c3f484b7098e 0x46c28684c31136) (w 0x1dc45c806711c2 0x7603b811a800f 0x18d433680571285 0xc645238db50322)))) (q (q (q (w 0x2c382869300f6 0xa5c0d88224807b 0x188441c808b0c0a 0x36d437986590d76) (w 0x2c7c17c803d0632 0x1ca01ec00b0e0a 0xa5404180a5009a 0x1f240b582650012)) (q (w 0x168466384030822 0x74430803d09f6 0x1c47184cb0fd2 0x19c47084c31136) (w 0x1e03b84b31172 0x2628e85210c2d 0x11640cf89d50f19 0x314005843317b6))) (q (q (w 0x243a288c4803b 0x1fa401788e1003a 0x7638c8483105a 0x3540368a4b14c9) (w 0x253c462403d8fd2 0xf428e80090272 0xc940ab801d0d2e 0x133c16f889b0906)) (q (w 0xbc47084b30fd2 0x1c430811b0e32 0xf65a787c8803b 0x374259804d8946) (w 0x740b783251136 0x1c430811b0e32 0x20c122862c809f 0x5743e487d704ca)))))))) (q (q (q (q (q (q (q (w 0x21c20d85fd0482 0x231402785210a46 0x5bc192889b12d6 0x218408d8719003a) (w 0x374026404f800e 0x1c640b783251136 0x191c132803c809b 0x134043841b0bfa)) (q (w 0x25ac462804f0b9a 0x5bc192889b01ba 0x218438c811b003a 0xab400ec0070966) (w 0xa4638848a807b 0x954072803f0c02 0x234006841b0abe 0xa638a84870532))) (q (q (w 0x158c259899b07c1 0x122c05e885b10b2 0x7412a803d1082 0x31345064007800e) (w 0xb2c07083170bf6 0x3200ec67f03ae 0x1d2a01ec4f109be 0x285408d403f800e)) (q (w 0x1fa406a88b902ca 0x13e57b81da809b 0x26fc5278a1317c5 0x1c1418c8b130f92) (w 0x1c0af874b11c6 0x13445c800b10c2 0x14e2948c10809b 0x15e3e484531ad1)))) (q (q (q (w 0x293a033c00b0409 0x2c5cc40738016 0x1f600587b280ef 0x261a043c00b1935) (w 0x2c314408b8016 0x2ce005880a814b 0xb1205cc00b1341 0x2c17140c58016)) (q (w 0x6e005801a818f 0x642070c00b05e5 0x2c02840e58016 0x39e005818a80a3) (w 0x65a074c00b049d 0x35408c400b8016 0x299438f800881d7 0x46c03680eb01fa))) (q (q (w 0x5bc3f481570d36 0x1344308719064a 0x5bc3f48745118a 0x1c6401788e1064a) (w 0x3ae08d804d10c2 0xbc47080071009 0x226c06e804d10c2 0x26c02b40ef81d6)) (q (w 0x15e075889b01ba 0x27dc043818700b1 0x11241698653137e 0x1f2402cc0dd0886) (w 0x218438c800700ae 0x226c4b588c5009a 0x3bc3f4811b01d6 0x1394004813a800f))))) (q (q (q (q (w 0x2fc0ed404d8906 0x138c0064057836e 0x1a004c5210012 0xab4003409b9082) (w 0x22c44b58890817f 0x2fc01f886481d7 0xa62728028807f 0x32406a86a30fe9)) (q (w 0x4665a387d481df 0x9a433a8b8907c5 0x20b43458d391846 0x2804077811909ce) (w 0x63c219867b0052 0x1c542b488590916 0x19c442b808d04aa 0x2f423080bf007e))) (q (q (w 0xa604d80070d1a 0x121433883a310a5 0xfe03684610696 0x1c04029829b181d) (w 0x2d2c0d0885680a7 0x19ec1498053058e 0xfc2458433090a 0x2f404d8029017e)) (q (w 0x210c44f4007800e 0xfe32c845e8053 0x159c0e1831b0b59 0x354575832080a7) (w 0x1c6476380e6811b 0x22ac4d8811a8137 0x27fc45540bf800e 0xc415540ef800e)))) (q (q (q (w 0x98407388390c46 0x238c18c86950412 0x226c273871901de 0x2343f4816f127e) (w 0x22ac082811b119e 0x2fc45c8861000e 0xc412d82c28063 0x22ac43088cf0b86)) (q (w 0x46c05f88b9000e 0x1c6eb88aa8063 0x22ac4d7811a811b 0x17fc04340ef800e) (w 0x1c642e6809b0c8e 0x1b41ba8c888137 0x33409a81198b92 0x23140c784ef023e))) (q (q (w 0x5743e484210136 0x220c471851901de 0x22e400388ab020a 0x46c0368861017e) (w 0x2343f480310b22 0x35ac5c2807c81df 0x19b435e82f90392 0x34c19980e70cd2)) (q (w 0x3bc30d83190dde 0x5bc01886990e32 0x22e4430808d0fd2 0x1143e44031817e) (w 0x41408d803104ca 0xc643080071156 0x18fc3238c3f1c95 0x4a4030407d8f7a)))))) (q (q (q (q (q (w 0x157c28f819c811b 0x2a404c40bf8ab2 0xc2410b80811366 0x7a204cc14908de) (w 0x1c4d440a9817a 0x210401840078062 0x39e1568030817b 0x2f2054c0a90061)) (q (w 0x7b2077c0071362 0x55c3e781590d46 0x39c42b8489135e 0xc405e800701de) (w 0xab453588528237 0x46e08d80070062 0x2fc27381590fa9 0x41409081570f9e))) (q (q (w 0x219442b87010912 0x1b44dc80ef01ce 0x46c01880bd000e 0x1c4f380a88063) (w 0x8c42cf40078062 0x12e025869e8063 0x2a65c684fb0b45 0x2f61bb805f0735)) (q (w 0x2ad409180ff08f5 0x2fe06a8165161a 0x39e00380950fb5 0x17b41ef80490221) (w 0x13cc3c183470486 0x35444887df0cfe 0x285409080c901ba 0x1b4c0368bf50b96)))) (q (q (q (w 0x762024c0071076 0xa043b887270096 0x172c3bb86cd0ea2 0x2342025c00717ea) (w 0xdac5df40ef8efe 0x47c12180fd0223 0x2a2468980c9068e 0x46e34b806d0906)) (q (w 0x48c08e81eb0e99 0x44412141298686 0x115c22c83470cae 0x1043f141118866) (w 0x1d8c08884e709c6 0x17aa020c4830866 0x40c3a68ae70bde 0x4c611e889c8223))) (q (q (w 0x4c209cc29d1159 0x1c8209dc1391512 0xe620a0c7431da2 0x52637c877d0ed6) (w 0x1a7a0b5ce091869 0x3744142417385d6 0x45608a817282eb 0x5ce1a8818d13e9)) (q (w 0x47c0c5c14d1895 0x8bc548418d8246 0x18e441b8a551272 0xdcc2df813f0766) (w 0xd520c8c0070686 0x5243298777193a 0x3541a28a9d09a6 0x6443be83a501b2))))) (q (q (q (q (w 0x16fc09f83b30c72 0x6460038cf306e6 0x1a5c0b484110151 0x1a442b88550866) (w 0x22cc02188a48153 0x10c4474193800e 0x25520cac0071122 0x267c42c844d00ba)) (q (w 0x64452405d8262 0x254457401991a6 0x1c007889f117a 0x8c03f8998832f) (w 0x48c08e805b01fa 0x180439640238386 0x124c358800d0dca 0x98c01180d50672))) (q (q (w 0x14343a587bb0806 0x2a40af855116fa 0x70c426844110ae 0x213c07183210652) (w 0x8e19088630642 0x10c054c32110ad 0x2152011c0070046 0x2342011c0230642)) (q (w 0x4f437e419d90d2 0x13946b3867f138a 0x1c3c026812f095e 0x87209ec4330906) (w 0xb4c02e419f8642 0x4c44cf80dd1b2e 0x1c3c009801700bb 0xca40e1884d0642)))) (q (q (q (w 0x674190819f10c6 0x8e01181390046 0x67e00380111be5 0x22b4457867f00a1) (w 0x640cb8329033e 0x444524019800e 0x3e4464405191a6 0x4f40098017113e)) (q (w 0x2394190884d0e1e 0x2c34c81c3115e 0x8c00c80510652 0x216a005c301000e) (w 0x21a40038193053e 0x370a00cc0070472 0x1da413b828f03aa 0x265427b85670bf6))) (q (q (w 0x19fc34b85b702c2 0x70c1908181109a 0x2c00c80070b6e 0x19c20489908047) (w 0x14c594808b0c3a 0xd846e1835b0d32 0x228c33f85670bf6 0x17142db8023115a)) (q (w 0x8e0058019000e 0x22c4029c67d0295 0x14c451408b9176 0x6540458043115a) (w 0x6400385c50046 0x1ae407440238016 0x2dec66f8b910c8e 0x344c2728d67009a))))))) (q (q (q (q (q (q (w 0x16dc14e867f0e1e 0x5a045c0070302 0x265200bc70f055e 0x60400380170642) (w 0x1c00c80230116 0x44456400b8016 0x7ec0bf401791ca 0x216a005c0070016)) (q (w 0x2443f184f3191e 0x25444a40198bf6 0x265c2a84023800e 0x301c059800d0c4a) (w 0x13cc33f87110446 0x314c446824710b6 0x1f8c0118019117e 0x2c036869d0122))) (q (q (w 0x22ca00cc8a5000e 0x29ca00cc019033a 0x76412181b506d6 0x1da46e18187068e) (w 0x1b42e5867d0bf6 0x3430f8b3c8047 0xbf4059865b1692 0x13cc3888223180e)) (q (w 0x19fc34b87e110b2 0x172c03188448117 0x2634510806d17ea 0x21a031c007031e) (w 0x18a043c0b9011e 0x8c045808f82be 0x1d2a045c091000e 0x24404580e700d6)))) (q (q (q (w 0x9b2035c0070b96 0x2fd42e580d51b5a 0x21c0e740b3800e 0x19fc05987df09e6) (w 0x12407588b102ae 0x1a74011863b00d6 0x64003800b0b96 0x66c1b586ce8093)) (q (w 0x13cc12181b50436 0x223c1a381d90356 0x17346e181870072 0x19f42fd876900a6) (w 0x1c03685cb0ace 0x55c04388548073 0x228c33f84f300c6 0x2443ee803907f6))) (q (q (w 0x2c00380491076 0xbc02e40398032 0x1c2e5811b0046 0x6401c81390e1e) (w 0x25444e40198016 0x42c3a54039800e 0x17b424983df0816 0x87c1a383050486)) (q (w 0x1734341803d00f6 0x23645fa80c10ace 0x110404887eb11a2 0x6445688bb0072) (w 0xe6003800b0b96 0x22ec01c808f118d 0x25c201cc0190016 0x218c192815702de))))) (q (q (q (q (w 0x28a01ec8ad14fa 0x53c3b3806f13de 0x2fd40ac85eb029a 0x1b406e812302e6) (w 0xf4003889d1422 0x6600580190072 0x22f201cc78103ed 0x5c02880110116)) (q (w 0x1c0058019032e 0x1bec05287dc807b 0xf441d88af0122 0x5c028800b032e) (w 0xa201ec0070032 0x1c00880230236 0x14400b803d053a 0x6600580070032))) (q (q (w 0x298401ec4ef1251 0x11843718bf5020a 0x6400581fb000e 0x6d46ae4049800e) (w 0x13ec334866d1442 0x3940698db1118e 0x186c43187810396 0x7ec077804911ca)) (q (w 0x1c005801908c2 0xd3411982fa8017 0xe045b588e9096e 0x1aac286874b0aa2) (w 0x126656856c8033 0x14e16e85f51b25 0x2a400c8321109d 0x373c0ed405d8016)))) (q (q (q (w 0x62035c6ab15c2 0x23200cc00717ea 0xd440c8155018a 0x159c2e684b3051e) (w 0x1aac458804b0182 0x27a01ac8910192 0x63c031820302ba 0x3343ef803500c7)) (q (w 0x63406e80d901aa 0x1ac00c88b31142 0x172c036832f0602 0x66003800b00ba) (w 0xd600380c310a9 0x20400a85670365 0x3d405b8163014e 0x1eec210826302da))) (q (q (w 0x213434d805b00d2 0x48a00ac32913ba 0x1f5400a8d610316 0x87442980dd1a9a) (w 0x2c01a832110b6 0x39ac19240158032 0x874020871901fa 0x934493404180da)) (q (w 0x1d5c0a080450d3e 0x1d243a681110ee6 0x1c5fa85cb0ea6 0xc3c160405d80da) (w 0x49402e82d704d6 0x173459480730286 0x12c44984b30ace 0x324035832f0d56)))))) (q (q (q (q (q (w 0x225442980cd01b2 0x1b42e5818d01ba 0x214c0b78063000e 0x37406a80411a7a) (w 0x2c01a818d0192 0x1b400385cb0032 0xf200ac301002a 0x326419d81050a32)) (q (w 0x1abc43c87768033 0x5600c8014807b 0x66432801110a9 0x12e00380418642) (w 0x4444588dd01ad 0x176003804b054e 0x26a031c0d50519 0x5743e58aed0842))) (q (q (w 0xa444f80dd142a 0x18c3f6816f064a 0x12c02e88bd0e32 0x2c00c82a70022) (w 0x146003801500a2 0x21dc45980f1101d 0x3ad4090405d9196 0x414370850702be)) (q (w 0x1760a3805c80c7 0x341b683bb1791 0x11b427d852508d6 0x198c183885d109e) (w 0x18c02e870301c6 0x144408284ef1be6 0x1a602880150016 0x42409a83bb1745)))) (q (q (q (w 0x128c13084fb001a 0xbbc38184e7094e 0x234c45988950fc6 0x1ae08285111196) (w 0x232409a818f0231 0x1084251809b09f6 0x2bb43e5871909ce 0x219445e87b90fda)) (q (w 0x18c6eb8bf508c2 0x47c06684ef00ea 0x1be003806d020a 0x24146cc836d0291) (w 0x13ec16983bb026a 0x2743798333001a 0x5ec5fa80770632 0x55c27785110b96))) (q (q (w 0x41408f80cd0242 0x1c0c30d800700da 0x20c04c40738cc6 0x139c2108261001a) (w 0x3c0ab87d50f9e 0x18ec0394077800e 0x174331807701c2 0x55c064806b00de)) (q (w 0x18c2778121023e 0x2c3618dd7020a 0x1b45fa8461002a 0x1c03485cb02f6) (w 0x10c1b4400b80a2 0xc0405f4015800e 0x57c2868d1d16fa 0x1944636807e8087))))) (q (q (q (q (w 0x48c05d80fd071e 0x14600385bf023a 0x21642b1827f1bdd 0x3243c183470226) (w 0x1b94188861100a2 0xce43588959092e 0x1eec33f82630086 0xc8442a8863109e)) (q (w 0x12cc20180150882 0x1d2c2a88b7d171a 0xc042df815f0a1a 0x5605480070016) (w 0x4c67383dd041d 0x14c400381450966 0x359c0934013909e 0x4c409d8483025e))) (q (q (w 0xc84431869b0026 0x54180803514fa 0x1c020800b0b22 0xcfc55080ae8027) (w 0x1aac12f815f0a1a 0x2a841e18116802b 0x12407640358816 0x80c3578777096e)) (q (w 0x1be402a404184d6 0x325c25b81530efa 0x36406e825f00a6 0x16fc3558035019a) (w 0xc040208015000e 0xd406680dd04be 0xd600385bf0d56 0x10630a83111521)))) (q (q (q (w 0x1d431c834d0825 0x1c9c2f58377017a 0x16fc3a8874d0f0e 0xf2021c0070082) (w 0xb5c56981c50a36 0x21744278014807b 0xd5200ac8370686 0x158c5bc800d0926)) (q (w 0x29c0308199012e 0x3d4055898d188a 0x1cc43ea82630842 0x55c0ac87cf0e72) (w 0x4a43a6805b00ca 0x5442b8041031a 0x1c2df8343106e 0x10a00ac84f10ba))) (q (q (w 0x1a0c01e885900a6 0x120c21984e708b2 0xd442987d510ae 0x37406c80d5019a) (w 0x217442780150192 0x4c005832110aa 0x1c640b783248027 0x4e009804a802b)) (q (w 0x1cc41bb82910d3d 0xd63a687710e4e 0x1dc439383770d3d 0x16fc01a8750807b) (w 0x229c00888dc806b 0x10e36988ba8083 0x10c098807902fd 0x17c34f4049800e))))))))) (q (q (q (q (q (q (q (w 0x1cdc39e871b0ee2 0x340402381ac8097 0x19443298cf70b3e 0x10f42df8199050e) (w 0x122023c00706e6 0x12600385bf02f6 0x194467b81ad0b3d 0x9c144828705ba)) (q (w 0x16fc00080650732 0x1c1a18373087a 0xb7441a81748003 0x1c4000804b008e) (w 0x16fc0bd83730686 0x122000c00719e6 0x64ff8001010a 0x10b41f580310125))) (q (q (w 0x298c6808a390c9e 0x1c67983730b7e 0x4542548c8a804f 0x406c8027020e) (w 0x16fc0bd837313fe 0x20dc2184001800e 0x8c43a38d2f0f56 0x33dc2cf8de70686)) (q (w 0xcf40968bef02d6 0x10f400083a10006 0x2c2df801306e6 0x12c43974001800e) (w 0x53c28b40038312 0x2854146801383e2 0xc1bb881f023e 0x2fd4180806d00ae)))) (q (q (q (w 0x2b12018c0070b7e 0x11e40f82850ca2 0xac00f81a302b5 0x4dc57b877116d2) (w 0x285409582d510da 0x1b408f8003008e 0x177c1de85bf17ea 0x285400980070486)) (q (w 0xc0402b804704da 0x2fd4036811f0006 0x63400380310b7e 0xbc572401380da) (w 0x1c15380110032 0x7841b78d58803f 0x1f2c3a681db00b2 0x3fc0ae85eb12f6))) (q (q (w 0x227c6a681730fda 0x22f438c83250052 0x7c00b8343139a 0x2fd415380190022) (w 0x28540ab806d023e 0x4c02085bf0006 0xe000800b000e 0x1b402b84370069)) (q (w 0x1c2df8bf50602 0x7e4bd804e8027 0x165437284990ca9 0x1d5c12681db0b2e) (w 0x3741bb84a9000a 0xc0400f86b304d6 0x1b406c80cd00ae 0xa600385bf17ea))))) (q (q (q (q (w 0x1c6c3ae824d0055 0x366434f876d0ee6 0xa42ef85370a2e 0x4c0b4801f04d6) (w 0x15c06680d901ba 0x16fc5fa830100da 0x12644b34013800e 0x141878ad30d8a)) (q (w 0x16359826b06ee 0x40c569891f0169 0x142ef8243077a 0x36406e8121006a) (w 0xc040368057019a 0x1600385bf17ea 0x25ec3a88a210079 0x1b40038bf50b7e))) (q (q (w 0x7e06680d901ba 0x146c2ef83410485 0x57456980290a26 0xc0400f8013000a) (w 0x16fc036805717ea 0x5445ab4005800e 0x1a7c2cb86e70dca 0x247c14187730c9a)) (q (w 0x33840ec8b070416 0x140c4820d0e5e 0x1b45fa80d901ba 0x5a002c0070b7e) (w 0x4444f80190072 0x35c06e8007054e 0x1fb444f8015117a 0x2fd415380190022)))) (q (q (q (w 0x1402080d501ba 0x40058003000e 0x4c468681668007 0x10c1c2815714fa) (w 0xe940c884f906a6 0x5ec03683b30a0a 0xef419384fb0806 0x177c25c8bf5123a)) (q (w 0x1c1b9843d0b7e 0x140828026800b 0x4001800717ea 0x4c444840018016) (w 0x1f7c01787d48007 0x1e0c28300800b 0x2152005c00f113d 0x345a009c8a101a2))) (q (q (w 0x2ffa00ac873069a 0x69200bc0010606 0x1e3c431401f8002 0x43c740278002) (w 0xd5c2cb817c8053 0x409983031026 0x1f5426a8b828057 0x20641a382430056)) (q (w 0x12cc06480ad0206 0x14343a58a150b4e 0x2fd4220868502be 0x17ec42d80010b96) (w 0x7c01480070046 0x1e40148019004e 0x1346dc4007804e 0x1e0008027000e)))))) (q (q (q (q (q (w 0x5e279803f002d 0x9c220878f0bc9 0x2382003c001000e 0x8e00080071182) (w 0x2182015c0f30065 0x12140c14031800e 0x8e01480230062 0x5e0008535002d)) (q (w 0x114450a80c90b01 0x1fa4334866b02ca 0x5c110893100fa 0x17ec0eb80c704ce) (w 0xbc45c82f70d0a 0xbc247801d0002 0x8c00388e10062 0x5e00088c0800f))) (q (q (w 0x40154007800e 0x8e10e8854803b 0x22015c0a110ad 0x262418a65170e) (w 0x5dc1e083c30bd9 0x172c35589cf0402 0x942cb8242805f 0x172c01d808902fa)) (q (w 0xba012c5a7142a 0x1b437f832d09fe 0x92018c0010b96 0x216c299885702be) (w 0xc0401b800710aa 0x400f8bf50f1e 0x96000878f0032 0x1f52019c10f00c1)))) (q (q (q (w 0x6201cc0010f1e 0x15ac26580310f1e 0xca018c00117ea 0x120c004801d021a) (w 0x140c0008db90d36 0xe400080070062 0x1e00f8301004a 0xdec22e400980c6)) (q (w 0x215c48e84e7068e 0x1a143c7853510b6 0xe200ec001006e 0x24036801d0382) (w 0x421a801f000e 0x1b32003c0011182 0x26a2004c6c91b96 0x4343401d8202))) (q (q (w 0xc60008684804b 0x82019c00104e1 0x424d40218002 0xee00089628073) (w 0x7ba01ec0011cc1 0x4058403f8002 0x10e00085328083 0xda023c0010659)) (q (w 0x400d40378002 0x6000825c8037 0xbe1cf84cd005d 0x1cfc39481b9007d) (w 0xe9425d8008807f 0x33c01f40098f3e 0x740d4403f81b6 0x2c44d401d8daa))))) (q (q (q (q (w 0x6600c88608017 0x238a024c77b1171 0x7c01b88d305b2 0x214a025c0070016) (w 0x37a026c0070052 0x2b5c3ea877d0c26 0x17ec5048d1d0966 0x14343a5815f156e)) (q (w 0xc4427885710c6 0xa401b885b003e 0xb442b40318602 0xc040188029109e) (w 0xc60148860805b 0x12016c02d0099 0x14c400f8039037e 0x2401f818c8073))) (q (q (w 0x15ac03686ff005e 0x218c355801f0b82 0xa4427885b0072 0xb40188301006e) (w 0xa442d4009809a 0xdc026817b0b82 0x12400e402d803e 0x1184003802d1136)) (q (w 0xa41c6401d8012 0x1c0048461003a 0x2401480188013 0x12c00780308033) (w 0x5c00380090032 0x215c010801e800f 0x218a004c029000e 0x2400cc86100f2)))) (q (q (q (w 0x76004810110a6 0x213c42e80f1008d 0x5c00e80090a0a 0x2601488570052) (w 0x76003802910b1 0x8642980430fa9 0x28540648a89004d 0xc1928157003e)) (q (w 0xe004853114fa 0x116401a82b916cd 0x6340ac80c90196 0x1a6c33a88eb1b1a) (w 0x15a42b180570066 0x8401284330906 0x1b8c429802b0046 0x1b0c18080090a62))) (q (q (w 0xa4003806d17ea 0xe00e8003003e 0x342d2817110b5 0x25344a4865b0be2) (w 0x10467380010076 0x13e2000c531000a 0x41b18aa7097a 0x1b4565822901f6)) (q (w 0x14c44278863133e 0x2400e801f14fa 0xc1808029000e 0x2b2c00a830a8003) (w 0x7c4cf8005875a 0xc040048531109e 0xc00e800101ee 0x861908015800e))))))) (q (q (q (q (w 0x2f54010834f0009 0xc00080f7002a 0xc0400e80090a62 0x14c4009801d0b8a) (w 0x2182000c69d0012 0x40184003807a 0xa400c4001802e 0x4e0bc8131000b)) (q (w 0x14642888ad3015d 0xcec64c40158002 0x8e2f18d148043 0xc3409f88eb0029) (w 0x8c01086ab0ac6 0x77a00ac001003a 0x345409a8ad30e26 0x23aa010c0010a32))) (q (q (w 0x5464c80210c9e 0x2200ac01d0002 0x52000c0010026 0x7c000801d0b8e) (w 0x2192000c0170062 0xa9a004c0010052 0x4e000801100c6 0x51c00280711165)) (q (w 0x2fd415380131162 0x1c000869d0022 0xa40014005803e 0x2a001c009000a) (w 0x400180059372 0xc541238a328007 0x35740da81c900ce 0x3433486bd09f6)))) (q (q (w 0x186c3318db10de6 0x7c04e87030066 0x64038885a8017 0x1e003800110b2) (w 0x55c27380810035 0x11409087d50f76 0x355418f81050382 0xa9c01480070016)) (q (w 0x1b400885cb186a 0xc4000801f002e 0xc0048005002e 0x2192001c4410002) (w 0x3c43040018002 0xa400b80030002 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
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
  intro h12 h15 h28 h32 h36 h44 h58 h59 h64 h91 h92 h100 h120 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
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
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2755209 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3998,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1069 85),(R u101 Z2000 101),(R u120 Z2793 120)⟩,⟨⟨Z287,Z4094,Z287,Z287⟩,Z1305,Z2222,(R u121 Z2979 121)⟩,⟨(R u12 Z516 12),Z1544,(R u15 Z2386 15),(R u120 Z3295 120)⟩,⟨(R u85 (R u65 Z868 65) 85),Z1810,Z2583,Z3668⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4023,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1111 85),(R u120 Z2057 120),(R u120 Z2840 120)⟩,⟨⟨Z401,Z4124,Z401,Z401⟩,(R u91 Z1384 91),(R u101 Z2304 101),(R u92 Z3091 92)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R Z1603 u79 79),Z2413,Z3321⟩,⟨Z925,(R u37 Z1878 37),(R (R Z2619 u59 59) u179 179),Z3818⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4042,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1168 85),Z2117,(R u120 Z2908 120)⟩,⟨⟨(R u65 Z446 65),Z4142,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1470 u157 157),Z2340,Z3155⟩,⟨Z719,(R u101 (R u65 Z1698 65) 101),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3500⟩,⟨Z969,(R u37 Z1908 37),Z2656,Z3908⟩⟩,⟨⟨⟨(R u36 Z151 36),(R Z4076 u32 32),(R u36 Z151 36),(R u36 Z151 36)⟩,(R u120 Z1226 120),Z2170,(R u121 Z2935 121)⟩,⟨⟨Z478,Z4165,Z478,Z478⟩,Z1520,Z2365,Z3210⟩,⟨(R u15 Z786 15),Z1758,Z2488,Z3557⟩,⟨(R u92 Z1030 92),(R u37 Z1960 37),(R u37 (R u21 Z2710 21) 37),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4004,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1077 21),Z2020,Z2797⟩,⟨⟨Z292,Z4100,Z292,Z292⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2261,(R u121 Z3026 121)⟩,⟨(R u15 Z525 15),Z1548,Z2390,(R u120 Z3301 120)⟩,⟨Z894,(R Z1815 u100 100),Z2590,Z3697⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4027,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1130 21),(R u57 Z2070 57),Z2850⟩,⟨⟨Z405,Z4128,Z405,Z405⟩,(R u92 (R u91 Z1424 91) 92),(R u101 Z2316 101),Z3105⟩,⟨Z651,(R u92 Z1644 92),Z2425,Z3327⟩,⟨Z929,(R u101 Z1890 101),Z2639,Z3824⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4047,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1188,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z2923 57)⟩,⟨⟨Z459,Z4147,Z459,Z459⟩,(R u85 Z1487 85),Z2344,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z723,(R u36 Z1723 36),Z2470,Z3517⟩,⟨(R u91 Z980 91),(R u101 Z1932 101),(R u36 Z2663 36),Z3915⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4082,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,Z1235,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2939 121)⟩,⟨Z492,Z1529,Z2369,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z795 12),(R Z1762 u100 100),Z2537,Z3602⟩,⟨(R u21 Z1048 21),(R u37 Z1971 37),(R u101 (R u85 Z2736 85) 101),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4012,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1083 21),(R u36 Z2029 36),Z2806⟩,⟨⟨(R Z298 u69 69),Z4115,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u92 Z1329 92),(R (R Z2275 u76 76) u100 100),(R u121 Z3036 121)⟩,⟨(R (R Z560 u76 76) u79 79),(R u15 Z1573 15),(R u15 Z2395 15),(R u120 Z3305 120)⟩,⟨Z899,(R u36 Z1828 36),Z2594,Z3756⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4032,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1142 21),Z2086,(R u120 Z2888 120)⟩,⟨⟨(R u1 Z414 1),Z4133,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u92 Z1431 92),Z2325,(R u57 Z3117 57)⟩,⟨(R (R Z670 u69 69) u79 79),(R u92 Z1651 92),Z2435,Z3412⟩,⟨Z933,(R u101 Z1895 101),Z2644,Z3868⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4066 u32 32),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1216,Z2156,(R u57 Z2927 57)⟩,⟨⟨Z469,Z4152,Z469,Z469⟩,Z1496,Z2349,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u15 Z734 15),(R u36 Z1727 36),Z2475,Z3524⟩,⟨Z992,(R u101 Z1936 101),Z2677,Z3943⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4086,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,(R u121 (R u91 Z1265 91) 121),Z2203,(R u121 Z2943 121)⟩,⟨Z504,Z1536,Z2373,Z3260⟩,⟨Z823,(R u36 Z1772 36),Z2557,Z3639⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1985 101),Z2753,Z3982⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4017,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1106 85),(R u120 Z2047 120),(R Z2830 u56 56)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4119,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u92 (R u91 Z1372 91) 92),(R u37 Z2287 37),(R u121 (R u91 Z3040 91) 121)⟩,⟨(R (R (R u12 Z586 12) u28 28) u140 140),(R u91 Z1586 91),(R u15 Z2401 15),(R u120 Z3310 120)⟩,⟨Z906,(R (R (R u36 Z1842 36) u44 44) u164 164),(R (R Z2615 u59 59) u179 179),Z3811⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4037,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1158 85),(R u121 Z2102 121),(R u120 Z2898 120)⟩,⟨⟨(R u65 Z434 65),Z4138,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1447,Z2333,(R u121 Z3138 121)⟩,⟨(R Z695 u142 142),(R u37 (R u1 Z1672 1) 37),Z2450,Z3491⟩,⟨Z946,(R u101 (R Z1904 u69 69) 101),Z2649,Z3901⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4071 u32 32),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1222,Z2166,(R u121 Z2931 121)⟩,⟨⟨(R u12 Z473 12),Z4158,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1510,Z2358,Z3206⟩,⟨(R u15 (R u12 Z778 12) 15),Z1737,Z2484,Z3547⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1941 101),(R u120 Z2686 120),Z3948⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4090,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u121 Z1280 121),Z2218,(R u121 Z2974 121)⟩,⟨(R Z509 u76 76),Z1540,Z2377,Z3291⟩,⟨(R u21 (R u1 Z842 1) 21),Z1782,(R (R Z2565 u58 58) u178 178),Z3661⟩,⟨(R u85 Z1064 85),(R u101 Z1996 101),(R Z2777 u56 56),Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4000,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1073 85),Z2011,(R u120 Z2794 120)⟩,⟨⟨Z288,Z4097,Z288,Z288⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2250,(R u121 Z2980 121)⟩,⟨(R u15 (R u12 Z517 12) 15),Z1545,Z2387,(R u120 Z3298 120)⟩,⟨(R u85 (R u65 Z873 65) 85),Z1811,Z2586,Z3670⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4024,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1112 85),(R Z2059 u100 100),(R u120 Z2841 120)⟩,⟨⟨Z402,Z4125,Z402,Z402⟩,(R u91 Z1393 91),(R u101 Z2307 101),(R u92 Z3097 92)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u92 Z1633 92),Z2414,Z3322⟩,⟨Z926,(R u37 Z1885 37),(R (R Z2620 u59 59) u179 179),Z3820⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4043,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1170 85),Z2124,(R u120 Z2909 120)⟩,⟨⟨(R u65 Z449 65),Z4143,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1475 85),Z2341,Z3158⟩,⟨Z720,(R u101 (R u65 Z1703 65) 101),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3501⟩,⟨(R u91 Z971 91),(R u37 Z1910 37),(R u36 Z2657 36),Z3909⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z4077 u32 32),(R u12 Z155 12),(R u12 Z155 12)⟩,(R u120 Z1227 120),Z2188,(R u121 Z2936 121)⟩,⟨⟨Z479,Z4166,Z479,Z479⟩,(R Z1521 u32 32),Z2366,Z3211⟩,⟨(R u12 Z788 12),(R Z1759 u100 100),(R u57 Z2490 57),Z3559⟩,⟨(R u92 Z1035 92),(R u37 Z1961 37),(R u37 (R u21 Z2716 21) 37),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4007,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1078 21),(R u36 Z2022 36),Z2798⟩,⟨⟨Z293,Z4101,Z293,Z293⟩,(R u92 Z1325 92),(R (R Z2271 u76 76) u100 100),(R u121 Z3027 121)⟩,⟨(R u15 Z530 15),Z1551,(R u15 Z2391 15),Z3302⟩,⟨Z896,(R u36 Z1821 36),Z2591,Z3703⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4028,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1131 21),(R u57 Z2074 57),Z2851⟩,⟨⟨Z406,Z4130,Z406,Z406⟩,(R u92 (R u91 Z1425 91) 92),(R u101 Z2317 101),(R u57 Z3106 57)⟩,⟨Z654,(R u92 Z1645 92),(R Z2430 u79 79),Z3328⟩,⟨Z930,(R u101 Z1891 101),Z2641,Z3825⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4048,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1194,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z2924 57)⟩,⟨⟨(R u12 Z460 12),Z4148,(R u12 Z460 12),(R u12 Z460 12)⟩,(R u85 Z1488 85),Z2345,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u15 Z727 15),(R u36 Z1724 36),Z2471,Z3519⟩,⟨(R u91 Z982 91),(R u101 Z1933 101),(R u36 Z2667 36),Z3917⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4083,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u57 Z1242 57),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2940 121)⟩,⟨Z495,Z1530,Z2370,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z817,Z1765,Z2541,Z3613⟩,⟨(R u21 Z1049 21),(R u37 Z1972 37),(R u101 (R u85 Z2742 85) 101),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4013,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1085 21),(R Z2035 u56 56),Z2823⟩,⟨⟨Z300,Z4116,Z300,Z300⟩,Z1331,Z2276,(R u121 Z3037 121)⟩,⟨(R u12 Z566 12),(R u91 Z1580 91),(R u15 Z2398 15),Z3306⟩,⟨Z901,(R u36 Z1831 36),Z2606,Z3773⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4033,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1144 21),(R u121 Z2093 121),(R u120 Z2889 120)⟩,⟨⟨(R u1 Z415 1),Z4134,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u92 Z1433 92),Z2329,(R u57 Z3118 57)⟩,⟨Z671,Z1656,Z2437,Z3415⟩,⟨Z934,(R u101 Z1896 101),Z2645,Z3896⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4068 u32 32),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u120 Z1217 120),Z2161,(R u57 Z2928 57)⟩,⟨⟨(R u12 Z470 12),Z4153,(R u12 Z470 12),(R u12 Z470 12)⟩,Z1500,Z2351,Z3193⟩,⟨(R u15 Z743 15),(R u36 Z1728 36),Z2476,Z3525⟩,⟨Z995,(R u101 Z1937 101),(R u120 Z2678 120),Z3944⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4087,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R u121 Z1271 121),Z2205,(R u121 Z2944 121)⟩,⟨Z505,Z1537,Z2374,Z3261⟩,⟨(R (R Z824 u76 76) u79 79),(R u36 Z1773 36),Z2560,Z3641⟩,⟨(R u85 Z1060 85),(R u101 Z1986 101),Z2770,Z3984⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4019 u32 32),Z35,Z35⟩,(R u85 Z1107 85),(R u120 Z2051 120),(R u120 Z2837 120)⟩,⟨⟨Z353,Z4121,Z353,Z353⟩,(R u92 (R u91 Z1373 91) 92),(R u37 Z2290 37),(R u121 (R u91 Z3041 91) 121)⟩,⟨(R (R (R u12 Z587 12) u44 44) u140 140),Z1588,(R u15 Z2402 15),Z3317⟩,⟨Z908,(R (R (R u36 Z1843 36) u44 44) u164 164),(R (R Z2616 u59 59) u179 179),Z3813⟩⟩,⟨⟨⟨Z87,Z4039,Z87,Z87⟩,(R u85 Z1159 85),(R u121 Z2106 121),(R u120 Z2901 120)⟩,⟨⟨(R u65 Z437 65),Z4139,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1449 21),Z2335,(R u121 Z3143 121)⟩,⟨Z700,(R u37 (R u1 Z1677 1) 37),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3493⟩,⟨(R Z957 u27 27),Z1905,(R u36 Z2650 36),(R Z3903 u32 32)⟩⟩,⟨⟨⟨Z141,(R Z4072 u32 32),Z141,Z141⟩,(R u120 Z1223 120),Z2167,(R u121 Z2932 121)⟩,⟨⟨(R u12 Z474 12),Z4159,(R u12 Z474 12),(R u12 Z474 12)⟩,Z1517,Z2359,Z3207⟩,⟨(R u15 Z781 15),Z1755,Z2485,Z3548⟩,⟨(R (R Z1014 u28 28) u148 148),Z1957,(R u120 Z2691 120),Z3950⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4091,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1288,Z2219,(R u121 Z2975 121)⟩,⟨(R Z511 u76 76),Z1541,Z2382,(R u120 Z3292 120)⟩,⟨(R u21 (R u1 Z847 1) 21),Z1785,(R (R Z2567 u58 58) u178 178),Z3663⟩,⟨(R u85 Z1065 85),(R u101 Z1997 101),(R u120 Z2790 120),Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4001,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 (R Z1075 u69 69) 85),(R u36 Z2016 36),(R u120 Z2795 120)⟩,⟨⟨Z289,Z4098,Z289,Z289⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2252,(R u121 Z2981 121)⟩,⟨(R u15 (R u12 Z519 12) 15),Z1546,Z2388,(R u120 Z3299 120)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1813 u100 100),Z2588,Z3689⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4025,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1128,Z2064,(R u120 Z2842 120)⟩,⟨⟨Z403,Z4126,Z403,Z403⟩,(R u92 (R u91 Z1421 91) 92),(R u101 Z2310 101),(R u92 Z3098 92)⟩,⟨Z618,(R u92 Z1637 92),Z2416,Z3323⟩,⟨Z927,(R u37 (R Z1888 u5 5) 37),Z2630,Z3821⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4044,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1171 85),Z2135,(R u120 Z2910 120)⟩,⟨⟨(R u65 Z450 65),Z4145,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1481 85),Z2342,Z3166⟩,⟨Z721,(R u101 (R u65 Z1704 65) 101),Z2462,Z3505⟩,⟨Z972,(R u37 Z1911 37),(R u36 Z2661 36),Z3911⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),(R Z4078 u32 32),(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,(R u120 Z1228 120),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2937 121)⟩,⟨⟨Z484,Z4167,Z484,Z484⟩,(R Z1524 u32 32),Z2367,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z790 12),(R Z1760 u100 100),Z2511,Z3598⟩,⟨Z1038,(R u37 Z1969 37),(R u37 (R u21 Z2719 21) 37),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4008,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1080 21),(R u36 Z2024 36),Z2799⟩,⟨⟨(R Z296 u69 69),Z4102,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u92 Z1326 92),(R (R Z2273 u76 76) u100 100),(R u121 Z3028 121)⟩,⟨(R u91 Z554 91),Z1553,(R u15 Z2392 15),Z3303⟩,⟨Z897,(R u36 Z1822 36),Z2592,Z3742⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4029,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1133 21),(R u57 Z2076 57),Z2858⟩,⟨⟨(R u1 Z408 1),Z4131,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u92 (R u91 Z1427 91) 92),(R u101 Z2320 101),(R u57 Z3111 57)⟩,⟨Z663,(R u92 Z1649 92),(R Z2432 u79 79),Z3375⟩,⟨Z931,(R u101 Z1892 101),Z2642,Z3854⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4049,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1206 u32 32) u56 56),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z2925 57)⟩,⟨⟨(R u12 Z462 12),Z4149,(R u12 Z462 12),(R u12 Z462 12)⟩,(R u85 Z1490 85),Z2346,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u15 Z730 15),(R u36 Z1725 36),Z2472,Z3521⟩,⟨Z985,(R u101 Z1934 101),(R u120 Z2674 120),Z3941⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z4084,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,(R u57 Z1245 57),Z2198,(R u121 Z2941 121)⟩,⟨Z502,Z1532,Z2371,Z3258⟩,⟨Z818,(R u36 Z1770 36),Z2548,Z3632⟩,⟨(R u21 Z1052 21),(R u37 Z1974 37),(R u101 (R u85 Z2745 85) 101),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4014,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1103 85),(R u120 Z2045 120),Z2824⟩,⟨⟨(R u15 Z309 15),Z4117,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1339,(R u37 Z2278 37),(R u121 (R u91 Z3038 91) 121)⟩,⟨(R u12 Z567 12),Z1583,Z2399,(R u120 Z3307 120)⟩,⟨Z903,(R u36 Z1834 36),Z2610,Z3774⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4035 u32 32),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1156 85),(R u121 Z2096 121),(R u120 Z2892 120)⟩,⟨⟨(R u1 Z420 1),Z4135,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u92 Z1438 92),Z2330,(R u121 Z3132 121)⟩,⟨Z683,Z1659,Z2439,Z3417⟩,⟨Z936,(R u101 Z1898 101),Z2646,Z3899⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4069 u32 32),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u120 Z1218 120),Z2164,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u12 Z471 12),Z4156,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1506,Z2354,Z3204⟩,⟨(R (R u15 Z746 15) u143 143),Z1729,Z2482,Z3545⟩,⟨Z1001,(R u101 Z1938 101),(R u120 Z2680 120),(R Z3946 u32 32)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4088,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,(R u121 (R u91 Z1274 91) 121),Z2214,(R u121 Z2945 121)⟩,⟨(R Z506 u76 76),Z1538,Z2375,Z3262⟩,⟨(R (R Z825 u76 76) u79 79),(R u36 Z1774 36),(R (R Z2562 u58 58) u178 178),Z3644⟩,⟨(R u85 Z1061 85),(R u101 Z1987 101),Z2771,(R Z3987 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4020,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1108 85),Z2052,(R u120 Z2838 120)⟩,⟨⟨Z373,Z4122,Z373,Z373⟩,(R u92 (R u91 Z1375 91) 92),(R u37 Z2291 37),Z3052⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u91 Z1592 91),Z2409,Z3318⟩,⟨Z922,(R (R (R u36 Z1844 36) u44 44) u164 164),(R Z2617 u179 179),Z3816⟩⟩,⟨⟨⟨Z88,Z4040,Z88,Z88⟩,(R u85 Z1166 85),(R u121 Z2109 121),(R u120 Z2906 120)⟩,⟨⟨(R u65 Z440 65),Z4140,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1452 21),Z2336,(R u121 Z3144 121)⟩,⟨Z709,(R u37 (R u1 Z1678 1) 37),(R (R Z2457 u44 44) u176 176),Z3495⟩,⟨(R Z962 u27 27),(R u37 Z1906 37),Z2651,Z3905⟩⟩,⟨⟨⟨(R u12 Z149 12),(R Z4073 u32 32),(R u12 Z149 12),(R u12 Z149 12)⟩,(R u120 Z1224 120),Z2168,(R u121 Z2933 121)⟩,⟨⟨(R u12 Z475 12),Z4160,(R u12 Z475 12),(R u12 Z475 12)⟩,Z1518,Z2361,Z3208⟩,⟨(R u15 (R u12 Z782 12) 15),Z1756,Z2486,Z3551⟩,⟨(R (R Z1015 u28 28) u148 148),Z1958,(R Z2697 u100 100),Z3951⟩⟩,⟨⟨⟨Z284,Z4092,Z284,Z284⟩,Z1294,Z2220,(R u121 Z2977 121)⟩,⟨Z512,Z1542,Z2383,Z3293⟩,⟨(R u21 (R u1 Z849 1) 21),Z1791,Z2570,Z3665⟩,⟨(R u85 Z1066 85),(R u101 Z1998 101),(R u120 Z2791 120),Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4002,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1076,(R u36 Z2018 36),Z2796⟩,⟨⟨Z291,Z4099,Z291,Z291⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2255,(R u121 Z2982 121)⟩,⟨(R u12 Z521 12),Z1547,(R u15 Z2389 15),Z3300⟩,⟨Z883,(R Z1814 u100 100),Z2589,Z3694⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4026,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1129,(R u57 Z2067 57),Z2849⟩,⟨⟨Z404,Z4127,Z404,Z404⟩,(R u92 (R u91 Z1422 91) 92),(R u101 Z2313 101),Z3099⟩,⟨Z650,(R u92 Z1643 92),Z2420,Z3325⟩,⟨Z928,(R u101 Z1889 101),Z2636,Z3823⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4045,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1182,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u120 Z2911 120)⟩,⟨⟨Z455,Z4146,Z455,Z455⟩,(R u85 Z1482 85),Z2343,Z3178⟩,⟨Z722,Z1712,Z2466,Z3506⟩,⟨(R u91 Z979 91),(R u37 Z1913 37),Z2662,Z3913⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4081,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1229,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2938 121)⟩,⟨Z491,Z1527,Z2368,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z792,(R Z1761 u100 100),(R u121 Z2516 121),Z3601⟩,⟨(R u21 Z1046 21),(R u37 Z1970 37),(R u37 (R u21 Z2720 21) 37),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4011,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1081 21),Z2026,Z2804⟩,⟨⟨(R Z297 u69 69),Z4114,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u92 Z1328 92),(R (R Z2274 u76 76) u100 100),(R u121 (R u91 Z3029 91) 121)⟩,⟨(R u91 Z558 91),(R u15 Z1569 15),Z2394,(R u120 Z3304 120)⟩,⟨Z898,(R u36 Z1825 36),Z2593,Z3746⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4031,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1140 21),(R u57 Z2080 57),(R u120 Z2887 120)⟩,⟨⟨(R u1 Z411 1),Z4132,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u92 (R u91 Z1429 91) 92),(R u101 Z2322 101),(R u57 Z3112 57)⟩,⟨(R (R Z665 u69 69) u79 79),(R u92 Z1650 92),(R Z2434 u79 79),Z3376⟩,⟨Z932,(R u101 Z1894 101),Z2643,Z3866⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4065 u32 32),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u120 Z1215 120),Z2154,(R u57 Z2926 57)⟩,⟨⟨(R u12 Z463 12),Z4151,(R u12 Z463 12),(R u12 Z463 12)⟩,(R u85 Z1493 85),Z2348,(R (R Z3183 u58 58) u190 190)⟩,⟨(R u15 Z731 15),(R u36 Z1726 36),Z2474,Z3522⟩,⟨Z989,(R u101 Z1935 101),Z2675,Z3942⟩⟩,⟨⟨⟨Z179,Z4085,Z179,Z179⟩,(R Z1256 u27 27),Z2201,(R u121 Z2942 121)⟩,⟨Z503,Z1533,Z2372,Z3259⟩,⟨Z819,(R u36 Z1771 36),Z2551,Z3635⟩,⟨(R u21 Z1057 21),(R Z1983 u167 167),(R u101 (R u85 Z2746 85) 101),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4016,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1104 85),Z2046,(R Z2829 u56 56)⟩,⟨⟨Z333,Z4118,Z333,Z333⟩,(R u92 (R u91 Z1369 91) 92),(R u37 Z2281 37),(R u121 Z3039 121)⟩,⟨(R u12 Z576 12),(R u91 Z1584 91),(R u15 Z2400 15),(R u120 Z3308 120)⟩,⟨Z904,(R (R (R u36 Z1839 36) u44 44) u164 164),Z2613,Z3810⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4036,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1157 85),(R u121 Z2100 121),(R u120 Z2897 120)⟩,⟨⟨(R u1 Z421 1),Z4136,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u92 (R Z1446 u76 76) 92),Z2332,(R u121 Z3137 121)⟩,⟨Z687,(R u37 (R u1 Z1666 1) 37),Z2444,Z3488⟩,⟨Z943,(R u101 Z1901 101),Z2647,Z3900⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4070 u32 32),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u120 Z1221 120),Z2165,(R u121 Z2930 121)⟩,⟨⟨(R u12 Z472 12),Z4157,(R u12 Z472 12),(R u12 Z472 12)⟩,Z1507,Z2356,Z3205⟩,⟨Z777,Z1732,Z2483,Z3546⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1939 101),(R u120 Z2684 120),Z3947⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4089,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,(R u121 (R u91 Z1277 91) 121),Z2217,(R u121 Z2973 121)⟩,⟨(R Z508 u76 76),Z1539,Z2376,Z3263⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1775 36),(R (R Z2563 u58 58) u178 178),Z3645⟩,⟨(R u85 Z1062 85),(R u101 Z1995 101),(R Z2776 u56 56),(R Z3988 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4021,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1109 85),(R u120 Z2053 120),(R u120 Z2839 120)⟩,⟨⟨(R Z375 u136 136),Z4123,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u92 (R u91 Z1376 91) 92),(R Z2299 u173 173),(R u92 Z3088 92)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u91 Z1597 91),Z2411,Z3319⟩,⟨Z924,(R u37 Z1875 37),(R (R Z2618 u59 59) u179 179),Z3817⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4041,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1167 85),Z2112,(R u120 Z2907 120)⟩,⟨⟨(R u65 Z443 65),Z4141,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1458 21),Z2339,(R u121 Z3150 121)⟩,⟨Z718,(R u101 (R u65 Z1692 65) 101),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3496⟩,⟨(R u91 Z967 91),(R u37 Z1907 37),(R u36 Z2655 36),Z3907⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),(R Z4074 u32 32),(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,Z1225,Z2169,(R u121 Z2934 121)⟩,⟨⟨Z476,Z4161,Z476,Z476⟩,Z1519,Z2362,Z3209⟩,⟨(R u15 (R u12 Z784 12) 15),Z1757,Z2487,Z3553⟩,⟨(R u92 Z1020 92),(R u37 Z1959 37),Z2700,Z3952⟩⟩,⟨⟨⟨Z285,Z4093,Z285,Z285⟩,Z1296,Z2221,(R u121 Z2978 121)⟩,⟨(R u15 (R u12 Z513 12) 15),Z1543,Z2385,Z3294⟩,⟨(R u85 (R u65 Z862 65) 85),Z1808,Z2573,Z3666⟩,⟨(R u85 Z1068 85),(R u101 Z1999 101),(R u120 Z2792 120),Z3996⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
