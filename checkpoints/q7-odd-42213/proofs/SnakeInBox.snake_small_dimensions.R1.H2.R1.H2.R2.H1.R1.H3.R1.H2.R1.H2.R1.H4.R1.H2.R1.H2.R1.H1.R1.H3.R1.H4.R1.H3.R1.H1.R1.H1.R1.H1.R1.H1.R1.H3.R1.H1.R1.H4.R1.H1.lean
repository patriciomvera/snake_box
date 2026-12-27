import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s2751601 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136354475212896) (lf 57349) (lf 57349)) (lf 56628540153895) (lf 132506252353741) (lf 2072701)) (node (lf 9731956871) (lf 7449600047) (lf 139103053766869) (lf 3195163)) (node (lf 47830433718291) (lf 136901614297269) (lf 468429893160960036) (lf 3277149)) (node (lf 8117288054694580748428) (lf 125358554259588) (lf 1135037413527748780) (lf 117658213859356))) (node (node (node (lf 10000343173) (lf 139654889193596) (lf 10000343173) (lf 10000343173)) (lf 1035923583082487942) (lf 990910679573102740) (lf 69826438225983)) (node (lf 7674638256168252833928) (lf 62125695672361) (lf 69825498701915) (lf 3162407)) (node (lf 118207768879239) (lf 12685107355) (lf 61029808136231) (lf 3260781)) (node (lf 1318945) (lf 1794253) (lf 140203907735759) (lf 138549740404776))) (node (node (lf 10134560903) (lf 8560118009301034123400) (lf 1117012018962530456) (lf 1157564759124410608)) (node (lf 15944596496389) (lf 3557187603) (lf 14967070935) (lf 3326259)) (node (lf 119307280507017) (lf 4228309039) (lf 66528037642281) (lf 83572547584016)) (node (lf 88521223381137) (lf 15906480325) (lf 141303419347177) (lf 126456051843126))) (node (node (lf 9740061028098481635332) (lf 12685025453) (lf 53332555767885) (lf 3227913)) (node (lf 99516339626131) (lf 846777897163456660) (lf 9445746397716005191840) (lf 3293511)) (node (lf 14698373275) (lf 507952) (lf 62129722466349) (lf 100065759117336)) (node (lf 10773348927599370608644) (lf 14966989007) (lf 2089191) (lf 125358553464916)))) (node (node (node (node (lf 1106053) (lf 131956697071716) (lf 1106053) (lf 1106053)) (lf 10846928735012546469894) (lf 1080987069898670284) (lf 8389607516)) (node (lf 13892706439) (lf 11879702671) (lf 139103322218709) (lf 3178785)) (node (lf 47832446984211) (lf 136901614280873) (lf 130307497435301) (lf 3244383)) (node (lf 10805797015) (lf 1468220762757849094) (lf 62129856897071) (lf 131951865233436))) (node (node (lf 13221601413) (lf 22542605918217) (lf 6308945942) (lf 69826371108926)) (node (lf 1812127763) (lf 7583703081) (lf 69825364451415) (lf 3326247)) (node (lf 12282159239) (lf 139100906021045) (lf 495453140528185382) (lf 3244399)) (node (lf 6509830173) (lf 5436448837) (lf 131407143362735) (lf 116560312827956))) (node (node (lf 13355835527) (lf 483375) (lf 8255152219) (lf 3187075)) (node (lf 46730922074117) (lf 11289668611578937106450) (lf 9371954918371161194702) (lf 3309887)) (node (lf 7969714099905612644488) (lf 69823216672815) (lf 136904835915945) (lf 1179664)) (node (lf 1351717) (lf 8707854109071898083468) (lf 8892402629997261095088) (lf 139650191573046))) (node (node (lf 84122371432581) (lf 15906218149) (lf 53332555702301) (lf 3244301)) (node (lf 99516339658901) (lf 30239992635415) (lf 6913040483) (lf 3244363)) (node (lf 51129505521685) (lf 393248) (lf 13429734148748914294828) (lf 123155503644696)) (node (lf 125906229469349) (lf 8781650092566125265038) (lf 1892535) (lf 138552693194836)))) (node (node (node (node (lf 1409359877) (lf 131956831289446) (lf 1409359877) (lf 1409359877)) (lf 96218610196615) (lf 6174711876) (lf 140754468831452)) (node (lf 44532435656713) (lf 16040452239) (lf 139103322218653) (lf 3293473)) (node (lf 10256777044238822162438) (lf 1116994424628740264) (lf 129757741613220) (lf 3162467)) (node (lf 12819062927) (lf 117661570228358) (lf 69826438291503) (lf 98967321215016))) (node (node (lf 7231862348606289805445) (lf 468400752277372936) (lf 123709622509781) (lf 141304359002337)) (node (lf 84672462880915) (lf 132503030849705) (lf 123710025195735) (lf 3260715)) (node (lf 1253401) (lf 139100905971869) (lf 66527500755045) (lf 3342703)) (node (lf 6509830161) (lf 7315497029) (lf 62129856946225) (lf 131953475846196))) (node (node (lf 7305658333200028598407) (lf 12483674284) (lf 122060556427418) (lf 3252619)) (node (lf 46732801187861) (lf 3557179412) (lf 53332689952801) (lf 3195205)) (node (lf 7969822190145161560200) (lf 17114325179) (lf 136905372803241) (lf 125353990062096)) (node (lf 55528894308389) (lf 7449747535) (lf 1007715) (lf 1867876))) (node (node (lf 756688309476966532) (lf 1433647) (lf 68725718556701) (lf 3293461)) (node (lf 117110136316053) (lf 30239925518358) (lf 59930162520133) (lf 3178833)) (node (lf 121506572230805) (lf 55531042021381) (lf 132507057823949) (lf 136349643374616)) (node (lf 125906229436549) (lf 62128917192781) (lf 1153058409375531192) (lf 126458199326806)))) (node (node (node (node (lf 2483200005) (lf 138554572243056) (lf 2483200005) (lf 2483200005)) (lf 127004935774343) (lf 120960776315076) (lf 1153060608667254972)) (node (lf 6493974569610265067656) (lf 26941189333009) (lf 139103053652125) (lf 3227941)) (node (lf 10268893319) (lf 4228341787) (lf 61029942616103) (lf 3342691)) (node (lf 999903581619568790) (lf 745549) (lf 13503584176538181550126) (lf 123156577386536))) (node (node (lf 4764803079) (lf 6789194545579406164104) (lf 123709622493337) (lf 141304224751857)) (node (lf 46730922074131) (lf 132503030833297) (lf 15101321431) (lf 3211569)) (node (lf 17593863946260) (lf 1135011022429847708) (lf 66527500754985) (lf 3219847)) (node (lf 15100813469) (lf 14027432133) (lf 508967238012370992) (lf 116560447045686))) (node (node (lf 22541666164741) (lf 3020201997) (lf 53332555816989) (lf 3326211)) (node (lf 83418980840616371454885892) (lf 103366442524836) (lf 53332622835744) (lf 3162439)) (node (lf 1270064576834265106) (lf 17114325167) (lf 62129722662989) (lf 139647641436176)) (node (lf 55528894275589) (lf 7449862223) (lf 2089209) (lf 2064508))) (node (node (lf 95118293082253) (lf 4228243495) (lf 105181121517887267174711324) (lf 3277079)) (node (lf 117110136283269) (lf 12819292327) (lf 57731139018789) (lf 3342673)) (node (lf 103914654638229) (lf 117111747289221) (lf 139104127590605) (lf 98966515908636)) (node (lf 30239724216359) (lf 12396716465226540220432) (lf 8523833435) (lf 139652339056726))))) (node (node (node (node (node (lf 155653) (lf 138553498501216) (lf 155653) (lf 155653)) (lf 56627600613383) (lf 123709085556881) (lf 68727732019293)) (node (lf 11745239183) (lf 4058562945784431820814) (lf 121510733455517) (lf 3244315)) (node (lf 30238247673863) (lf 101717107875993) (lf 486445941139210276) (lf 3293533)) (node (lf 8117414157133615939732) (lf 1630279) (lf 1957999) (lf 123155772080156))) (node (node (lf 11074084997) (lf 1035927981531652230) (lf 1761367) (lf 69827176546398)) (node (lf 1204243) (lf 3288702993) (lf 53332690001999) (lf 3211559)) (node (lf 118209782161559) (lf 12819325083) (lf 495453140528414790) (lf 3309933)) (node (lf 18143888220177) (lf 1794255) (lf 140203907735727) (lf 139649252048936))) (node (node (lf 11208302727) (lf 8560118009301034107016) (lf 1117015867454570648) (lf 1157564759124345056)) (node (lf 29139004497941) (lf 3959873587) (lf 17114587355) (lf 3162431)) (node (lf 101715631349909) (lf 8523341879) (lf 132506789404901) (lf 85771570872336)) (node (lf 123705863938201) (lf 13758931085) (lf 141303419347121) (lf 131953610063926))) (node (node (lf 84122371432583) (lf 15906250925) (lf 68725987057749) (lf 3293449)) (node (lf 117108525670547) (lf 1499191) (lf 9445746397716005126304) (lf 3342663)) (node (lf 981886983818403986) (lf 507936) (lf 68726792429645) (lf 1245208)) (node (lf 99517413531813) (lf 16040730831) (lf 2089175) (lf 126458065109076)))) (node (node (node (node (lf 1204359) (lf 136354743648356) (lf 1204359) (lf 1204359)) (lf 10847144907794660253702) (lf 1080978823360118928) (lf 68727664902236)) (node (lf 13892968591) (lf 12819226791) (lf 123709890928797) (lf 3211553)) (node (lf 47832446984199) (lf 136901614280857) (lf 129757943210180) (lf 3277151)) (node (lf 10805797007) (lf 1468229558850871302) (lf 69826572574799) (lf 136349911810076))) (node (node (lf 11074183301) (lf 26940786647049) (lf 5839044630) (lf 1153061708313116862)) (node (lf 3422740499) (lf 7583703057) (lf 69825364418639) (lf 3162411)) (node (lf 14429642887) (lf 139100906021021) (lf 1071984270166769830) (lf 3260783)) (node (lf 2214797329) (lf 6241787981) (lf 140203773255855) (lf 123157382692916))) (node (node (lf 11208417415) (lf 163831125229612) (lf 8255168603) (lf 3195139)) (node (lf 46732801155093) (lf 1482805) (lf 1843297) (lf 3326271)) (node (lf 7969822190145161576596) (lf 11732696719070832541742) (lf 136905372803301) (lf 116557896908816)) (node (lf 29140078370853) (lf 1695823) (lf 9445818464107209818288) (lf 1736788))) (node (node (lf 92918464454789) (lf 12684992653) (lf 68725987057693) (lf 3178773)) (node (lf 117108525703317) (lf 34638307581975) (lf 194620404039779) (lf 3260747)) (node (lf 414348759850500108) (lf 1613893) (lf 13429788193594314162220) (lf 125354526933016)) (node (lf 125905424130181) (lf 1712209) (lf 1761463) (lf 139652204838996)))) (node (node (node (node (lf 2483101701) (lf 138553901154406) (lf 2483101701) (lf 2483101701)) (lf 127005338443943) (lf 6174711828) (lf 140754468831420)) (node (lf 44533509398537) (lf 8781505959783715618958) (lf 139103053717709) (lf 3326241)) (node (lf 10268893331) (lf 1116994424628641944) (lf 1062977070777794724) (lf 3195235)) (node (lf 14966546575) (lf 126457663250566) (lf 13503584177088541540430) (lf 100066832859176))) (node (node (lf 1105927) (lf 468400752277356552) (lf 119311441764505) (lf 141304358969585)) (node (lf 1220629) (lf 132503030849681) (lf 140202833862875) (lf 3309867)) (node (lf 18143619768341) (lf 139100905906333) (lf 57731273498665) (lf 3252619)) (node (lf 10625756950164750401552) (lf 5167947789) (lf 62129856716849) (lf 138550545711156))) (node (node (lf 1122313) (lf 1417261) (lf 1810525) (lf 3260675)) (node (lf 46732801122309) (lf 29140413874196) (lf 53332622934096) (lf 3227973)) (node (lf 1270046982634954770) (lf 12819292335) (lf 1117024664621465768) (lf 126453501706256)) (node (lf 55528088969221) (lf 6375989319) (lf 1007667) (lf 1884262))) (node (node (lf 9887797112474236461060) (lf 3288719399) (lf 68725718491165) (lf 3326229)) (node (lf 99516339626117) (lf 34088551759894) (lf 59930162520101) (lf 3211601)) (node (lf 103914386186381) (lf 1459212463857246212) (lf 132507057823917) (lf 138548666662936)) (node (lf 810742502202318980) (lf 53331750395921) (lf 8523849851) (lf 131955757547606)))) (node (node (node (node (lf 4630683653) (lf 139654083887216) (lf 4630683653) (lf 4630683653)) (lf 100617059360903) (lf 120960776315028) (lf 2089087)) (node (lf 7674566190327676371080) (lf 7583703087) (lf 8265136760400524181660) (lf 3260709)) (node (lf 12282175639) (lf 8254906427) (lf 57731273252903) (lf 3178861)) (node (lf 999903581619568782) (lf 745551) (lf 140203907735783) (lf 125355600674856))) (node (node (lf 2617434119) (lf 8560118009301034123428) (lf 136903762026649) (lf 141304224751841)) (node (lf 29139004465171) (lf 132503030800529) (lf 140202833862863) (lf 3162419)) (node (lf 13745371906056) (lf 1564735) (lf 66528037642341) (lf 3277179)) (node (lf 10805780625) (lf 14832771277) (lf 508966138500743216) (lf 117659958689846))) (node (node (lf 22541666230281) (lf 7315234853) (lf 68725718605909) (lf 3350935)) (node (lf 86321931657363) (lf 103366442524820) (lf 53332488618016) (lf 3211591)) (node (lf 10537361555) (lf 1144019321196298414) (lf 62129722662957) (lf 85772107743256)) (node (lf 10773132750418941878276) (lf 6375989263) (lf 2040039) (lf 2080894))) (node (node (lf 112710479126669) (lf 3154436111) (lf 123709890978005) (lf 3293463)) (node (lf 7822122132367603810436) (lf 855785096552431766) (lf 59930162274341) (lf 3178845)) (node (lf 103914386137229) (lf 125908377182341) (lf 139104127590573) (lf 100066027552796)) (node (lf 25841275035655) (lf 132506252353743) (lf 8523833403) (lf 125359358771296))))) (node (node (node (node (node (lf 155655) (lf 139653010145376) (lf 155655) (lf 155655)) (lf 56628540203047) (lf 132505178579089) (lf 68727664902236)) (node (lf 13892722831) (lf 11879702695) (lf 139103053766813) (lf 3293467)) (node (lf 47830433718279) (lf 136901614297241) (lf 130307766132933) (lf 3342685)) (node (lf 8117414157133615939724) (lf 56630687948871) (lf 69826572574823) (lf 125354795368476))) (node (node (lf 13221568645) (lf 1384489) (lf 52232641372183) (lf 69827176546366)) (node (lf 1543675923) (lf 7583703085) (lf 69825498701911) (lf 3227943)) (node (lf 12282159251) (lf 104466222637210) (lf 495453140528414758) (lf 3342701)) (node (lf 2214830105) (lf 14631420108) (lf 132507191861423) (lf 100067638165556))) (node (node (lf 13355786375) (lf 385069) (lf 1794139) (lf 1157564758855909600)) (node (lf 46731190542357) (lf 3691405331) (lf 14967038159) (lf 3211583)) (node (lf 119309428007049) (lf 8523341871) (lf 128108608659625) (lf 92368640737296)) (node (lf 123705863938193) (lf 15906611405) (lf 132507057660081) (lf 136351656640566))) (node (node (lf 92918464454791) (lf 12684992677) (lf 53332555767837) (lf 3326217)) (node (lf 117110136283283) (lf 34638307680295) (lf 9445746397715736690848) (lf 3162443)) (node (lf 1286173) (lf 4161142816) (lf 68726792429613) (lf 116558433779736)) (node (lf 125905692598437) (lf 13893165199) (lf 2089143) (lf 131955623329876)))) (node (node (node (node (lf 9798992004) (lf 138553766936676) (lf 9798992004) (lf 9798992004)) (lf 10847144912193109417990) (lf 1744981) (lf 8389492828)) (node (lf 927837190414786694) (lf 11745419407) (lf 139103322218701) (lf 3244321)) (node (lf 10256632912558071889926) (lf 136901614182553) (lf 129757943210148) (lf 3318163)) (node (lf 12819112091) (lf 127008023109831) (lf 69826572574767) (lf 138548935098396))) (node (node (lf 13221666949) (lf 468400752277372964) (lf 51682885550102) (lf 141304359002361)) (node (lf 225194276496244755) (lf 91882494582086001678942224) (lf 12913153249393756520526) (lf 3195179)) (node (lf 14429905047) (lf 103915996946589) (lf 1908841) (lf 3285391)) (node (lf 53328528744465) (lf 7315529805) (lf 1080995317645164718) (lf 125356405981236))) (node (node (lf 13355901063) (lf 1433773) (lf 549490837760466970) (lf 3219847)) (node (lf 29139004465157) (lf 29140480991253) (lf 53332690051153) (lf 3350935)) (node (lf 7969822186296669536392) (lf 12819325111) (lf 132506789388457) (lf 117657408552976)) (node (lf 55528357437477) (lf 5436465223) (lf 9445818464106941382832) (lf 1753174))) (node (node (lf 92919001325701) (lf 15906349229) (lf 68725718556749) (lf 3227925)) (node (lf 99516071190661) (lf 34088551858214) (lf 1876069) (lf 3293515)) (node (lf 86322065875085) (lf 55531042086981) (lf 13429788191944442740780) (lf 126454038577176)) (node (lf 99517413499013) (lf 62128917192783) (lf 2039929) (lf 123159664394326)))) (node (node (node (node (lf 4630585349) (lf 139653412798566) (lf 4630585349) (lf 4630585349)) (lf 100616656707719) (lf 5704810516) (lf 140754468700348)) (node (lf 2951623176328392572936) (lf 1450033) (lf 121510330736797) (lf 3178789)) (node (lf 100615582834835) (lf 1116994424494424216) (lf 1892455) (lf 3228003)) (node (lf 855771900466610318) (lf 126458200121478) (lf 13503521126143398363182) (lf 1376296))) (node (node (lf 1543577607) (lf 92919941079177) (lf 123709622509721) (lf 141304358969569)) (node (lf 15944596496403) (lf 97318390276241) (lf 15101321435) (lf 3326251)) (node (lf 13745439023113) (lf 851282596235411612) (lf 66528037642343) (lf 3187075)) (node (lf 10805813401) (lf 7315628109) (lf 508967238281003088) (lf 139650057355316))) (node (node (lf 22541666164743) (lf 3288703013) (lf 53332555817045) (lf 3293443)) (node (lf 83417800140907063963435012) (lf 3557064724) (lf 53332622934048) (lf 3293509)) (node (lf 1270064574820999186) (lf 140200551833775) (lf 1941613) (lf 136349106503696)) (node (lf 29140078338053) (lf 7449731143) (lf 811059) (lf 1966192))) (node (node (lf 9887797121271134789636) (lf 4228259887) (lf 105180088500219139439820828) (lf 3211543)) (node (lf 117108525670533) (lf 105015777091735) (lf 55531981545509) (lf 3260753)) (node (lf 121506572230797) (lf 1459221259950268420) (lf 139104396091597) (lf 139648178307096)) (node (lf 1026915284316102788) (lf 62128917192721) (lf 8389615707) (lf 136353804124246)))) (node (node (node (node (lf 4630814725) (lf 138555109113976) (lf 4630814725) (lf 4630814725)) (lf 127005875364007) (lf 118761551593620) (lf 69827243663423)) (node (lf 7674638256168252850316) (lf 3288703017) (lf 1826911) (lf 3309861)) (node (lf 14429659287) (lf 549473243359494170) (lf 61029808365639) (lf 3195245)) (node (lf 999903581619536014) (lf 181425459019852) (lf 132507192058063) (lf 126455112319016))) (node (node (lf 4764917767) (lf 8560081976655523119240) (lf 136904298930329) (lf 141304224686305)) (node (lf 46731190509587) (lf 3691421747) (lf 15101321423) (lf 3227955)) (node (lf 17593863946248) (lf 4228341815) (lf 62129454227497) (lf 3309947)) (node (lf 15100813465) (lf 15906513101) (lf 132507192107217) (lf 123157516910646))) (node (node (lf 9739988966106397196292) (lf 486415151055273996) (lf 51133398294557) (lf 3178761)) (node (lf 99516071190675) (lf 101167217803412) (lf 9445746397716005191888) (lf 3227975)) (node (lf 12550643867) (lf 4228259873) (lf 68727060930637) (lf 92369177608216)) (node (lf 10773348923201055662084) (lf 4058707078566841466894) (lf 2040023) (lf 117661971955796))) (node (node (lf 95118293049477) (lf 7449468967) (lf 139103322218715) (lf 3326231)) (node (lf 1237015) (lf 101717107974313) (lf 486445941139456068) (lf 3195229)) (node (lf 121508719730837) (lf 116561924366468) (lf 1080994217999302828) (lf 1277980)) (node (lf 56628003282983) (lf 123709085573265) (lf 8255135803) (lf 126458870415456))))) (node (node (node (node (node (lf 141838207991812) (lf 126459138850916) (lf 141838207991812) (lf 141838207991812)) (lf 56628540137479) (lf 132506252353681) (lf 8389607532)) (node (lf 11745222791) (lf 12819243183) (lf 123709890928845) (lf 3326235)) (node (lf 47832447000599) (lf 101716973658265) (lf 128108474179749) (lf 3211615)) (node (lf 8117414157133615890572) (lf 56630687883271) (lf 62129856897103) (lf 126454307012636))) (node (node (lf 11074117765) (lf 26940786663461) (lf 6308945990) (lf 69827176415294)) (node (lf 3422724115) (lf 3288670225) (lf 69825498701903) (lf 3309863)) (node (lf 14429642899) (lf 103916399665309) (lf 468430992672604198) (lf 3211631)) (node (lf 2214830097) (lf 1679437) (lf 140203773452463) (lf 1474612))) (node (node (lf 11208351879) (lf 483373) (lf 6376104027) (lf 3162371)) (node (lf 29138736029701) (lf 3959840787) (lf 17114587343) (lf 3277119)) (node (lf 6789122479188201341064) (lf 69823216705591) (lf 132506789404841) (lf 100065222246416)) (node (lf 123705863905425) (lf 15906480269) (lf 9445818464107210014896) (lf 138550679928886))) (node (node (lf 92919001325703) (lf 11611185293) (lf 68725987057741) (lf 3178765)) (node (lf 86321931657349) (lf 34638307680279) (lf 9445746396616225063072) (lf 3195211)) (node (lf 18143888236565) (lf 4161142816) (lf 13429788193594314358860) (lf 117657945423896)) (node (lf 99517145063557) (lf 16040714383) (lf 1892567) (lf 136353669906516)))) (node (node (node (node (lf 1089541) (lf 139653278580836) (lf 1089541) (lf 1089541)) (lf 100617059377319) (lf 51132995510293) (lf 141304224653501)) (node (lf 26940249612297) (lf 12819226767) (lf 123709890863261) (lf 3277089)) (node (lf 10256777027746147745798) (lf 833265998702641304) (lf 127558718357668) (lf 3342687)) (node (lf 10403111055) (lf 118211393151111) (lf 69826438291535) (lf 139648446742556))) (node (node (lf 13221798021) (lf 468396903785332744) (lf 999917878962077846) (lf 141304359002353)) (node (lf 10134659219) (lf 97318524493969) (lf 12913288357932669026382) (lf 3244331)) (node (lf 118209782145159) (lf 139100905971885) (lf 62129454243941) (lf 3309935)) (node (lf 6509830169) (lf 6241755205) (lf 1974385) (lf 126455917625396))) (node (node (lf 13356032135) (lf 1532079) (lf 14967070875) (lf 3227907)) (node (lf 46731190509573) (lf 3557179428) (lf 53332690051105) (lf 3178821)) (node (lf 7969822190145161576584) (lf 140200551866551) (lf 136904835899561) (lf 123154966773776)) (node (lf 29139809902597) (lf 6376005711) (lf 9445818463007429755056) (lf 1835104))) (node (node (lf 92919001391241) (lf 15906218125) (lf 51132995575837) (lf 3277077)) (node (lf 117108257235077) (lf 34088551858198) (lf 57731139264581) (lf 3342667)) (node (lf 103914386186389) (lf 46734412128261) (lf 139104396091621) (lf 131951596797976)) (node (lf 125906229502117) (lf 53331750412305) (lf 141303956054201) (lf 125358687682646)))) (node (node (node (node (lf 4630618117) (lf 136355548954736) (lf 4630618117) (lf 4630618117)) (lf 127005875314855) (lf 50583239688212) (lf 139104060407996)) (node (lf 2951695233922430500872) (lf 3288719401) (lf 139103053717661) (lf 3195173)) (node (lf 118207768879251) (lf 4228341811) (lf 61029942616135) (lf 3309923)) (node (lf 999887088542466190) (lf 647245) (lf 13503584177088541343790) (lf 117659019165736))) (node (node (lf 2617319431) (lf 128104447385737) (lf 136904298930389) (lf 141304358904033)) (node (lf 29138736029715) (lf 132503030833321) (lf 123710025162959) (lf 3178801)) (node (lf 18143619751945) (lf 1135011022429913260) (lf 62129454243881) (lf 3195259)) (node (lf 10805813393) (lf 6241755149) (lf 508967238281003056) (lf 1490998))) (node (node (lf 13745036271621) (lf 7315267629) (lf 68725987057755) (lf 3318163)) (node (lf 83418980732527781374738436) (lf 103916265447573) (lf 436900847076114464) (lf 3342661)) (node (lf 1270064576834273307) (lf 17114325175) (lf 68727060930661) (lf 138548129792016)) (node (lf 55528894341157) (lf 5302181903) (lf 8188084274) (lf 2031736))) (node (node (lf 86321394720901) (lf 7449485359) (lf 105181121531399715726917660) (lf 3227927)) (node (lf 117110136348821) (lf 12416639143) (lf 59930430971973) (lf 3293521)) (node (lf 121508719730843) (lf 125908377247941) (lf 139104396091565) (lf 92369446043676)) (node (lf 1368103) (lf 12396644407632502292496) (lf 8389615675) (lf 138552827412566)))) (node (node (node (node (lf 9463472261) (lf 139654620758136) (lf 9463472261) (lf 9463472261)) (lf 127005338427527) (lf 120960574849172) (lf 69827243532351)) (node (lf 7674638256168252850312) (lf 26941055115281) (lf 53332690034775) (lf 3326245)) (node (lf 100615582834823) (lf 12819341499) (lf 56631493189671) (lf 3244397)) (node (lf 999903581216882830) (lf 1695949) (lf 132507192058031) (lf 131952670539816))) (node (node (lf 4765048839) (lf 8560118005452542083208) (lf 1117015867454570708) (lf 141303956250849)) (node (lf 46732801122323) (lf 3959857203) (lf 17114603743) (lf 3309875)) (node (lf 17593863929864) (lf 8523341883) (lf 66527500738601) (lf 3342715)) (node (lf 15100813457) (lf 14832738501) (lf 132507192107185) (lf 125356540198966))) (node (node (lf 9740061023700435124228) (lf 11879686309) (lf 68725718605853) (lf 3211529)) (node (lf 117108257235091) (lf 103366241058964) (lf 8302034753247350751392) (lf 3260743)) (node (lf 14698127515) (lf 4161142816) (lf 68727060930605) (lf 98966247473176)) (node (lf 10773348927599102173188) (lf 14027448519) (lf 2039991) (lf 123159530176596))) (node (node (lf 918828892453707908) (lf 4228243471) (lf 123709890977949) (lf 3162395)) (node (lf 30238247673875) (lf 101717107974297) (lf 486445941139456036) (lf 3244381)) (node (lf 6936696433977169445004) (lf 125358017388676) (lf 1135039063399170220) (lf 116558702215196)) (node (lf 30239321546759) (lf 132505178595473) (lf 13946306041455445753914) (lf 131956428636256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x208e1c284a3084d 0x20963e085350f85 0x18c413c0690019 0x7b419682e09053) (w 0x79c17041ed81e6 0x17cc313482b81e6 0x20be06582d0905b 0x7e41764831857a)) (q (w 0x1abc0ee824b0692 0x193c32486510d2a 0x4e2419c0070c8e 0x16143124835820e) (w 0x15bc016837e906f 0x20e630884190836 0x189c41dc5d305dd 0x12f425a83a4907b))) (q (q (w 0x2106071800c907f 0x32421c2bd05dd 0x32422c0dd01da 0x212608988478232) (w 0x30c168484b80ee 0x1ecc2b787ac909b 0x6f40a7484f8f62 0x214e274852290a3)) (q (w 0x21563eb843b0f95 0x10f43e748578ec6 0x1d8c42dc7d710b3 0x217e078841a90bb) (w 0x1b9a430c5d90fb5 0x1cb439048638e72 0x18c419786148e43 0x219e1ac825090cb)))) (q (q (q (w 0x21a63e784390f95 0x1f32435c5350b71 0xbea436c7cf086a 0x78c128486f86ae) (w 0x21ce1a1862690e3 0x1fea43ac6310c29 0x1ce434048778a62 0x21e633a810c8d03)) (q (w 0x21ee3bc80f10efd 0x9ee13f827b05d9 0xb4a13fc1b5032d 0x155430b487d857a) (w 0x188c1a5487f88a6 0x1f6a440c5d3057e 0x3c43d348838c5a 0x135a443c7cb110b))) (q (q (w 0x15bc30c44d7893a 0x195e32b867a9113 0x1bb233dc1f705d9 0x92c1ce86b30e1a) (w 0x22362ee87cc9117 0x39416d488f8fae 0x224e072800c9123 0x1ad244ac3d7084d)) (q (w 0xbea35ac24b0cb6 0x17542804897842a 0x226e19886149133 0x1ea233bc7330ced) (w 0x1ea643d80e901d6 0xe9243dc4970835 0x1e9224ac483092a 0x1e4a44ec7910606))))) (q (q (q (q (w 0x227644e830705fe 0x43433ec65b0cf9 0x228612f8250913f 0x228e24c85750c31) (w 0x22963b7853b0ed5 0xbea453c33105b5 0xd3c12848a9841e 0x22b623187729157)) (q (w 0x189a457c4b9085d 0x123426e48b18bf2 0x22d624283a49167 0x1392359c6b30495) (w 0x226a45bc1bd097e 0x45400648b98922 0xaf41684115823e 0x22f623586089177))) (q (q (w 0x224a45fc1d105a9 0x32460c7a701f2 0x231607788c381be 0x231e1a182a906cd) (w 0xda2464c0770131 0x17cc30448cb8342 0x233e1a18366919b 0x32468c34305d9)) (q (w 0x235607388d381b6 0x15fa46bc0e702a1 0x113c26448d98782 0xe744318726889f) (w 0x21ca46dc5950993 0x237625288d10ba6 0x1abc46fc7330c9d 0xcbc12848e1800e)))) (q (q (q (w 0x237c37448e38652 0x165246fc39d000e 0x8ba472c623068a 0x193443c48e7803a) (w 0x32326c0070c96 0xaf416748e9824a 0x23b639986e891d7 0x109a477c5d109fd)) (q (w 0x121422848f1894a 0xaf417648f382be 0xcac199825091eb 0x22d624c88b48667) (w 0xd6a47bc1d10a01 0xd6e0ce81970646 0x3232cc65b0cb1 0x189232dc0f301c2))) (q (q (w 0x38416d48f98b2a 0x23f60e8822c91f7 0x3cc45348ff8a7a 0x240e2f986049203) (w 0x104a482c34311e9 0x1352483c46501a2 0x6bc1b14909835e 0xda415487949217)) (q (w 0x243e2af8606921b 0x181a488c29506d1 0xfd426c49138b62 0x245e0628778922b) (w 0x1a48cc3eb09b5 0x1602327c6510c9e 0x16062e385cd077a 0x662328c1af027d)))))) (q (q (q (q (q (w 0x155c3ea491b82ba 0x16c09e491d8fa2 0x7ce01781f2923f 0x1e9a490c6b50e61) (w 0xec430249238612 0x85e10b8794924b 0x942493c0cb0f4d 0x32c43e49298426)) (q (w 0x24b60ae82509257 0x92a497c3710fa1 0x7bc16c48e191c2 0x24ce1e0837c9263) (w 0x24d60e4836b0a1d 0x32c49bc5d305a1 0x24ee23189398c12 0x24e623189390ec5))) (q (q (w 0x104a357c6af0495 0x174427e493d88c6 0x1ba6374839c927f 0x2506196832704a1) (w 0x11424a1c5f50c09 0x251e261894582be 0x23fa4a4c02f06f9 0x99416d48ff8552)) (q (w 0x253631c87d49297 0x17a48bc0cb122d 0x1c32386490cba 0x25460ae8324929f) (w 0x10524a9c57b0a19 0x174c313495586d6 0x10424acc8d112af 0x191c003495b88c2)))) (q (q (q (w 0x6bc09e46478c92 0x257623284128c93 0x10aa4afc46509a9 0xdac2084961820e) (w 0x2596081813c92c7 0x24824b3c15f0749 0x189c1408595067e 0xaf417849698c46)) (q (w 0x25b625287cc92d7 0x25be24984810749 0x143a4b8c5b309b1 0xaa43ea497386f6) (w 0xbc006497586d2 0x25e60ad818292ef 0x18224bdc0790139 0x25fe168897d8ba6))) (q (q (w 0x1e5233fc7350cfd 0xae404e49818486 0x1e5c25287a29307 0x261625287da8f2f) (w 0x38c4c3c15b0161 0x27c03d84089313 0x1e9a4c5c1c10132 0x46c0a3498d8616)) (q (w 0x2646034809a931f 0x60a4c9c1f30a15 0x344168499582be 0x26664908594932f) (w 0x266e23581a909a9 0x218e1ce88630e0d 0xcda4c8c0771321 0x1b400643378642))))) (q (q (q (q (w 0x2324cfc15b133b 0xaac1b249a1851a 0x268e153836886cb 0xda24d2c2ab0e8d) (w 0x99419c49a78556 0x26ae2aa860c9353 0x12944d6c5f310e5 0x26c61b58420935f)) (q (w 0xda24d9c3df09bd 0x11c430449b5834a 0x26e62ea84fe936f 0x3143bd49bb85a6) (w 0x26fe2388412937b 0x22c0cd49c1818a 0x2716041809e9387 0x61a4e3c5850c45))) (q (q (w 0x16c3a449c980f2 0x273627485249397 0x26da368c7390da1 0x164444549cf8be6) (w 0x16144e649d18b1e 0x54401182dc93a7 0x174429149d581da 0x27662f9862293af)) (q (w 0x13924edc3fb09c9 0x12dc27249dd8972 0x155c30349df87f6 0x53c010814a93c3) (w 0xb6c18f89a893c7 0x3a417049a985ba 0x279e041829293cb 0xb824f4c4530c29)))) (q (q (q (w 0x60a4f5c0210046 0x14e43e949ed82ba 0x27c62b7861293df 0x1072450c2871141) (w 0x196400349f381e2 0x150429f88088cb3 0x27de041819c93eb 0xce21aac3551155)) (q (w 0x7c416e4339849e 0x22ae4a582dc83e3 0x252e0fb833b05f5 0x16142db49f98c52) (w 0xbec146819c93f7 0x13a429349fd86a6 0x10c023809893ff 0x280e244841a9403))) (q (q (w 0x26fa502c49d09c1 0x9420e4a0781a2 0x28162298a049413 0x1b4a505c5f30c49) (w 0x23b61ba839d11da 0x7d2506c5410fa9 0x2682133c02704ce 0x10cc4f949a1808e)) (q (w 0x26460e08990941f 0x22524e9c52f13a5 0xaf444048958956 0x195632a80069103) (w 0x1a325c64b000d 0x1aac12540078ca6 0x1aae356824a8ca7 0xb22125c6b10495))))))) (q (q (q (q (q (q (w 0x1afc16446ad8d7a 0x1aee35d82c88d63 0xe72164c6c10591 0x1b9c1ce46bd8dca) (w 0x1b06375839c8d7f 0xe72372c6ed0739 0x1c54275439d8dde 0x1bae38c84ea8dcf)) (q (w 0x13aa376c71309d5 0x1c4427546ef8e2e 0x1c4639d85fe89d7 0x17fa389c73f0bfd) (w 0x1cf42ff47158e6e 0x1b0e39a86c28bff 0x1b62350c7350d41 0x1cd432946d98e6a))) (q (q (w 0x1aee39a86ba8ca7 0x13aa35ec7350d79 0x1ce434b44eb8e6a 0x1bf639c86fc8d2f) (w 0x192a38bc7390e39 0x1ce4355464b8e72 0x1afe39c86be8d57 0x1c52376c7390dd9)) (q (w 0x1ccc33047158e72 0x19b6399866c8cc3 0x1a9234cc7330d31 0x1ccc36946a58e66) (w 0x1b7639986dc8da7 0x1b9a356c7330d59 0x1cb434d46e78e66 0x1c66396872a8d37)))) (q (q (q (w 0x1bd236fc72d0dbd 0x1cb400346f58e5a 0x92e396824a800f 0x198a360c72d0d81) (w 0x1c3433846638e1a 0x1a1638686848ce3 0x1b52348c70d0d21 0x1c3437046d58e1a)) (q (w 0x1bde38686f68dc3 0x1952381c70d0e05 0x1c3437246558e1a 0x1b2e36686ca8dcb) (w 0x1a1a34fc6cd0d3d 0x1b3435446878d9a 0x199636686648d53 0x1a4a339c6cd0ce5))) (q (q (w 0x1b3416446938d9a 0x1b361d088388593 0x1442386c1d11375 0x1cae306871d8aaa) (w 0xb3a396c1d10a05 0x1f42399c1d11132 0xafc47047358a7e 0xb440e787378582)) (q (w 0x8c0fa473985aa 0x273239dc2dd1156 0x185239ec58513f2 0x20e62be873f84da) (w 0x222a44cc1e905b9 0x13fc28082570762 0x27e60f382dc9377 0x2042508c53b0fa1))))) (q (q (q (q (w 0x32509c5310a76 0x20e43084a15842a 0x285e1fd84dc9073 0x184420c83c11071) (w 0x7441674a198912 0x28761b5841e9437 0x21ca50fc5830c49 0xac16c4a218bf6)) (q (w 0x288e15483688057 0x289627f85d10c09 0x15f2513c3f109b5 0x185416c83c504d2) (w 0x80c47042698c26 0x160c2db4a2983fa 0x3fc3274a2b8aaa 0x28be0e686b2945b))) (q (q (w 0xe72458c4a11161 0x552518c3ed07e2 0x99c16f40a98152 0x30409f4a33830e) (w 0x28de10089cc946b 0x28e600386790221 0x21fe26d887f0b75 0x28ee35586c50695)) (q (w 0x2c2260c4c111e5 0x2c6070815b024e 0x49e37287230ad9 0x3fc479c2c505dd) (w 0x28fe0598414947b 0x29062a0853d1015 0x1154521c4a109a9 0x13d4106822c948b)))) (q (q (q (w 0x29261e2857c948f 0x289a525c4f10bad 0x1c3374a4d88c2 0x290e22c8a42949f) (w 0xdca528c25f03e9 0x294e27e84ff03a6 0xda252ac4970c29 0x125c3be4a57835e)) (q (w 0x296e100852694b3 0x125c52ec0f70835 0x298605a865494bf 0x298e27485850a45) (w 0xbc2532c5d305d9 0x114c2094a6783fe 0x29ae2aa85b494d3 0x29b604080790131))) (q (q (w 0x28b2537c3d90b69 0xaa452b4a2d8206 0x29ce2f989e094e3 0xdfa53ac5570c19) (w 0x61c20f83c30052 0x1314217402981ee 0x29de2fb86088787 0x29e613a82770c49)) (q (w 0x29ee13a82770c51 0x29f61fc86bf0de5 0x29fe35e871b0ad5 0x1f6a540c257075a) (w 0x95c53f4a838bc6 0x9cc5328a7894ff 0x6c2814a6584ea 0x175411382ec950b)))))) (q (q (q (q (q (w 0x15aa543c4fd0a06 0x196436b4a8984ae 0x279a545c01b06e6 0x17ac3db49e786a6) (w 0xd0c1d48a86951b 0x29c45468a7d1502 0x1aba540c4a1079e 0x2a0a543c3170d5a)) (q (w 0x136c26a82a71502 0x17542934a81835e 0x9d413982f2951f 0x2a4e27485d69523) (w 0x104254ac5650c19 0x1bdc1fc4a9786da 0x181254dc6b31533 0x2a762b183a9127e))) (q (q (w 0x136c54e83cf1535 0x6bc54a829714ee 0x293e52780d89537 0x2a0453882a71535) (w 0x2a6e0e482de9503 0x149a540ca811211 0x9cc4e64a9d807a 0x32409f4a9f84ee)) (q (w 0x13a427f4aa180b2 0x2a961ec85229547 0xec54e4aa787a6 0x2aa61d48372953b) (w 0x13f2555c33b05d9 0x74c5424aad89d2 0xe6c1cc83f8950b 0xebc1da8502955f)))) (q (q (q (w 0x2e405a84789563 0x1ba4360864f0e02 0x294c20784fc9567 0x2ad61da8a7e94a7) (w 0x1184234866f01b1 0xd8c19f888b0496 0x74c09e813f014a 0xa5c0d782cb0456)) (q (w 0x2ade2538447053a 0x1afc19f872711f1 0x13fc55185d11116 0x129c55a8ab71562) (w 0xa5c5408a71088e 0x1ad439248f9853a 0x116406c4ab79512 0x174431140d988aa))) (q (q (w 0x36444583d114a6 0x92c35a866f0dae 0x2941b1833f156e 0x8ac0e9813d027e) (w 0xeac14e82970596 0x22c206cc1af09b2 0x294e55b8ab5067e 0x13fc55185d112d1)) (q (w 0x2adc27f4a5394a6 0x18a4311833f0ba2 0x3641d58a5307a2 0x2a0453888f909b2) (w 0x36614e8297035e 0xcfc47cc5fb0c4d 0x2ae61da84fc94a7 0x1f5255dc4e91539))))) (q (q (q (q (w 0x3645414abd8c5e 0x2afe19e86ae81b3 0x188a560c5550c21 0x2b0e25384d907a2) (w 0xd8a562c5650c0d 0x2b0c4458ac7867e 0x115c23381af1593 0x2b2e2f98ac514f2)) (q (w 0x2b3630184f30bad 0x293a49fc93f0c0d 0x2b2c5414acf814a 0x3663e88a8101b2) (w 0x2592540c57703e9 0x64117496580aa 0x2b4602c86549597 0x1832569c3b10739))) (q (q (w 0x1641194ad584ae 0x3641b44ad783a6 0x127421740d9835e 0x2b6e0e4850295b3) (w 0x2b6256ec3a90821 0x13ec3064ad98706 0x2b86253862695bf 0x184a571c5fb0c49)) (q (w 0x2b9e1978ae58aee 0x2ba604283ff0139 0xffc2ce838d07d1 0x1d5a262c4c5010a) (w 0x18522cec743092e 0x1c8c2b44aeb8c5e 0xeb44454aed8dca 0x1f3439a80d895df)))) (q (q (q (w 0xa5c14e86b281b3 0x2bce19882de95e3 0xd141b34af581ee 0x2b9e3178ae695ef) (w 0xd8a06cc0d90fad 0x294c4454af98696 0x2bf6274850095f7 0x14cc51b83d50a4d)) (q (w 0x10ba57fc20109d2 0xdfa580c0fd0706 0x2c0e20d841d077e 0x362582c8cd0fb5) (w 0x238c57240d98bba 0x12843724ae584a2 0x12843744b07894e 0x174c4684b09894e))) (q (q (w 0x2c3623184d49617 0x16ea587c5df0f6d 0xf7c2044b118aae 0x2c561f984da9627) (w 0x1f1a58bc46b09a9 0xacc04e4b1988c6 0x20f61a1883c9637 0x61a015c02b05b5)) (q (w 0x124c3084b1d80f6 0x20c04e4b1f8aea 0x250416d4b218566 0x1f32592c0f71647) (w 0x2a0416c40d981b2 0x1efa540c6130056 0x1042593c79b05fa 0x2a7c1b344f789ee)))))))) (q (q (q (q (q (q (q (w 0xadc15882509653 0x2a9e55384d89657 0x1c8a596c03f0711 0x2cbe2b483750daa) (w 0xbb2598c2230479 0xbc2599c341040a 0x1abc32a8a2d040e 0xf3429142078d66)) (q (w 0x272553caa707a2 0xda259ac09f003e 0x96c0ed4b378546 0xdc406484169673) (w 0x2cee23d83a4882f 0x1c6c2b44b3d890e 0x42c1054b3f8ca6 0x27c00f807e9683))) (q (q (w 0x6a44af407f813a 0x2d1607e82fa9687 0x6640cb828f0119 0x2d1e1d184b5011b) (w 0x18425a4c58513b1 0x12242104b4b8c7a 0x2d3e2b78610969b 0x1e7a5a8c15b0019)) (q (w 0xbea5a9c79b0a76 0x1a40a8421b8436 0x2d5e031800c96ab 0x209e0898119104d) (w 0x6ec5acc119029d 0x16143144b5b80c6 0x9a6540826896bb 0x2a06017850703e9)))) (q (q (q (w 0x2d7e0a5804102a1 0xdd25b0c11d0295 0x2825b1c6470d9e 0xf541c54b6580f2) (w 0x2da62bd861696cf 0x2dae2b981ef0a19 0x51a5b6c5571205 0x325b7c0e700d2)) (q (w 0xf725b8c1250252 0x22ac54043dd912a 0x2a06218841a912b 0x24c25b9c2850441) (w 0x3cc0f84931865a 0x13a429784fe96eb 0x115c24f84d496ef 0x2b5656a836896f3))) (q (q (w 0x106a5bdc4470825 0x235a5bec419005a 0x6bc09c48d780da 0x244e489862496ff) (w 0x18aa5c0c4a51685 0xa440ce4b838b46 0x10e442f4b858c56 0x2e2620384e2970f)) (q (w 0x22c0ce4b8b8c7a 0xc1c0f482e0971b 0x2e461f584de971f 0x2e324d9c4b71365) (w 0x131c3154b8d897a 0x125c30b4b938b42 0x2e5e31d88b8972b 0x6725ccc0c51069))))) (q (q (q (q (w 0x1bc0a34b9b86b2 0x10dc5014b9d8376 0x106c1df841c973f 0x2e8e15383669743) (w 0x10825d2c3430c49 0xe3c2174ba7890e 0x2ea62b7850c871f 0xbba5d5c1b909c1)) (q (w 0x2ebe15e8bad8686 0x23725d8c1190339 0x2cc20e48dd8402 0x3ac43d4bb385a2) (w 0x175a5dbc433176b 0x6941b14bb9857a 0x12dc090838e9777 0x2ef6137857e871f))) (q (q (w 0x11425dfc1a50271 0xd0c1b04bc18962 0x2f1625984509787 0x2f1e1f083e30c55) (w 0x2eba5e4c3b90831 0x9b42bf4bcb820e 0x2f3615485b88aff 0x2f3e202807b0141)) (q (w 0x27c2444c3311111 0x2cc45d4bd18662 0x2f560e4851297a7 0x172a5ebc1a906c5) (w 0x118c2084bd9978e 0x3c4219841a97b7 0x2f7e0e1814a97bb 0x18425f0c1b106d1)))) (q (q (q (w 0xe4a5f1c56f0c5e 0x18c4308404f809e 0x3c416e4be58912 0x2fa60de814a97cf) (w 0x536012802d0299 0x2fae0f480dd05b9 0xd825f6c1c3028d 0x1a941064bef8636)) (q (w 0x2fce18d836297e3 0x22625fac2fd05b5 0xd444a84bf785fa 0xacc5fcc2511282) (w 0x1ec0c04bfb8572 0x2944704bfd891e 0xbb459982f1067a 0x30060f482d897ff))) (q (q (w 0xccc2cf82b10b8d 0xac41204c038c32 0x111c1ce4c058426 0xd244454c07876a) (w 0x9940f94c09868e 0x9f410441f38a16 0x185a605c5230a4e 0x34c32c4c0d8666)) (q (w 0x9bc04e4c0f817e 0x11f45e0426384c6 0x238c5b482509783 0x58a5b4c353069a) (w 0xc7c12843238646 0x1854308826d1823 0x9c00f82389827 0x1cde39b82d0803f)))))) (q (q (q (q (q (w 0x22f2191c323032d 0x10fc0a54c158be6 0xb0400e864c982f 0x103c16882d5057a) (w 0x2b3412d8b3e9833 0x306e3048607076a 0x1a640858a6703b9 0x307635986af0caa)) (q (w 0x10a4607844b0e25 0x307e28f85d705a2 0x11b4610c25b0c19 0x303c32a839d0d66) (w 0xb4416780d3017e 0x175c22583d3183e 0x307e214842b0a3e 0xa4614883e70b59))) (q (q (w 0x10aa610cc21059d 0x308e08582f1007e 0x10a2612c3cd0715 0x1afc43c4c27894a) (w 0x30a621d89f290f3 0x107c615c4531199 0x30be07c89f8985b 0x30c6107835305f5)) (q (w 0x4fa619c6dd0e51 0x12245ee4c3580b6 0x30e61128312986f 0x2f8261dc66500b9) (w 0x241bf4c3d8556 0x17cc2528622987f 0x310e2b486069883 0x51a622c3071739)))) (q (q (q (w 0x17c2623c11f00ce 0x9bc2be4c49887a 0x19945184c4b878e 0x2cc4d84c4d80be) (w 0x313e15789c49363 0x10e45014c5180de 0x31561f084e698a7 0x11e262bc5f90bad)) (q (w 0x12944844c598756 0x316e094819c9213 0x280a62ec3cd11e1 0xf1c5de4a038862) (w 0x317e17e89f8977b 0x27324ffc53113fd 0x14c455d4c618a62 0x2f261dd8bc89577))) (q (q (w 0x2f42631c639169d 0x151c6024bd18c5e 0x2ff60e28bfc980b 0x311a5f5c30717d5) (w 0x12043664c478606 0x298e2978a628d9b 0x2a5a632c5311545 0x18c450c4c6788da)) (q (w 0x31a60d58ba29433 0x28da601c5471805 0xeac56e4a378a66 0x1d44298875298d7) (w 0x31b60e8887c8ea7 0x31be22a84610739 0x298247bc4e911ed 0x124444440c18182))))) (q (q (q (q (w 0x29561988a549113 0x23da530c9ef0f29 0x312c0c348f78a62 0x165a638c6191897) (w 0x31ce39486af0ab6 0x2e2263ac1d905a5 0x121444d4b898c6e 0x27cc44a8be6890b)) (q (w 0x225621d830b01e2 0x142c28683bf1291 0x10aa4a4c56f18c6 0x110427049f38202) (w 0xbc283837e98c7 0x31de083813a8a0f 0x31e62bb832f0c31 0x31ee23e848d0749))) (q (q (w 0x31f63e385e51041 0x237a63fc1010851 0x109c0808c81870a 0x1c1c2574c838852) (w 0x6d40b14c858d7e 0x10420b1c19d033e 0x19645b1839d08b6 0x42416282f0833f)) (q (w 0x11b44928410990f 0x322e13e85989913 0x3236323866b01a9 0x782647c307182d) (w 0x3b45aa4c9184aa 0x45c06e814a96ab 0x324e0838428822f 0x2782508ca110fa9)))) (q (q (q (w 0x44c00648ef91de 0x325e1fa87d4992b 0x323262acc5509c1 0x326608381090216) (w 0x138a64dc4910c2d 0x16e264ec401091e 0x49a64fc27304fa 0x32862da85b904ae)) (q (w 0x270a651c1ab166d 0x9ac60849c386b2 0x9fc0c08183051e 0xec087427f8332) (w 0x188a608c2ef05da 0x65a652c5f90952 0x20ec3124ca7837e 0x32a6371838a9077))) (q (q (w 0x222a1b7c36f0829 0x20ba655c4a90956 0xff41d2482f857e 0x1352657c403195b) (w 0x201a658c4d90756 0x1e1a2a4c5490a9e 0x1a9c1054cb3976e 0x14c43e04cb58caa)) (q (w 0xc0c3e34cb78f7e 0x1b043804cb98ee6 0x222a62ccc591977 0x32c4151ca7d0546) (w 0x177c3b04cbd89b2 0x3306607839c997f 0x1a72661c6470cb9 0x331e0ee8cc58caa))))))) (q (q (q (q (q (q (w 0x33260e0806f029d 0x332e35786a50411 0x237a666c4ab0c51 0xcf45784ccf879a) (w 0x1492668c36306d2 0x61a669c2f10baa 0x14aa66ac26f04da 0x1bec23a49299252)) (q (w 0xe4c2174cd78d7a 0x646634cd98bce 0xcd266dc2cf05a2 0xb6266ec24d049e) (w 0x2946464cdf85fa 0x128c24f86e899c3 0x339613b859499c7 0x339e07682ff03e1))) (q (q (w 0x33a61e283bd09bd 0xbba675c2fd185d 0xe42676c2bd020e 0x1b741c54391808a) (w 0x2bc0a84cef8dd2 0x80447a4cf1829e 0x33d608588de99e7 0x222a67bc5f3106d)) (q (w 0x8041184cf98abe 0x33f631082f299f7 0x14aa67fc0ef02a1 0x19646544d018706) (w 0x264e4c9850c9953 0x10a2681c0e7028d 0x6841ad4d058212 0x134024835a9a0f)))) (q (q (q (w 0xd6e17f82dc809b 0x10aa684c1af119d 0x46c17d4d0b8c9a 0x222a687c3031a1b) (w 0x10941794d118682 0x234268ac9ff1a27 0x1b8a547c201151e 0x330c02e4d178cb2)) (q (w 0xe1c085842a9987 0x346e34c86ae9a33 0x34761008d151925 0x193268fc49d12b1) (w 0xcec5a24d21817e 0x2a3c6898958968b 0x181a689c2010686 0xd0c3144d238be6))) (q (q (w 0xd0c67b4d25894a 0x34a622b89d09a4f 0x34ae2ad85591115 0x81a1c9c0490725) (w 0xb3a696c0c7016e 0x10c426f4d2f857e 0x149a698c48b0972 0x14841174d339452)) (q (w 0x73414e82329a6b 0x34e609289889a6f 0x34ee08080b90275 0x34f60e983710a01) (w 0x34fe101838713fd 0x109a6a0c33f15c5 0x2b4409f4d43879a 0x1abc0ff864e95a3))))) (q (q (q (q (w 0x351e15485ba9a8b 0x18126a4c2a906c1 0x104a6a5c5f5088e 0x19626a6c4290266) (w 0x181a6a7c101020a 0xcec3154d518bee 0x35561d6856c9aa7 0x19626abc2a506c1)) (q (w 0x4fc0808105002a 0x356e0aa831c9ab3 0x55a6aec03912c1 0xeac2dd41578632) (w 0x357e19d83628633 0x16d26b0cca300bd 0x358e2ae86050756 0x35961a2833f0d65))) (q (q (w 0x275e2c289d7106d 0xe726b3cabb0855 0x7dc1794d6987aa 0x35b60748c8e9ad7) (w 0x271c6b7c5d10a49 0x115c4454d718b0a 0x340e0368d029ae7 0x2c526bac49f1115)) (q (w 0x89c47a4b1588ce 0x53a6bcc3611aef 0xa042924d7b887e 0x1c33c4d7d84f2) (w 0x7444754d7f9822 0x2e8e0d88ba29b03 0x16e26c1c4631199 0x30941c58d8587aa)))) (q (q (q (w 0x404082864b0db6 0x4ea6c3c429084e 0x8c26c4c055020a 0xe2c01c8d8b807e) (w 0x353c6c7c42b1b1b 0x364635f839d0db6 0x364e1ec83cf0b71 0xd926cacb7b1b22)) (q (w 0xf46704d978356 0x366e21484271b33 0x16dc635855b1955 0xcfc1a286210b72) (w 0x440e982329b3b 0xebc6ca8d869b3f 0x291a6c3c413082a 0x17e465285d70b1a))) (q (q (w 0x192c35f86a90156 0xf46c686db0dc6 0x291c6a18d84948f 0x17943ba4a47884e) (w 0xebc2148a471b0b 0x10541b88d870826 0x1dd46ce8d489b2b 0x105415483711b0e)) (q (w 0x368430d84ae9b43 0x2dec6c986c10e16 0x104c1d782a91b2a 0x33bc2154d95882a) (w 0x368e00e82329b43 0x369621483d30855 0xda268bcd171849 0x4dc1b44da78266)))))) (q (q (q (q (q (w 0x2d8c2084da98462 0x16dc1d68c071b57 0x19646d4852110d6 0x10a42158d93070e) (w 0xaa405c80c91b4e 0x36b61c3842a90d7 0x10426d7cd4f0cb2 0x1b5c1ce8375088e)) (q (w 0x8c401a842a9b63 0x80e10183871b67 0x36d6358831706c1 0xdb42088c0709f9) (w 0x10ac1e9844b0dd2 0x36d42eb8da70852 0x3246d786550c9e 0x36de27482030172))) (q (q (w 0x10426dcc63d1171 0x1e3a55cc36d1572 0x20126ddc77b0bca 0xf542cb4dbd8bca) (w 0x319411389cd13fe 0x2a7c39287311512 0xe742548a5293ff 0x89c4e6858f0d66)) (q (w 0x1c944ff8a8918ca 0xa5c14e8daf0caa 0x4cc6d24dbf9a7e 0x116c18b86e906c6) (w 0x1acc2fb8a770bae 0x2e406486550c9e 0x370e2cb85249b83 0x11dc6e2c4490bad)))) (q (q (q (w 0x36bc32a87051b6a 0x320c1c28aa49b8f 0x3192552cdaf073a 0x7f4114888b0aca) (w 0x8b40e689d08453 0x175c1638229139a 0xf4c64284e90be6 0x40469d84290856)) (q (w 0x34fc274845b154a 0x37261ea89d88453 0x359a6e5c4ab084e 0x6ac02f4d67870e) (w 0xf4c53f8c649b9b 0x10a4215822b16f6 0xebc6df81011a76 0x373e20a83710826))) (q (q (w 0x26ec30182c70bad 0x10ac11583d318ca 0x2a940808d3b0852 0x13a469f8dcf08b6) (w 0x10541b88413075e 0x11746e3422b852e 0x1c0423b4aa5954a 0x2dec0d28dc78d82)) (q (w 0x40421481391b26 0x1c1423b4dcf954a 0x10ac2138d4f16f6 0x37462098415075e) (w 0xd826e9c39b08ed 0x1a8c6eac20d04f2 0x4ec11881050c96 0x1ef26ebc3711a76))))) (q (q (q (q (w 0xe6c1c54dbd9b7a 0x13ec3034dd988ee 0x8342fb822f1bb7 0x192c32a86a30d66) (w 0xdc469d813b020a 0x37426eec297053a 0x69437187051bb2 0x4ec09f81051a9e)) (q (w 0x37462098415075e 0xebc1658d3b1549 0x139a552c413082a 0x34ee4e58407037e) (w 0x8a43ec863d154a 0xebc22985af0456 0x108c22083710826 0x1f3c20681310bda))) (q (q (w 0x2a9669f84e9082a 0x1f5415482291b9d 0xb2c2748d3f154a 0x10541b88413075e) (w 0x374431e8d3a8453 0x1f3c20984530fb2 0x109c6e487da954b 0x101c26f849d097e)) (q (w 0x114c6c88dd71396 0x272e22d8371075e 0x12d425e807b0749 0x101c26f80a11a77) (w 0xa9c6ee874900a6 0x1df40dc89cb052a 0x104c2298aa5137e 0x17b4211844106e2)))) (q (q (q (w 0x10543e7840d0262 0x1f541548d869397 0x10541b882291396 0x272e61284268453) (w 0x295c1158ce309b2 0x1b8c3278413075e 0x4e408281011a9e 0x8ae20a8371035e)) (q (w 0xaa46c3882318dd 0x6bc09c8d4f0456 0x8ae20a83710826 0x12fc5c442298452) (w 0x8a61148794954b 0xa7414b8dc11b7d 0x34fc55c8db70552 0x3241658b8989d2))) (q (q (w 0x362a612c2290172 0x353c32c842b00aa 0x83413c835e9b0f 0x362e09981350462) (w 0x364621583d30715 0x10a421583d31b19 0x3246c386e31b4e 0x2bcc4094db78172)) (q (w 0x18dc3154dbf8f0e 0x20842cd84bf06ae 0x17843c7459b8f8e 0x166e6df859b15e6) (w 0x20146dfc5e10ff9 0x294c2cdc59b1b9f 0x4d411781c90d5e 0x375e06280b30852))))))))) (q (q (q (q (q (q (q (q (w 0x12ac6eccce515c5 0x377e3578ddd9aca 0x4d411781c90b35 0x375c6ef8d910166) (w 0x1b8c39886a3041a 0x1964327864b0caa 0x16bc05c80c9018a 0x1aba6c8c297053a)) (q (w 0x1892394c7291bb2 0xe746728ab90ba2 0x2ae435f4dd78e62 0x165418e87270baa) (w 0x1ad40aa8ae30bf6 0x12a40aacdd70d0e 0xd7411781c90b36 0x10ac09e83d3007e))) (q (q (w 0x364408280550852 0x16bc05c80c50166 0x166e6db8297053a 0x8bc2e884f30c0d) (w 0x192c351820d1b82 0x2e40648135020a 0x29da279c297053a 0x364637486af08b6)) (q (w 0x116c6ebc5f50c11 0x5560aa8c849bb3 0x15409e835d1bb2 0x10ac1e98ca91bc3) (w 0x166c63384f30852 0x16bc05c80c9018a 0x166e6db8297053a 0x1f0c6f1c5e51035)))) (q (q (q (w 0x2bc41548a531bcb 0x10a408286551b4e 0x37926f3c0b90192 0x362c57882a91bba) (w 0x192c32a87310d46 0x4d40828d4f1a6e 0x8bc1988a9a9b17 0x15401f87891032)) (q (w 0xf4c6db8ca90552 0x3240598d8b0856 0x166c0628de70172 0x369a6c5c229184a) (w 0x193a279cc6709e6 0xa7414b8d911bc2 0x10ac1e98db70552 0x3246c58c6709e6))) (q (q (w 0x166c0628de70172 0x2e22279c229184a 0x1ba22cdc0b90192 0x32c426a83cd08aa) (w 0x136a5c4c4d9084e 0x128c6718c6f18d6 0x4146a7864f1712 0x1546544c25835e)) (q (w 0x10a4215813d0946 0x13cc2cd81af184a 0x8a405c80c90596 0xcc42488a328453) (w 0x8a6114879489e7 0x237a279c1b909e5 0x33bc2cdc201190e 0x2dec1d783711aba))))) (q (q (q (q (w 0xf4c209841518ee 0x31ae083842912c2 0x31cc35781cd18c9 0x193c19e83410686) (w 0x31ce69f8d1d146e 0x32468ec3d31951 0xd741184d8b8172 0x25940ff805505e6)) (q (w 0x32405c8c731b16 0x10a44b083d318d6 0x8a61148795020e 0x832635c3170d61) (w 0x31ce117823304e6 0x31ba6c5c05b0465 0x128c09c8d919a9e 0x4ea6dbc413099e))) (q (q (w 0x37866a7865900aa 0x10ac6f2c03f045d 0x2b26f3c10500aa 0x28f416281a302ae) (w 0x1a1c332865900be 0xebc1b88d5d073a 0x105441a8c7716f6 0x10a44b083d30826)) (q (w 0x1bec23b41a3820e 0x37ae0808b629bd3 0x37be1d78ded820a 0x201440d863d1111) (w 0x36ec2f28889901e 0x1f0c5e887c89be3 0x37c46f9c7bf0ef6 0xaa41ae86291be3)))) (q (q (q (w 0x8cc0d781a50a42 0x5400e8aa1045e 0xa743574df596c6 0x31cc11982730d4a) (w 0x37bc00a801d045e 0x37de082810714a6 0xe2c1cd81a508ed 0x1a8c35386fd0dc2)) (q (w 0x745508c73035e 0x18046fa8def002a 0x4140808107084e 0x17dc6214df5875e) (w 0x222c6fcc71b1887 0x31f46fdc45b0d7a 0xaa414e835d0c52 0x8bc11981fd0a42))) (q (q (w 0x2d8c00a801d1542 0x11da6fec3af070a 0xe2c355839b1aa2 0x1bf438b86e10ad2) (w 0x1a8c35382a9053a 0x8cc0d781a504e6 0x74550822f18e6 0x37d46fe8def002a)) (q (w 0x109c2098415075e 0x10a40828101020e 0x8c4122820c8dfb 0x37d66398c9103c2) (w 0x19545298af11b4d 0xd7a6fec101020a 0x78412382450696 0x17dc6444dff9922)))))) (q (q (q (q (q (w 0x2bc46f88c7d1b82 0x8cc0fe851f053a 0x21ac6fe8dff045e 0x1b1434e8df51712) (w 0x192c32a864f0d46 0x3140648133026a 0x41c11482cb0dfa 0x109c21481050202)) (q (w 0x37c425586bc8dfb 0x180423b86fb0552 0x37ec6f44dff899e 0x2a418e4e018d7a) (w 0x1c6c33f86531c07 0x17542e886070ad2 0xf64255852318fa 0xaa414e835d1c02))) (q (q (w 0x9cc26784251bfe 0x8cc1178107034a 0x37ac5508015003a 0x10545bd8d89075e) (w 0x37fe37e84130452 0x6946f8cdf118f9 0xa742b486ab1aa2 0x1c5c35f84ab0552)) (q (w 0x41c6ff8c730d46 0x8bc1398aa1099e 0x37ac00a801d0466 0x2dec6c48413075e) (w 0x37fe20a82290dfa 0x4ec1e9805911d9 0x2dec1d78dff0856 0x1bf41148413082a)))) (q (q (q (w 0x2bc414e8c429bff 0x338c23b886b1b4e 0x1bec391864f018a 0x195434e8df50c8e) (w 0x32405c864b0d46 0x111c1658107020a 0x2b1c578486b826a 0x381e2578da71c0b)) (q (w 0x111c435839708c2 0x195438381330dfa 0x37fc06480b90c96 0x381a435c229020a) (w 0x192c32a87070266 0xe641d484db020a 0x21ac2088ded072e 0x2e406486fd0452))) (q (q (w 0x379a435cdff0266 0x1a7c6c386591922 0x17ec29086249b0f 0x3244578835d045e) (w 0x187c1b04ded8d3a 0x8c46da851f0bae 0xf4c32a8ca91bda 0xaa434c87289bdb)) (q (w 0x95414b8c9106ba 0x37b41c38de71b1a 0x1b8c21583d3027a 0x35941b14de79b0e) (w 0x382628f85d69c0f 0xd9c6d48db50c3e 0x4dc32a8ca91c0a 0x12bc09bcde700aa))))) (q (q (q (q (w 0x32405c8d870e1e 0x10ac1e982cb0452 0x37fc37e844710d6 0x1bf421583d318de) (w 0x32405c886b1b0e 0x36a616582291bfe 0x344c17981ff1951 0x12bc6d48de78686)) (q (w 0x1bf421583d3088e 0x2e44358d870e1e 0xb2c1148dff0192 0x32405c8d8718de) (w 0xf4c16582291bfe 0x36a637e886b0856 0x36c2705c33110e9 0x4da706c4af0732))) (q (q (w 0x32405c842b07a6 0x1c3c21583d31c1a 0x4de06480b91b0e 0x379e21583d31bcd) (w 0x10ac1e981371c1a 0x21ac6c3870f0dfa 0x8a46ff80c90172 0x324411741378596)) (q (w 0x32a434e820119f6 0xea41ba46fd8caa 0x1b5c09b81af09b6 0x37fc06480b91b0e) (w 0x36a420882cb0452 0x2084444878e826f 0x8bc64882308453 0x36a61d78b6290d7)))) (q (q (q (w 0x2d8a09bc1370f29 0x544764dff802a 0x3836215813b07a6 0x133c707c015027d) (w 0x36de20a84131b6e 0xebc2148b7b1c19 0xbca708c413082a 0x23f2709c83b0a42)) (q (w 0x2bc43588ca50a42 0x17943da4e1594a6 0x22fc70cc7a51c2f 0x13a42eb8e151c37) (w 0x11dc1cd84491952 0x12fc6314e158caa 0x27643d887b50c6e 0x320c0dc83d51b2a))) (q (q (w 0x22fc3d287ab073a 0x10342f68e1508b6 0x41408381310846 0x104c20a83af08a6) (w 0x4042138de10e0a 0x20526cac1650852 0x37ba70ec5e90bca 0x104c20a84291b2a)) (q (w 0x387e57883689b2b 0x69470d8e2194a6 0x104c1d781071c2a 0x378438281050caa) (w 0x10542148101084e 0x26fc45f87789bc3 0x10a46f78d951bc2 0x18a26cac413082a))))))) (q (q (q (q (q (q (w 0xb5470c8df70a42 0x10a4083842706ba 0x8bc11984150826 0xdc400a801d1542) (w 0x385a6cac4151b2a 0x32c06487a51bfa 0x4dc21481071b2a 0x37861c2888a9b2b)) (q (w 0x37ae6c48deb1c19 0x37de09b88bf0f4d 0x10541d78b7b1bd5 0x37ae6ca8df70826) (w 0x318a6fbc6550d61 0x32241ce4dfd8372 0x385625484ab0be6 0x37ac06581370f4d))) (q (q (w 0x1ed42558e009bd7 0x21bc0d2829d0552 0x2dec3d28131062a 0xebc6ca8aa118ee) (w 0x4ec07e83710826 0x8bc119827303ee 0x4dc0648415003a 0xb546f580590bda)) (q (w 0x37ac0648415003a 0x10a41158dee90df 0x2a82115c413082a 0x256a115c22b035e) (w 0x4cc5c4495b86da 0x41411580c90c9e 0x1922115c4290202 0xe743278d4f00aa)))) (q (q (q (w 0x32424f84a319c6 0x256c1158db70172 0x2a860d784da92b7 0xe7463784110752) (w 0x32405c895b1b0e 0x8ac24f84a31b6e 0x32c6db495b90de 0x8ae437822b12b6)) (q (w 0x35a2437c1d705a9 0x359431386290892 0x353c6b4c65512b7 0xebc065837110de) (w 0xb526c3c1050202 0x361c6f78d95803a 0x104c20a85e50f46 0x1e4c21387910196))) (q (q (w 0x8ac09b8429020e 0x373601c8dcc9bd7 0x353c215813b0272 0x17943d14def8cca) (w 0x37bc1ce84ab1c2f 0xebc1b881a30f26 0x37ac5bd8413082a 0x8ac09b87910196)) (q (w 0xe746ca8d4e9c37 0x1e4c2f287a30956 0xebc70d8e11020e 0x37ac5bd8413082a) (w 0x4dc11587910196 0x2bc45238594826f 0x13a41c586e10e5e 0xd1432680ab0bae))))) (q (q (q (q (w 0x294c3138ca510e6 0x11241cd8427007a 0xdc41d78429026e 0xd8469b8d64948f) (w 0x2bc471081a700ba 0x294c1ce86e50cca 0x1f4a6f4c6bd1bd2 0x7341164deb8bd2)) (q (w 0x256c578820d1c37 0x1eda4adca530d4e 0x33341a18e239bd6 0x4dc6f483d5070a) (w 0x10a4213803d075e 0x2a4c1c54de986e2 0x196436e80ab1527 0x17cc1ea839d0dd2))) (q (q (w 0x37a4712c03d13b2 0x109c20983af148e 0x291e20a83710852 0x1dcc6f4c6311171) (w 0x1d7c3b487750eb6 0x36d415489fe9c4f 0x175c05586550cb2 0x375411649ff89d2)) (q (w 0x13d4639805d054e 0x1b8c2eb86a90cca 0x27fc654838b0156 0xebc21389ff807a) (w 0xb0c57883609b6b 0x32a427485d705ce 0xf46da81090caa 0xe6c224845b084e)))) (q (q (q (w 0x36d61b88429026e 0x318a6eac5e50ec1 0x4dc3b14e298c6e 0x38b62f287da9c57) (w 0x89c4e64e2f8f6e 0xaa453f859718ca 0x38ce2f2877a9c63 0x1f4a71ac63d1035)) (q (w 0x38e63ed8e378bc2 0x17943db4e3b870a 0x196471d839c9c7b 0xf41d78e2f0212) (w 0x36d41b88429084e 0x291e20a8413148e 0x32941c5851d0bad 0x1726dac39b0892))) (q (q (w 0xe147108df5034e 0x1bfc6da88ed08ee 0x1a8436c869f0cca 0x1b3c36b86d50da6) (w 0xebc5b183750156 0x2d8a369c427007a 0xf41d786d30212 0xe92369c429084e)) (q (w 0x34d46774e218966 0xf544768015003a 0x229a69ac45b13b2 0x378271dc0e905fe) (w 0x1abc356820d1b6a 0x18a26f0c6ab0d46 0x37841a18d1316ce 0x294c14e8af10dc2)))))) (q (q (q (q (q (w 0x74119822f04e6 0xebc3698003002a 0x34d42148427007a 0x10a4213803d075e) (w 0x2d8c0848e2e8da7 0x1ef25b3c3af007a 0x18c45a74d358bca 0x1ecc3da87ad0f62)) (q (w 0x37c622e8df09bc3 0x4326f0cde10f55 0x31cc3538e3f8cae 0xf46f88879070a) (w 0x38e243cc2330552 0xaa46f088790402 0x5400e8233045e 0x114c2148b670006))) (q (q (w 0x21e63698427075e 0x91413c81e10459 0x17dc57883610696 0x1b0c275869f0bae) (w 0x2ac36786d70daa 0x23b45b18375070a 0x3802275c03d075e 0x310c3554b6788b6)) (q (w 0x31cc35187178e2e 0xa741548b67070a 0x74119822f04e6 0x13ac621c3af002a) (w 0x2d8a275c45b007a 0x239e6ff820111ce 0x26fc27581091c72 0x10541d786d310f2)))) (q (q (q (w 0x10a4213803d0826 0x37d2275c137148e 0x1b3c36b86a10d3e 0x19646b446d386ea) (w 0x13641ae8ccc90f3 0xa5c44583cd07aa 0x7f44454a4794a6 0x2fc435741fd870a)) (q (w 0xf54666834517e3 0x291c11881fd19de 0x8ba6b4ca531a6e 0xd1c17586b3039a) (w 0x31bc1ea8ccd0692 0x35a408486590caa 0x11542148427007a 0x291e14e8a469ad3))) (q (q (w 0x31bc3328be100b9 0x198c4ad4be1870a 0x6c41a2805d0cca 0xf341ea84d9199a) (w 0xf45238be119de 0x35a422a8429084e 0x256e70d86ae8cc7 0x23c1a4834705d6)) (q (w 0xf341ea84d9199a 0x330c32c864f18de 0xf46b486630212 0xdc41d78429084e) (w 0x33bc3978e30811f 0x1f22331c2970dca 0x38ca5f0c78f1c76 0x35a65f0862f1136))))) (q (q (q (q (w 0x35a46f8c5e50f85 0xaa46b4cc7d17c2 0x2fbe5f785fe9beb 0x35a24ffc6e513fe) (w 0x27fc1e683d5179a 0x89c27f49ff9bea 0xb0c18e82ed0ba2 0xd8218ecaf106ba)) (q (w 0xc746b4c23105d6 0x330c18ecd370ad6 0x2a45c48bcd0362 0x31bc34183cd07aa) (w 0x196432786550e4a 0xebc22989ff0212 0x11542148427007a 0x23c1b8846508c6))) (q (q (w 0x23e09b8e2b0f4e 0x23b433e80030219 0xbac66640a998de 0x33bc00e83d5045e) (w 0x4244738dff16c6 0xebc054456b807a 0x30ec36b40a988aa 0x368a369c3750da6)) (q (w 0x13640d886d3002a 0x291c0548823079a 0xebc22a856b007a 0x2f822b5c429084e) (w 0x2f3463e8df30bca 0xf405483cd07aa 0x1e12369c46508c6 0x1f643178b4f1136)))) (q (q (q (w 0x2f344ffc7db0faa 0x239c67783cd07aa 0xebc22986d30212 0x11942318455007a) (w 0x23c3b1856b0f4e 0x13ac2148427026e 0x2d72047c413082a 0x2b6a275cd711296)) (q (w 0x15ae30c82df0aaa 0x33c22e846f11bd 0x239e0088aca8da7 0x252e00880190465) (w 0xaa414e892119c9 0x9f43698d9b1296 0xd0c314895907aa 0x109c01e80a51a26))) (q (q (w 0x2bc2523ca530852 0x2944a58acb9c7e 0x291c56dc64d007a 0x23c052813714a6) (w 0x30ee2148427007a 0x368e3de8de90ef5 0x18047138be10bca 0x37d66ea87749bd3)) (q (w 0xe1428f8d3d16cd 0x31f43db846d1c3a 0xa5c154829d1bd2 0x4400c894b045e) (w 0x19326f4c4271b36 0x2946f48e01819e 0x37a62148427007a 0x2224198863d0ad5)))))))) (q (q (q (q (q (q (q (w 0x15ae402878f1036 0x1d0c3c481bd1549 0x2bac3ff48898f06 0x15ac444833110ea) (w 0x2a922b5c6011c4e 0x1d6c3a0876f038a 0x1d2270dc7690eea 0x2a960e187d5154a)) (q (w 0x386c3ed88890f9e 0x366c4a582a70552 0x5a4668488988a6 0x387606786551c37) (w 0x1baa718c35913ed 0x1b4c35781cd070a 0xbac2ff822d0bae 0xd7c19e834105ce))) (q (q (w 0x1964238845d02d2 0x29406786550c9e 0x29470e42e7807a 0x22242148427007a) (w 0x23c09b8c3b1bd2 0x11765f0877486bf 0x1d6c3b7862f1135 0x387601e864c9877)) (q (w 0xa643574e33884e 0x38fe0e582d48533 0x348203ec07d0019 0x365443c4d2181a6) (w 0x390620a8e3f075e 0x390e32a8af11785 0x294c052803d15b5 0x391600d8ca895b7)))) (q (q (q (w 0x291c314841107aa 0x29456d83431a26 0x109c01e8137011e 0x17e41ce4a478852) (w 0x2b6e314862707aa 0x18a42fc83d51b8d 0x7445b14e478c4e 0x109c01e810910fa)) (q (w 0x104c20a83af0852 0xf45298e429c93 0x2fc0698429084e 0x73c7244e43948e) (w 0x38cc2144e4990fa 0xaf40e588329c67 0xb04168483383a2 0x38ce0e78e331c97))) (q (q (w 0x38cc16982c11c81 0x104c2148427007a 0x390601e8d209c67 0x38ce21484271c66) (w 0x291c7198e431c91 0x2040284a47826e 0x38060528e009c67 0x188c63583d50dc9)) (q (w 0x33ba721c5d312ae 0x203a724c46108aa 0x1932726c7bf0bca 0x8ca727c03d039e) (w 0xafc70e80151596 0x2b2e01e8e4f05a6 0x393e2148427082a 0x393a728c6e50ddd))))) (q (q (q (q (w 0x393e09b808f1c96 0x1ba22b6c3b50ad9 0xa62729c46d08b6 0x12443be4299853e) (w 0x330c117429f8f9e 0x193c357829904e6 0x114c1af8de08533 0xe5c6e9435f948e)) (q (w 0x28a414c822c9ba7 0x393c09b8e409453 0x19326f0c429084e 0x109c01e8e55814a) (w 0x37a43d34e578852 0x4dc72b801b0822 0x37866f08e4f148e 0x37a611681f90d5d))) (q (q (w 0x36a62098da90829 0x36aa5ffc20117fd 0x21f26d5c3971ba6 0x36a2727c0d3039e) (w 0x36aa636ce4f18da 0x1aba6d5c6590e0a 0x175c1b0831b0682 0x2ffc0d986ef054e)) (q (w 0xaf447581cb19a2 0xec43064e578d1a 0x67c72dc4111cb3 0x395a0cfc64f1ca6) (w 0x3604068864f0caa 0x42409b8e4f18da 0x17844034e5d8216 0x5aa730c80f1cbf)))) (q (q (q (w 0x1bf40ac8cc3034e 0x10445b183970732 0x424327868305ce 0x165c51b41598216) (w 0x5ae32c87311952 0x165e176831b0bad 0xcf45b183b302b1 0x42417383610822)) (q (w 0x10a46cd84270216 0x10441cb8b6282b3 0xaa4661835f0dfa 0x5640858109054e) (w 0x10a42138e5d011e 0x56609b8a471bc2 0x10445b18397033d 0x23c6cd815908e2))) (q (q (w 0x42c09b81091cba 0x256a0accde10852 0xd841758341067a 0x42c0ac819f8c9e) (w 0xb9e6f084290212 0xcf41b181670639 0xa9c1548af11986 0xdb432c87250caa)) (q (w 0x39740478d9b02b2 0x378421481090216 0x10420b3c2e7026e 0x366c32a81671c36) (w 0x4240858e5d011e 0x59e09b8de10852 0x10a4084810b033d 0x59c2388a7715e2)))))) (q (q (q (q (q (w 0x4dc6cd865502b2 0x3974047810b0212 0x22220accde10852 0x6c20880cf026e) (w 0x10a472e808f02b2 0x2b2a0accde1148e 0x103c21484271c96 0xf40848c6c82cf)) (q (w 0x103c213842902ce 0x19346618d6882cf 0x34c3278b890362 0x10a4213803d014a) (w 0xb3c6bb864c833f 0x2bc45c482bf06ba 0x29406986550c9e 0x10a40cf8427007a))) (q (q (w 0x134a0b3c167082a 0x2940698b630752 0xf40b384130822 0x4dc0ac8429084e) (w 0x1ecc5f187b082cf 0x27fc0cfc7b50f5a 0x4400c82330552 0x114c52381371b36)) (q (w 0x23c0ac846508c6 0x6a46cd42e782ce 0xc7620884d50036 0x6c6cc435f826e) (w 0x1a0e2148411084e 0x59c04782e706bd 0x23ac326416782b2 0x2fc2148427007a)))) (q (q (q (w 0x4dc0e888bf01a6 0xbac70142e782ce 0x1c6c33f86a1041a 0x9cc01e8a89156e) (w 0x174427482a904ae 0x34f4542822f0baa 0x366c00880191b3e 0x4dc22a846108ca)) (q (w 0xb9c047816702b2 0x56233fc4270852 0xb9c047867f06be 0xdc46ec8cce86bf) (w 0x118c633841109a6 0x294213803d06be 0x23c0b381590852 0x2d3c6f8408f85ce))) (q (q (w 0x18c431787fe82b3 0xb9e15f8af082cf 0x37c21afc5e50f7d 0x19fe1af81590c5e) (w 0xe92350c56f1695 0xe46f246fd810a 0x256e2f087c09113 0xd411749ff8bca)) (q (w 0x2226444842b0076 0x11dc4cb82e706c1 0x1b943608d650e02 0x105471f83af05cf) (w 0xa9c0d946c18826 0x72c6b2836106c6 0x1f4414f8b4e948f 0x2b2e06887cf0c7a))))) (q (q (q (q (w 0x6f45c58b4f0ea1 0x2b2c3604c6d8c7a 0x23c25284a90956 0x1b063ec87d51c5e) (w 0x19641ce8ab1152d 0x22fc44480d3017e 0x12a425586c103a2 0x206a360c08f1c5e)) (q (w 0x56640c880902b2 0x1c1c26682e7095d 0xebc09386bf0b76 0x104c20a8b7b1c7e) (w 0x16ea173c2a91b26 0x23b41d48a978762 0x371c1da83189597 0xe7218ccd93088e))) (q (q (w 0x49a54bca31152e 0xda426885bb0762 0x2a5c60788890396 0x127c17382a91b26) (w 0x10442678368999f 0xd82667c2a9199e 0x35a61548bcd0c42 0x1a4c6078a471111)) (q (w 0x35a41d4839d0dca 0xc6471784110952 0x364c17380d1199e 0x1b0404781370552) (w 0x301c160865885cf 0x105438682d306e2 0x342a349c1d10826 0xdc4160870d87a6)))) (q (q (q (w 0x74420a82d30d26 0x28a615f8a288d27 0x319422585d70ab6 0xf4c654839d09d2) (w 0x34c1b6864d0856 0x22243498c0f017e 0x338c23b4c0783a2 0x301c2088ab1088e)) (q (w 0x2fc607864f0e0a 0x222434980d101a6 0x4dc36082e703a2 0x42405642e7811e) (w 0x1c3c6d584ae815b 0x1bac2eb8a470896 0x34447581cb17fe 0x191c3448655181e))) (q (q (w 0xaf461188bb017e 0xc6c38946899c9e 0x23d429486eb0bae 0x1a24047431b857a) (w 0xd82344c13705ce 0x10ac18d82eb044e 0x72c5ff838b0b26 0x1cc43718ccf11d6)) (q (w 0x303c251849f094a 0xaf46118e4f1176 0x3604173808f0d12 0x364c2b442e785ce) (w 0xa5c38d831b873a 0x38fc39c86470cb2 0xb4416082d5039e 0x1c6c14b86528b27))))))) (q (q (q (q (q (q (w 0xd401d85690462 0xf3c1ec842b179a 0x164c344c8ed07a6 0x73c2e982bf0c0e) (w 0x11b471f82d505a2 0x164e209841516f6 0x103c30583b116c5 0x34c16688890ba6)) (q (w 0x1c34729460b817e 0x2fc06988890c9e 0xb3430584110d83 0xec418d460b8b26) (w 0x2bc46ec8c210c1a 0x175a18dc72514ee 0x195418d470d8896 0x182c05f80d3181e))) (q (q (w 0x1a22523c593081e 0x29dc6ec860d0762 0x103c52388890396 0x23c173859301a6) (w 0x4342154689826e 0xe7433c8a4787a6 0x2fc0698c0f000e 0xa5c1548dfa800f)) (q (w 0x35942574bff88da 0x1afc3838bff06c2 0x11b422384630dca 0x1b1c0d98af897ff) (w 0x1b1e359824b0d22 0x1c7e2b486e70e3d 0x1b1c2fb8d510bae 0x8c429482a7052e)))) (q (q (q (w 0x10ac5e680350076 0xf4c1e783d90956 0x2be6236846317fe 0x1c7e2eb871f0c0d) (w 0x1b040e58af9000d 0x1a24208844708da 0x23c09b85930c16 0x28a22c9c2e7140e)) (q (w 0x13a463285d70aca 0xe6c225842b1952 0x34c05f80070c9a 0x74463388890d26) (w 0xb9c04781370b26 0x164e1008528800f 0x195450384631cad 0x308c45d80bf0c9e))) (q (q (w 0x1042305ce4f057a 0x303c32a860b0636 0x23c09b88bb017e 0xaf46118e4f05ce) (w 0x1c15e8a1b000e 0xb9e6318768800f 0x321218dc11f0019 0x2d3c0ac460b875e)) (q (w 0x59c71a880482b3 0x31f47268bcd02b2 0x114c30583cf07b2 0xa9c0d3836882b3) (w 0x14846b28ae28c17 0x8bc215829d15e2 0x540868c730466 0x23b43538003003a))))) (q (q (q (q (w 0x12ac37286bf0cea 0x23c5bd813702b2 0x5662098415075e 0x1a261ba86d50d39) (w 0x10ac01a803b10d6 0x23b4349c00107a6 0xebc0ac86c18002 0x23c209841516f6)) (q (w 0x288c33f4159800e 0x133c70c86d588ba 0x31f4209845308ca 0x23c09b8159094a) (w 0x11bc18c4159800e 0x2be60b483689453 0xc62565c94b1595 0xaa4565841115f2))) (q (q (w 0x2ffe00d88ec95f3 0x1df43058c6d0fa9 0x8ca603c7631c76 0x10ac02e8ded1c0a) (w 0x1954326865d0c16 0x2f40e488890c8e 0x2cc17f877d05ba 0x127460384910ec6)) (q (w 0x301e3db87cf0036 0x1f0a636c63d0fa9 0x1b4a667c7bd0c7a 0x22243be86d3817a) (w 0xbfc71d82dd0392 0xa9c3a04d0b8166 0x318c0d081bf06d2 0x108c20685ed1a16)))) (q (q (q (w 0x1ffa685c41108a6 0x127468587fb169e 0x342e3db841108a6 0x1e0c0e488890da5) (w 0x1da417f8e3b05ba 0x342c66780b318da 0x38bc2558c070822 0x12ac2548af90f4e)) (q (w 0x23c09b87d91c5e 0x386257cc159000e 0xaa45654c07894a 0x6a42f2845c9597) (w 0x128c5ff83a909b6 0x1176207849f094a 0x136c0d48acb1be5 0x103c22e8bff0752))) (q (q (w 0x117624f84a50946 0x114c23284cf0da9 0x301c252845d0822 0x56457c84a518fa) (w 0x566003808f026e 0x204222ec61f0bad 0x39845a786d58bc2 0x150c2854acb82ce)) (q (w 0x205440d856f15f3 0x364a603cacb101e 0xf642c98c070552 0x23ca603cc8507a6) (w 0x377457848f38212 0x54119829d0552 0xe743978659003a 0x23cc25586c10dca)))))) (q (q (q (q (q (w 0xdac60383431a26 0xb1422e88f2980f 0xe2c174842a88bb 0x196400e8015045e) (w 0x12ac377845d0bae 0x7400a822e98db 0x301a685cc870cb2 0x10541d7845316f6)) (q (w 0x21aa603c7d90826 0x35de0ff8d698072 0x42c0ff8d690855 0x1e9a34bc6970c96) (w 0x8041c54d69800e 0x35dc68586d91b33 0x36c41ba869f0d9e 0x18aa36cc01b0732))) (q (q (w 0x149c2c185d51556 0x2d8a555c2010b26 0x1b6421580a50216 0x6c003808f0732) (w 0x321c6cc842a8db3 0x1a5c36f80050212 0x1b6425787070e16 0x1b6600d8007011e)) (q (w 0x1a4c21580a516c5 0x6c36c839707a6 0x23c0038159180e 0xaa45148c848db3) (w 0xd046e146df888e 0x80417882f30baa 0x321423782289453 0x1c6436f8a291596)))) (q (q (q (w 0xf4c21284af0e16 0x15aa114c44708a6 0x1a5c067894b054e 0x2cc25786df0e0e) (w 0x10ac052844708a6 0x15ae60384110452 0x164c5e68acb0fb5 0x8a42b583cf07b2)) (q (w 0x56436c841108a6 0x35a409b808f000e 0xd0c4798de68453 0xa5c14e8dde8ad7) (w 0x3524327865506c2 0x1a5c393856b0216 0x344c1a188f30036 0x252c14e86aa8db3))) (q (q (w 0x1b4c2ca8c8d0e4e 0xb0c0ff81f91a92 0xd0c17782f31076 0x28a60b483628dbf) (w 0x92c34781b306c5 0x1ca437385d70bf6 0xa5c14e82a705d2 0x4400c894b045e)) (q (w 0x1b7c6a48a291932 0x23cc68986d90822 0x17ee60384ab0686 0x5642fd82290fb1) (w 0x8a609b808f000e 0x8a22fdc2c30bad 0x165a114c2250c02 0x239c06a45978586))))) (q (q (q (q (w 0xea426d468f990e 0x323432c81a9073a 0xd746c647298036 0x10ac17983a909b6) (w 0x1ca408581ff0d82 0x8ac00386970db6 0x127c251860102b2 0x103c1148225011e)) (q (w 0x1c542eb4acb8036 0x1b6c1c546ed8dda 0x23cc215833d0dda 0x2b2c0028109014e) (w 0x1294251860102b2 0x8940478229093e 0x11843728cd08ddb 0x1bb42088715899e))) (q (q (w 0x564114849f0946 0x1bb6112808f0c02 0x56437687150825 0x23c24f84a30c02) (w 0x2d8a376c229044a 0x6a420884db0752 0x1c564738c8d08ca 0x10542308d0b0739)) (q (w 0x321c68c87150826 0x128c24f86ed0402 0x23c30081590452 0x566112822b000e) (w 0x21aa114c25b03c1 0x1bb6215803b006a 0x1bb238ac38b0855 0x19bc35e869b07a6)))) (q (q (w 0x1400080d50cd6 0x2b2e1e98cee8ddb 0x291a603ce550856 0x1a8c35386bf0cae) (w 0xc008801918e6 0x52a523c6ed180e 0xa846724c07992a 0xb944a58cab0c4a)) (q (w 0x11742eb8c8d0586 0x1b9c0ff81f90e5e 0x394c339868f0dca 0x38542f9847108da) (w 0x23c223822b000e 0x2a1844a 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,50779349004302458756177961),(15,6789194545579405975685),(20,68916889244796382031904925),(21,103366442524805),(38,76774980796214072717869191),(39,126457663250599),(62,779209056996925574),(63,515044718053547161499015979150),(70,67102983767830900373586054),(71,50779349004306307181355049),(84,16617317571325542482079106699482030086),(86,3209981194294503047187),(88,118209647976595),(96,1823973793681547270),(108,8412530502476195242009),(138,100615582834820),(139,65289927187903518518485139),(147,37480722248671019093557292),(155,6198651001501764984857),(166,7969880750134456926341),(170,5624920749386154481781761504936779049792310129565623250026514),(171,1270064577169817627),(172,76469022671120475678744617),(177,549711270910478341008260219022),(179,1157565308946219104),(181,171520924168810484483171334781911703797764),(207,66497561474192870334038068),(209,30528587061574419704127508),(246,828761848849604741),(248,1031425481885515909),(249,71335183677941553137254565),(254,2089311044680134223620899460161575),(257,3837386685925183266823),(259,2089231806845254059076751080964100),(267,127005875298344),(269,7010591510958125006983),(276,10773389486384832880644),(277,50779349004302458756079641),(293,220455974060076),(305,8744693534779314937998),(307,125355601207437),(308,77380587534761645697310888),(317,30239925592079),(319,549711874266452900061037904020),(328,131957436235919),(332,17281140446292341691412265411371122692),(335,139103052759068),(336,11602063207602897699920910255761478135278748377109),(337,277325772619590373231051546670),(356,15089697890763104739346),(371,42540326452410889806135926146932146200),(396,307043285734533586578026397724),(397,824242854582960260),(398,240188780772717486578908463125),(401,549711270947254737214635131022),(409,139100905914525),(411,1135011022027194523),(412,1135011021691650204),(426,140200551833772),(429,824258248618221716),(431,140203034181686),(434,62126567981073),(439,46734411726853),(455,8302007728900203028615),(456,117661570228361),(457,126457663250575),(462,224306412503116),(481,972895730905170070),(494,38387453479846891496267846),(523,454914145603756037),(551,9371954918370892693659),(578,1153060607526084765),(586,121510330744989),(608,139102919516317),(610,1085494518219399313),(612,201766424133708),(619,1004356049392238624),(629,455617248347862551842549194846),(633,76472970819332340091953300),(635,490950090522591317),(643,128106796458149),(676,1121524411662123108),(693,314468205555069787594637361156),(694,13429788191944442880044),(703,1135039063399170237),(704,633901471333153050184327233708),(713,4058752127206894788649),(715,53880029634598),(717,2089311044680208033113542966165508),(718,8154420226473410658320),(765,67076786446391),(767,14905536733288342437946),(773,2751701009),(803,213856219611140),(804,53327991848968),(805,216055242866692),(806,1992356458997280194564),(807,218254266122244),(808,53327991832584),(809,213858904293420),(810,222652312633348),(811,3318039),(812,224851335888900),(813,99516339626118),(816,3252489),(817,1405115747668105100331352080998838025159254022),(818,3350793),(822,3252501),(824,3318037),(825,3350805),(827,3252503),(829,91813382119474),(830,3350807),(831,9408979009251392127030),(832,3219739),(833,232760535889618931535023636501),(834,3318043),(835,3350811),(836,1319609671501783044),(839,45860475440596568873227355220521189397),(840,3318049),(841,17281992421399176030518632078587011079),(843,7971244495989633307269573162188804),(844,3252517),(845,3285285),(847,3350821),(848,1139543212245655772),(850,3252519),(852,3350823),(853,216057927548972),(854,14646976032994075500562),(855,217707194990636),(856,14905230450026009223186),(857,222105241501740),(858,224854020571180),(861,14351828127814722674706),(862,213861052039244),(863,216060075294796),(864,17281992421400083020031248229820866567),(865,3187007),(867,2555821312079070106391991952801808),(869,3350847),(870,9445872508950864920789),(872,3219781),(873,3431477246561202905094),(874,140203839586406),(876,21103604051301042311408177458618638357),(878,3252551),(879,11601829023915025209036952538284191876552371380242),(880,3318087),(882,222657145061452),(883,218259904036963),(884,217709342736460),(885,224307217989731),(886,1159774879056768860979985685966444031096561671),(887,222108194734179),(890,3285329),(891,3318097),(894,119860458823823),(897,3318109),(902,53882445848626),(904,14757962780698666025018),(905,15053110685878018850874),(906,12027736551054609924102),(907,118781573967613882750320684),(908,3285359),(910,125907236061293),(911,309521886191373409568223019052),(912,3285357),(916,16118755653428424583373481051856977926),(917,1031432077814243420),(918,3984965149812410720297),(921,468429891147571241),(922,125352446599209),(923,1955562061586669551620),(924,1955562061588078952454),(925,8412544059460069523593),(926,3732416498465690024694163004235870),(927,1153060608734363821),(937,8486529173794392449040),(971,9371909852130196578344),(980,689132662241525788),(1041,56631359103055),(1042,8855473083358559150134),(1043,84122774151305),(1044,84122438606985),(1045,6936804533563372576901),(1046,69827377741886),(1047,46733204037657),(1048,46732935602201),(1049,2576009637333004807194080471728132),(1050,391843406298685460),(1051,572024230469492798),(1052,9445872508401713119436),(1053,572017629976780822),(1054,69825297047574),(1055,15101321420),(1056,959353042293014660),(1057,34088551882774),(1058,99516071190662),(1059,84122774159492),(1060,10268893316),(1061,707149264271319181),(1062,29140413816857),(1063,8744567407048492089396),(1064,8302007711854148894856),(1065,495453140528439366),(1066,119307280253012),(1067,119305065365528),(1068,136903761535072),(1069,119307280253024),(1070,119305065463832),(1071,990910679572979865),(1072,2039934),(1073,192970331111500),(1074,9408979012007419617453),(1075,140200551858348),(1076,119307280056404),(1077,722988418703555085364703068164),(1078,119307280056406),(1079,55528894341140),(1080,837769048171552933),(1081,69827176415287),(1082,1148557008301686972),(1083,8412724170455587283040),(1084,2576098780501477326252078119567364),(1085,1139529467276009620),(1086,30240126828564),(1087,626454483561356895021456293920),(1088,96113661366432238636785710),(1089,141304224751742),(1090,117108257234996),(1091,84122639433780),(1092,468422192754098183),(1093,3320765255823988736044),(1094,2039894),(1095,983126),(1096,959370087072440467),(1097,959366236432547972),(1098,9187528004530670469273),(1099,7010591510957722353799),(1100,1031425481885687956),(1101,1153060607593193629),(1102,833250047327371304),(1103,15089679859869974413318),(1104,105015844151461),(1105,9445872508949925167261),(1106,8855464059666629992472),(1107,1139511872942481556),(1108,7010591510958125162646),(1109,101167217877140),(1110,9297843613625530097688),(1111,1013428677844189334),(1112,69825498669118),(1113,77380587521269540660576461),(1114,139103053660317),(1115,9445881507353825247385),(1116,1153060607928737949),(1117,3691421716),(1118,68727664812061),(1119,55528894308372),(1120,117107988676660),(1121,959350843269759108),(1122,117108257235078),(1123,572019278774345760),(1124,53198639728292136364343429),(1125,1318960),(1126,8523849820),(1127,69822679744544),(1128,69822679760934),(1129,707149264137011332),(1130,86321931657350),(1131,65288783422205409042309253),(1132,1135039063399112876),(1133,33854018585810625662386222),(1134,4685936918815998140457),(1135,3320765255821304053764),(1136,2140029502323630850052),(1137,139100905971886),(1138,906210496653181138927253831743),(1139,468396903785209861),(1140,100615448477828),(1141,3691421732),(1142,3689754181594427990020),(1143,4612194984565888819236),(1144,69825498636358),(1145,47832917008403),(1146,34088551882790),(1147,4464575992129231691817),(1148,69825297104955),(1149,846777897163399315),(1150,3837377660034230853670),(1151,508962286787174438),(1152,1139511872942481541),(1153,69827377856604),(1154,69822679785510),(1155,53332018634781),(1156,572010485164728345),(1157,6510067737),(1158,11275214880),(1159,68727664943149),(1160,1450016),(1161,4686036011753440526385),(1162,508960090515308561),(1163,810733700538114069),(1164,114905475416096),(1165,8191210155471317213334),(1166,131956697178221),(1167,184665178586136593),(1168,201764276387884),(1169,136901614182452),(1170,563017029805252677),(1171,98961750958101),(1172,71939646596761015184359593),(1173,382836208453320729),(1174,95669055627419),(1175,125350030385157),(1176,1031425481885720733),(1177,130306356584580),(1178,127558717317157),(1179,8254824468),(1180,684615869347307573),(1181,563003285439946777),(1182,68725986992148),(1183,563009334029361220),(1184,103915996954781),(1185,68726725247067),(1186,122060556427421),(1187,140202498285725),(1188,9335174030110970650836),(1189,468400752277233669),(1190,141304224751728),(1191,1475820599486753849348),(1192,104466222637213),(1193,1139538264442904740),(1194,13221142548),(1195,69825297104947),(1196,572008833883758630),(1197,140199947190326),(1198,53332018438164),(1199,436900846605959197),(1200,47833453879321),(1201,13221199957),(1202,247720521641435143),(1203,113263389155483),(1204,38387896282777701094899756),(1205,30240126844950),(1206,117656267792479),(1207,139103053717710),(1208,4169464113549619372064),(1209,1044961021926867077),(1210,16106463264),(1211,108312969494662),(1212,8117414157133615890579),(1213,62870636653085369849487502),(1214,8389361715),(1215,68725651185684),(1216,8560118009300698333224),(1217,72845455256526777146785932),(1218,139644487065687),(1219,86321730322579),(1220,117108525678739),(1221,4868332964280174423327107244474504),(1222,136901614051380),(1223,6789226065828122886280),(1224,7674552683927042113669),(1225,8707908163810620702888),(1226,8117553784115428565140),(1227,46732801359901),(1228,33854018585804027250196524),(1229,68725987065885),(1230,761192459464155270),(1231,6235706647277745545350),(1232,113260906021007),(1233,2751725585),(1234,819734304602374193),(1235,7583563793),(1236,9298019301845659517076),(1237,15905824860),(1238,69827377741879),(1239,572025878663061559),(1240,990910679572062229),(1241,68010194893611054185111712),(1242,3221463065),(1243,68727664713757),(1244,486445941139071012),(1245,2109620692289712716710386317246500),(1246,6715317451105014849557),(1247,68725181227028),(1248,68725181227033),(1249,9408839390520346411162),(1250,7674638264415596716168),(1251,572024230469492830),(1252,66497856833787026402869393),(1253,12027736554903505084422),(1254,495453140528439334),(1255,69827377668125),(1256,38387490413869084560539692),(1257,572019281996062758),(1258,7969822201690503454853),(1259,4685981958661636407358),(1260,69827377872990),(1261,77380144799411771631329440),(1262,9445746394417134698656),(1263,77380144799408473029337248),(1264,68727664943205),(1265,7969822190145161576581),(1266,6936804533563037032601),(1267,8781474434586324025489),(1268,140754468438109),(1269,846777897163235461),(1270,8117414171977224265876),(1271,126451958226985),(1272,1153060609002873020),(1273,47833453633555),(1274,1080989263015518249),(1275,8191210148874247389329),(1276,828761848581095557),(1277,4685981960860727042096),(1278,8191183131675536392342),(1279,17113595958),(1280,6494006103054195196039),(1281,1139534415213011092),(1282,9445746394413442785373),(1283,68725181423645),(1284,972894627433619589),(1285,69827377872958),(1286,131949516365865),(1287,968391031027835033),(1288,131956697145449),(1289,1080990362527146085),(1290,824251651749724292),(1291,77380144799411771899838671),(1292,77078356133923176916386005),(1293,55528894382121),(1294,120960574455877),(1295,131400163344446),(1296,69825297080375),(1297,7583637536),(1298,4612172464368527310884),(1299,508960090381459488),(1300,51131451678741),(1301,1076490610653593648),(1302,1787959290313760772),(1303,14905424107008606674981),(1304,1837530776884428881),(1305,564567155771003225575670390932),(1306,144131132672245765),(1307,495452590638030889),(1308,3173083187703512612868),(1309,4648863265240792809516),(1310,34088551653395),(1311,9999917124),(1312,1117018059497611305),(1313,572010485097168925),(1314,572010485097603104),(1315,9500898116784727206561789862697369946470985433109),(1316,1080994217999442092),(1317,549499084701474866),(1318,508960089911697440),(1319,25389360799403214108672004),(1320,1026918033095172228),(1321,8523595835),(1322,1153060607123431581),(1323,6509953049),(1324,139103053717532),(1325,3837386691973973729321),(1326,990910679572979869),(1327,1139529467276206237),(1328,126455112474729),(1329,572019281996062790),(1330,69822679752751),(1331,247725470047715335),(1332,14831755284),(1333,1067415241476603984),(1334,53199119357155448965890183),(1335,4169450606599095320655),(1336,62128916865049),(1337,69827377897573),(1338,68727060865116),(1339,8389361723),(1340,69827176046639),(1341,69825296998447),(1342,4132476041012858945552),(1343,37480832969667857997201457),(1344,1013430876867567764),(1345,1761406),(1346,3984965149810598518789),(1347,19042574141505591390339090),(1348,13429788193594314162225),(1349,3099395315889445421062),(1350,1761334),(1351,4685941425713019543593),(1352,30239858483222),(1353,98531955759052710952189958),(1354,68726255484973),(1355,1010193228048634083570570797104),(1356,14942367147398458343440),(1357,103366240927781),(1358,468430992672219143),(1359,468430992873758767),(1360,53332488618009),(1361,486445941273698340),(1362,77077323026144019138609168),(1363,3837386691975785865248),(1364,1459212464192790532),(1365,633902377325937933076073472041),(1366,486445941273698372),(1367,1513271053555212304),(1368,468429892825489444),(1369,2515249074903823188992562502352900),(1370,37480832969669508069965873),(1371,307042983687456031321362907180),(1372,468429893161099341),(1373,544992186538844167),(1374,141304359002224),(1375,1783460090746355756),(1376,140754468700269),(1377,572024229395554336),(1378,68727664844845),(1379,8523309088),(1380,314473645795058552064851673120),(1381,3763563682484472832006),(1382,4612176966318350024741),(1383,25389360799404313821626372),(1384,122405252013124181435760646),(1385,1837528577391312965),(1386,68725651120160),(1387,3837377657284981891077),(1388,972895727079120967),(1389,15053115172981817532478),(1390,50583239794765),(1391,563005484933095461),(1392,572024229395554366),(1393,69826370846779),(1394,9445872508948650041518),(1395,1148557009375109293),(1396,8892262985418631422092),(1397,1148557009375428796),(1398,33853944789827131569438764),(1399,32946549363266367393218604),(1400,222105241526313),(1401,1139510222534189204),(1402,1139527815861141661),(1403,69822209974304),(1404,1085497268072390852),(1405,38386863166017186210103340),(1406,468430992873914404),(1407,463926292258414633),(1408,999917878961037335),(1409,1026939476591673476),(1410,17046675548),(1411,1824027674583752780),(1412,1783495277937418316),(1413,69827243204646),(1414,563003286044188704),(1415,2039862),(1416,4612194982366664065072),(1417,1080987069898653895),(1418,563003284902903825),(1419,563003286043754525),(1420,9297978721614351212598),(1421,72845455265533976401526924),(1422,66498484090639526938181777),(1423,1153060609002741965),(1424,8892267488468502978700),(1425,828761848916713620),(1426,959367887847800989),(1427,8412548563055132721192),(1428,3837386693622704234528),(1429,132503634845865),(1430,1468220762757849127),(1431,33853944789819434383802372),(1432,4706088535477877643381044008779910),(1433,56628540227631),(1434,7674638256168252850309),(1435,3020161041),(1436,10773389459995748507652),(1437,1013431426489106636),(1438,123709890928846),(1439,33853944789819433645621292),(1440,727939573918184966781059522583),(1441,53332622876701),(1442,828762947890700311),(1443,68010157747887788702957702),(1444,572025879736934494),(1445,1139543212715417820),(1446,9335065929974743072916),(1447,1153060609002873052),(1448,86322065752196),(1449,8855464068462723014696),(1450,65288783476248604302254213),(1451,689131017068421252),(1452,7969822190145161461895),(1453,972878684850626695),(1454,572019281996005438),(1455,7969822190145161560199),(1456,7969961814928219381908),(1457,3689691126247949647876),(1458,62870636653085369849487496),(1459,170159794680888893517279396277448190820380),(1460,9335083946570799308981),(1461,1085495068914524333),(1462,572025879736918108),(1463,55616491367525793297211525),(1464,12282159236),(1465,1035925232349929606),(1466,1031425481885589637),(1467,508966138433806372),(1468,563003285842878496),(1469,52232909922324),(1470,120960776315013),(1471,53327991848980),(1472,572010484829167645),(1473,9445881516150320775343),(1474,77380661294717441678770326),(1475,1013430876733087897),(1476,14610258207224705490976),(1477,76473450434700800018350225),(1478,8301967182757513920662),(1479,8449455562006065258644),(1480,8302034753247350358097),(1481,1153061708514320574),(1482,1139540462392541341),(1483,1139547610023370909),(1484,3210116305032505958425),(1485,9408839372927153651854),(1486,6789163011584847675537),(1487,1139547610023633044),(1488,118761551667348),(1489,53330475032593),(1490,69827176546359),(1491,8302007727800557535380),(1492,1139543212447015076),(1493,9445746397716005191837),(1494,69822679760918),(1495,69822679785494),(1496,8191210140627440353415),(1497,972894630654156850),(1498,1139529467276009625),(1499,1139528917520195737),(1500,67076786413621),(1501,4160987161),(1502,138554573168781),(1503,15944596504596),(1504,1139534415481462938),(1505,8523276336),(1506,1148541614803345562),(1507,1153061706366836926),(1508,118761551700173),(1509,572004985123282969),(1510,508967238012370985),(1511,72845344589573134576918664),(1512,9408979020804116619421),(1513,9999671349),(1514,1062977070777794597),(1515,6510067741),(1516,633902378027517763353822347440),(1517,68725986992196),(1518,990910129817165977),(1519,68010047175511386971357332),(1520,76776124413265903276703772),(1521,1148557009375502556),(1522,1148557009039925461),(1523,959367887847719065),(1524,8302007711854148894868),(1525,1031423831812808851),(1526,68008866462291280396451976),(1527,14905536733288342437936),(1528,30829748465705265861550086),(1529,8254873632),(1530,846777347407683732),(1531,1031424932129874068),(1532,1148517422460141725),(1533,9408924944619749482641),(1534,8301958157414907936913),(1535,3689754181594427990037),(1536,1031427681110368425),(1537,633901773564598946092073427101),(1538,8892371076208741654664),(1539,65288783381669163501142148),(1540,38386715538020300621275180),(1541,727940178971584252433408524294),(1542,1139540462862188701),(1543,1842018980395655174),(1544,84023517582450822507331602),(1545,1153060607593275566),(1546,69827377766429),(1547,5030592243528567713122289458528404),(1548,28110661563310171893194758),(1549,37783433372946194298683429),(1550,16617114660564635238629881849370001412),(1551,171519428503378819233158244680865000112134),(1552,563000534513369133),(1553,47832447205383),(1554,29319661241943296714096644),(1555,69825498636310),(1556,1121513418358431897),(1557,14832099453),(1558,959374482702590077),(1559,959367887847760005),(1560,828762948495548566),(1561,3006791),(1562,184665178586120209),(1563,9335065929424987136153),(1564,1116994424628510761),(1565,631425892711017193029010423832),(1566,7584096273),(1567,125358017388679),(1568,572025879535558743),(1569,93545605664988381443473181798442994119625301590851589),(1570,6678482547142590365841),(1571,6752269527285920596103),(1572,9445854489604955504793),(1573,594282856124500891624589729940),(1574,2292152472784079615701248995540996),(1575,7674633757517434462344),(1576,7674633757517434527889),(1577,1139534415078301844),(1578,9445746396616225054880),(1579,69825565777970),(1580,307037240588872628475169177628),(1581,8191210153272293834887),(1582,572010484829134927),(1583,824258248953725061),(1584,544996034964398118),(1585,5192910944804581875748044407046296),(1586,544994935452770340),(1587,68726255427661),(1588,34087612129297),(1589,14905252968024146075666),(1590,306087041421726674669605844189980453956929199418974214),(1591,1837521980522930254),(1592,5192923328738667914020240177209492),(1593,727940178934492589958258294790),(1594,454892702778163205),(1595,391843405828882440),(1596,9445872508950931742893),(1597,139103322218702),(1598,138546921832502),(1599,51682885181459),(1600,255042852133805447216663412740),(1601,255044061170355068633245335556),(1602,4649011904371877331020),(1603,47832447107091),(1604,68727664713805),(1605,13503584176538181550119),(1606,15717068780756244143063044),(1607,41210611658986026595257867047145750676),(1608,10773348927599706152964),(1609,51682885427225),(1610,84122774061188),(1611,131947905556497),(1612,26296165952668867930267652),(1613,1139540463197847709),(1614,77380144799411770892746909),(1615,508963937866604583),(1616,2515298598550983041090666382344268),(1617,3020103697),(1618,69826371084375),(1619,8302034716959037333646),(1620,3763487110841554223108),(1621,38386900045993434027507756),(1622,1013429776953213073),(1623,123709689569425),(1624,53332622811168),(1625,76473044561290229835415580),(1626,30829305680793252013326340),(1627,8486529194685113376822),(1628,9297992271997732044824),(1629,191870819483724),(1630,2271870064389685977445135959834656),(1631,136899398647832),(1632,27203967239144242988359686),(1633,885524789128048197636),(1634,161079661477892),(1635,30224768984008543076139012),(1636,65288783422203759506407569),(1637,17531416839961858464342022),(1638,572017631654699070),(1639,9482765964655509372982),(1640,222105040134176),(1641,4058752127205888016406),(1642,8744747577974843482260),(1643,29017651170518961356374044),(1644,8191327264457878585478),(1645,30225101070441715888963590),(1646,103915929854108),(1647,846777347407683748),(1648,15717068780757343856017412),(1649,1783478785128718412),(1650,13503521126143398363185),(1651,1031424932129742981),(1652,8744770122914773704864),(1653,959367338091946117),(1654,391847256133115929),(1655,3763541157889266212870),(1656,7969822190145161552008),(1657,463904850171043881),(1658,222855504085979446974875844612),(1659,572025879736934462),(1660,309519165997544756920166334510),(1661,3837386668332997222408),(1662,4685972946511357853718),(1663,65289853400915678338285701),(1664,1071984270166507591),(1665,55616823422432118175875205),(1666,51682885427219),(1667,76774980719648479395299361),(1668,572010482681380889),(1669,1012666387416795292665098059782),(1670,855785096552431769),(1671,855784545857093785),(1672,27203708975712865310138412),(1673,4685941425714160394281),(1674,299612623073587295913683378214),(1675,3763500621640436334596),(1676,56630687752199),(1677,161082346160172),(1678,3763563672035219521540),(1679,1004372540053184550),(1680,25691666153874806527926278),(1681,8523849836),(1682,572017632325853239),(1683,572025879736934455),(1684,2576175538225075449395465706487852),(1685,34156176249234388490338350),(1686,2089231806845364757556692634509333),(1687,3959857188),(1688,8302003224201131196573),(1689,2109625644049131898388847865774084),(1690,140202765713462),(1691,468429889603969032),(1692,117110270566547),(1693,1013432522242138253),(1694,3837377684775725506565),(1695,4464575992130506661895),(1696,8523726907),(1697,51682885640271),(1698,143617668984422448746939432964),(1699,508966138500743209),(1700,7583809577),(1701,68726725271643),(1702,3468402264857574121497),(1703,1842020078028251140),(1704,8389492795),(1705,1153061708313116735),(1706,13429788191944442781740),(1707,7583809581),(1708,123615875099830626728206356),(1709,698235057715145910116499554322),(1710,391843405828792327),(1711,1564704),(1712,79790764481689888984449028),(1713,4612235519711716900941),(1714,222109872152620),(1715,544992186539368455),(1717,91813382119446),(1718,41210611658986026595257867047414210710),(1719,554003234286264358),(1720,4685981958661636603942),(1721,309514329703916443748513726508),(1722,240189082819664412155060797484),(1724,279253417023840293),(1725,5030592243528567713122289458528392),(1726,468430992672546863),(1727,212944427136656475319624056836),(1728,55529028624425),(1729,69827377766485),(1730,100615515521048),(1731,172880225806060309890126654625872573833239),(1732,391835709247488007),(1733,3837138962656105013265),(1734,98531291680769657035685929),(1735,807168341448905566681276162070),(1736,240188478356786131135161884676),(1737,508963938873499696),(1738,37936708091909),(1739,62126567923729),(1740,98530332310453589293457414),(1742,2576145825548438619956475047960624),(1743,3837377657284981858309),(1744,30830929205962365309468678),(1745,77078355872688551347273756),(1746,5839118358),(1747,26389956976661),(1748,3689731631706561101828),(1750,56630687481863),(1751,15089900570886466060292),(1753,31435281358727548951117831),(1754,807175292440344976820114178054),(1755,3579096240098713477140),(1756,1139543211976859805),(1757,85770363125788),(1758,123153758814262),(1759,140202765762656),(1760,20771175325707727691258799827561127942),(1762,53882311630898),(1763,37480242601799905253621788),(1764,572025878461669447),(1765,69827377684559),(1766,79791723712386121001410564),(1767,123153758863456),(1768,2515271359638251137185177799819268),(1769,12839492374438441771036),(1770,140197933531160),(1771,8389361755),(1772,8389353557),(1773,563017030409166885),(1777,131953677287536),(1780,980479945325401194999694303268),(1781,1499238),(1783,15089828487453904896004),(1784,140203839586358),(1786,83571339870232),(1787,17531416866987303042596868),(1788,117270416693095596282044460),(1790,5192910944804581875748044407021720),(1791,3689691126247949672454),(1792,25691666045788415471034374),(1794,1819524071734714400),(1795,222109871996960),(1796,549495784153169959),(1797,9408979012007419617437),(1798,2028476196176672281756444364292116),(1799,310765968152494085),(1800,3689740674640413638676),(1801,4685936904520669257750),(1802,15053115190025522962517),(1803,100616589262888),(1804,98964502659124),(1806,2619680866042317520900),(1807,222105241460768),(1808,1148541615004565708),(1809,835638),(1810,2576175535202428827431022421532676),(1811,45943830283361617287807000),(1812,42374172999981008267325882664245002392),(1813,6198790622437203173461),(1814,1499262),(1815,1032246),(1816,9408839372927153651857),(1817,7305658333200229924999),(1819,2089062),(1820,1032294),(1821,1139511323186667673),(1822,2089014),(1823,29140078370836),(1824,25692293347692855265779733),(1825,2576098779594782961546606078746642),(1826,30830486412042050748956678),(1827,2576173057811192995662985037332508),(1828,30831187487404843432730630),(1829,3556933651),(1830,125352782102582),(1832,3763586205431351590988),(1833,1783494178157273166),(1834,1992356458997481521156),(1836,68725651382341),(1837,68725651447885),(1839,140203034198116)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751601,get4 s2751601 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751601 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3242172c5f70bf5 0x19bc44482030d36 0x8ac00380d5191a 0x39542154203844a) (w 0x11761cb83d30d26 0x342c36e820118d9 0x1a4e09482fa8bf7 0x394c37286c10bf5)) (q (w 0x12ac25480071c2a 0x11b42f98225011e 0x128c72c8bfe8bf7 0x894231808f093e) (w 0x1b045b14c6d97b6 0x10446ec860d0762 0x23c05e80cf08e2 0x3212648c225000e))) (q (q (w 0x31b40478d699cb2 0x18226bbc2250822 0x23c6bb8d9b8896 0x104400d845d044a) (w 0x894003808f0456 0x35de1e98c8488bb 0x1c6708dab8856 0x23c2238c6d0456)) (q (w 0x19d26d8c46d044a 0x10ac38bc10d0e2e 0xa741548b6707a6 0x36c4001894b052e) (w 0x1174223846d0dda 0x8941158007011e 0x8b222ecc9118da 0x2bc4114836105d6)))) (q (q (q (w 0x191c32a842b0d2a 0x174c2578c2307a6 0x3764304860d0e0e 0x33c2388a770d2e) (w 0x894003808f017a 0x35a2114c45d18da 0x10ac1e98c6d1bb2 0x1c208801b1932)) (q (w 0x894047845d0452 0x1c64c8daa8d2f 0x111c114845d18da 0x1a5c2368225011e) (w 0x6cc3488af09ad3 0xbac38f83630bee 0xf4c21582e985d2 0xa9c154820116ce))) (q (q (w 0x252c4738297053a 0x8a434b846d1ad2 0x31b4112822b011e 0x306c116422988ba) (w 0xcfc6b282a7121e 0x21ac505805d068a 0x10ac2eb851f0a3a 0x1bb41018ce1014e)) (q (w 0x322452384ab0dca 0x1c2548c910be6 0x8a470a86650d3e 0x80e112808f0456) (w 0xa5c14e82a916cd 0x2ffc20882031296 0x23c25584a918da 0x89411485f31912))))) (q (q (q (q (w 0xa8420842039922 0x12ac10186d91a26 0x894003808f0452 0xa5c15386c68407) (w 0x8b434481e08453 0x78413c8bf083c3 0x1c7c2fb822906c2 0x8a60d9836883c3)) (q (w 0x148c2e88b2f0c0d 0x1b441ba41e183c2 0xa741b0834b0d8a 0x2ac0f08247048a) (w 0xf642158bcd0c9a 0x1b0464283d3079e 0x2dec20a822b000e 0x11b44df893d011e))) (q (q (w 0x78611282030826 0xa5c14e82a90e2d 0x5462182330856 0x26fc49e8003003a) (w 0x104c23684150d82 0x23c003820316f6 0x23b2150c2250456 0x105415081e10956)) (q (w 0x104c236808f16f6 0x1aca0f0c2250406 0x1b046d442a18682 0xf4c2158109000e) (w 0x2dec20a85fb190a 0x80c209846d127a 0x11760f08225011e 0x8bc14e82a705d1)))) (q (q (q (w 0x117400e80150466 0xf642158593179a 0x17ec64283d3079e 0x26fc49e8b7b082a) (w 0x80c0f0841308da 0x786112822b011e 0x80e2098bff0821 0x5660f081590fb1)) (q (w 0x78648182c91495 0x8be0fe8a9f0459 0x10ac1e98cef1116 0x13ec2b2888919c2) (w 0x3764304860d0bee 0x8941158007011e 0x564208837118ce 0x34f42748c728593))) (q (q (w 0x35400080110032 0xb1c11786b285d3 0x13fc30185650bae 0x180c525422f89d2) (w 0x118c164893c88bb 0xf4c0fd8db28b27 0x19c435e865315e2 0x7ee06a8c8d0cd6)) (q (w 0x3212164c2c90825 0x18dc17345fb888e 0x388a173c7750ede 0x17ec1e983d910a6) (w 0x164c1128c67011e 0x13f22c9c1590592 0x17ee274822f159a 0xba633686a505d1)))))) (q (q (q (q (q (w 0x14372822f19dd 0x2ac22e8606845f 0x8be2f9822f0856 0xb1c05589d11b41) (w 0x13d46b285d70c4a 0x1b942f9822f039a 0x111c0ac8c670956 0x8be0028225011e)) (q (w 0x29c21585fb19dd 0x141178415014a 0x56463384ab0dca 0x23c2c982c9088e) (w 0x376c444422f844a 0xba420a83710c9e 0x12ac2f986e9045e 0x23c16484470b26))) (q (q (w 0x564633822b000e 0x9e4357422f844a 0xa643278361045a 0x33c27d85651112) (w 0x26fc208860d017a 0x8ac117847114ee 0x3212117c22502b2 0x80456542c79812)) (q (w 0x140848c870856 0x111c0ac822f18ce 0x552174c225011e 0x319c112808f058e) (w 0x37a20aac159045e 0x13c42b282e50532 0x222451282998c9e 0xb2405e80cf15be)))) (q (q (q (w 0x89411584130822 0xa62163c159045e 0x181a14cc4fb1112 0xa0a164c4ff0ba2) (w 0xf6c1ec81f90682 0x195472986af15e2 0x15ac6d542838c9e 0x13d417282830216)) (q (w 0xdc414c82c9039a 0x5641178c670456 0x894047844708c6 0x1aaa141c2c705d2) (w 0x6cc34586811ab6 0xf4c21582eb06c6 0x239c14b82a702aa 0x17542748c8d1b3e))) (q (q (w 0x8ac00385011112 0x894047844708c6 0xa0c20a82e908e2 0x155c2b28603045e) (w 0x7ea0aac2c702b2 0x55400c8acd0586 0x319c003822b0aca 0x11c4112808f088e)) (q (w 0xa0c20a82c705d2 0xa0c49f8159045e 0x166c38a415582b2 0x1aca0fdc0050212) (w 0xbcc0e68d8d04ea 0x222469f842b0586 0x193c0858c2303fe 0x338c37286dd03f6))))) (q (q (q (q (w 0x166a0fdc4a3093e 0x2bfc69f8ab91a7a 0x15f2117c15909d2 0x2bac30b83c719aa) (w 0x36ec141c331030e 0x2fbc2eb429997c2 0x29c3318cef09d2 0x1b9472a87290856)) (q (w 0xb265f985fe858f 0xb242eb8c6b06c5 0x222406a84f50352 0x1b9433682c7000a) (w 0x10441b8836d19c6 0x56411580070826 0x127c25284a302aa 0xa62163c225011e))) (q (q (w 0x37d46dd80e9036a 0xb1c22984651c32 0x13b4003822b18fa 0x23c252815502b2) (w 0xdb40fd4299844a 0x564047841106e2 0x7ea163c299044a 0x564112808f06e2)) (q (w 0xb2616384610532 0x7ec6cf8a891509 0x10543478c8b179a 0x19cc391872f0592) (w 0x13342308c6f0dca 0xa6411782c708ca 0x23c25184a5093e 0x5540ac822b000e)))) (q (q (q (w 0x167c4f341fb844a 0x238c3b7821d0566 0x13ec3b682df1a8e 0x1d044448d3f0392) (w 0x2f4305864f07ee 0x1da43b084f30eb6 0x1ba41b884ed0ebe 0xdb425586bd0de2)) (q (w 0x38bc3ec84a90822 0x7ec0ac84130166 0x8ac047800702aa 0x6ec3a7421d844a) (w 0x1e0c39d860b028e 0x1ef471d82ff0236 0x2f43be4299844a 0xb740e488890c9e))) (q (q (w 0xdc43db8e3b05fe 0x10441b684ab0dd2 0x2cc71787d90952 0x23c0aa81590826) (w 0x1c3d3821d044a 0x5543ec421d844a 0xdb451f84f2858f 0x1da42768dc70eb6)) (q (w 0xaa46ce83608593 0x6fc5c5876f05cb 0x1da4164860b0e82 0x5540ac849d0456) (w 0x874223845303f6 0x38bc112808f0956 0x15dc32242c9858e 0x238c12886150c2e))))))) (q (q (q (q (q (q (w 0x2040ce8353069a 0x3b43a7800d0376 0x1e0c14c860b01ba 0x17b43de8e3b0236) (w 0x1dea14cc61b08a6 0x2cc1ad82e995e6 0x2ac41b681c9082a 0xb94047435b9b8e)) (q (w 0x263a172c22502b2 0x1d221e3c2ff0e76 0x6f417287d51716 0xb2414c835b0c16) (w 0x5540ac84ed093a 0x874223845303f6 0x38bc112808f0956 0x89400387a7058e))) (q (q (w 0x8741178dbe843b 0x323214cc1fb100a 0x36fc1008d3f190e 0x34fc6618cfa8593) (w 0xaa41b481a71b7e 0x5ac55542e5900a 0x238c3fe82711a7e 0x59c575816b8bc2)) (q (w 0xb9640282e50ffe 0x34fc1168655145d 0xd0419e8dbf0402 0x184a1adc2a906c2) (w 0xf141ad816702d6 0x59405e82e50936 0xa641cd84450592 0x1c20687ab100a)))) (q (q (q (w 0x7ec047849d0456 0xdc420982c7043a 0x5ae0ac82250822 0x345214cc8b90ef9) (w 0x28dc10085831aa6 0x1f6c3188e37093a 0x564163821d011e 0xa0a0b5c22502d6)) (q (w 0x1db2164c0e9036a 0x238a172c7750bc2 0x20e42de862b06b2 0x21d40de84e3077a) (w 0x1f6c1adc6310c22 0x8ac0fd8dcf05ca 0x5ac2298447045e 0x564276821d058e))) (q (q (w 0xb1e112808f093a 0xb1c3da85e10f5d 0x1c0b58447045e 0x5ae10e8225011e) (w 0xdc41b68cf50ad5 0x23c25584a902b2 0x8940b5834311e6 0x64558422f843a)) (q (w 0x1b7c5148dc71932 0x23cc1178411082a 0x12a425583431a26 0x23c0fd821d02d6) (w 0x564112822b000e 0x36bc1ce400782aa 0x104c20880b906da 0xe1c327408f882e))))) (q (q (q (q (w 0x1ba421580cf017a 0x33020aacc670826 0x24f415e836d1846 0x5663b9875f17b6) (w 0x1dd40b5c0cb0825 0xaf461141fb8f6a 0x32141e78a6e843b 0x303a115c5571a96)) (q (w 0x2934476422f843a 0x7a42a6850e858f 0x105e6108cda85cb 0x303c66d8255152d) (w 0x1c15e821d059e 0x15cc289445d817e 0x1caa24dc54d03ca 0xe64257456b83d2))) (q (q (w 0xd645c14593872e 0xb6c2fdc8e30b37 0x224191819c8c07 0x32c3b040898232) (w 0x357432743238f4a 0x1d7c05c8a2d027a 0x2a42331c323045e 0x23cc1b3864f0216)) (q (w 0x2b5435946818682 0x338c331839c8d13 0x127c25183a909a2 0xaf420b46638036) (w 0x5643af821d017e 0xc8c3318aa10ee6 0x104c24f84a3000e 0x29dc34441598822)))) (q (q (q (w 0x1e4c344c6810cc7 0x198c3ec468f8f42 0x6c3db86918d02 0x175c54a85fe8d2f) (w 0x82c28f86b317fe 0x23cc6438341067a 0x1a9406a8005058a 0x128c67186e50cda)) (q (w 0x1b060d4801b093e 0xc2362c36d0fa1 0x1b460f386c780ee 0x308434c84fb03b9) (w 0xec42e98ce3059e 0x1e843c8860d0c12 0xda413a83628db3 0x1bb63e386df8cc6))) (q (q (w 0x8bc34086630f65 0x104c208801b0dda 0xe7437285e50cc7 0x128c1d484d119c6) (w 0x542376c411093e 0x10343a3806f087e 0x1b0421547158166 0x1c7e11787179932)) (q (w 0x17b4211839d0e2a 0x6c24f84a30996 0x6a40d081310822 0x18343e347158362) (w 0xec430687b28e57 0x18343ec48b98822 0x1c5e0d48716931f 0x128c67186e50d1e)))))) (q (q (q (q (q (w 0x1a3e72c801b093e 0xc1c17f889d0f42 0x279e09884110596 0x308416784fb0ad1) (w 0x32e439586090ba6 0x1c7c1818131113a 0x1b9439186630352 0x127c2518ce3073a)) (q (w 0x279c36c83030262 0x1c20884130036 0x263e1d8898e9453 0x1e842f2868f0f25) (w 0x104c2088007026e 0x1a3e01c842a826f 0x2e46a7813d0cb2 0x1c5c3444a2f835e))) (q (q (w 0x28bc3b987610d13 0x128c671839d0dca 0x28fe208801b093e 0x2a843b9856b0ed5) (w 0x291e1b5836d0752 0x1c52385e5147d 0xb2c09b84130822 0x104c34b8410948f)) (q (w 0x1bc368800c8d2f 0x36ec3a381130232 0x6840d481b1191e 0x17b4211840d0d2e) (w 0xdac20980b30996 0x6c34846978822 0x1a5c38b84130822 0x128c0038ce30dca)))) (q (q (q (w 0x104c208801b093e 0x291c09882cb026e 0x1a4672d87d8826f 0xb3a09bc5e5026e) (w 0x18240ee86978ba6 0x1cac3e185570abe 0x1b4638f87a50f8e 0x104400d87150db1)) (q (w 0xd0419e8c1e8e2b 0x10ac42182f11c8a 0x1d5c5ce80fd0e2f 0x2fc10e82bd0c1a) (w 0x1c541d8872b1172 0x56437684db0362 0x4dc36c80b30946 0x1c20884130036))) (q (q (w 0x396c3b941378bca 0x279c51f83a91542 0x104c20880070596 0x16bc0d486d08ddb) (w 0x1b9451486990cc6 0x128c0038ce3073a 0x104c208801b093e 0x56637681590262)) (q (w 0x198e15e80bf0e2d 0x4dc208898f02b1 0xbfc17e8e2a82b3 0x1bb630487728da3) (w 0x2a8451783a90739 0x1c5620984110036 0x128c67186e50d11 0x203a344c01b093e))))) (q (q (q (q (w 0xb2c344836d0ad6 0x20843d1841106d6 0x8bc569860c8ad7 0x20843e4856b0f6a) (w 0x1044209800702b2 0x566251849f0e2a 0x2f40aa8abb0e51 0x17a40da88150f1e)) (q (w 0x2fdc08d880f191e 0x31f409b87a30eea 0x108c20682cb0da2 0x2cc26580070bda) (w 0x127c38a84110826 0x5560ac82e30946 0x1b7c5ce81b10eb1 0x4dc3ba88210236))) (q (q (w 0x128c24f87150166 0x6c0aa86d902b2 0x15ae00384110826 0x128c24f87151b09) (w 0x3964372468982b2 0xc0c09b856b1042 0x5640aa86d90d12 0x127c20984110036)) (q (w 0x1d8a09bc0070946 0xf4c3db815592c2 0x5666cd8137190a 0x1c3ca456b8fb2) (w 0x51c03787488d13 0x1b7c0d386890342 0x29464c810b0caa 0xb2c1e9842b01fa)))) (q (q (q (w 0x104c208801b0166 0x194c1a082f28db3 0x354646866b007e 0x1b646ec8c848dbf) (w 0x15ac3ec81370f6e 0xc1c344456b8d22 0x56672d856b02b2 0x1f622b5c5450a1d)) (q (w 0x15143e0415982b2 0xf4c1ec85130a46 0x72427d8c850f7e 0x37642e985d1059e) (w 0x1e9439585550c12 0xdac09b80070f26 0x336a09bc1590822 0x183461082cf09f6))) (q (q (w 0x104c05f821d057a 0x4dc3d386918822 0x4de72d8159000e 0xb3c66d825506c1) (w 0x1b6628f820a82b3 0x109417782f10682 0x179409b87d88e2f 0x32c3d541378fb6)) (q (w 0x1a5c304471f8ed2 0x13fc2ad86ae8e57 0xb7447181c904e2 0x175c32782c305b6) (w 0x1c523abc4e91ace 0x1e1a38ac4a3093e 0x18c414c48b98bc2 0x31409b82998f9e)))))))) (q (q (q (q (q (q (q (w 0x1f6c3b187150826 0x15342b78512931f 0x28a66d788b893cf 0x1c5c19e85ff0bad) (w 0x1405388f30856 0x26ea38bc0d51932 0xb0c445836904aa 0x1a043948c230baa)) (q (w 0x1e4c38b81a9017a 0xb2c09b8601000e 0x128c37284130036 0x338c352866d093e) (w 0x263c098841106da 0x291e3178602947f 0xb740e489bb06d1 0x1ca461185d50586))) (q (q (w 0x1c5c0d480bd0d02 0x4dc1658601000e 0x1b94209801b0166 0x1a94336849f0946) (w 0x4c4208836d19c6 0x38f43e44681931e 0x263c51f83070d02 0xbcc01f87288d03)) (q (w 0xec42dd835d11e6 0x1e7c16384d10d82 0x1ddc64c8bd10856 0x263c09882cb026e) (w 0x104400d849f0946 0x1c3cd87a30826 0x136c1d488ec8d83 0x1e4c360879b8352)))) (q (q (q (w 0x6c24f84a3000e 0x1b0634084130822 0x1f0c3bd81a9058d 0x1efc5c782e50662) (w 0xcc45c742c786d6 0x292e4048789147f 0x16ec52582e50d89 0xea41d884db06ba)) (q (w 0xdac05988f311da 0x292e20984110036 0x1b7c26d835d04b9 0xea41d883b303be) (w 0x23b434d82c305e6 0x1ca43378c23007e 0x32642158a4b01aa 0x6c09882cb000e))) (q (q (w 0xb1c3cd84130822 0x104400d86810d82 0x128c24f84130166 0x1d3a0efc98f026e) (w 0x1ffc6228d930556 0x36fc63d835a858f 0x1ffa1adc3cb093a 0xd6c3ed43b38c06)) (q (w 0x13b41e983d910a6 0xa6614c87da86b7 0x1f542f087570fa5 0x1f3c3188603060e) (w 0xa6405e83070166 0xd6c642844b0fb6 0x77c09b849d0f6e 0x263c1b683710d12))))) (q (q (q (q (w 0x67205ec4110826 0x17841a8862b0522 0xd645c241df84a2 0x1f4418388988523) (w 0x2f420980b30d12 0xd4c68740bd931e 0xb6c4718e17041e 0x1b4400384130166)) (q (w 0x2f609b898f017a 0x1d7a14cc7150ec5 0xd6e48b875b01a2 0x37f2337c1b909c5) (w 0x108c20684910c62 0x1c7c1ad849d0bda 0x2f420981fb0532 0x1ec2be4299826e))) (q (q (w 0x1a060c3861700f2 0x5740ad807d04a1 0x1c5a03ec1870306 0xe7433686a5045e) (w 0x127c2518ce30dca 0x1c0b286c50cdb 0x104c208801b0c02 0x4dc14c87b70262)) (q (w 0xe7411787a68d37 0x2f4209841106da 0x1e12360c49f0946 0x1a6c36087ad120e) (w 0x198a34dc0bd0f6e 0x1e4460b821d01fa 0x17b4211840d0622 0x1b060d084cb0166)))) (q (q (q (w 0x126c148832b04a1 0x3f43ea862f13e2 0x1e9c10e845d0cc6 0xea426d81a10d82) (w 0x127400381650cda 0x104400d836b0c02 0x127c25181310826 0x4dc05e82990f6e)) (q (w 0x1de214cc69b09da 0x1df222ec01b0f36 0xa6422e8663920e 0x128c24f869b09da) (w 0xa6605e84130822 0xf4c1ec88530415 0x17fc64282490b2e 0x92635385d70896))) (q (q (w 0x1c12484f5059d 0x1c3c2c981370c02 0x6c10e8655045e 0xaf420980bf0822) (w 0x164c1ba82990f6e 0x1e9c11786d70e1e 0x2f420984110036 0x1df2124c7b70532)) (q (w 0x112e3d3829981a2 0x11762da829b0b31 0x1e0a0efc29103bd 0x1f6a27ac1b5037a) (w 0x6ec3a142498492 0xccc30a4593836a 0x922336c4910b2f 0x6d460b469b8bca)))))) (q (q (q (q (q (w 0x1b0618184cb0236 0x46c0a3899f04fd 0x70c2488c470d8b 0x3443c786c1100a) (w 0x1ed418184130166 0x92434d87a303f6 0x108c2068137017a 0x2f624e80070bda)) (q (w 0x1d8c09bc0c9145d 0x7ee05e84a318de 0x464006800f0e2d 0x6d4124cc8f0226) (w 0x108c3d0878d0f8e 0x1a6e09880b30bda 0x1e22360c1b50eed 0x6d42c98c3d148e))) (q (q (w 0x2ec236fc6c1060e 0x944041800d06b2 0x5740ad8745001e 0x1e7c3c98c3d0e2e) (w 0x185c0c18b8f0af6 0x4c4198828315d6 0x1c5624e80b30dbe 0x1dda38bc00f0019)) (q (w 0x1b7c38a877b0492 0x2cc0fd81310d36 0x1c2f68423081a 0x118c2658453093a) (w 0x118422386e508ca 0x2f463786730d52 0x36dc3b941fb8946 0x1a6e19e83628493)))) (q (q (q (w 0x21fc14d82a50d6a 0x1d843ad8c3b0662 0x118c22982491b6e 0x31bc26784cd08ca) (w 0x7a124c0bd0946 0x270c0cd82891342 0x25040b9807706b2 0x1b40f3882b0062)) (q (w 0x323c0898119001a 0x1e3418380e9036a 0x19ec149401f8f42 0xd6404182c3067a) (w 0xa6c3a286b50b06 0xa942da8251052a 0x1e7c0ae887f187a 0x155466a8b8f0f26))) (q (q (w 0x2bac30b81830506 0xa2619880e9036a 0x46433dc9f90019 0xc1c36f8c8f0226) (w 0xdac00f82890eee 0x12742658463082a 0x31bc20684230bda 0x114c26684cf0946)) (q (w 0x92400380bd08ca 0x18bc2fd8aea8dbf 0x9bc50082388bf7 0x94414a861703c6) (w 0xd641a8836711c6 0x1d0c040819d0676 0x17ec3c48c3d0b26 0x3b4006811900ce))))) (q (q (q (q (w 0x1ddc18386df01ba 0xdac124801f0512 0x103463781fb082a 0x127400385ed0846) (w 0x118c25184cb08a6 0x2f426784cd08ca 0x8ac156401f8bca 0x370403a86ef012a)) (q (w 0x8241a58529048e 0x1b241b1836904ea 0x195433386b70d4e 0x4cc09a81050c8e) (w 0xf3c00387610192 0x10ac05283d907b6 0x11b42238c8507a6 0x32141e98155017a))) (q (q (w 0x1d605e846d088e 0x2563bd89610eb5 0x1efc2aa81e90a21 0x38a43e1822b0b6a) (w 0x12742f687bd0372 0xdac0aa83d9079e 0xf4c04a8075082a 0x114c211840d190a)) (q (w 0x2f42368e2b088e 0x206422e831880eb 0x1c3c71487191b5e 0x108c25781b90e16) (w 0x1dcc229849d0bda 0xeac1da878d1006 0x32405c84471b8e 0xf4c6e383af082a)))) (q (q (q (w 0x1d43e3877312c2 0x1d605e8447081a 0x1f1c3b98d7712c1 0x111c03a847108de) (w 0xf645354075817a 0x321430887c3079e 0x1ef423786310bf6 0x1d4223849d1b46)) (q (w 0x166204ac0bd08a6 0x9dc06480b91b5e 0x16d418c84150e32 0xeac1d7870b0e1e) (w 0x15541e98dc7095e 0x389c30b816712c2 0x114c0b283311136 0x180400f80bd088e))) (q (q (w 0x32405c8a2882ab 0x12bc1d7870f082a 0x389c4b083d31b8e 0x7ee30080bd088e) (w 0x18c43b78a6b0c21 0xf644b087690bf6 0x11bc64283d3079e 0x127404a815503f6)) (q (w 0x1d405e844708a6 0x28fc1414075803e 0x2cc3ec87950efa 0x321423683af082a) (w 0x2f42238453000e 0x25603a801f09ea 0x2320aacc8f0f31 0x1bc033800d02b6))))))) (q (q (q (q (q (q (w 0x1a24183814700da 0x3f41e584f501d2 0x1df424e83d30856 0x23603a801f012a) (w 0x6ec0408b9b11c5 0x3b43a78617001a 0xb1c155855501ba 0x10ac07e8d930b6a)) (q (w 0x1e6440185fb0ffe 0xf3c1e9849d000e 0x21940ef409587b2 0x3f43ec85fb0c62) (w 0x6f424e83d30856 0x11c42378c85012a 0x2f42238453011a 0x140a00fc075003e))) (q (q (w 0x7a42b540758aae 0x7e2f2801e811b 0x111c231846d1909 0x2564b083d3017a) (w 0x26200fc01f0f4d 0x18c42cb41fb8106 0x47e08f88968493 0x9be05e84630f9d)) (q (w 0xb2c1918db70ec1 0x23cc0ab80ac8513 0xb4c20a801d0c9e 0x1a1c10e82bd045e) (w 0x2b42f28288815b 0x118467184a318de 0x7c05e844708ca 0x68c0838e1082af)))) (q (q (q (w 0x1da438f8dbd0347 0x7c165800702ae 0x19fc6b3895a82af 0x1f6199807c8513) (w 0x3f461e8e310e8d 0x17843e083870856 0x1dec0da828900fa 0x1794144c0330f8e)) (q (w 0x1ba405680b3181e 0x111c2518c6f08c2 0x7c137815708ca 0xb1e24e80bd08a6) (w 0xc661b88e4b0c9d 0x11763e384150cfe 0xd2a18cc3190829 0x16241b182d1057e))) (q (q (w 0x111c37483191942 0x1e4496446f817a 0x144619981870306 0xb1c22e846f12b5) (w 0x133c365826f08a6 0x118437480ad099a 0x7c23284a318de 0xa22163c0bd088e)) (q (w 0x1dec163803311aa 0x2b41378453093a 0x128c63784610dd2 0x111c00f846502ae) (w 0x34d40abc5e5017a 0x1c3c60784148513 0x111c64284af075e 0x1c1405686fe858f))))) (q (q (q (q (w 0x87422382c71ba6 0xa2415e8997015b 0x7c05e826f02ae 0x9be2f2879282af) (w 0x8ac6c982a519b5 0x1d6c0dc82e68457 0x12742f68423081a 0x424115809508a6)) (q (w 0x111c64283d30856 0x87415e80bd08da 0x7c0ab84cb1c7a 0x2b3449f4289800e) (w 0x96412a8096858f 0x1df455282c719b6 0x1974030822b0512 0x306408480d30c8e))) (q (q (w 0xf6c21588bb059e 0x25464283d3079e 0x111c229800708da 0x8740ab84cb017a) (w 0x25600f8e3d057a 0x2b2115c6d90bad 0x55c26580bd012a 0xaf44cb801f1c7a)) (q (w 0x337a00fc01f1c7a 0xd34128409583d2 0x13a460540ad86a6 0x7e00f87da817b) (w 0x19320abc3af0829 0x135400d803d1a9a 0x104c0528411084e 0x383c20a42898852)))) (q (q (q (w 0x31ba09bc1371a9e 0x6bc09b84d9079a 0xa2421484271baa 0x34842094137803e) (w 0xa262148427007a 0x1d8a173c31d0825 0x7c09b831d9926 0x2cac2d185ca826f)) (q (w 0x184c1dd832911c6 0x9721edc5750c22 0x1abc2ad81d7054a 0x13a403985d70bfa) (w 0xaf433483f91666 0x2d8c37c8ca9073a 0xea41e682890c9e 0x6c4052801b181e))) (q (q (w 0x134c20882e70352 0x109c01e84d50826 0x6d46b640738852 0x1e843c687b30513) (w 0xe92173c0fd0846 0x20c0b1845d898e 0x94461e83590e8a 0x1e7c0ae815b02be)) (q (w 0x18bc0c1857919aa 0xcc407482c90c2e 0x1ddc3c886c11136 0x132c2f6828882c7) (w 0x132c17381630f4e 0x1c23184650bda 0x3f4098807308a6 0x108c09b801f0852)))))) (q (q (q (q (q (w 0x21c02842c9881a 0x130c22e40518422 0xf6c22ec5fb010f 0x1bc6bd446f8c5e) (w 0x1e2461e85930e86 0xb243bc830708de 0x108c20682e702c6 0x3f426580070bda)) (q (w 0x119423184530852 0x7c09b813100e6 0xd7410588f482c7 0x1f62164c5b90536) (w 0x4c400f807308c6 0x6c448a42e7826e 0x16267208426895f 0x1f440d883191711))) (q (q (w 0x33243178b4f0e92 0x1edc181843f0faa 0x17b4211840d0b12 0xf407e81310996) (w 0x1bc0a44319884e 0x6840d8843f0e92 0x2cc069864f1712 0x103418c81091176)) (q (w 0x3f426585ed0846 0x109c214803d08a6 0x4c400f807302c6 0xb9e34482e7026e) (w 0x10fc3a483031991 0x17b4211840d0f6e 0x4dc21480fd0996 0x7c17384af0d12)))) (q (q (q (w 0x208c1ea82c88633 0x31bc5188b890d46 0x34c607864f0c96 0xb9c18c81091176) (w 0x10a401e8455000e 0x7c0398163084e 0x11943be81370262 0x7c09b813100e6)) (q (w 0x1eac5fb87fa80e7 0x58e4de8760826f 0x185213fc15b04fd 0x196c3ad42c991c6) (w 0xc6636887b685cf 0xc7600f831d1c79 0x10fe20981311c01 0xd041b0827305d9))) (q (q (w 0x2d8c2b286af087e 0x183430483b10ba6 0x29434180cf0c9e 0x4c4209841114ee) (w 0x9ce2148427007a 0x10343cc82890f05 0x9fa21fc5ed0846 0x1b407e800d097e)) (q (w 0x1df407e814700ce 0x1df22fec47108a6 0x13d434485fd01d2 0xc1c3ca45fd88e2) (w 0x3f4003843f0bfa 0x1e9c13984710852 0xecc1ed808684e7 0x1d3c4d381670ffe))))) (q (q (q (q (w 0x2cc0aa8c450342 0xc1c21480fd0826 0x108c20687991006 0x77a0aac0070bda) (w 0x12fc0de82db065e 0x12fc30183070c62 0xc1c3ec81678c62 0x3f420980b30f2a)) (q (w 0x9cc00381550852 0x1e9c00f8073063a 0x6f42fd81de82ab 0x1e843188865097e) (w 0x59e183816683bf 0x34471806700a1 0x114c237405181fa 0x37407680508767))) (q (q (w 0x77c3ec887502ce 0x10a407e84270706 0xc7413980070f9e 0x554229801f00e6) (w 0x1cc3e740518f4e 0x59e0988d2082ab 0x7430384fb1b51 0xb5420a85d30582)) (q (w 0x25c11441df85a2 0x336c030825904aa 0x394c16383cd07ae 0xaf434882cf1832) (w 0x193c32f868b02ce 0x77c05280d30c96 0xf40988007140e 0x8a60eb82ce82cf)))) (q (q (q (w 0xf412cc0cb1a41 0x922163c42704e7 0x6ca124c4910522 0x12fc1244097812e) (w 0xd0447a41b38c62 0x1f62124c5991916 0x13d407e81670366 0x7c2148155084e)) (q (w 0xc74039805101a2 0x7e02880d10efa 0x7c039c8bb1c5d 0xdc446f401f80a2) (w 0x556041809a80a3 0xd9a00fc01f0fb5 0x9420b3c3410536 0x9c40d9c33313da))) (q (q (w 0x9e613c820a8523 0xe7218ecc8711e6 0x29146588d4f079a 0x129409980c909b2) (w 0xf6e6a78e1487af 0x68a21fc1e305b1 0x85434945fd800e 0x187c1a4822a8c07)) (q (w 0x22a2115c2ef05e2 0xcbc333c8e3015a 0x19c08c81468cd3 0x9fe089827e8cff) (w 0x1eb4427854d0b8d 0x9f410546838f62 0x20ec17985210d0f 0x1b841c5468b8686))))))))) (q (q (q (q (q (q (q (q (w 0xfc348c20b0d4e 0x20ec179852104fa 0x7c1a184ab0856 0x9f434846b7800e) (w 0x18a44ac83d50a42 0x109c01e80070686 0x37ba348c01f0852 0x1b06003840f06e2)) (q (w 0x1404064856503b5 0x13a4360841509fa 0x1a7c2f487fd011e 0x12ac25480071c2a) (w 0x7c2528689026e 0x22ac5b886668d93 0x200a333cc5f17ea 0x1a2436886670d92))) (q (q (w 0x1a2a364c01f094a 0x32401f864b0d46 0x17f44b08a3d05e6 0x1b243de8343020e) (w 0x7c25280070ed2 0x2e406486588d17 0x1b663608e0c8d93 0x322470a84a90826)) (q (w 0x78236fc01f0be6 0x32420788ed14ee 0x12ac25486df0172 0x7c2f98c891c2a) (w 0x175c05386b083c3 0x23b453b890309e2 0x1b942f9801b081e 0x49433d868889e3)))) (q (q (q (w 0x1edc36887b70252 0x13f400c8b388d63 0x1dac3b684e90a02 0x60c4fe89408df3) (w 0x19ec3c3815b0372 0x1be43648033070e 0x13c4208845308e2 0x12ac254849d000e)) (q (w 0x1a7c2f98c890d16 0x17a45fb801f1c2a 0x2c8a33dc6890da2 0x7843ad81b913fa) (w 0x127433d8415137e 0x1b44358842b0d16 0x23a445441e18f6e 0x199c3b9467b8c06))) (q (q (w 0x204c45387868ccf 0x1e1237fc5e90d63 0x1f62385c80d114e 0x199c062877d114e) (w 0x1b641ce47158da2 0x12a420a8413075e 0x1a2236cc01f0956 0x1b4433386d90e2a)) (q (w 0x78634481e10f6e 0x371c6f781a51c1d 0x104c20a83af073a 0x13c434f86f88db3) (w 0x12ac25480071c2a 0x1a7e00f85f31912 0x7c34f80c907b5 0x1edc0f085e917ee))))) (q (q (q (q (w 0x2aec05e469f8d12 0x21c205ec76b0eda 0x25040c182e102ba 0x2fdc3c281b913fa) (w 0x2f41ed83710df3 0x26fc2298e150d52 0x1c34f8413082a 0x1094345801f093a)) (q (w 0x78407e85e917ee 0x2f634487b70da2 0x1ac4429862106c5 0x109409980c50e16) (w 0x2f433386d90da2 0x1edc3688bf70bd2 0x1294344800703c2 0x2f600f84ab0952))) (q (q (w 0x78667b859116cd 0x1d8a1edc94105bd 0x2f605e86b7020e 0x27f40568941087d) (w 0x1b4430181290372 0x1da43b082e70eb6 0x10fe36f841485cf 0x24bc0f4871d0c0d)) (q (w 0x26fc173843f1a9e 0xdac252849d0be6 0x12a420983af073a 0x7c05984150956) (w 0x2bc334809485cf 0x3c1b880fb0ed6 0x356409c40af881a 0xb9c6e38763034a)))) (q (q (q (w 0x104c1d7839d094a 0x2cc20a84ab0952 0x17f43b140fb803e 0x1a2405e80b301f6) (w 0x17cc64484f0817b 0x140538a9281f7 0x6457e838a814f 0x1f4405380d50002)) (q (w 0x10ac09887b717ee 0x12ac35f86db0be6 0x406a40a78952 0x11c405380a5021a) (w 0x12a434480fb0822 0x19cc2f98c890956 0x2f40988e150cfa 0x46c37c40a7803e))) (q (q (w 0x51a07dc307026e 0x46c09bc307133a 0x37ac1c386590146 0x1edc62380fb06e2) (w 0x3207dc4f50856 0xb9e033877d04fe 0x3ec07e814700da 0x10544df845309ea)) (q (w 0x127470a80a70826 0x1a24183801f094a 0x2b468740a7817a 0x238c21fc20f01f7) (w 0x1edc1838bf51156 0x2f405384f18fb2 0x26fc3be40a78d12 0x204c47180948bfb)))))) (q (q (q (q (q (w 0x78c0564669900e 0x1a2e471811f19be 0x1a7e10c8545047d 0x47c1a983070d15) (w 0x1edc18387d9001a 0x3a406e80ed0bfa 0x1a2405385fd8166 0xb9c0a340a7817a)) (q (w 0x33c20884f508a6 0xb9e00783070036 0xd8c0d0867f026d 0x10441b687d117d6) (w 0x196464c839d0da6 0x42c07e830705ce 0x68433f800c826f 0xdc43e88beb06c6))) (q (q (w 0xebc1ce8659001e 0x127409b8413082a 0x23cc3448307094a 0x29c35b810b0686) (w 0x7c25484ab017a 0x1f544eb87d2801f 0x24bc0f489e70d3e 0x34033836b0fb2)) (q (w 0x19643be8471060e 0x104c20a83af073a 0x2cc07480dd01da 0x23cc212810b001e) (w 0x2f405383430d6e 0x1a2400f84a90956 0x19dc7298608801f 0x109c01e85f3021a)))) (q (q (q (w 0xe14053c01f0852 0x1edc4538deb0fb2 0xf432680cf0efa 0x2941838131084e) (w 0x2fdc3db40bd8852 0x1a22173c7d1026f 0x389205ec00f017a 0xb9c1b884f108b6)) (q (w 0x104c20a83af084e 0x7c0078429017a 0x2f634485fd0d12 0x116c1ce80c91a9d) (w 0x10442f98c89014e 0x7c2148415014a 0x7c21389d907aa 0x36d455a84fc814f))) (q (q (w 0xe146d3873d09d2 0x1ac46fb870b0dc6 0x17a406480c50d92 0x3f45298bf70cce) (w 0x2cc2088427007a 0xb9e2148415014a 0xba2278c4e91571 0x32a427887bf03d2)) (q (w 0x1c146da8dd308ee 0x3143648df70dc6 0x2cc3b087c70192 0xba436882e685d3) (w 0x109c01e8a530d12 0x10540528411017a 0x3c053801f0852 0x1dcc36888a685cf))))) (q (q (q (q (w 0x2e041eb87610eb6 0x105405980a705ce 0x7c00784270852 0x103c30440a7817a) (w 0x175c0558e4285cf 0x104c22d8cef0a3a 0x276464483d505ce 0x10a4213803d0be6)) (q (w 0x315c04742e7803e 0x1bfc385838509d2 0x229c0b1408f97ee 0x3954062808f0f8e) (w 0x103c18c80b3007a 0x7c21484270036 0x1a24052801b1bee 0x10a4213803d14a6))) (q (q (w 0x29c17380bd003e 0x22a4471408f801e 0x2b6c5fa82e98676 0x109c40388130d82) (w 0x3f42f48bf7075e 0x1c2a23bc01f0852 0x541b8813f034a 0x320c3718db48bfb)) (q (w 0x11dc2fe8def1bee 0x1a240038bf70cce 0x10a4213803d14a6 0xebc00782e7017a) (w 0x29c00f808f0826 0x2da445444778f6e 0x17a440388130cd2 0x2bc19880948bfb)))) (q (q (q (w 0x2be1b887730ed6 0x2a1c38d856704b9 0x271c28e85d70d76 0xd141ae85f9194a) (w 0x4fc0d28e471b8e 0x5c2fe8385015e 0x294c00a8371003a 0x374200bc3af08a6)) (q (w 0x197c6da8c831ac2 0x37dc43c864d0dc6 0xf452986590c96 0x5c3db40af884e) (w 0x3f4213868908ee 0x104c1d780af017a 0x3c21482e7011e 0xc640538007003e))) (q (q (w 0x5c0808762802f 0x5e00780bd0852 0x1d8a057cc250c99 0x40405780150ca2) (w 0x29c04780170ec6 0x10a4213803d017a 0x1e9c0078691001e 0x84c10c807c801f)) (q (w 0xc0c362877c802f 0x34427a807d988e 0x3c20a808f8166 0x7c22984a5093a) (w 0x34427a8146814f 0x29c20840af8166 0x2f612d82ce814f 0x359431285b106c1))))))) (q (q (q (q (q (q (w 0x9762f98607121e 0xd82173cd651415 0x1d8a18cc62519ca 0x29c00784150196) (w 0xfec27140a78f6e 0x1e522b3c63d08ef 0x942053c007014e 0x7822fec0ad1236)) (q (w 0xc6430382d509f6 0xcec129825d0c4a 0x3408f821501f6 0x1df403e80e701b6) (w 0x103c22985f308e2 0x1f60de8303075e 0x23b43278d670fa5 0xb54160801d0bd2))) (q (q (w 0x1ba4207800f132e 0x3c03e8dc7075e 0x1c9c37284a5093a 0x29c25583af0d7e) (w 0xd8203ec01f0952 0x359465581e194f2 0x233400f465190de 0x34414f808e8ccf)) (q (w 0x3c33387d90826 0x1f400f84a5093a 0x235401981de80fb 0x13d43c18c170166) (w 0x17b4211840d140e 0x1f408d8303001e 0x1ff2047c01f094a 0x17a432c88ed1ace)))) (q (q (q (w 0x265c16a82c1003a 0xebc6e3800f073a 0x129425584a9081e 0x13d460b41df803e) (w 0x77c20980b301a2 0xc0c03e811b011e 0x3c2f68423081a 0x1f6053801f094a)) (q (w 0xb5427d825b0ad1 0x3c207825d0c0e 0x17cc64486e50e46 0x29c00f84a90956) (w 0x1f603e87b6811f 0x1bb20efc58d0b6d 0x180403e808f02d6 0x23e007801f0be6))) (q (q (w 0xafc00e865106e9 0x3c4cb82d50ba6 0x1af436786e5081e 0x7c25484ab075e) (w 0x12a425283af1b8e 0x23c053801f0956 0x23c0b58762811f 0x1c3ca800f00fa)) (q (w 0x34c3278e5280fb 0x23e20a8411017e 0x3c21482c70829 0x36546d440a780fa) (w 0x103c6c38101058f 0x7c01e8c19007a 0x1f42148427001e 0x19c00640a7814e))))) (q (q (q (q (w 0x82435286e88ad3 0x1f42c484288ca3 0x3c053841302d6 0x175c28f838a80fb) (w 0xbbc353861f0dc2 0x12ac212822b05e2 0x9ec04b8366814f 0x56204bc34314ca)) (q (w 0x18404b820b09e2 0xedc346865d0d46 0x193c323864b0756 0x105404780d31b8e) (w 0xaf44cb8343120a 0x42425584a91832 0xaf410e80a70856 0x1f40078007003e))) (q (q (w 0x23d4343862880c3 0x29c4b08060811f 0x87415e8007094a 0x1a4403e800f003e) (w 0xd0c0ac406180fa 0x12ac1ce836d057a 0x104400f80070952 0x104c05f821d045e)) (q (w 0x1a44007807d00c2 0x46c5f4400780fa 0x7e2ef8800801f 0x1860e1843d0295) (w 0xc62898bbd0061 0x1f63c780c50ee9 0x177c04bc0070fad 0x10a41eb8426814f)))) (q (q (q (w 0xb6c47189a882d7 0x9ee0f289528457 0x371a1dbc2b10485 0x12f42b343d786da) (w 0xef427144f1874a 0x18c425f88390c22 0x19760328a6c8b13 0x199e2b7854d0a19)) (q (w 0x3002334c33113c9 0x8fc121828511c6 0x1a2607482dc8d0f 0x1a2e033811910a1) (w 0x1544346c63f0be1 0x17cc23886048d23 0x13b43ed877d123a 0x1a7e21e86910bb2))) (q (q (w 0x3b4345c68b0019 0x1a7c3ec46a781ba 0x2d7c64a46898d12 0x301a358c14b0d3f) (w 0x79c35381bd0cfe 0x1a2604b843d0d12 0x13521dbc551076d 0x2e74353c7490362)) (q (w 0x118c2528c2701fa 0x218407486890f9e 0x2e043e746b7812e 0x1adc35dc8610efa) (w 0x15a2344c689012e 0x1a243ec46b780da 0x1b0644c87d08d13 0x236428646c581d2)))))) (q (q (q (q (q (w 0x1b1634486c48da3 0x1b4e3c289cf101d 0x143c36cc9330a19 0x10342ec86d30a9e) (w 0x1a2436286c101da 0x7a43e846c1812e 0xb82344c6890d82 0x1f62170c0e91282)) (q (w 0xd0c5ae46898d12 0x12943ea87d30d83 0x1a2e21e868a8d8b 0x2cc3be895d0f9d) (w 0x374076868b0cd2 0x129426a46d385ba 0x8dc0de81508dbf 0x1f3c42c863b0be2))) (q (q (w 0xcc43ed877d1702 0x1a2436985d905b6 0x2e043fe4237812e 0x1a2c35d46ed8f0e) (w 0x79c11b80e901ba 0x8de04b86890da6 0x1adc343c1e90d0d 0x1a2e2c28ba48d13)) (q (w 0x1aee3ec8d270fa9 0x6ac3a446d38fa6 0x1bfe0838c268df3 0x101c3a447058f9e) (w 0x6ac24e817d09c6 0x4e44d6877d0342 0x1f6c08380b3139e 0x18fc3db87630fb2)))) (q (q (q (w 0x5f616e82d90bb2 0x5f43db86d30fb5 0x176c2ec8237014e 0x1c143ed417d812e) (w 0x17640be87b70ec6 0x5f611b8097014e 0x2584369c03f1951 0x103c512470585e6)) (q (w 0x37344b0407580ea 0x1c5608381390276 0x394c330841506e2 0x26b425580750c0a) (w 0x247443082250be6 0x1edc3b187d90faa 0x72411b8097014e 0xd0c50f407582fa))) (q (q (w 0x1df41938b2b0b02 0x17cc05980c505b6 0x199438a45818fb2 0x10a41c284a9073a) (w 0xdc4083822512c2 0x13a42c0850106da 0x1edc3b187db0fa6 0x29c03a85510c7e)) (q (w 0x5f40f181c9046e 0x1f4404b85db0bb2 0x5f6613886080eb 0x16063b187cf020e) (w 0x1d404b80a70f6e 0x18e42f84075846e 0x1df238cc5510e2b 0x20d238dc0c5172e))))) (q (q (q (q (w 0x2e5c38ec77d034a 0x1ca63db87238e36 0x41c394817d0f9d 0x25c05387b70ec6) (w 0x24ca03ac075046e 0xb74287850d005a 0x1d42a781e9005b 0x20b203ac097081a)) (q (w 0xad432e417d868a 0x19766ae813c846f 0x33e2394c38312c1 0x123c1d2473d8aba) (w 0x1d43d3474588fe 0x1d4184809680eb 0x1d5e0d28b9880eb 0x1e462dd83d10b6d))) (q (q (w 0x1e9a3cdc4911755 0x12ac213407580ea 0x10f434847b3870a 0x2fac2a686889057) (w 0x904145862a909f 0xca44718b2b0b46 0x1a0a145c30705b6 0xcac1998b2b0b46)) (q (w 0x782195c5af0c02 0x155c27e41e1868a 0xb42341c9e10ba2 0x155c341860d081e) (w 0x24dc3034683857a 0x2196059800e90b3 0x1a7e21e869f00c1 0x36c006806716b1)))) (q (q (q (w 0x13d43c488d70d3e 0x1a7e21e84cb136e 0x1a7a0efc29b03bd 0x17cc3ed469f93c2) (w 0x36c35b469f8d3e 0x70c21e814f00c2 0x1ade2c1852a80c3 0x1d42ef8baf0f6d)) (q (w 0x1052438c7db01fa 0x349c3e94879803a 0x176c3db87d510ff 0xd0c0858158912f) (w 0xb2c05f8323057a 0x18618680609133 0x1e3c03088310ee9 0x225c3e482bd132e))) (q (q (w 0x18d403a88710bbe 0x1863ec80970c7e 0x118c5ed8adf059d 0x6c41fc4635857a) (w 0xbc41e986d290e3 0x2012369c42b0852 0x1f2244bc7bd175e 0x225c6c1880f0c6a)) (q (w 0x3f403a86330236 0x1fec34187fe8c6b 0xaf436946838f7a 0x118c53a87d48da7) (w 0x46c34187d1112f 0x1d404b80610c6a 0x1a0e6c187da8c6b 0x136a44dc0610f9e)))))))) (q (q (q (q (q (w 0x1d4446bcc970362 0x225c4bf80b3173a 0x1f3c231830d00ea 0x18431a889b0c66) (w 0x1843e74635812e 0x1d4449c80748ea3 0x344231ac7d90c6a 0x360c7164897867a)) (q (w 0xedc2ed82229137 0x3403681eb047e 0x153c32181190226 0xa1411143b7861a) (w 0xeda321c243047e 0x25c31a80610bb2 0xe1c20b4061814e 0x2fc15e8463044a))) (q (q (w 0x2fc36943b780ea 0xedc231897f01a6 0x1843b0897f0856 0x118c053863509da) (w 0x3f403a87511276 0xede6c187c880c3 0xedc20bc9af0fb5 0x2e7446b87488c6b)) (q (w 0x118c03a897f0166 0x235e0fb82f08da7 0xc3431a86330da5 0x1d4449d80610ec6) (w 0x1f6404b8075014e 0x11b422d888a80c3 0x18d64e584d28c67 0x139a1c8c3fb0721)))) (q (q (q (w 0xc3441546d38802 0x1eda3a8c0970ec6 0x25c03a85df1062 0x15223a8c7511057) (w 0x202440787bf1a4e 0x10f42f8854f0d3e 0x18604b8061061a 0x1d845d78a731131)) (q (w 0x1d4112876f0eea 0x1d403087611176 0x1842ec809680c3 0x1863ec8751014e) (w 0x6022a4c1070f6d 0x20ac030469f82be 0x18444d87ce80c3 0xede2ec83b68ea3))) (q (q (w 0x1f3c1db89af10c1 0x1f643a88061012e 0xede1c38c8080c3 0x36a235bc3830d6d) (w 0x104a3a8c2d310f2 0xf5e4cb841507ae 0x1052028c36d00a1 0x1484047482b86e2)) (q (w 0x23e48288f10c52 0x105244ccd1b03b9 0x1461eb82c100a2 0x105420983711b21) (w 0x31bc2c58ccc86e3 0xa821ebc6590686 0x10041d242a1867a 0xb1e16384149137))))) (q (q (q (w 0x265a46cc01305a9 0x18ec3e748df857a 0x245e0308097122b 0x245c03084a51105) (w 0x253404b4883812e 0x29c3db491780c2 0x246e2ed87d2814f 0x220c04b89170d82)) (q (w 0x18431687db014e 0x1e6c3ad462d812e 0x1c643ea46c18e3e 0x1c7e21e84e48e33) (w 0x13d43e7829f09c1 0x1274252885d0d82 0x18b403082cb000e 0x18b603a80d10196))) (q (q (w 0x10f400689870f05 0x2bc0a5806d00ce 0x344059830d09ea 0x25c21480fd0ec6) (w 0x2be31680750196 0x303c5ce8c6f0d4d 0x309c3d980fd0216 0x176c3e985df0f6e)) (w 0x1d40598097061a 0x32c3b180af0c5a 0xaf80ea 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,66527433515093),(7,8302007711856162185364),(11,626467483461813756522984087700),(15,123157584216160),(20,68916889244796382031904925),(21,103366442524805),(22,8560320691076481851556),(24,5111761501465224958596606862622853),(38,76774980796214072717869191),(39,126457663250599),(40,2515268883758283246918209531707398),(48,1135000021809946709),(57,8456151060),(58,761165517469425716),(62,9371648634557662142485),(63,515044718053547161499015979150),(67,17114587340),(68,549711271537550547573542109319),(70,1040457421158785193),(71,48851704951304102679496190124737495046),(74,1031427681043259561),(75,136346421878869),(83,57180443811894),(84,16617317571325542482079106699482030086),(86,12819292332),(87,6235571511246948311061),(88,118209647976595),(94,59926940893229),(96,1823973793681547270),(108,8412530502476195242009),(125,824253301151547545),(138,100615582834820),(139,65289927187903518518485139),(143,7010591510957722378375),(147,37480722248671019093557292),(155,1031423831812767798),(166,7969880750134456926341),(170,7674633752568625463432),(171,51132995575828),(172,30225433125349140077887494),(177,6715317487940734992405),(179,62126098341920),(181,38386973864500975383027733),(190,69827377741871),(207,66497561474192870334038068),(209,3210116305033042796564),(217,76472675441738631404036244),(239,572019282331631663),(240,8523825199),(246,828761848849604741),(248,1031425481885515909),(249,71335183677941553137254565),(253,6494042131851214160008),(254,2089311044680134223620899460161575),(257,3689763195391356551244),(259,2089231806845254059076751080964100),(267,127005875298344),(269,7010591510958125006983),(270,47832447229959),(276,55528894382125),(277,7047484998005965422740),(279,15089828512194930057237),(283,6383334645811997974663),(292,110621361574200783258705973),(293,220455974060076),(300,3136189716049103593478),(302,222109872660593),(305,8744693534779314937998),(307,125355601207437),(308,77380587534761645697310888),(311,140199007273000),(313,3136266277794537988117),(316,10847144917140509089798),(317,1139538264442904745),(319,67103500276666613709832339),(321,631425893006340754539971584148),(324,5030592243528567699616438647201942),(325,348491518001453017728641284673003767103624),(328,76472675432724834878128175),(332,85767611654165),(335,139103052759068),(336,222105577119788),(337,277325772619590373231051546670),(355,3689731649848637276166),(356,1153060607593193646),(368,6789217066326187810969),(370,1085493417432490153),(371,1819524076835553324),(372,626454788412605287701530460223),(396,110621398517234025747824702),(397,824242854582960260),(398,88859811269309687924940806),(401,6715425574331791884309),(405,42540468506036743741594133699188523060),(409,139100905914525),(411,1135011022027194523),(412,1135011021691650204),(426,140200551833772),(429,810733705034899477),(431,140203034181686),(434,62126567981073),(439,46734411726853),(440,250093207596888787963529584660),(455,8302007728900203028615),(456,8892344071105933795465),(457,126457663250575),(462,224306412503116),(473,9408979020800895295581),(475,31133160660864922755940356),(481,972895730905170070),(483,68915524041608742923608212),(491,21103786585559230477891961611654053892),(493,815247201072816276),(494,38387453479846891496267846),(523,1143983031339114551),(543,824254950620340377),(549,98966516178965),(551,9371954918370892693659),(558,9408979020803512828085),(567,9408979020803512639657),(571,77380144799411771899764896),(578,1153060607526084765),(586,121510330744989),(589,1085493417432424617),(599,62128917299217),(608,139102919516317),(610,1085494518219399313),(612,201766424133708),(619,1004356049392238624),(629,455617248347862551842549194846),(632,76473450434699700372865184),(633,76472970819332340091953300),(634,88520954478620),(635,490950090522591317),(643,128106796458149),(648,76472675441732034132869265),(676,100061396803607),(691,76473450434700800018735264),(692,761192459464155268),(693,1040457421158686884),(694,13429788191944442880044),(703,1135039063399170237),(704,1121519462718824503),(708,77078356133923176916418720),(713,88520953921552),(715,1153060607593136285),(717,1153061708514443439),(718,8154420226473410658320),(765,9408979020803647176885),(766,67102135280663800793243798),(767,14905536733288342437946),(769,855785096552456327),(773,2751701009),(793,37782363340203724858834988),(794,98531217871284161563254790),(801,574473698252265855907775185030),(803,213856219611140),(804,53327991848968),(805,216055242866692),(806,1992356458997280194564),(807,218254266122244),(808,222852783928999253625931096070),(809,213858904293420),(810,222652312633348),(811,3318039),(812,224851335888900),(813,99516339626118),(814,3209981184398831304711),(816,3252489),(817,85768417222709),(818,3350793),(819,1139543212245196964),(820,9334881263145278742681),(822,1153060607928680605),(823,9445746397716005126301),(824,3318037),(825,3350805),(827,3252503),(829,7010591510958125162628),(830,3350807),(831,6789163015433339699335),(832,5132043909859618731981602729132177),(833,139646366130261),(834,3318043),(835,76473118411300978417803400),(836,626467786025377615198645592210),(837,572024230469492791),(838,9187564043776003080376),(839,47830232276999),(840,9187564039927108141225),(841,855785096552431751),(843,8254824484),(844,3252517),(845,3959873568),(847,8117553768722064375948),(848,1139543212245655772),(850,3252519),(852,3350823),(853,216057927548972),(854,14646976032994075500562),(855,217707194990636),(856,7969822190145161560196),(857,222105241501740),(858,224854020571180),(859,1044962118283944007),(861,1135039056016367671),(862,213861052039244),(863,216060075294796),(865,3187007),(866,8855473053120378626103),(867,59243416400319521383055493),(868,1842018978516606982),(869,3350847),(870,9445872508950864920789),(872,76171182117838039444455588),(873,77380144799410672119685280),(874,140203839586406),(876,8560320691077354127492),(878,3252551),(879,572010485164728352),(880,3318087),(882,222657145061452),(883,218259904036963),(884,217709342736460),(885,224307217989731),(886,69521499471817567128707157),(887,222108194734179),(890,3285329),(891,3318097),(892,9663946777),(894,119860458823823),(895,572010484828921881),(897,3318109),(898,2069021204715647165872585847226372),(901,68915560935085892810080284),(902,53882445848626),(904,14757962780698666025018),(905,15053110685878018850874),(906,9335174030110970544312),(907,9798991877),(908,9335174016363853586544),(909,76473745582583430322003989),(910,702609374316797972),(911,77380439947316950446899353),(912,3285357),(913,626472923812523462301395116057),(916,109407245885465),(917,68725651185700),(918,3984965149812410720297),(921,468429891147571241),(922,125352446599209),(923,1955562061586669551620),(924,1955562061588078952454),(925,8412544059460069523593),(926,37783101318059662709833774),(927,1153060608734363821),(930,123709890871453),(936,30226281675576529375084550),(937,8486529173794392449040),(939,391859900516638745),(968,508966138500735024),(971,9371909852130196578344),(980,689132662241525788),(1041,56631359103055),(1042,8855473083358559150134),(1043,84122774151305),(1044,84122438606985),(1045,55531041619973),(1046,69827377741886),(1047,46733204037657),(1048,46732935602201),(1049,2576009637333004807194080471728132),(1050,391843406298685460),(1051,572024230469492798),(1052,9445872508401713119436),(1053,572017629976780822),(1054,69825297047574),(1055,15101321420),(1056,959353042293014660),(1057,34088551882774),(1058,99516071190662),(1059,84122774159492),(1060,10268893316),(1061,707149264271319181),(1062,29140413816857),(1063,76473450452694305189732505),(1064,8302007711854148894856),(1065,495453140528439366),(1066,119307280253012),(1067,119305065365528),(1068,68726724927508),(1069,119307280253024),(1070,119305065463832),(1071,990910679572979865),(1072,2039934),(1073,192970331111500),(1074,8302007711856162185237),(1075,140200551858348),(1076,119307280056404),(1077,722988418703555085364703068164),(1078,119307280056406),(1079,55528894341140),(1080,101553901355195060925857825),(1081,69827176415287),(1082,1148557008301686972),(1083,8412724170455587283040),(1084,46731727372293),(1085,1139529467276009620),(1086,30240126828564),(1087,1035897741673111607),(1088,96113661366432238636785710),(1090,117108257234996),(1091,84122639433780),(1092,468422192754098183),(1093,3320765255823988736044),(1094,2039894),(1095,983126),(1096,959370087072440467),(1097,959366236432547972),(1098,9187528004530670469273),(1099,3320765255824324354092),(1100,30225285519868054475153412),(1101,1085491219885859022),(1102,833250047327371304),(1103,15089679859869974413318),(1104,105015844151461),(1105,9445872508949925167261),(1106,8855464059666629992472),(1107,1139511872942481556),(1108,7010591510958125162646),(1109,101167217877140),(1110,9297843613625530097688),(1111,1013428677844189334),(1112,69825498669118),(1113,77380587521269540660576461),(1114,139103053660317),(1115,9445881507353825247385),(1116,140198202359836),(1117,3691421716),(1118,68727664812061),(1119,55528894308372),(1120,117107988676660),(1121,959350843269759108),(1122,117108257235078),(1123,572019278774345760),(1124,53198639728292136364343429),(1125,1318960),(1126,8523849820),(1127,69822679744544),(1128,69822679760934),(1129,707149264137011332),(1130,86321931657350),(1131,91812912316438),(1132,29138400387077),(1133,33854018585810625662386222),(1134,4685936918815998140457),(1135,46732935602205),(1136,2140029502323630850052),(1137,139100905971886),(1138,906210496653181138927253831743),(1139,468396903785209861),(1140,100615448477828),(1141,3691421732),(1142,3689754181594427990020),(1143,4612194984565888819236),(1144,69825498636358),(1145,47832917008403),(1146,34088551882790),(1147,4464575992129231691817),(1148,69825297104955),(1149,846777897163399315),(1150,3837377660034230853670),(1151,508962286787174438),(1152,1139511872942481541),(1153,69827377856604),(1154,69822679785510),(1155,53332018634781),(1156,572010485164728345),(1157,6510067737),(1158,11275214880),(1159,68727664943149),(1160,1450016),(1161,4686036011753440526385),(1162,141304224751712),(1164,114905475416096),(1165,2039910),(1166,131956697178221),(1167,184665178586136593),(1168,201764276387884),(1169,136901614182452),(1170,563017029805252677),(1171,98961750958101),(1172,71939646596761015184359593),(1173,382836208453320729),(1174,95669055627419),(1175,125350030385157),(1176,1031425481885720733),(1178,127558717317157),(1179,8254824468),(1182,68725986992148),(1183,563009334029361220),(1184,103915996954781),(1185,68726725247067),(1186,122060556427421),(1187,140202498285725),(1188,9335174030110970650836),(1189,468400752277233669),(1191,1475820599486753849348),(1192,104466222637213),(1194,13221142548),(1195,69825297104947),(1196,572008833883758630),(1199,436900846605959197),(1200,47833453879321),(1201,13221199957),(1202,247720521641435143),(1203,113263389155483),(1204,38387896282777701094899756),(1205,30240126844950),(1206,117656267792479),(1207,139103053717710),(1208,4169464113549619372064),(1209,1044961021926867077),(1210,16106463264),(1211,108312969494662),(1212,8117414157133615890579),(1213,62870636653085369849487502),(1214,8389361715),(1215,68725651185684),(1216,8560118009300698333224),(1217,72845455256526777146785932),(1218,139644487065687),(1219,86321730322579),(1220,117108525678739),(1221,4868332964280174423327107244474504),(1222,136901614051380),(1224,7674552683927042113669),(1225,8707908163810620702888),(1226,8117553784115428565140),(1228,33854018585804027250196524),(1229,68725987065885),(1233,2751725585),(1234,819734304602374193),(1235,7583563793),(1237,15905824860),(1238,69827377741879),(1239,572025878663061559),(1240,990910679572062229),(1241,68010194893611054185111712),(1242,3221463065),(1244,486445941139071012),(1245,2109620692289712716710386317246500),(1248,68725181227033),(1250,7674638264415596716168),(1251,572024230469492830),(1252,66497856833787026402869393),(1254,495453140528439334),(1255,69827377668125),(1256,38387490413869084560539692),(1257,572019281996062758),(1258,7969822201690503454853),(1259,4685981958661636407358),(1260,69827377872990),(1261,77380144799411771631329440),(1262,9445746394417134698656),(1263,77380144799408473029337248),(1264,68727664943205),(1265,7969822190145161576581),(1267,9335137994714465509540),(1268,140754468438109),(1269,846777897163235461),(1271,126451958226985),(1272,1153060609002873020),(1273,47833453633555),(1274,1080989263015518249),(1275,8191210148874247389329),(1277,4685981960860727042096),(1278,8191183131675536392342),(1279,17113595958),(1281,1139534415213011092),(1282,9445746394413442785373),(1283,68725181423645),(1284,972894627433619589),(1285,69827377872958),(1286,131949516365865),(1287,968391031027835033),(1288,131956697145449),(1289,1080990362527146085),(1290,824251651749724292),(1291,77380144799411771899838671),(1292,77078356133923176916386005),(1293,55528894382121),(1294,120960574455877),(1296,69825297080375),(1297,7583637536),(1299,508960090381459488),(1301,1076490610653593648),(1302,1787959290313760772),(1304,1837530776884428881),(1305,564567155771003225575670390932),(1306,144131132672245765),(1307,495452590638030889),(1308,3173083187703512612868),(1309,4648863265240792809516),(1310,34088551653395),(1312,1117018059497611305),(1313,572010485097168925),(1314,572010485097603104),(1315,77078356138423475257122964),(1316,1080994217999442092),(1318,508960089911697440),(1319,25389360799403214108672004),(1320,1026918033095172228),(1321,8523595835),(1322,1153060607123431581),(1323,6509953049),(1324,139103053717532),(1325,3837386691973973729321),(1326,990910679572979869),(1327,1139529467276206237),(1328,126455112474729),(1329,572019281996062790),(1330,69822679752751),(1331,247725470047715335),(1332,14831755284),(1336,62128916865049),(1337,69827377897573),(1339,8389361723),(1340,69827176046639),(1341,69825296998447),(1342,4132476041012858945552),(1343,37480832969667857997201457),(1344,1013430876867567764),(1345,1761406),(1346,3984965149810598518789),(1349,3099395315889445421062),(1350,1761334),(1351,4685941425713019543593),(1352,30239858483222),(1354,68726255484973),(1356,14942367147398458343440),(1357,103366240927781),(1358,468430992672219143),(1359,468430992873758767),(1361,486445941273698340),(1363,3837386691975785865248),(1364,1459212464192790532),(1366,486445941273698372),(1367,1513271053555212304),(1368,468429892825489444),(1369,2515249074903823188992562502352900),(1371,307042983687456031321362907180),(1373,544992186538844167),(1374,141304359002224),(1375,1783460090746355756),(1376,140754468700269),(1377,572024229395554336),(1378,68727664844845),(1379,8523309088),(1380,314473645795058552064851673120),(1383,25389360799404313821626372),(1384,122405252013124181435760646),(1386,68725651120160),(1387,3837377657284981891077),(1388,972895727079120967),(1389,15053115172981817532478),(1390,50583239794765),(1392,572024229395554366),(1393,69826370846779),(1394,9445872508948650041518),(1395,1148557009375109293),(1396,8892262985418631422092),(1397,1148557009375428796),(1398,33853944789827131569438764),(1399,32946549363266367393218604),(1400,222105241526313),(1402,1139527815861141661),(1403,69822209974304),(1404,1085497268072390852),(1405,38386863166017186210103340),(1408,999917878961037335),(1409,1026939476591673476),(1410,17046675548),(1411,1824027674583752780),(1412,1783495277937418316),(1413,69827243204646),(1414,563003286044188704),(1415,2039862),(1416,4612194982366664065072),(1417,1080987069898653895),(1418,563003284902903825),(1419,563003286043754525),(1420,9297978721614351212598),(1421,72845455265533976401526924),(1422,66498484090639526938181777),(1423,1153060609002741965),(1424,8892267488468502978700),(1426,959367887847800989),(1427,8412548563055132721192),(1428,3837386693622704234528),(1429,132503634845865),(1430,1468220762757849127),(1432,4706088535477877643381044008779910),(1433,56628540227631),(1434,7674638256168252850309),(1435,3020161041),(1437,1013431426489106636),(1438,123709890928846),(1439,33853944789819433645621292),(1440,727939573918184966781059522583),(1441,53332622876701),(1442,828762947890700311),(1443,68010157747887788702957702),(1444,572025879736934494),(1445,1139543212715417820),(1446,9335065929974743072916),(1447,1153060609002873052),(1448,86322065752196),(1449,8855464068462723014696),(1450,65288783476248604302254213),(1451,689131017068421252),(1453,972878684850626695),(1454,572019281996005438),(1455,7969822190145161560199),(1456,7969961814928219381908),(1457,3689691126247949647876),(1458,62870636653085369849487496),(1461,1085495068914524333),(1462,572025879736918108),(1463,55616491367525793297211525),(1464,12282159236),(1465,1035925232349929606),(1466,1031425481885589637),(1467,508966138433806372),(1468,563003285842878496),(1469,52232909922324),(1470,120960776315013),(1471,53327991848980),(1472,572010484829167645),(1475,1013430876733087897),(1478,8301967182757513920662),(1480,8302034753247350358097),(1481,1153061708514320574),(1482,1139540462392541341),(1486,6789163011584847675537),(1487,1139547610023633044),(1488,118761551667348),(1489,53330475032593),(1490,69827176546359),(1491,8302007727800557535380),(1492,1139543212447015076),(1494,69822679760918),(1495,69822679785494),(1497,972894630654156850),(1498,1139529467276009625),(1499,1139528917520195737),(1500,67076786413621),(1501,4160987161),(1503,15944596504596),(1504,1139534415481462938),(1505,8523276336),(1506,1148541614803345562),(1507,1153061706366836926),(1508,118761551700173),(1509,572004985123282969),(1510,508967238012370985),(1511,72845344589573134576918664),(1513,9999671349),(1514,1062977070777794597),(1515,6510067741),(1516,633902378027517763353822347440),(1517,68725986992196),(1518,990910129817165977),(1519,68010047175511386971357332),(1521,1148557009375502556),(1522,1148557009039925461),(1523,959367887847719065),(1525,1031423831812808851),(1526,68008866462291280396451976),(1528,30829748465705265861550086),(1530,846777347407683732),(1531,1031424932129874068),(1532,1148517422460141725),(1533,9408924944619749482641),(1534,8301958157414907936913),(1537,633901773564598946092073427101),(1538,8892371076208741654664),(1540,38386715538020300621275180),(1541,727940178971584252433408524294),(1542,1139540462862188701),(1543,1842018980395655174),(1544,84023517582450822507331602),(1545,1153060607593275566),(1546,69827377766429),(1550,16617114660564635238629881849370001412),(1552,563000534513369133),(1553,47832447205383),(1555,69825498636310),(1556,1121513418358431897),(1557,14832099453),(1558,959374482702590077),(1559,959367887847760005),(1560,828762948495548566),(1561,3006791),(1562,184665178586120209),(1563,9335065929424987136153),(1564,1116994424628510761),(1566,7584096273),(1567,125358017388679),(1568,572025879535558743),(1572,9445854489604955504793),(1573,594282856124500891624589729940),(1574,2292152472784079615701248995540996),(1575,7674633757517434462344),(1576,7674633757517434527889),(1577,1139534415078301844),(1578,9445746396616225054880),(1580,307037240588872628475169177628),(1581,8191210153272293834887),(1582,572010484829134927),(1583,824258248953725061),(1584,544996034964398118),(1585,5192910944804581875748044407046296),(1586,544994935452770340),(1587,68726255427661),(1588,34087612129297),(1591,1837521980522930254),(1592,5192923328738667914020240177209492),(1594,454892702778163205),(1595,391843405828882440),(1596,9445872508950931742893),(1599,51682885181459),(1602,4649011904371877331020),(1603,47832447107091),(1604,68727664713805),(1605,13503584176538181550119),(1609,51682885427225),(1610,84122774061188),(1611,131947905556497),(1613,1139540463197847709),(1614,77380144799411770892746909),(1615,508963937866604583),(1617,3020103697),(1618,69826371084375),(1619,8302034716959037333646),(1620,3763487110841554223108),(1621,38386900045993434027507756),(1622,1013429776953213073),(1623,123709689569425),(1624,53332622811168),(1625,76473044561290229835415580),(1626,30829305680793252013326340),(1627,8486529194685113376822),(1629,191870819483724),(1630,2271870064389685977445135959834656),(1631,136899398647832),(1633,885524789128048197636),(1634,161079661477892),(1635,30224768984008543076139012),(1637,17531416839961858464342022),(1639,9482765964655509372982),(1640,222105040134176),(1641,4058752127205888016406),(1643,29017651170518961356374044),(1644,8191327264457878585478),(1645,30225101070441715888963590),(1646,103915929854108),(1649,1783478785128718412),(1650,13503521126143398363185),(1651,1031424932129742981),(1652,8744770122914773704864),(1653,959367338091946117),(1654,391847256133115929),(1655,3763541157889266212870),(1656,7969822190145161552008),(1657,463904850171043881),(1659,572025879736934462),(1661,3837386668332997222408),(1662,4685972946511357853718),(1663,65289853400915678338285701),(1664,1071984270166507591),(1665,55616823422432118175875205),(1666,51682885427219),(1667,76774980719648479395299361),(1668,572010482681380889),(1669,1012666387416795292665098059782),(1670,855785096552431769),(1673,4685941425714160394281),(1675,3763500621640436334596),(1676,56630687752199),(1678,3763563672035219521540),(1679,1004372540053184550),(1681,8523849836),(1682,572017632325853239),(1683,572025879736934455),(1684,2576175538225075449395465706487852),(1685,34156176249234388490338350),(1686,2089231806845364757556692634509333),(1687,3959857188),(1688,8302003224201131196573),(1689,2109625644049131898388847865774084),(1690,140202765713462),(1691,468429889603969032),(1692,117110270566547),(1693,1013432522242138253),(1695,4464575992130506661895),(1696,8523726907),(1697,51682885640271),(1698,143617668984422448746939432964),(1699,508966138500743209),(1700,7583809577),(1703,1842020078028251140),(1704,8389492795),(1706,13429788191944442781740),(1707,7583809581),(1710,391843405828792327),(1711,1564704),(1713,4612235519711716900941),(1714,222109872152620),(1717,91813382119446),(1719,554003234286264358),(1720,4685981958661636603942),(1721,309514329703916443748513726508),(1722,240189082819664412155060797484),(1724,279253417023840293),(1726,468430992672546863),(1727,212944427136656475319624056836),(1728,55529028624425),(1729,69827377766485),(1732,391835709247488007),(1733,3837138962656105013265),(1735,807168341448905566681276162070),(1737,508963938873499696),(1739,62126567923729),(1740,98530332310453589293457414),(1746,5839118358),(1750,56630687481863),(1751,15089900570886466060292),(1756,1139543211976859805),(1757,85770363125788),(1758,123153758814262),(1762,53882311630898),(1764,572025878461669447),(1765,69827377684559),(1770,140197933531160),(1771,8389361755),(1772,8389353557),(1777,131953677287536),(1784,140203839586358),(1787,17531416866987303042596868),(1788,117270416693095596282044460),(1791,3689691126247949672454),(1794,1819524071734714400),(1795,222109871996960),(1796,549495784153169959),(1797,9408979012007419617437),(1800,3689740674640413638676),(1801,4685936904520669257750),(1804,98964502659124),(1806,2619680866042317520900),(1807,222105241460768),(1808,1148541615004565708),(1809,835638),(1814,1499262),(1815,1032246),(1817,7305658333200229924999),(1819,2089062),(1820,1032294),(1821,1139511323186667673),(1822,2089014),(1823,29140078370836),(1828,30831187487404843432730630),(1830,125352782102582),(1832,3763586205431351590988),(1833,1783494178157273166),(1834,1992356458997481521156),(1839,140203034198116)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751601 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4c4186885d0e31 0x1d8c0308097000e 0x18b45e58b0e8c5b 0x2b6a316c09700ea) (w 0xdb44788659094a 0xaf43a8882b082a 0x309c084810b0686 0x2bc03a862d014e)) (q (w 0x18b61528cca86db 0x1d4232cc33f068a 0x2ebc085810900a2 0x18430084ab0952) (w 0x29c03a82bd015e 0x1865ae891a80a3 0xd0c1b6809700a2 0xf5c2094051814e))) (q (q (w 0x42c08487511056 0x29c15e8051184e 0x218403a80af06da 0x73c4194051812e) (w 0x29e1a18cf2812f 0x2be21480fd09d5 0x30d21b6c1ad123d 0x38fc39c41ad835a)) (q (w 0x13ae083896a87af 0x1b8a353c4a90739 0x18d62098635181e 0x1e52360c9f516a5) (w 0xf468b4719941a 0x10a426980a5019e 0x1194252841311e2 0x1d460598954819f)))) (q (q (q (w 0x271a275c20109d5 0x13e420a479b8ba2 0x201a27cc00710fa 0x13e23d9c8090a6a) (w 0xd4412848338196 0x245e2ed87d69107 0x94248fc2b31389 0x29c3db493392a2)) (q (w 0x14cc55149398fa6 0x2536444864c9277 0x245c2ef893910c1 0x254e1a183629273) (w 0x17249cc9390f4d 0x24e43eb405d8362 0x256e0fb86b69273 0x219a49cc9390f29))) (q (q (w 0x150c286486786a2 0xb1e08082c692bb 0x263e182811b029d 0x1eda4cbcb810ef9) (w 0x2b4499499d9176 0x1842499c6170af6 0x13824cfc5790932 0x220416749a19c42)) (q (w 0x26de04b82ce9353 0x49a030c4a500c1 0x15409e49bd875a 0x5ae252816a937f) (w 0x222a4e1c33b19e5 0xef441c49cb857e 0x27b618f833493cb 0x51a4f2c9e50c21))))) (q (q (q (q (w 0x72c16749f58382 0x47e181811e93f3 0x2ada500c1b91a61 0x14d44fd4a1f84ae) (w 0x28a629c8cfa944b 0x222427c307109d 0x152c4a4400b8016 0xc76002831c8113)) (q (w 0x350a195c62f0655 0xcc447d4949879e 0xcc407b82da945f 0x14145be837e947f) (w 0x10dc20c83c10be2 0x141631d84890c22 0x8da525c0391bfd 0xe8c0054237836e))) (q (q (w 0x9fe06d827e8017 0x24ca195c3310655 0x17843ed49338666 0xcc407482da94d7) (w 0x29be1a88ae494db 0x127427183bd1959 0x186463484290e92 0xa7c19884850372)) (q (w 0x1f3c31d83430efa 0x1edc3ab8107184e 0x1d5e2528b5c877b 0x29d62ed88dd0fa5) (w 0x1d2402982a70461 0x3408c8b5b10a2 0x27540fa82dd01ba 0x1f3c134832f037a)))) (q (q (q (w 0x8042998a7510ba 0x176c04487d30fa2 0xc2c3db840d0c72 0x21842ef83bd0ec6) (w 0xfac5e640899272 0x1f3c24e81bd09ca 0x16143ab8b5d10ba 0xd0c2ed87d30a6e)) (q (w 0x2243ea83bd0ec6 0x24e443085df0f6e 0x18ec03087ce83eb 0xd0c04487d503ea) (w 0x1e5443085df0f6e 0x2264de85b880c3 0x1420edccc503b5 0x2f2c3d340518a5a))) (q (q (w 0x9a648a85f083eb 0xef63d388bb161d 0x41c61387230f9d 0x1d5e53689968e47) (w 0x9a248ac7630612 0x2184391891510ba 0x1441de8309161e 0xc34624426980c2)) (q (w 0x9a613487d6877b 0x1c8e2c585851951 0x217605689f70bf9 0x17ea48acc330b29) (w 0x219c3154939897e 0xc960b0832490cf 0x1d6a29bc5370459 0x28ca4cbc1a9035e)))))) (q (q (q (q (q (w 0x1a40a449bd8662 0x27de1fe84e293ab 0x1c12030c0610fad 0x1c1647980c9020e) (w 0x249e13489270ec5 0x19fc519c9870019 0x309c0da80fd1a06 0xc3405987cf0896)) (q (w 0x2184030892704d2 0x18ec02883bc94db 0x249e030892714da 0x21822c0c581161d) (w 0x18418487cf0eae 0x1d8a184c581124e 0x9a4028871b077a 0x184184863b124e))) (q (q (w 0x1db4062878680a3 0x2cac107824080c3 0x9a65fa832911c6 0x1f5a184c8e305b5) (w 0x32d4482405180a2 0x1c6e39a87948b03 0x1d5e3cc85390ff9 0x1e66028871b000d)) (q (w 0xf543118259126d 0x129421488f1007a 0xf47248634924f 0x129447889270852) (w 0x25644ad86288c6b 0xb5249bc4a511e2 0x14b40688415126a 0x12d4270495b800e)))) (q (q (q (w 0xd0c49b4a6d88fa 0x10442298b4e94eb 0x2a1e2b7850b06d6 0x2a1c544c62f0fb5) (w 0x1e6402880070a5a 0x257413286169527 0x142c1b5841108a6 0x1c29687990ade)) (q (w 0xcc430b426580a2 0x14b453a80cf0ef6 0x10442298515000e 0x15bc285836b00a2) (w 0x1c29687990bd2 0x9944c987cf00a2 0x15bc02880070a5a 0x1c5308a930f32))) (q (q (w 0x7cc4ae40cf80a2 0x33c31e8a8683e7 0x144003852d0f32 0x14b453a8634819f) (w 0x12ac3824265800e 0x324c0838e110c6b 0x1c06787188f33 0x14c440a40cf80a2)) (q (w 0x14c43e94a87901e 0x2a5e02880071527 0x1ff2550ca6b0fa2 0x29945e1487790ee) (w 0x87447980d3196a 0x1ef41a1890509f2 0x1eaa132c51504ca 0x1efa551c7a514ea))))) (q (q (q (q (w 0x2a8c13287fb14ea 0x8942f480070a5a 0x9960288aa1019e 0x6ca148c1b90521) (w 0xa7c60182710aee 0x34c2258cb5037a 0x23cc3b180b301a2 0x20cc48284f9043a)) (q (w 0x33c11287b70686 0x99431e84cb0a2a 0x1e9c0288aa10bd2 0x9963e88a970fa2) (w 0x13e62f488eb0f91 0x29d44788e1d0851 0x9c42c04833894a 0x1ef4606821d152f))) (q (q (w 0x104422988330f06 0x17a405f80d30196 0x89427c841512b6 0xdac4ae81c90a2a) (w 0x33c2f0856f0a16 0x13e602880070a5a 0x13e43da85e91545 0x1c29682650bc2)) (q (w 0x12341be44f980a2 0x142c0f584f90d42 0x1c296840d12ba 0x9942b780cf00a2) (w 0x1dd421f8932891b 0x32c2298be30f1e 0x142c1b584150822 0x15bc003852d04f6)))) (q (q (q (w 0x10fe0288907019e 0x4fc09c8035058d 0xb1e27680cb035e 0x10fe132843f0f9d) (w 0x1f24411822f18dd 0x10442298be3102a 0x12362468265082a 0x14b4246836b0a15)) (q (w 0x144132856f000e 0x199c0e482ce891b 0x10fc24687bd057a 0x173a21fc0cf04ca) (w 0x12361b482951232 0xcac22987790352 0x67c3d5862f0c26 0x14b4300843f0f6a))) (q (q (w 0x15bc2768051000e 0x67e06785af04ca 0x96420980a90829 0x23c44938429007a) (w 0x2a627684a5058e 0xdac16a81c913cd 0x109a12cc0cf082a 0x2a43e742c78a2e)) (q (w 0x9f465a432b85c6 0xd0c48286290a36 0x23c4054883d007a 0x33c1128007094a) (w 0x8740ac40a980a2 0x2a43de8343057a 0x96405f80d30656 0x99427680cf044a))))))) (q (q (q (q (q (q (w 0x1a82054c7a7033e 0x96422581598922 0x2a63d380a904ca 0x67e53585e5150d) (w 0x4f42518d5d1951 0x6bc649810712c2 0x2d8a12cc0b90192 0xe412c83a90a62)) (q (w 0x41c4b0813d09b6 0x6c00380b9035e 0x1db212cc4130822 0xa2a132c76b0a62) (w 0x6c424e875300de 0x17341f584db09a6 0xc1c18482b10b46 0x104c059825904ca))) (q (q (w 0x18bc43b8cb70766 0x14b40cf8a6b150e 0x2a40678051000e 0x14b453a87b6833f) (w 0x324a12cc051000e 0x9643e7428b8c6a 0xdc212cc19f0bd2 0x23c426c8a4b079a)) (q (w 0x13540808461027e 0x12940d784150272 0x1bb429887848657 0x2e0419582651c76) (w 0xdc6028800710ee 0x18406285310e15 0x8d407d80b304ca 0x229c45582dd04d2)))) (q (q (q (w 0x180417e83710166 0x67c05480cf0a5a 0x186028800704b2 0x2e0428d82890f0d) (w 0x256413280fd11e2 0x32dc1a186ff184e 0x96443b84a500c2 0x17b42068423033e)) (q (w 0x2a40678051000e 0x3ee0f4866680c3 0x18605480cf00c2 0x17a40cfca930fa1) (w 0x1eda11ac051000e 0x93c2cf89290e52 0x1c12cc2c90a5a 0x114c63c8235019e))) (q (q (w 0x18f405480510826 0xa2a134c76300c2 0x58e24881630686 0x18f40b18c7904b1) (w 0x1c0678a6b0a2a 0x1841348051046a 0x1c0cf87630152 0xe442e6416380a2)) (q (w 0xac42cf8c051252 0x31e41648235849e 0x18f4296842314d2 0x58c054830700c2) (w 0x93e0288007019e 0x2cc184824d0469 0x58c183819f049e 0x144003852d0846))))) (q (q (q (q (w 0x18431e80a9019e 0x18606780a901f6 0x1a054ca130f65 0x3ee03080511422) (w 0x1eba0b1c5e90ff9 0x1f5211ac7b10a6a 0x14d43e9424f80c2 0x17a4127c24f04b3)) (q (w 0x1ffa134c051000e 0x1eda144c7fd0a6a 0x33c2b581c910fa 0x1e9c07d841506d6) (w 0x91c66d428b84d2 0x11541ba841086e3 0xdc41bac7130732 0x8bc36b86eb1772))) (q (q (w 0x1edc53a82bd043a 0x14b430080bf01a6 0x13b40678225000e 0x1454028826901f6) (w 0xa2e3d387cf0516 0x31bc2088935059d 0xaf4003852d1046 0xd0c252808e8723)) (q (w 0xe443758bb906ea 0xdc432586d70d46 0x22ec05f80d3045e 0xa2415e821d09da) (w 0x9a41458235104a 0x89402880070c02 0x23e07d8061019e 0xb5211ac2590fa9)))) (q (q (q (w 0x10541b5856b0392 0x160212cc0fb019e 0x1dd410e84910522 0x23c112832306b6) (w 0x33c13d851504d2 0x144003852d01f6 0x34c05f80cb0166 0x2a5c0d9428984b2)) (q (w 0x112c14f87db09ea 0x89414487b7043a 0x9ec28a808f0996 0x9a44ad852d019e) (w 0x34c05f80b301f6 0x1784028800704b2 0x14d43ea408f8f4e 0x1c047823484b3))) (q (q (w 0x232030c05100c2 0x33c07d806112aa 0x9a60598136811f 0xd0c19888b900f9) (w 0x25841e9870505be 0x7a428a8c93018a 0x3ec03080b304d2 0x1f63b1808f019e)) (q (w 0x1f45f583070d11 0x33c02880070a5a 0x1c127806101f6 0x40409c406180a2) (w 0xb540ec873680fb 0x414214408f90de 0x33e52c8614818b 0x12242738bc91071)))))) (q (q (q (q (q (w 0x2f2453683a481f7 0x832127c4e718aa 0x17a43db420d806e 0x9ee071887a84d3) (w 0x2bda144c73f0c21 0x18bc402428b852e 0x1843e542918c7a 0xc8e2448614853f)) (q (w 0xd6e03b80f5030d 0xb042148d1d0855 0x63c657809a86eb 0xe460c0818f82be) (w 0x6721ccc1cf0ca9 0x27a1d9c4bd010a 0x10fe042819d07c2 0x112e12d82550b75))) (q (q (w 0x3592143c28704a1 0x7ac4b94455854a 0x1dc0dc818e83d7 0x13e61a2808e831f) (w 0x11561b1845506d1 0x113625485f90899 0xb4228bc0651c65 0x34044b0456b857e)) (q (w 0x35ac083883b0b06 0x38c4bc4581820e 0xb5412a836881c7 0xa4c496819a8b3f) (w 0x29d21f1c3e307c2 0x173630d86450a8e 0x42c178803f0859 0x2ebc5a089048c6b)))) (q (q (q (w 0x1a2624b85968ccf 0x304a375c5e90ef5 0xddc1d246ed86a6 0xe942ba86108e0b) (w 0x1c4e08289be8e17 0x125c4a247298182 0x7d60fa82688e7f 0x1d4e0e881cb1839)) (q (w 0xda23d9c53d0fa1 0x125c34048259c0a 0x1d4e15e87528d03 0xa4a0fac1f514d5) (w 0x84c157808306b2 0x20ce0db85110b4e 0x32d243dc3210669 0x241408582a90536))) (q (q (w 0x107a483cbaf1786 0x12a421443b98772 0x1abc3528666924f 0x7d60fa87628ccf) (w 0xb3c53282270415 0xaf432586a306c2 0x35a352c9050686 0xb3a494c6470cd6)) (q (w 0x1b92496c9290032 0x32c426c8a4307da 0x309a49ac1a908aa 0x6dc28849459caa) (w 0x25ce72a842892b7 0x18a40fb86b711e1 0x25e61a184a511a2 0xd261a481f911e9))))) (q (q (q (q (w 0x351a419c4971065 0x1844273855507d6 0x279e05d8654937f 0x2672509c0810135) (w 0x314c0fa4a4b8166 0x292e3d385e91496 0x22ec1678019120d 0x241e5d78109057a)) (q (w 0x29a640287ff0a2a 0x1ef2533c10b14cd 0x17a452587ab14d2 0x3154366889a9497) (w 0x18f421c848909ce 0x7d4525889b837a 0x26e64dc8a1a94d3 0x22fc39980b31439))) (q (q (w 0x1ccc4d882d4943b 0x19341ba49b183a2 0xb54160801b1112 0xdd60e88a1b0e66) (w 0x22ec16780190d49 0x2ebc479810b057a 0x17a43de85150686 0x7d2326ca69100a)) (q (w 0x292c32687ab1136 0xdd2352c29f0c9b 0x125c63843758a7e 0x27946274a4b81d6) (w 0x1e4c3a3806f12b6 0x1bac07584970bd2 0x145448384af126a 0x29a625284cb0c8a)))) (q (q (q (w 0x1f0c15e82290ccd 0x292c19985e904e2 0xcce4048a530a2a 0xd8c1a185e90f85) (w 0x29a419987890352 0xcce2658645094a 0x102458985a90a55 0x1bc4ad8c4f0772)) (q (w 0x1e4c3a38545002e 0x1bac07584970bd2 0x145448384af126a 0x1f0a00bc4a50996) (w 0x1e7c2a285e914ea 0x251200bc333002e 0x8cc116894b006e 0xcce154854105aa))) (q (q (w 0x2a2a1dcc8950be1 0x171a204c2d50582 0x15bc2a6896f0b42 0x80417845a997c6) (w 0x150c0f945c7857a 0x4141eb41f38ade 0xf5e06181390186 0x10fc0ca844f0339)) (q (w 0x2aa426b443f8106 0x342c2c186d70c56 0x74c27e8d19146e 0x13a4298820118ca) (w 0xd461a88b92889f 0xee226bc3591825 0x28721dcc43b0616 0x131c2cd46678912)))))))) (q (q (q (q (q (q (q (w 0x1f6c24489388daf 0x10e4366870a8dd7 0x166c128470b8912 0x12ce2598bc50642) (w 0x2c7c43a8289074a 0x1c2e244870b0eea 0x122414484b310e9 0x12ce3ed8b1f074a)) (q (w 0x107a26bc4d70c55 0xfa40bc8395187e 0x159c609828f13da 0xa2425d85e10c56) (w 0xe7c24488750b42 0xa3e21187db07f6 0x1f6a1cac489170d 0xa3e244828f1272))) (q (q (w 0x185419085770669 0xfa624484511696 0x1d743b581d116ed 0x2e1c5da887a8ed7) (w 0x10e42448875178a 0x2f1c5c389ec912b 0x10e462a84dd0386 0x10e445b49078976)) (q (w 0x107a45bc48913ca 0x18aa49ac8bb0166 0x16b666e89ed0b5a 0x220e5c986d71105) (w 0x1f4449ccd810f29 0xec42048a1a928b 0x74469f88f718ca 0x25141af879500c2)))) (q (q (q (w 0x178450d879c86bf 0x19523cec2bd1cbe 0xb0400d8af11112 0x286c39982d5057e) (w 0x27fa444c53f03a2 0x29ba1afc35f0f3a 0x160c3cec62b0b36 0x1e5451b87a7010e)) (q (w 0xd441d24945963e 0x17ec2cd848115ca 0x2c7c3d78351810e 0x25164a285e113cb) (w 0x2c7c4a283510f59 0x1e76043879c928b 0xe943db834f0649 0x168c2d08ae511c6))) (q (q (w 0x251458f87a70f3a 0x8a4665432586be 0x6c05b8972869f 0x31941d888bf1516) (w 0x1e540e888f71a7e 0xd7e03087db094a 0x1f4c0fa813106e9 0xc9449c835f0f2a)) (q (w 0xd7e3e887cf0596 0x387a1bac46909b5 0xf1a3ceca430dca 0x1e721e3c0f10376) (w 0x32c447bc4d918ba 0x1294529877d0352 0x1e543d387db14aa 0xc963e7835f064a))))) (q (q (q (q (w 0x74430885551371 0x24e624b8dba86bf 0x1b5e5c986d714dd 0x25ba1a8cb1f06a1) (w 0x89c63046d78dae 0xe2a49dc93b128b 0x148413e83d5122a 0x18a44ab82ed11e2)) (q (w 0x129461383430216 0x287c1668c64922b 0x25ca166c369011e 0x1f456849b99296) (w 0x294c70f80c50182 0x18844a289ba93ff 0x13a41b48363067e 0x25164ff84a90956))) (q (q (w 0x299c6828347136d 0x23e404b49b7857a 0x34144db82cf14ce 0x9ac03f4097857a) (w 0xc840ca407f813a 0x6a46af8b9284d7 0x125c3d1896f0eee 0xf5c0dd87748643)) (q (w 0xf9c3c7875900fe 0xfac2e583a50b42 0x136c14a8297054e 0x270c5c943d786d2) (w 0x1e3c4b787871272 0x6a41eb43e7892e 0x15bc0f9832107ce 0xb2c2498481092e)))) (q (q (q (w 0x15bc3098b4f08a6 0x27b408d826a83e7 0x25c15c877b066a 0x2144f882cb00fe) (w 0x1ddc4b7875b0b3a 0xfac0d081a90362 0x129448484d309aa 0x125c229860103e6)) (q (w 0x2f620f9cb4f0926 0xda41b182950676 0x15bc3da83a50b42 0xc862d288e284d7) (w 0xda414a89190b95 0x15bc13583a50642 0x7cc249848108a6 0x1b5c3bc426b969e))) (q (q (w 0xc8624b81a90f1e 0x15bc190826b0c25 0x1fa135c1f3169e 0x238c04583ff0566) (w 0x6c43bc896f0b3a 0x180436f81a10352 0x27c4249849708a6 0xc945a781f304d6)) (q (w 0x22e159825080ff 0x24ea03fc07f0f9d 0x18aa0f9ca250b0a 0x6c4a6426b8b56) (w 0xb5416084290266 0x25c39981d11436 0x25e52587768037 0xaa440488890f61)))))) (q (q (q (q (q (w 0xcd61b48795064b 0x116437282a104dd 0x1e8c3bb82a507da 0x32c44ba8a550f3e) (w 0xda41b184d509b2 0x225a137c07f066a 0x179441c8793074e 0xcd63cf87a3054a)) (q (w 0x15542c1893b1021 0x206c308862b0bc2 0x127c19a82a91012 0xcec137849d0946) (w 0x9be03f836906c6 0xcd6404835f0f61 0x107c1afc0eb0ef9 0xf5e136857d0782))) (q (q (w 0x7d43af876b0ed9 0xcd4308855507ae 0x29543be43358d82 0x6bc0d48795066a) (w 0x1e4a137c07f04de 0xfc42f2888b067a 0x9d43cf87a3054a 0xe9413588e2866b)) (q (w 0xcd415483251036 0xcec24e84a3093e 0xda41b184d509b6 0x160c51b878684d7) (w 0xd8419d862b0bc2 0x1e242638dbb0552 0x25bc3bb87850f1e 0x1204249826b0352)))) (q (q (q (w 0x1fc1378453092e 0x16cc65286e484d7 0x1e22137c36908aa 0x1e7c192879d14aa) (w 0x13646588c5d04de 0x9be2528a5306d2 0x1e2400d8a550f61 0x6c3e843259012)) (q (w 0x1e5413784a50f4e 0xf1c3a143358d82 0xcd452a877b0eb6 0x1e5419282a91786) (w 0x9bc0d781a90362 0x1fc360826b094a 0x1b94150836284d7 0x179424f83f10f26))) (q (q (w 0x94c0d484d509b6 0x25bc2be87770796 0x18541e28453092e 0x1352137c79f0c26) (w 0x25c3ae432593d2 0xc940d081af0352 0x25e211826f0f2e 0x1f0c6af844f0da9)) (q (w 0x18542aa84531bc6 0x184404881b0c26 0x9be04b8a23012e 0xcd63b78a4b0f11) (w 0x15f404283eb04c5 0xf142ce896f1a8e 0xcd430986150aaa 0x6840d781a90362))))) (q (q (q (q (w 0x25c360860104de 0x25c2528324812f 0x25c0d480ce812f 0x24a204bc07f04d6) (w 0x299c2758201190e 0x80445d88e7057a 0x98e6828928819f 0xaf431a8399059d)) (q (w 0x1f52135c2a11a0a 0x317454c407f80fe 0xd8c26c8cb11aca 0x12941b4829d054e) (w 0xc96486807e84df 0x9ac19ac2bd13f1 0x160c043862a84d7 0x18442aa85790b6e))) (q (q (w 0x24e415487db0733 0x15041b0833b04d6 0x125c1cc43c58552 0xcec1e287b50ef2) (w 0xe66154854106c2 0x18ac3c784970c21 0x2f342dd85830aaa 0x6a41cc849d09a2)) (q (w 0xaa42a083610676 0x321c0098cc28733 0x28a468c822d078b 0x36ec2f087870402) (w 0x6a41cc8a550f1e 0x150415481af0362 0x28946aa85b88733 0x1ad43928e230b0a)))) (q (q (q (w 0x13b430083330396 0xd145e184a514a6 0x15041b080970732 0xc940d787950552) (w 0x35c20e5c7a700fe 0x17a417d878703ee 0x29543bd82ff0236 0x12941b0833b0396)) (q (w 0x150404b83991786 0xc940d487950552 0x2bc3b641cb80fe 0x1d8452a81f5062a) (w 0x12945e181cb0eb6 0x1e5415485410732 0x1fc19281af0352 0x28ea03fc0970bda))) (q (q (w 0x1fc3e740978502 0x72e5608a2480ff 0xda41b182a50541 0xc561f883748503) (w 0xa0a192c829087d 0x11e2199c49701ee 0xf5e55883999976 0x74450d84090e65)) (q (w 0x102615f8a1a87cf 0x2e52227c063028d 0x2aca2d2c4971896 0x353c09c813d00aa) (w 0x16ae02c8a3480ab 0x161c2e5c38510a5 0x1b0607b89bc8c57 0x1b0236acc5d09b1))))))) (q (q (q (q (q (q (w 0x20462d46c1892e 0x32c452988f68daf 0x2a2403f46df8352 0x1e5436f87258996) (w 0x1e540d48a230faa 0x8cc01b89b88e67 0x1dae0e888bf11fa 0xf1e3a183c70ef5)) (q (w 0x135426981b114f9 0x1dde03086010732 0xe923c9c5af0e66 0x1aa410643ff87fe) (w 0x73469b8731045a 0x83643989690b2a 0x8b405581d31bed 0x83427485210bae))) (q (q (w 0x109c01e835d0036 0x6e1a288730852 0x17e44588ca504de 0x1fc3c98a8914a6) (w 0x16bc3ca853f0996 0x1744274896883a7 0xebc27e820d839a 0x140a3c9c3b51562)) (q (w 0xeb41d484fd041a 0x74c544879309a6 0x1fc2d787950a7e 0xcc401441d38996) (w 0x24543b5877d0f4e 0x114c23c870315e2 0x14fc030860109a6 0xe5c2d781310f2a)))) (q (q (q (w 0x1b540d08a530736 0x132c03f862f0fb6 0x1f6c62e81d30e66 0x132c03f862f03a6) (w 0x1e9c141877c8053 0xf41f381d38f52 0x14fc03084270852 0x134c22984d90342)) (q (w 0xa0e19987b0841b 0xebc6a3872d0f12 0x134c10681a1076a 0xf9a106c53f09b2) (w 0x23fc0e88233006e 0x1840e982a900c2 0x1f541fa859314b2 0x17b4322820d0a7e))) (q (q (w 0x1ccc01484cb00fe 0x1cb414141d38f2a 0xeb41d487890342 0x8340e983f11962) (w 0x191439987950a7e 0x132c03f85ed0052 0xa425287248053 0x74e3ca81a912ea)) (q (w 0x34aa106c4a51511 0x351c47f8c9f0812 0x1b9415083608507 0xf1e1e387788813) (w 0x10241e383330f4d 0xaa46a3855b0506 0x136c0d081b10faa 0x128c03086010732))))) (q (q (q (q (w 0x8342f68645093e 0x1fc29f802903a6 0x351a0e9c7950996 0x74c3ea83c78ab2) (w 0x1e5429f8029041a 0x25d20e9c4cb00fe 0x132c03f8795041a 0xa601481d309a2)) (q (w 0x350c02ac0550739 0x13643ba84590b56 0x6a436f8cb109aa 0x136c1b683f883a7) (w 0xe7402a86f11a9e 0x26140e940558d7a 0x132c03f86010c5e 0x1520e9c0290f2a))) (q (q (w 0x32c43b785ab1a86 0x135426c84591446 0x1521fcc1a90c02 0x288a204c76f0b56) (w 0x6a430084090352 0xfe61fc849f0946 0x74c1fc83150fa9 0x74e01487950352)) (q (w 0xfe626a887109a5 0x10262d781d30eed 0xf9a36fc0290ec5 0xa9c6c543e780c2) (w 0x99c0c381b70eb2 0xcc407b82df0392 0x9bc3c783e70f6a 0x14fc26a84530dbe)))) (q (q (q (w 0x109c214803d03a6 0x16bc265807f0c5e 0x6c65242678f2a 0x1dd452985f91162) (w 0x14fc2048267035e 0x18bc2d780290f2a 0x172a00dc4cb00fe 0x1b040fa876d0b1e)) (q (w 0x6840d787750eb6 0x1e5429f801b04ce 0x1fc31781d30052 0xea4396401b8996) (w 0x1b04269875f075a 0x6bc3ba875b0f26 0x6c1cb8cb10342 0x74c01487950a7e))) (q (q (w 0x132c03f862f0b5e 0x4fc53f8a848037 0x14fc02a805915ae 0x74457a87b480ab) (w 0xea428142678392 0xf5c1cbc4db075a 0x1e3c0d7805504ce 0x1294251849f0eea)) (q (w 0x18042d7862f0036 0x14fc265807f00c2 0x6e0e980290f2a 0x1dbc21481071be1) (w 0x17b400d86450052 0x3752133c4cb00fe 0x1d6c199875f1b02 0x99c51181a1035e)))))) (q (q (q (q (q (w 0x19143ca81d30052 0x132c03f85ed0036 0xea61f883c684cf 0x1563b781af00a9) (w 0x6c25180291446 0x1804133849f0f2a 0xa0c199875e878f 0x6840d784d10eb6)) (q (w 0x14fc3008055078e 0x19143ca81d30052 0x132c03f85ed0036 0x156133849f0946) (w 0x7240e88af50f61 0x99c558839684cf 0xea43c4876f035e 0xa40e9801b00aa))) (q (q (w 0x6e3e887950a7e 0xda2014c4a50da9 0xf46774055853a 0x175a0e9c4270852) (w 0x116426a42678156 0x2af403f4283893e 0x9bc3ed429d8996 0x9be486829d0f2a)) (q (w 0xc9214ec8470339 0xacc08d8989015a 0x3ac4ad87b7049a 0x1df43a48915092e) (w 0x6a40d084230fb6 0x1fc317826f0362 0xd2a192c7d50996 0x1c84135856d048e)))) (q (q (q (w 0x1bec38087a70d86 0xd8430b84790662 0x134c6a38555076a 0xaa40d480610c02) (w 0x38c043829c848f 0x26e214ec60f0af2 0xc5c168800d0066 0x9ac424834b1312)) (q (w 0x185c19883610f4e 0x28c44c886cb053a 0x20c1ac824707d6 0x6843a4895b04e2) (w 0x186c15481af0362 0x17b426585af0c8a 0x154a123c0eb09da 0x1c142bc850b0bc2))) (q (q (w 0x3f40ce84c7010e 0x111404183590852 0x3ac3a4824712b6 0x6c40d481a10efa) (w 0x1fc2f685af0c8a 0x9bc3ca83250996 0x9bc0d48a590036 0x91e0d78762810f)) (q (w 0x9bc0d780870ec5 0x154c1988992810f 0x155412685e1172a 0x1f543a48d4712b6) (w 0x1df424b80eb0f2a 0x1fc2f6820d0c8a 0x6c40d4801b0996 0x6e137808709a2))))) (q (q (q (q (w 0x7d43af80cf0ed9 0x17945ca87610662 0x18bc3b78d470aaa 0x6c3ae875b0eea) (w 0x6a404384a509a2 0x1fc030826f035e 0x2454134401b8996 0x18bc2d78a610fb6)) (q (w 0x1c6400d84cb00fe 0x5a445d401b8036 0x135422c8a3080ff 0xcf4470408789b2) (w 0xd8c00c827504aa 0xaf445d82cf06d2 0x33e68282bd0c6a 0x2c7c106c45d0f4d))) (q (q (w 0x135422980cf0fb6 0x9be183830884d7 0x24a2135ca8904d5 0x22ec16780190352) (w 0xa7609882bd00c2 0xaf431a826b1a0a 0x2c7c190820c862f 0x9ac54483170fb6)) (q (w 0x3ac6288510841b 0x16bc48a820c84d7 0xa8a18bce2f041b 0xc861b4836304ea) (w 0x2cdc55743259486 0x19d433c86ab0dea 0x175c28e89688667 0x43405280ab0b3e)))) (q (q (q (w 0x109c1a2803d0666 0x17e44588ca50852 0x4c452983250732 0x135426c86d50b5e) (w 0xa8c1b4410d9962 0x1e9c078830904e2 0x32c436a85af1486 0x294c112889d09b2)) (q (w 0x8343008061021a 0x22a2151c3170036 0x10a419d877b01fa 0x1e9c4588a3f0612) (w 0x227415187a90732 0x1b5426a8cb1021a 0x6c11280610c02 0x2e72086c317041a))) (q (q (w 0x46c3a4877d01d6 0x6a40d887b70606 0x6c106810d0547 0x1d24135877c821b) (w 0x1bc627826e841b 0xa02135c7490f4e 0x1f541f6826f8dca 0xc5e65884d90506)) (q (w 0x1f541fa859304d5 0x18406783170f52 0x13641f5810d0036 0xc0c03789f4819f) (w 0x3f43db87490efa 0x1f541fa835f0852 0x46c5ce426b89b2 0xc963db87490606))))))))) (q (q (q (q (q (q (q (q (w 0x2cc199c9cb05a1 0xd8c13a82a5064a 0x221c192434b86d2 0x1f541f683f50696) (w 0x32c4067826b0506 0x43400d806109b2 0x22ec31a892c819f 0x1a0419887a7057a)) (q (w 0x341403087490efa 0x22ec3d4426b8262 0x6a40d8826b0166 0x33c0d0810d00c2) (w 0x43600d80cf0546 0x9ae5f189150fb5 0x114c18b83258b5e 0xc5e0d4810d09aa))) (q (q (w 0x325c3a481c10419 0xfac229877d064a 0xd2e00d84d909aa 0x2f8c2ce82bb0b51) (w 0x6c448a87db1512 0xd2c00d86010b5e 0x145a1afc10d062e 0x9fc00681190422)) (q (w 0x2641f083df00ee 0x256c04182af1316 0x3ac106874900de 0xd7c52c81b10efa) (w 0x132c18b834b0342 0x24ca04cc10d0036 0x33a086c11b1862 0x26600d80990546)))) (q (q (q (w 0xe9439f887b08a1 0xa241b1833b1726 0xb2c3178b1f15d6 0x18bc229848c819f) (w 0x1aaa18bc56f17c6 0x153418b434b867a 0x6a4344878686bf 0xea61838a3e872f)) (q (w 0x18bc2f0859b072d 0xf1e07e88d6872f 0x95435a43e18526 0xb3c1ce8341067a) (w 0xaf41b4846906c6 0x192c354831c87cf 0x87412487270e62 0xf5c27e81d909d2))) (q (q (w 0x1f441cc83af076a 0x1f541cc83b50b6a 0x18430080cf07ce 0x129424e801b044a) (w 0x114c04c849f0946 0xf840ce421d89b6 0xe94288808506b2 0x1cfc2c182950e92)) (q (w 0x1df42da85bb01d6 0x30f41d383b50b26 0xd7c1f387d50732 0x180426d8453043a) (w 0x128c24e801b00c2 0x87615e8099093e 0xd8c19d8b930749 0x33c240862f163e))))) (q (q (q (q (w 0x9ba067c099093a 0x87406787d507e2 0x33e04c849f0946 0x1c4412582290fa1) (w 0x10ac19e851f0bae 0xa740848c8711e6 0x346424f84a50c02 0x127406783971666)) (q (w 0x2f8a084c2bd0132 0x33c0d4810914b2 0x6741e383e28213 0xd6404182af1316) (w 0x834288806f049a 0x1df424b80eb0e92 0x6840d481b10212 0x6c26582bd019e))) (q (q (w 0x291a067c099093a 0x1843d38887060e 0x1df418a826e8213 0x1f543d38307147e) (w 0x128c24e801b0212 0x4260678099093e 0x1e9c106c3a90ef9 0x6c06781090352)) (q (w 0x38f404c84a50fb6 0x26604c84a50fb6 0x33e2da83b50731 0x10b41e684591565) (w 0x42626c84d51962 0x42467183f306e9 0x193c325865f00be 0x297a084c011016a)))) (q (q (q (w 0x2643b1421d8886 0x17fc704842a8493 0x32d432a8429093e 0x2dc1a0833d1aba) (w 0x33b409e82f1018e 0x1804124810716fe 0xaf430d801b044a 0xda2125c099048e)) (q (w 0x341426c894f0126 0x180408440938022 0xa7609e801b044a 0x11ba18ec6890ef1) (w 0x166c5c9831d12de 0x8743c4431d8c5e 0x28f419d831d0f62 0x17b4211829d149e))) (q (q (w 0x24c24e80110996 0x41c5bf813d1aba 0x89404c824b0492 0x22e214ec0610036) (w 0x33c26d431d8a42 0x1e9c10e831d189a 0x4245278c870856 0x128c24f829d187a)) (q (w 0x4f46ae80110126 0x1804124810716fe 0x132c2f680610846 0x92c04c801b044a) (w 0x1d7c10e875a8127 0x92c04981af0352 0x26426585ed0846 0x33e37f87da8127)))))) (q (q (q (q (q (w 0xc22049c0930492 0xbec45482151126 0x23a2084cceb05fa 0x33ac17e81090c06) (w 0x87630188928213 0x1eda125c2fd147d 0x15c1db429d8126 0x30c141813f14fa)) (q (w 0x179414e4309870a 0x15342b785c8863b 0x175c14a82cd0fa2 0xd142c1851d06d2) (w 0x1f6c52988b1194a 0x3164224810507d6 0x32c421481010612 0x1804030838509b2))) (q (q (w 0x1f54124801b09aa 0xb4436588808613 0x21c2d9829b1216 0x21e26c83690186) (w 0x316422489c70fb5 0x208c2138309010e 0x136465880610c02 0xc743d3824909aa)) (q (w 0x261404c81f50fa6 0xba44854087863a 0x2854120409985fa 0x14c32285c10b86) (w 0x39409f86150c2e 0x33ac04c8bf50166 0xa7426585ed05fa 0x1354214845301fa)))) (q (q (q (w 0x21c124801b063a 0x155454d8c648483 0x2b4301429d8c2e 0xb6407281e3001a) (w 0x33ac5b8809917ea 0x129418e87c905fa 0x924049801b0482 0x542814087810e)) (q (w 0x6bc04340158026 0xc5c0cf40878492 0x24e2f080870a5a 0x21a04cc235010d) (w 0x178404c42419422 0x245465b40938126 0x92629a8515150e 0x135422983250f6d))) (q (q (w 0x9640438249130a 0x1f6a124c093010e 0x21c29682bd12f2 0x21c0cf82598f6e) (w 0x245440a42e98126 0x23ac3db43098f82 0x15bc184895d0392 0x16bc124809305d2)) (q (w 0x1ed453a87ae85d3 0x21c29682e90f4a 0x962124c2490126 0x1e9c12480990126) (w 0x67c42787628127 0x92604385150036 0x92212cc62f06a1 0x1edc0498259019e))))) (q (q (q (q (w 0x178431789e4819f 0x16bc18442498596 0x14b453a87da84b3 0x24c1248259010e) (w 0x1a1a067c7b7019e 0x1d8c1838beb0ad2 0x1bfc53542498a5a 0x90404c81eb0492)) (q (w 0x1edc043852d0036 0x9aa049c093019e 0x6a42d7877d092e 0x33e0438093033e) (w 0x33c0d782a30ec1 0x29aa067c0930036 0x14b43d382bd12f2 0x90606787b7010e))) (q (q (w 0x1d8426585ed0b99 0x1d6c2f08a550eea 0x6a40678241041a 0x33e049801b035e) (w 0x1e9a106c8330e91 0x3ac10687db002e 0x28440f582490efa 0x68429682250bda)) (q (w 0x6bc11a81b10352 0x6c04380cf0126 0x22940f58248802f 0x6bc11a801703ea) (w 0x14b400d8093019e 0xb1c6524017810e 0x33e0cf80868127 0x29ec52980931979)))) (q (q (q (w 0x6a401487d306d2 0x8363ed84a50b5e 0x8343be84970219 0x5c06785e50606) (w 0x26a2086c0870036 0x1b2c2e482550b06 0xfac14a8a7b1aca 0xda41b1839d0dca)) (q (w 0xa0c01484d91962 0x1f4a106c4a50352 0x13646588c590126 0x91c252802909aa) (w 0x4342f287db041a 0x14b403086010f4e 0x33c2b78017010e 0x2cac107823a8127))) (q (q (w 0x7a404a832911c6 0x6c067809305fa 0x17a400b80870a5a 0x414663401b802e) (w 0x4e42cf82d50582 0x4fa043c0c305a2 0x30c043809391b2 0x17a400d8098810f)) (q (w 0x199c3e84017802e 0x1f3a00dc7a70f2a 0x6841b14099802e 0x43624486a0819f) (w 0x2bc4060807d0ca9 0x6941b18369067e 0x264530801a80fb 0x6e04c84890d42))))))) (q (q (q (q (q (q (w 0x26400d83950ec5 0x6941388944841b 0x1f4c3e8877d0592 0x12243ca820d0dd6) (w 0x26400d863d14aa 0x26424486a114c2 0xaa446589be8037 0x1e543ea87630872)) (q (w 0x38ba106c4890e32 0x1e9c15484eb0396 0x6c10687950faa 0x1d8a0e5c0990912) (w 0x1df41548395136a 0x72c52a87950faa 0x7f20e5c0990036 0x298c2928ca51a82))) (q (q (w 0x16140f9855b0ab2 0x1f543e887db09d2 0x18c400d87190f2a 0x8ca0f9c0990396) (w 0x96c1fb83690122 0x252435f81270de6 0x32945128bcd075a 0x1f543ed85850552)) (q (w 0x18c40f984ed0f2a 0x1c6400b86010396 0x6e3e980990036 0x35943798d9707ed) (w 0x156c2ac86e50d7e 0x35f2048c5b70b72 0xb0432541278baa 0x187c10485d70d46)))) (q (q (q (w 0x156432841cb9afa 0x20ea0f9c5b5193e 0xd0c3ed41fd884a 0x298c0fe8b5c841b) (w 0x8343ed87d50b0a 0x26421c889b1432 0x1744212852283fb 0x20ec3128629041b)) (q (w 0x202440785850686 0x10e40fe889b1432 0xa3c38541fd8132 0xe7c2d642418c7a) (w 0x162425f88390372 0x122431888750512 0x95400e81da848f 0x15545bb8aad06c2))) (q (q (w 0x7f43b141db97ca 0x18f439f83e883fb 0x26444d87628493 0x37e06f856884b3) (w 0x46c00789e3029e 0xc0c21c826b837a 0x10e450c87c90513 0x9640fe80990036)) (q (w 0x230c0a542a38ec6 0x46c181811f13c6 0xcec21c87b7037a 0x12745c881f2823f) (w 0x6f44e68ca5070e 0x16145318b5d0c56 0x89408f82890f86 0x9aa08fc4890872))))) (q (q (q (q (w 0x10e408f87bf0606 0x34ac1528a24823f 0x273465283871996 0xcfc2c28a630c56) (w 0x47c3b141f3868a 0x6c0fe82590546 0x226c132411f8132 0x47e04c811f0152)) (q (w 0xd0c0fece1312c1 0x174c1a74259820e 0x27344298623070e 0x109a132c345067e) (w 0x31c437426b8a42 0x214c1c381cb1996 0xcfc2748621139a 0x40447041cb868a))) (q (q (w 0x10a42c882291576 0xa263148a5312ae 0x255c14480c718e9 0x18f414784b28513) (w 0xec4166428f8132 0x75c099850118ca 0x19542eb8d65011e 0x149c1c384290202)) (q (w 0x964132861d04d6 0x23e1a2833f09d2 0x23c00080c709f1 0x16bc047c2590396) (w 0x100412483a48397 0xd8c0d0856709c6 0x18f42448289093a 0x72e30081cb0596)))) (q (q (q (w 0xbf4675867b0591 0x31e43db80ad0f6e 0x72c244863d0f4e 0x2641478259044a) (w 0x67c3e8801b023e 0x2dc06386548397 0xaf411482d10542 0xe1c21642499a32)) (q (w 0x92469a4265820a 0x304140426b900a 0xa72140c1a5177e 0xa3e24b833101ee) (w 0xa760838d190501 0x1eac14787831a6a 0x9ae00b880504d6 0xa743d5828f0f05))) (q (q (w 0x1ffc6de801719da 0x5c3ff826b002e 0x926124811e84d7 0x3414162870d1909) (w 0x741b986cf0c8e 0x20e45bb8aad074e 0x1845f286310aaa 0x346424484e9002e)) (q (w 0xa3c3c7401d8c56 0x1f5400e87b5053a 0x2a408f826b0492 0x72c123401d8396) (w 0x72c13587db0596 0x6fc4d24249823e 0x36ec0d2858906d2 0x37c470c828f0bca)))))) (q (q (q (q (q (w 0x4243da42a38912 0x7412482a30f92 0x72c00d826b0676 0x76c3ea401d823e) (w 0x4263ed8a3d1a32 0xa3c1b181a51b75 0x2eec3c741db848e 0x76c3e487b50496)) (q (w 0x9ac00e82490212 0x2a408f801b044a 0x24d4726401d8396 0x42600b87fb0912) (w 0x17943c2829d0f7d 0xf0408487ad14aa 0x18c443a826d0afa 0x2024407848917ca))) (q (q (w 0x72c00b801d0ff6 0x7cc047401d823e 0x2a7c665408f84b2 0xe1c2e982290122) (w 0x298c41b89cd15c6 0x12ac25487d50b0a 0x5c300808f0512 0x1f52047c259044a)) (q (w 0x42612c822503e6 0x1ec41258bbb0f11 0x2a7c31641db8f86 0x273457183870122) (w 0x16143158a63194a 0x5c047810903b6 0x21a047c259044a 0x23c3e84087834a)))) (q (q (q (w 0x47c0e580a9003a 0x4146d6401d8036 0x22543828b4c811f 0x21d43188439120e) (w 0x1d8c5f2857b0912 0xe92048c8bb0166 0x21d43188907112a 0x2f942bd85790912)) (q (w 0x1f6c0488dd50153 0x2d72048c01d0132 0x1f542c28837041a 0x2142084c343175e) (w 0xc0c0a589e301be 0x4240de87b70236 0x26408680910872 0x2892048c01b003a))) (q (q (w 0x1a8c15286bf0ac2 0x1d8a06fc2091996 0x4343e740918122 0x2e1c3d34109846a) (w 0x5c0848091023f 0x1d8c00e80990912 0x42615f83708123 0x12fc26b82a51455)) (q (w 0x1f6c3578be50c62 0x2dc063864f0faa 0x22ec68c8b33067a 0x38bc24482bd19da) (w 0x740488099021a 0xa9405e8a248397 0x37c29285d519b6 0xb4205ec5850212))))) (q (q (q (q (w 0x77a0f9c2c1016e 0x226122829b0112 0xe140f980bd817a 0x2f2c11284ed0856) (w 0x77e2c28ca5011e 0x161465283850179 0x7ce1a280de817b 0x17443cd88370956)) (q (w 0x42405e85290a46 0x23c65281df0202 0x72c5e587d50b0a 0x43427682250c02) (w 0x24400d801d0132 0x1f6c705877c817b 0x4343ea829d0f4e 0x1e9a084c0990912))) (q (q (w 0x4247174137826e 0xbf410e8bf68213 0x1f0c3d8833b19d6 0x3dc3be41cb83b6) (w 0x76e0598bbf0f4e 0x2246b88a5301bd 0x16146528385084a 0x12ac19f81f28113)) (q (w 0x148c2e8879b106e 0x4dc0ed80890a52 0x72c2c2808f194a 0x180405e810904b2) (w 0x26408684ed044a 0x8d4048801b003a 0x6e00e8099021a 0x1f4a00ec631116d)))) (q (q (q (w 0x6e42d240898036 0x24632e8280811f 0xd8205ec3430b01 0x90400e40df868a) (w 0x1a9404c81310c36 0x7604481f5002e 0x262084c099072a 0x6943be410d8dd6)) (q (w 0xd0c1b187630397 0x18f452a8109021a 0x1d8a086c01d0132 0x17a404441db8212) (w 0x288a086c10d0f6e 0x77e3be87d5034a 0x740ed879509e6 0x9a20f9c10d0132))) (q (q (w 0x3dc3b182098e3a 0x7404481f30166 0x4343ea41098212 0x2460d2809083e7) (w 0x1784106c1070f1e 0x23c106421d8662 0x2240f9821d10ea 0x43400e80990912)) (q (w 0xa942ca408f83b6 0x1aa45e186ab0e62 0xb0c13e820b0d46 0xbbc41d84ab007e) (w 0xd0c41e896105e6 0x22428a8107011e 0x9a40ed8109044a 0x3dc104408f8112)))))))) (q (q (q (q (q (q (w 0x2240ed808f0166 0x294494401d803a 0x7d4054864c811f 0x5e00e8089002e) (w 0x28fc3ca86a103bd 0x12242f682e30626 0x5c13483950ec6 0x2a604c801d0112)) (q (w 0x4da00bc0170131 0xb2c1ca8763017a 0x151404c85e10fb6 0x22400e80a9002e) (w 0xb5c488823a8213 0x43607b877d034a 0x43404a80bd0f6d 0x424072800d0432))) (q (q (w 0xe543b185e10fb6 0x15140f5801703d2 0x22400e80990152 0x3200ec7d7002f) (w 0x1f5a044c12900ee 0x1bfc58740998bbe 0x6a40d887428153 0x28fc2f78a5e81cb)) (q (w 0x4360348c948213 0x181a09bc1f91a89 0x14f42db41db8aaa 0x28b417841df8aae) (w 0xaf405b80c7026e 0x7ce10289cc83d7 0xe841d186cd0815 0x1f5c44680510f96)))) (q (q (q (w 0x11f427081bf09ba 0x7e600b87ca80a3 0x269c3f9420980c2 0x13c14982508417) (w 0x1f341d1842f0bce 0x62c20585c50b7a 0xe8c0b08189031a 0x6fc02882090742)) (q (w 0x185413684dd09c2 0x1f32027c47d0c22 0x144104804f1782 0x1460df8c62809f) (w 0x138a0c4cd6f0c49 0xf7c1d2418b8972 0x13e258804e831b 0x109a104c483128d))) (q (q (w 0x4e2106c9d90d6e 0x2582008c13d0022 0x29dc357421d870e 0x4343a4424195aa) (w 0x4360a8814b16be 0xe72122c26312e5 0xe4293424788ae 0x92655d813d006e)) (q (w 0xd9a125c0f71501 0x1843dc42599522 0x76c28942638f76 0xb5416881c90ba6) (w 0x18400b87de83b7 0xe2436e86ae84d7 0xa062b7895c84db 0x12b2144c3b519ad))))) (q (q (q (q (w 0xd0c41d428f90c6 0x1084229860c853b 0xdfa151c36b09f6 0x34c6bf42bf9742) (w 0x222a164c2bd017e 0x2cb429142cd87a6 0x115c4a142e98a4a 0xc4e1dd84e08613)) (q (w 0xc5e2ab852f13f5 0xc76258847b09c1 0xaae15581ab06d1 0x2f0a125c48b0495) (w 0xc962f983431226 0x11d432a84a90189 0x31c06580c3016e 0xdc09d40c58e06))) (q (q (w 0xca6096885c806f 0xd3e21a811d115d 0x10621a8c07902fd 0x6f4005435f8916) (w 0x162c4ec400b897a 0x3a45f643719b26 0x13a46be8b2886e7 0x2e84283841c86eb)) (q (w 0xe5e4be8a1a872b 0x20821ccc1b11345 0x30a21cfc06108c6 0x14da15fc43b057e) (w 0x121c36943a18552 0xea612b83688747 0x61a13fc1b504fd 0x17c219bc181066e)))) (q (q (q (w 0x190a1d8c63f0a96 0xdec36343bb804a 0xf1e15e884c8783 0x106a1e6c4b919b1) (w 0xddc5d343d78916 0x13841fd8b3a87bf 0x10f41d1883f0e3e 0xef21f0c63f037a)) (q (w 0x14bc55643bd8a9e 0xb0c09b43e38aae 0xfa6472862687cf 0x2822194c1b70651) (w 0x3d442040ef81de 0x10261a1890a87ef 0x2c7a210c4830d3d 0xd0c5d144258c5e))) (q (q (w 0x6262c28188888b 0x3a43b144498686 0x1dca22cc7a70efa 0xa1a22ec7a1061a) (w 0x27e2130c31f04c2 0x142143c90f0ba6 0x1f32028c453093a 0x12d4653431f800e)) (q (w 0xcbc16f446982be 0x124c30b41ef83de 0x11e600b87cc88df 0x11f63b280610ecd) (w 0x1f5a240c0610f99 0x1843fa44878e32 0x111c46d448d8fce 0x189413b85b107b2)))))) (q (q (q (q (q (w 0x181c1da83610c4e 0x2bba13bc8cd0be6 0xda41b1860d04ea 0x1322249cad514ee) (w 0x23343038319076a 0x17cc30484470be6 0xc66505882d07b2 0x113a086c8570219)) (q (w 0x146c17941198232 0xd8a227c10712c2 0x9e417844b38266 0x2994490427985de) (w 0x95c30344c799ca 0x10f44c744c986c2 0x5740cd44d1837a 0x6e28a801a82bb))) (q (q (w 0xc8a1d9c1bf0765 0x10dc1af44d78c76 0xf0607a83c086bf 0xafa275c1b710b9) (w 0xd0412c40f181e2 0x436098810c84b3 0x76a124c5310491 0x1c29680cb12aa)) (q (w 0x1cac2aa8bd483b7 0xafe1b5840f0c1a 0x103e23f84b50cdd 0x13ce6448dcb0405) (w 0x1c1a1844f0f31 0x13e62e98c88889f 0xb9c35e8df913a1 0x1d4428942e78dca)))) (q (q (q (w 0x348a27dc1e917ee 0x276227dc4fb0aaa 0x13e41db42c7858e 0x146c06480b905e2) (w 0x1c6ec842b0346 0x15946b240b9820e 0x3262f982770c0e 0x68e10184f71205)) (q (w 0x4146a786c91055 0x90c17b822285e3 0xdf40048025047a 0x126c0f285cf0802) (w 0x29840cf82b70ae6 0x18dc296824d0bc2 0x12fc31b886683cb 0x90e003840d03ca))) (q (q (w 0x2f1423f829910f9 0x7240f487a702c2 0x17943db819f14c2 0x16841d285a304a2) (w 0x10340f285e10486 0x245984161800e 0x14341be80250b7e 0x179429681610a1e)) (q (w 0x10342f0819f14c2 0x58612185a3000e 0x138c26e81bd0881 0x18dc20084230bda) (w 0x79620684bf02c2 0x7a43d380d110f9 0xefc3be85130392 0x5842b881e5091e))))) (q (q (w 0x1784530819f0f6e 0x346003852d0bca 0x281c3d389630119 0x8d450885ed090e) (w 0x196c1ed416188e2 0x121c15e87a703d2 0x8d20f2ca110bda 0x34600380d10bc2)) (q (w 0x1b9472981530899 0xd1c37786e70d0a 0x321c0f282ed0bae 0x145427681f70426) (w 0x17a43db877d0be6 0x8d450885ed090e 0x54e00380610fb2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,66527433515093),(5,1013423726082072711),(7,8302007711856162185364),(8,17593863946245),(10,486445941138726917),(11,139102516093015),(13,1139527811834110039),(14,139104865656919),(15,123157584216160),(20,572010484829118496),(21,103366442524805),(22,8560320691076481851556),(24,5111761501465224958596606862622853),(27,175654130839355399),(38,76774980796214072717869191),(39,9445872500154771898583),(40,5192910944804286691779978677968989),(42,3020234784),(46,79792682911547807630409732),(48,16979255381),(57,8456151060),(58,761165517469425716),(62,38386604690896831077466116),(63,418865005472260125),(67,3689740657049234284569),(68,6752215479142120038541),(69,1085469776657350801),(70,1040457421158785193),(71,25388475337674377253666820),(72,4169356004064456024086),(73,238708374114566149),(74,1031427681043259561),(75,4649079440771954163756),(76,1499256),(83,572013781216305193),(84,1121466132713889817),(86,12819292332),(87,455617247499249269109257125975),(88,118209647976595),(92,309521583627809550342000279577),(94,8560329651539981819929),(96,1823973793681547270),(98,8214690355266556165292223898001429),(100,1819524076835487845),(103,1318974),(104,1148541608158486613),(108,8412530502476195242009),(111,8523218991),(113,8117526762517664342163),(114,85771571437601),(119,972894627769163909),(120,9187505486532533493892),(125,633901773527669425848832401568),(132,9482766001495927595165),(134,55616491349508643994894352),(138,100615582834820),(139,65289927187903518518485139),(140,6789122479188067098759),(143,1013430876732858420),(147,468430990323638319),(155,17531453724441157293981700),(166,7969880750134456926341),(169,39880227367757604403833614888409333788),(170,7674633752568625463432),(171,51132995575828),(172,1139543212245655709),(174,8191210155471317213326),(176,8855000171861506695197),(177,123157584068704),(179,62126098341920),(181,4685909891720541315093),(190,69827377741871),(196,4685981958661636341798),(197,9445746396616157954208),(198,119860794851527),(199,68007870329103000978653317),(207,126459139006569),(209,314474552784580183114539188300),(214,436871705521192977),(217,76472675441738631404036244),(229,10469253145),(233,3763559178885583716428),(237,69215615403939337012158489),(239,4612194985665198686249),(240,8523825199),(242,594263812923016956343046561843),(245,982941922646356913473246666773),(246,828761848849604741),(247,1139536611954237588),(248,1031425481885515909),(249,4058752127208975163439),(250,127005673848919),(252,139096341798996),(253,6494042131851214160008),(254,38387195193890916597440534),(257,3689763195391356551244),(259,2089231806845254059076751080964100),(260,140202431127709),(261,1080981564084715537),(262,70126220681077911467049047),(267,127005875298344),(269,7010591510958125006983),(270,463918594066161671),(276,55528894382125),(277,7047484998005965422740),(279,15089828512194930057237),(282,131956831363177),(283,779215654804922503),(288,1783494178089844768),(290,232759024621407228233905127428),(291,15053106167432971141196),(292,36573806527539157284364295),(293,1013428127954018461),(295,77380587521268441148989600),(300,30239724142614),(302,222109872660593),(304,12819341489),(305,1139528367697477686),(306,463922444504342535),(307,67076786151443),(308,1892406),(309,1139533859148005463),(310,25994783133577488414113798),(311,4169369527510876217376),(313,3136266277794537988117),(315,69827377807422),(316,88859811125191751070040070),(317,1139529467276009619),(319,999920074092650643),(320,1139543212379906212),(321,436899197472735261),(323,563012079385419817),(324,32946770778245046251143196),(325,69822142816288),(327,3542202753600629358668),(328,1157564208629399648),(334,69826370789398),(335,16980279383),(336,222105577119788),(337,65289853238766846809251877),(341,7583506449),(351,70126146709430938404036629),(355,4686036002406920863831),(356,212951378718396210410770571270),(358,28715308972093318854197292),(368,6789217066326187810969),(370,1085493417432490153),(371,2576175538527306917808272749199404),(372,98531513050719486512644174),(376,15089891563691237908503),(388,68726725288027),(393,77379554490087315038904480),(394,508960089374457885),(395,4686036006804967432240),(396,572025879669817406),(397,824242854582960260),(398,77379554476576516559511712),(399,117655865196629),(400,33853243727977340482306080),(401,1153060607929000124),(402,69827377897527),(404,8191322743263783526545),(405,4685909891720541315092),(409,27203708975707366946603028),(410,30240126902313),(411,623988277361513036796581281932),(412,1135011021691650204),(420,571987392802971689),(421,1769949291864244268),(423,123709488152729),(424,56825896815999337094086801),(426,140200551833772),(429,66498779238544706290983045),(431,1121520016569172125),(434,62126567981073),(438,436871705521209361),(439,46734411726853),(440,4686036006805034360880),(441,68008866570379870677942408),(442,468430992873742368),(455,8302007728900203028615),(456,4564086902801737155058316266799240),(457,126457663250575),(458,1049457474728665236),(459,563005484932964393),(460,6509895697),(462,224306412503116),(463,9371513496330056687701),(464,508963385493471268),(465,77380144799408472895103136),(468,7315234848),(472,9187564042126735638712),(473,1013423728363749521),(476,9445854479156642119833),(477,4706088540011644650869879785701509),(478,9445854487955687940249),(480,69218862224589580804358277),(481,972895730905170070),(482,215418190967795064966951804934),(483,30240126771225),(486,8302007728900135895174),(491,1013428677709635732),(494,38387453479846891496267846),(495,8449622214436684669076),(496,1121528813467639961),(497,563012082741321796),(499,16624611785777595736539140),(500,110621398517234025747955790),(507,117108525670534),(508,101553901355202208690978892),(511,1085487370991141009),(516,69825498374169),(519,1153045214363517085),(523,1143983031339114551),(528,8080633258976881049740),(530,1148557009375371469),(543,42207532655818064223487422742362464392),(546,572010482681323537),(548,4685981958661636284454),(549,508963937866588197),(551,38387859335238111205974041),(554,222109872562208),(556,81917106159640),(558,9298280511169976664088),(564,8302021207809422663822),(567,1139540462392680636),(571,77380144799411771899764896),(572,139102583955577),(574,1139528367697231896),(576,16980295765),(578,1153060607526084765),(579,136355549347945),(582,1139547059529613432),(585,4612100399076565696544),(586,121510330744989),(599,62128917299217),(601,34086538371093),(608,139102919516317),(610,1085494518219399313),(611,2576143351784017050432535127269420),(612,68727664525357),(616,1121520014555553928),(619,1139547610023633084),(629,8191178622027387027601),(632,76473450434699700372865184),(633,314474553411805511517530153045),(634,88520954478620),(637,574473395983912960500951916629),(642,1139547610023633080),(676,100061396803607),(691,76473450434700800018735264),(693,3959857172),(703,1135039063399170237),(713,88520953921552),(715,1153060607593136285),(717,1153061708514443439),(719,29140078297108),(722,626470203840253964546456395924),(725,184665178854596613),(739,463901001746030614),(765,9408979020803647176885),(766,67102135280663800793243798),(769,855785096552456327),(773,2751701009),(793,37782363340203724858834988),(794,423386197420032007),(803,213856219611140),(804,53327991848968),(805,216055242866692),(807,218254266122244),(809,213858904293420),(810,222652312633348),(811,3318039),(812,314470924457423677706564067334),(813,99516339626118),(816,3252489),(817,85768417222709),(818,3350793),(820,9334881263145278742681),(822,1153060607928680605),(824,3318037),(825,3350805),(827,3252503),(830,3350807),(831,6789163015433339699335),(833,139646366130261),(837,572024230469492791),(838,9187564043776003080376),(839,47830232276999),(840,9187564039927108141225),(841,855785096552431751),(843,8254824484),(844,3252517),(845,3959873568),(850,9372085527155850346583),(851,15053115173532311601228),(853,216057927548972),(854,14646976032994075500562),(855,217707194990636),(856,7969822190145161560196),(857,222105241501740),(858,224854020571180),(861,1135039056016367671),(866,8855473053120378626103),(868,1842018978516606982),(872,76171182117838039444455588),(875,8191210153272293859463),(876,8560320691077354127492),(878,3252551),(880,3318087),(882,222657145061452),(884,217709342736460),(886,1153060607593275575),(891,3318097),(892,9663946777),(894,119860458823823),(895,572010484828921881),(897,3318109),(898,1031444175731146949),(905,391835709717291015),(906,9335174030110970544312),(907,9798991877),(909,125355600846953),(913,38387564236863727164506116),(916,122406949154115208255578133),(922,125352446599209),(923,1955562061586669551620),(924,1955562061588078952454),(925,8412544059460069523593),(926,37783101318059662709833774),(930,123709890871453),(937,1764713253186938012756388855562244),(939,8486511172590022500448),(968,508966138500735024),(985,125351909728297),(1042,222109871972384),(1043,84122774151305),(1044,84122438606985),(1046,69827377741886),(1047,46733204037657),(1048,46732935602201),(1050,391843406298685460),(1053,572017629976780822),(1055,15101321420),(1057,34088551882774),(1058,99516071190662),(1060,10268893316),(1061,707149264271319181),(1064,8302007711854148894856),(1065,495453140528439366),(1066,119307280253012),(1067,119305065365528),(1068,68726724927508),(1069,119307280253024),(1071,990910679572979865),(1072,2039934),(1074,8302007711856162185237),(1076,119307280056404),(1077,722988418703555085364703068164),(1078,119307280056406),(1083,8486529217774857560160),(1084,46731727372293),(1087,1035897741673111607),(1089,1153061708514320556),(1090,117108257234996),(1091,84122639433780),(1093,3320765255823988736044),(1094,2039894),(1095,983126),(1096,959370087072440467),(1100,30225285519868054475153412),(1103,15089679859869974413318),(1104,105015844151461),(1105,9445872508949925167261),(1107,1139511872942481556),(1108,7010591510958125162646),(1109,101167217877140),(1110,9297843613625530097688),(1112,69825498669118),(1113,77380587521269540660576461),(1114,139103053660317),(1117,3691421716),(1118,68727664812061),(1119,55528894308372),(1120,117107988676660),(1122,117108257235078),(1123,572019278774345760),(1124,53198639728292136364343429),(1126,8523849820),(1127,69822679744544),(1128,69822679760934),(1129,707149264137011332),(1130,86321931657350),(1134,4685936918815998140457),(1135,46732935602205),(1137,139100905971886),(1139,468396903785209861),(1141,3691421732),(1142,3689754181594427990020),(1143,4612194984565888819236),(1144,69825498636358),(1145,47832917008403),(1146,34088551882790),(1149,846777897163399315),(1152,1139511872942481541),(1153,69827377856604),(1154,69822679785510),(1156,572010485164728345),(1157,6510067737),(1159,68727664943149),(1163,1892472),(1165,2039910),(1166,131956697178221),(1167,8892267488468502978696),(1169,136901614182452),(1170,563017029805252677),(1171,69825095983126),(1173,382836208453320729),(1175,125350030385157),(1176,1031425481885720733),(1179,70126220505421030774784055),(1182,68725986992148),(1183,563009334029361220),(1184,103915996954781),(1188,5839134799),(1189,468400752277233669),(1191,1475820599486753849348),(1192,104466222637213),(1193,8523276320),(1195,69825297104947),(1196,572008833883758630),(1197,9335043388883103547537),(1199,436900846605959197),(1200,47833453879321),(1201,13221199957),(1202,247720521641435143),(1203,113263389155483),(1205,30240126844950),(1206,117656267792479),(1207,139103053717710),(1208,4169464113549619372064),(1210,16106463264),(1211,108312969494662),(1213,62870636653085369849487502),(1215,68725651185684),(1216,8560118009300698333224),(1217,72845455256526777146785932),(1219,86321730322579),(1222,136901614051380),(1226,8117553784115428565140),(1227,85772108308513),(1228,33854018585804027250196524),(1229,68725987065885),(1230,12214247444),(1231,1153060608197370013),(1232,633902377437140877206640754848),(1237,15905824860),(1238,69827377741879),(1239,572025878663061559),(1240,66498890031568349148127273),(1241,68010194893611054185111712),(1242,3221463065),(1248,68725181227033),(1250,7674638264415596716168),(1252,66497856833787026402869393),(1255,69827377668125),(1256,38387490413869084560539692),(1257,572019281996062758),(1258,65287897906426778783719557),(1259,4685981958661636407358),(1260,69827377872990),(1261,77380144799411771631329440),(1262,9445746394417134698656),(1263,77380144799408473029337248),(1264,68727664943205),(1265,7969822190145161576581),(1267,14942101406429315383300),(1269,846777897163235461),(1271,126451958226985),(1273,47833453633555),(1275,77379554490089513927573649),(1276,29140413947945),(1278,8191183131675536392342),(1280,1013428127954239645),(1281,1139534415213011092),(1282,9445746394413442785373),(1284,972894627433619589),(1285,69827377872958),(1286,131949516365865),(1287,968391031027835033),(1288,131956697145449),(1289,7674566190327542120583),(1291,77380144799411771899838671),(1293,55528894382121),(1296,69825297080375),(1297,7583637536),(1299,508960090381459488),(1300,4464575966839121977352),(1303,1139511872942481555),(1304,1837530776884428881),(1305,707147614802460804),(1307,495452590638030889),(1308,3173083187703512612868),(1309,4648863265240792809516),(1310,34088551653395),(1311,1139527816062607517),(1312,1117018059497611305),(1314,572010485097603104),(1316,1080994217999442092),(1318,508960089911697440),(1319,25389360799403214108672004),(1320,1026918033095172228),(1321,8523595835),(1322,1153060607123431581),(1323,6509953049),(1325,3837386691973973729321),(1326,990910679572979869),(1328,126455112474729),(1329,572019281996062790),(1331,391843407506776071),(1333,1892478),(1336,62128916865049),(1337,69827377897573),(1339,8389361723),(1340,69827176046639),(1342,4132476041012858945552),(1345,1761406),(1347,9371981942711529709673),(1350,1761334),(1351,4685941425713019543593),(1353,126451958227045),(1354,68726255484973),(1358,468430992672219143),(1363,3837386691975785865248),(1366,486445941273698372),(1375,1783460090746355756),(1377,572024229395554336),(1378,68727664844845),(1379,8523309088),(1380,314473645795058552064851673120),(1383,25389360799404313821626372),(1386,68725651120160),(1387,3837377657284981891077),(1388,972895727079120967),(1390,50583239794765),(1392,572024229395554366),(1393,69826370846779),(1395,1148557009375109293),(1396,8892262985418631422092),(1398,33853944789827131569438764),(1404,1085497268072390852),(1405,38386863166017186210103340),(1408,999917878961037335),(1409,1026939476591673476),(1410,17046675548),(1411,1824027674583752780),(1412,1783495277937418316),(1413,69827243204646),(1414,563003286044188704),(1415,2039862),(1416,4612194982366664065072),(1418,563003284902903825),(1419,563003286043754525),(1420,9297978721614351212598),(1421,72845455265533976401526924),(1422,66498484090639526938181777),(1424,8892267488468502978700),(1426,959367887847800989),(1427,8412548563055132721192),(1433,56628540227631),(1434,7674638256168252850309),(1435,3020161041),(1438,123709890928846),(1439,33853944789819433645621292),(1441,53332622876701),(1442,828762947890700311),(1443,68010157747887788702957702),(1444,572025879736934494),(1448,86322065752196),(1450,65288783476248604302254213),(1451,689131017068421252),(1453,972878684850626695),(1454,572019281996005438),(1455,7969822190145161560199),(1456,7969961814928219381908),(1458,62870636653085369849487496),(1461,1085495068914524333),(1462,572025879736918108),(1463,55616491367525793297211525),(1464,12282159236),(1465,1035925232349929606),(1466,1031425481885589637),(1468,563003285842878496),(1469,52232909922324),(1470,120960776315013),(1471,53327991848980),(1475,1013430876733087897),(1478,8301967182757513920662),(1480,8302034753247350358097),(1487,1139547610023633044),(1488,118761551667348),(1489,53330475032593),(1490,69827176546359),(1492,1139543212447015076),(1494,69822679760918),(1495,69822679785494),(1497,972894630654156850),(1499,1139528917520195737),(1500,67076786413621),(1501,4160987161),(1503,15944596504596),(1505,8523276336),(1509,572004985123282969),(1510,508967238012370985),(1511,72845344589573134576918664),(1513,9999671349),(1515,6510067741),(1517,68725986992196),(1518,990910129817165977),(1519,68010047175511386971357332),(1523,959367887847719065),(1528,30829748465705265861550086),(1532,1148517422460141725),(1533,9408924944619749482641),(1534,8301958157414907936913),(1540,38386715538020300621275180),(1541,727940178971584252433408524294),(1543,1842018980395655174),(1544,84023517582450822507331602),(1546,69827377766429),(1552,563000534513369133),(1553,47832447205383),(1555,69825498636310),(1557,14832099453),(1558,959374482702590077),(1559,959367887847760005),(1560,828762948495548566),(1563,9335065929424987136153),(1564,1116994424628510761),(1568,572025879535558743),(1577,1139534415078301844),(1578,9445746396616225054880),(1583,824258248953725061),(1584,544996034964398118),(1585,5192910944804581875748044407046296),(1587,68726255427661),(1595,391843405828882440),(1599,51682885181459),(1602,4649011904371877331020),(1603,47832447107091),(1604,68727664713805),(1605,13503584176538181550119),(1609,51682885427225),(1613,1139540463197847709),(1614,77380144799411770892746909),(1617,3020103697),(1621,38386900045993434027507756),(1623,123709689569425),(1624,53332622811168),(1625,76473044561290229835415580),(1626,30829305680793252013326340),(1631,136899398647832),(1637,17531416839961858464342022),(1639,9482765964655509372982),(1640,222105040134176),(1641,4058752127205888016406),(1643,29017651170518961356374044),(1645,30225101070441715888963590),(1649,1783478785128718412),(1651,1031424932129742981),(1652,8744770122914773704864),(1654,391847256133115929),(1655,3763541157889266212870),(1656,7969822190145161552008),(1659,572025879736934462),(1662,4685972946511357853718),(1663,65289853400915678338285701),(1666,51682885427219),(1667,76774980719648479395299361),(1668,572010482681380889),(1670,855785096552431769),(1673,4685941425714160394281),(1676,56630687752199),(1679,1004372540053184550),(1681,8523849836),(1682,572017632325853239),(1683,572025879736934455),(1684,2576175538225075449395465706487852),(1686,2089231806845364757556692634509333),(1687,3959857188),(1689,2109625644049131898388847865774084),(1692,117110270566547),(1693,1013432522242138253),(1696,8523726907),(1697,51682885640271),(1699,508966138500743209),(1700,7583809577),(1704,8389492795),(1707,7583809581),(1710,391843405828792327),(1713,4612235519711716900941),(1714,222109872152620),(1721,309514329703916443748513726508),(1722,240189082819664412155060797484),(1724,279253417023840293),(1726,468430992672546863),(1727,212944427136656475319624056836),(1728,55529028624425),(1729,69827377766485),(1732,391835709247488007),(1735,807168341448905566681276162070),(1737,508963938873499696),(1740,98530332310453589293457414),(1746,5839118358),(1751,15089900570886466060292),(1756,1139543211976859805),(1762,53882311630898),(1764,572025878461669447),(1765,69827377684559),(1771,8389361755),(1772,8389353557),(1795,222109871996960),(1809,835638),(1814,1499262),(1819,2089062),(1820,1032294),(1822,2089014),(1823,29140078370836),(1832,3763586205431351590988)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751601 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b42121ce510bad 0x1e9c126808d03d2 0x12a412182bd03ca 0x17a43db8153041a) (w 0x284427684870a5a 0x5843be82350a2a 0x372c2f98c890bda 0x54e00380610fb2)) (q (w 0x23604681e90db1 0x1e9c12182bd04d1 0x86410684a9011a 0x32246e581530012) (w 0x1f6c27685150be6 0x121c50882350fb2 0x14b42f68061081a 0x1843ec408d800e))) (q (q (w 0xd9c0d0804c82a7 0x2664263852b04e2 0xd0c5d284c90b06 0xb0c2f982e30a2a) (w 0x322424e84a90486 0x14b42f9820d1b96 0x2342d78515000e 0x13b406880610fb2)) (q (w 0x131c6838366809b 0x1324468849d0586 0x87c1a189ad174a 0x1340fb804b008e) (w 0x1454068808d0b5e 0x1f641718dcb0be6 0x1a9c1f4404780c2 0x11c134404b8e62)))) (q (q (q (w 0x1e9a023c0d10fb6 0x303c33f804d860e 0x58638d80330166 0x24bc27782670c9d) (w 0x1d8c0dc8161082a 0x10ac23882f10efa 0x33bc0d186e9073a 0x8346e584a90fa2)) (q (w 0x1f6c10c85f31912 0xcc023871b0fb2 0x344003852d00c2 0x2ac21540478a2a) (w 0x2ae3748cef0c9e 0x145437280c90fa1 0x372c6ec85f31912 0x3443ed80610fb2))) (q (q (w 0x58613f87168193 0x9a20f2c2530bf9 0x10542ea80d51772 0x23b4121867308e2) (w 0x372c644804b0406 0x16bc3ed8dd90be6 0x13b428a80d1011a 0x12e00080050192)) (q (w 0x12c3ed844f04d1 0x12e06484ed01a2 0x3224677896104d1 0x1f6c6ec85f31b96) (w 0x356025851501a2 0x127405581610ef9 0x74c121845308e2 0x17cc6e58c890346))))) (q (q (q (q (w 0x3543ed8dd90ec6 0x145406880070096 0x1f6406484ed008e 0x76c3d3404780c2) (w 0x14b405c87b709f6 0x1f4c0cf89ef14c2 0x1843ec80d10fb6 0xb9a025c007008e)) (q (w 0xc0c08d8c3103ca 0xb1c0dc849d14c2 0x68c238877d0fa6 0x37646e585f31912) (w 0x1f6c04685af1526 0x11c03087d901a2 0x2ae0258763000e 0x2e615e822f05a1))) (q (q (w 0xb9433f83bb0019 0x1e9c22c830703d2 0x9fc05587b70172 0x1df40dc804b0ec6) (w 0xe742298471093a 0x1f4c6ec81a3058e 0x1f642f98c891b96 0x11c530819f0fb6)) (q (w 0x18429680d1011a 0x96c4754047800e 0x93419c404b9a46 0x17d42238608811b) (w 0x2e603087e08157 0x95427f40c98fde 0x1244198818681a3 0x2334502862681ab)))) (q (q (q (w 0x10f42ef87b70686 0x1f640de863f0be6 0xee444787cb00c2 0x10f42f686910c7e) (w 0x58618585d90fb6 0xef43e58c2f01e1 0x14b42f6888f00ea 0x1e9c185843d0be2)) (q (w 0x1f4c6938b0e80eb 0x1f643ea80f18bb6 0x17643ed863b0c7e 0x58403086ba8347) (w 0x176c1dc87d30f96 0x177c44780750f6e 0x17b42ec87db0346 0x245c3e940758f4e))) (q (q (w 0x68e10082f282c3 0x27720edc8610fad 0xf320f2c4b90626 0x10d40de814f008a) (w 0x2c6a101c11d069e 0x5c3f1420d880e 0x2dec147421980c2 0x8be1e98dc8843f)) (q (w 0x90e1e883cf13b1 0x6e3bf801b0f19 0x277202ec1af00b9 0x11220c6c1e5031a) (w 0x161451b41e58402 0x16e02d823084a7 0x99e0af847f08a1 0x9c60a58b551091)))))) (q (q (q (q (q (w 0x2e1a14cc0350d1d 0x6ec08c42c788f6 0xb962b28d228233 0x28c20bec4a502f9) (w 0x22a173c5570612 0x119c372408b8572 0xbde0da815085e3 0x348a183c34317ad)) (q (w 0x1e44c1430b8752 0xce607389d48627 0x18121bec49309b5 0xe7623384d3075a) (w 0xbca1dbc3410ca5 0x80429c8a8f1602 0x10c11143b98686 0x41c67e8c928447))) (q (q (w 0xe4e1f283928777 0x11da1dec4bb13b5 0xf4c29143bf8976 0xebe1d78924879b) (w 0xd0c1008b0b0c49 0x5600a805c87a3 0xc7202ec8e7149d 0x11943f4431d8862)) (q (w 0x66c0b98b2087b7 0x22ca0b9c083036e 0x1bc18843e58c7a 0x2afa1f4c1490296) (w 0x19c406b88f30682 0x640ee869d0d32 0x91631a824483bb 0x265205cc0170171)))) (q (q (q (w 0xa6c57644158906 0x35e447544479116 0x74e6e581d28893 0xf2620285750791) (w 0xf9a077c14101dd 0xbfc5f34141858a 0x74e25281d287cf 0x99a202c4a51619)) (q (w 0xe746044267896a 0x12e2f9804b105a 0x113600b80610fc9 0x2062227c3cf09b5) (w 0x11c3f54451889a 0x11c3bf44718ff2 0x10417d44778f02 0x11c3f140418086))) (q (q (w 0x96c16a447b8fe2 0x118c235877e8907 0x86610c87f08927 0x1fba24dc26b0fd9) (w 0x119c69440b98172 0x7d60fa87cc898f 0x3226ec1b9066d 0x1152071c35b01c6)) (q (w 0x100c273435b960e 0xc3e165830e89df 0x1e0227bc0750ec5 0xe5a27cc77f00c2) (w 0x1e9a1cbc9b108a6 0x155c47740d981b2 0x13f64cd877a89f7 0x1dfa27fc49516f9))))) (q (q (q (q (w 0xaa40ef45018cb6 0x18449e87d883bf 0x52419c8b568a07 0x141e24f84288673) (w 0xb2227fc4ff1605 0x241416982c98076 0x142e15e8343175e 0xaf417782c905d9)) (q (w 0xbbc0a082f28593 0xf0e08e83c28283 0x155c49f82a309f5 0x13ee1a184488547) (w 0x1f6a138c1bb04e1 0xe341e14511935a 0x145e0d4877c871b 0x66a14fc29f0fb1))) (q (q (w 0xd4228dc08306b2 0x56c28d8bf91282 0x714277435181c2 0x60403b840a89df) (w 0xf64147451b92ce 0x120624087d88a53 0x7d2295c58b0e79 0x179c3e641f58596)) (q (w 0x22ec0f586ae8a5f 0xb420f5c2bd13f2 0xaf44a988cd02d2 0x14f654687cc8a6f) (w 0xe821c3c3870cb1 0xcf41db43a18402 0x22e0458b34876f 0x1ba220cc7050831)))) (q (q (q (w 0x308c3278cdb0ac6 0x18342fa80bb019a 0xaf461086091176 0x1e9a2adcd430ab3) (w 0x12ec59e402b8056 0x1aca25dc4e509ce 0x2cf44d045618182 0x12ee1d184bb07f6)) (q (w 0xe92185c30b1ac9 0x1dc20f83790842 0x1e9a210c1b7092a 0x3dc3d3424b8496) (w 0x12560de84ba81ef 0x1e9a1f2c40107c9 0x6ec4ea40e981d2 0x9d42cf83328977))) (q (q (w 0x1352199c36306d2 0x158c306456588ae 0x163453c85b88ad3 0x694061859e8adb) (w 0x181c12a86968adf 0x25ea1d4c3a906d2 0x15c63bf85010102 0x1e9a196c32d0f4d)) (q (w 0xb643d341e383c6 0xb7616e87a685b3 0x1e9a0f6c1ed0f4d 0xc043d342db85b6) (w 0xb7e16f87a68603 0x1e9a079c0f30f4d 0x3743d340e181c2 0x3b607687a681bb))))))) (q (q (q (q (q (q (w 0x1e9a16bc2d70f4d 0x79c3d340f981f2 0xbf617e87a683cf 0x1e9a17fc2ff0f4d) (w 0x7a43d34327864e 0xc46165831083d3 0x1e9a198c3310f4d 0x217c3d3432f865e)) (q (w 0x15d645387a68ae7 0x1e9a2bdc9010f4d 0x27ac3d3457d9282 0x160e50787a68b03) (w 0x1e9a2c4c8ab0f4d 0x7c43d3459591c6 0x2c605887a683e3 0x1e9a2cecc5f0f4d))) (q (q (w 0x2b9c3d345a18e76 0x16a659287a68b47 0x1e9a2d6cb270f4d 0x2dd43d345b39262) (w 0x16e661b87a68b6b 0x1e9a2ddc8450f4d 0x2fec3d345bd97ba 0x121624287a68b7f)) (q (w 0x1e9a08bc1170f4d 0x339c3d345c194aa 0x17266dc87a68b8b 0x1e9a2e5c5fb0f4d) (w 0x8ac3d345cd97f2 0x173e47d87a68457 0x1e9a04ac0950f4d 0xb43d342e185c2)))) (q (q (q (w 0x17be33487a6805b 0x1e9a2fdca3f0f4d 0xb2c35245ff945e 0x42608487a68c0b) (w 0xcda1b9c3730f4d 0x22443d343378596 0x18765b587a68c1f 0x1e9a0f7c1ef0f4d)) (q (w 0xb1c3d3461f8cb6 0x35606a87a6858f 0xfa21f3c3e70f4d 0x14043d343e98596) (w 0xb2e16584dc8a03 0x1e9a138c2710f4d 0x29743d3435186a2 0x15c62b887a689bb))) (q (q (w 0x18863f385db0fc5 0x17cc31285291059 0x34c43c82d48a53 0x189e04288c881a7) (w 0x134a2acc46b0ab1 0x11ac2ac84a30ab6 0x188403087f089a7 0x15f44e485cc8ab3)) (q (w 0xc9e19382de8ab7 0x714142828d013d 0x10c420c428d8afa 0x188621c83d68833) (w 0xa72315ccb115f5 0x6e464e462d8b0a 0xeee1dd8cd28c63 0xbb617685d514b5))))) (q (q (q (q (w 0xbb2068c25701a1 0x11dc3c542ed8402 0xcc407b85a48c6b 0xe544c682dc8b4b) (w 0x25fc15f8bda872b 0x155c44c42bf88c6 0x1824610860d0bee 0xf4162810e8c87)) (q (w 0x14e417688d105e6 0x1abc4cc86770402 0x8041dd42ed8686 0x144a1ddc1070a72) (w 0x148447845139356 0x136458a8ce28c9b 0xc2c1b146518c9e 0xe8e1d183a48617))) (q (q (w 0x194e2df807715d1 0x119c22b82571591 0x181c0d781e106d2 0x159232cc5f3119a) (w 0x96c2db465b8942 0x332a152c2a5059e 0x18cc6eb45b7807e 0x3cc0c346339116)) (q (w 0x954475418780ee 0xb2606582c88cbb 0x1aac2e886db05d1 0x67232fcae30c4a) (w 0xec42143938726 0x174c610403b91ea 0x19a64d781528ccf 0x6bc52280cb0665)))) (q (q (q (w 0x18f419886188667 0x19be4e081528c33 0xd2a338c4bd13ed 0x9e442186a30682) (w 0x1615e8005014a 0x2963098a490c29 0x15f42e7802b0019 0x9e617e86031862)) (q (w 0x9e45b880f30b39 0x1ac032800c84f3 0x3d4210434b8f2a 0x243c6b28cf681eb) (w 0x358c25484ab0dca 0x10862c285f3015e 0x358c6a083451955 0x243c2c28cf71692))) (q (q (w 0x12ac1ee46038be6 0x1072121c2430b1e 0x2543ca40218042 0x10761a1827687bb) (w 0x3fe07f81030c8d 0x1e32309cb190f71 0x1fe21edc49307b6 0x1eea249c7eb00c2)) (q (w 0x18563de87b9008e 0xc2a323c059027d 0x6c458a865b0dca 0x7a60f487948617) (w 0x173206ec0dd05b9 0x19ce48f85bf16ca 0x1a33ac4a51059 0x14e400346798a82)))))) (q (q (q (q (q (w 0x19fe29a80068cf7 0x1882033c0670f29 0x8fc3ca462181d6 0x1a065e783a4847f) (w 0x6740cc808116a1 0x2e941ec8998833b 0x1a1e2e989570d0b 0xd8c2b782750e6d)) (q (w 0x4fc09c8369006a 0x64047456f8186 0x210c344c03b011f 0x354404b81de8d1f) (w 0x1d54023874a8d23 0x18d40d386978e9a 0xd4c2ef822b110a 0x2c10180630082))) (q (q (w 0x11c43641a785fe 0x273c40e422b8996 0x221c115881f091a 0x53c26888850c6a) (w 0x2c10181a7028e 0x46c17f85e50342 0x132c115885a8017 0x16ec00784390f96)) (q (w 0x2b2005c2ff0016 0xb720d3c0410b12 0x69c00682038046 0xbfc08d8373130e) (w 0x51a005c00b01d2 0xbfc0d080ed0406 0x69c51942038236 0x2e00587ce834f)))) (q (q (q (w 0x8ae0d4813108b1 0x51c0d385170015 0xbfc0d0800b0456 0x86a005c2030236) (w 0xb741a989770252 0x3dc2d48d39083e 0x8c0aa41a78916 0x343a58caf00ee)) (q (w 0x6843b180470356 0x55609281290016 0x8c01383910d2d 0x5543b3800d0356) (w 0x2c0d08129024a 0xd7411640238bda 0x12740fb8539105a 0x22a44fe82fb0f2a))) (q (q (w 0x30ac01141558342 0x15f40e480ad02aa 0xb6c16e85890fb2 0x17a423d82670aea) (w 0x17ac2f281a708e2 0x5b42018a128047 0x10c1d98195074a 0x556040826705f2)) (q (w 0x11c4508caf0ae1 0xd3419687cd05b2 0x1a5c0aa82fb015a 0x2dc400687630356) (w 0x69c01180f301c2 0x2c0d085eb04ce 0x5fa011c5ed02ca 0x5b603b8581031e))))) (q (q (q (q (w 0x5fe3a081af0e9d 0x63e0d581b10ed1 0x65600385e910ed 0x6540178c2d0fbd) (w 0x2dc407981f105ba 0xbec142843e805f 0x1674056857d0b42 0x3cc0f881ed0056)) (q (w 0x34020843e832b 0x16a469c82b306a6 0x1c21087df0ffe 0xbc0ca85e90ffa) (w 0x1fb4402849b1006 0x5fc2f58763035e 0x1794011800b031e 0x15f404a417f8342))) (q (q (w 0x5fc43b87571862 0x126c40185e9005e 0x1d8c0d788050fda 0x2c2f280230bd6) (w 0x6bc2ef87708047 0x7e0058023003e 0xff420187450a35 0x3cc03b8b35041a)) (q (w 0x26a011c00d0106 0x3cc0f880770b42 0x99c5b88caf04f2 0x5b2017c3530106) (w 0xbc2be8b7101e6 0x1d8a017c01f0342 0x25637c80778016 0x173c006402f805e)))) (q (q (q (w 0xd4c056857d03da 0x2dcc4c3802282db 0x17a417d82790442 0xb6a011c61f02da) (w 0xbec0208155051a 0x25ec52882d882ab 0x2b42be85b3046e 0x11a4657815506a6)) (q (w 0x25401180090102 0x260d0801f005e 0x7e3c581a50ee1 0x2c3b180090395) (w 0x8e0e580768013 0xbe24885770c31 0x1d5424680f712b5 0x3dc0f785a482ab))) (q (q (w 0x5fe02387cc82db 0x17ac0aa818f8f96 0xbc0b6824d0922 0x6ac00483010342) (w 0x185a017c02300ee 0x13ac25a83a50af2 0x2b424886970766 0xe942bc846e82ab)) (q (w 0x3dc20a81b3171a 0x4a4248833102aa 0x63c2464129815a 0x2d42094c1290b4a) (w 0x35416f8183004e 0x9e24883310c3e 0x172401385eb0251 0x2418081a1005e)))))))) (q (q (q (q (q (q (q (w 0x9e01180770356 0x3cc19480790301 0x11fc0af800d168e 0xbe25c80b1025a) (w 0x2040388745030d 0xcb418980a115d2 0xca403c84070572 0x6ac00587490972)) (q (w 0x2417e81a10046 0x1d140c2407180ee 0xae41898ae90322 0xd4c056857d00f2) (w 0x2c8412840d5880e 0x20fc189895100f6 0x345b8819d0102 0x3ce06a8407030e))) (q (q (w 0x5cc0418d3b0419 0x4b6203857d0253 0x2145b8815d0115 0x123c3a2883f0766) (w 0x3840c1408b880e 0x22c070c0f302b6 0x22e3aa80d5025a 0xcb42be80ad0251)) (q (w 0xbd40cb40d5880e 0x233423840f38336 0x384229848b0fb2 0x6ac045802701aa) (w 0x24180802300ee 0x2542f280710342 0x195456b87d080e3 0xf8c40a408b9aca)))) (q (q (q (w 0x256410881b101e 0x96c1b08c7f0116 0x73440640d58466 0x35463f8d230116) (w 0x1f3404a83610466 0xde4382800d0066 0xa54029841f06d6 0x64c2f4809d0136)) (q (w 0x12741d2807b17fa 0x3dc3ca84e3081e 0x68424586711a72 0x8c24380770496) (w 0xc042f280270c82 0xce038800905fa 0x57c25a808101e5 0x100c28d83a5001a))) (q (q (w 0x3dc69c86710066 0x190401181a10916 0x9c004830100e2 0x20401740338bca) (w 0x57c25a8c6301e6 0x62c220402f8602 0xbc1d284ef0806 0xb7a017c3010e8a)) (q (w 0x110404e832904be 0x13940bb817502e2 0x21433883fd01e6 0x2c0d0802f097a) (w 0x1c42f286410046 0xcc0048301004e 0x2603b81ab0e92 0x1f3a005c3810791))))) (q (q (q (q (w 0x2603b81af0012 0x8e3dd801704c5 0x1592013c3ab19ad 0x196c57d402f8156) (w 0x230428040339586 0x1de10c855880e3 0x2dba00dc1530035 0x18dc1df40858382)) (q (w 0x25609289868117 0x170204dc40502a5 0x273c0a9409d8212 0x3862c881f281ab) (w 0x38a079cdd902a5 0x163429540e3836e 0x4962f981e08213 0x90a094c1b70ab5))) (q (q (w 0x73c3a9412d870a 0x2be29a80ae82ab 0x9220aec257088d 0xc343ca416d89d2) (w 0x1e520b9c5f102e3 0xad43ca41758aa2 0x60615b879482ef 0x1e520c1c1e30f29)) (q (w 0x15343ca41858a9e 0x6462a287948317 0x1e520c9c5470f29 0xac43ca41958576) (w 0x67615787948337 0x1e52037c06f0f29 0x1ac3ca406d80da 0x196032879480d7)))) (q (q (q (w 0x1e520d3c1e70f29 0xbf43ca41b38606 0x73610787948397 0x1e520e7c2110f29) (w 0x8543ca41e18426 0x136026879483c7 0x1e520f3c9230f29 0x8e43ca41ed8476)) (q (w 0x7c611e879483df 0x154a0f9c2250441 0x8941874203844a 0x83e1128310841b) (w 0x1a32108c2c305d9 0x84e0b88175087a 0xbcc161827d0d0d 0x2ac1be421585de))) (q (q (w 0x852055c4db079e 0x17cc1a18ba5158a 0x4ec00982d2842b 0x24c2b7421b818e) (w 0x222a049c1a50186 0x119c25384cd0ada 0x66c12842218be6 0xb2416841818302)) (q (w 0x2dc417d4225857a 0x147c4b5422b83c6 0x1cf2116c10712c2 0xc6c0a7423388be) (w 0x5c3b2423799e2 0x19c00642398ee6 0x78c09782fa8477 0xe401e813a825f)))))) (q (q (q (q (q (w 0x8f629f83968073 0xa8a121c1a707cd 0x10ba124c8bb0166 0x2b644eb424d8726) (w 0x83c076425796ba 0x8da076c149029e 0xe542f8423799fe 0x5ca12dc98d110a)) (q (w 0x8212fc63902ea 0x7a416e4021804a 0x98e03388c4804b 0x52c0a7806711a9) (w 0x9f61d58c8484f3 0x288a142c3b5167d 0x1644505428d8012 0x35f416642af868a))) (q (q (w 0x2744312885313b2 0x2602158c5f309d2 0x73c02182510306 0x94625b8a168087) (w 0xace0c581e91751 0xe8a021c04303d9 0xad621889df063a 0x19c036c06d0019)) (q (w 0xcbc0c182d8856f 0xc7c3e542b98396 0x1c3dd42bb846a 0x1c3e542c38f72) (w 0xaee2f182ba859b 0x1c169c5e30f99 0xbb60c182e085bf 0xbd623180ab09a9)))) (q (q (q (w 0x2f6a17cc23b028d 0x62c0f4850f06d6 0xc0603082d285fb 0xc043ec82bf05f9) (w 0xaec16f852d033e 0x10c0368980833f 0x3a417083270336 0x7a402680dd0316)) (q (w 0x1f3c0cf87ca8087 0x1b402382d280db 0xbb42e6406d8f96 0x2cfc42c419b809a) (w 0x133c610419f8ad6 0x49c51d42bb8752 0x912093c56b05a2 0x6415e81dd0576))) (q (q (w 0x143215dc8bb11d6 0xdac28942d38aaa 0x6a414142e18822 0x7be13081ee8507) (w 0xbb63fe867f0fd9 0xada17ec5e100d9 0x1e22089c1510226 0x258c28743019382)) (q (w 0x113c137430383d2 0xc3652684651686 0x6dc03c81770141 0x2860c8830280f3) (w 0x35c34783b70cd5 0x128c26c40d78032 0xa0c18a826f07da 0x1406b41778352))))) (q (q (q (q (w 0x23ac45d82bb03ae 0x674149400589a6 0x169c0f083590106 0x2fe05f84128107) (w 0x2c720ebc5eb0f85 0x47425d41e18382 0xc0e2338a268527 0x3fc09a869510d5)) (q (w 0xf1451440ff91ce 0xaa41008d190742 0x6c41fa8650826b 0x28a409a8c870026) (w 0xaa41008d190742 0x183413e84288027 0x157c2fa8d470f22 0x31da09ac2a9121e))) (q (q (w 0xe2a02cc0591296 0x4dc68289f31b26 0xcf4154820103fe 0x41c09a82a10dc2) (w 0x8c414c8654826f 0x4d41508137190e 0x15041548059020e 0xaa409a80590282)) (q (w 0xa3209ac1070a82 0x17844f74137850e 0x14e40b1414185fa 0x5060a082de82c7) (w 0x1f2a0ffc5e30fe1 0xcf40f541418282 0x1a434041eb8682 0x1a3c47540698ca6)))) (q (q (q (w 0x574303427d9176 0x266c23580aa82bb 0x7a40c581f08157 0x1ae035862685bf) (w 0x1df4055c1a90155 0x1df405587ce85fb 0x7ae0f58448861f 0x2e820e0c1c1179d)) (q (w 0x381a188c433110a 0xd6c3ed43138b3e 0x1f6218ac7d50bc6 0xc5426a84630982) (w 0xc563ea8a4d074a 0xf2c18dc6e508a9 0x29143ea8a4d062a 0x257a18ac5e30fb6))) (q (q (w 0x293418a877d06b6 0x178c3e587db0faa 0x1f541d3835a862b 0xc6a18ec5e30fb6) (w 0x291418e84d907da 0x178c3e587db0faa 0x51a18ac315074e 0x27a091c1b30246)) (q (w 0x27e0db8bcf0dfa 0x6d409180b30625 0x1eda189c5e30fb6 0x2c1c15b831312a6) (w 0x136c229846104fe 0x9fe2f187db093a 0xc4c15b80db0129 0xaf41a18c10812b))))))) (q (q (q (q (q (q (w 0x2c1c33b80950f6e 0x1f6c3b184231612 0x65404f40958bc6 0xfcc3a4806f0627) (w 0xbd43ec84c1012a 0x9fc26680bf07d6 0x32c419040958ec6 0x70205fca5309b2)) (q (w 0xe943a4806f032a 0x130405f83cb07de 0x136426a84630fb2 0x29142d78763012a) (w 0xcca04ac5e30fb6 0x1f6c25384db08c2 0x9fc266841284ff 0xc4c3a4427f8196))) (q (q (w 0x16bc05f83ef0982 0x178c3ed84d907d6 0x14c13f8b0d0fb2 0x291404a80cb027e) (w 0xc542f187cb0fb6 0x25433187ca812b 0x2f3c1ff809e812b 0x1bb4097409f832a)) (q (w 0x234c09140bf8366 0x48e0d9806f010a 0x4be0cc815b056d 0x2fe08e80bf0245) (w 0x2fc3db83430449 0x27c322842308a6 0x1f6c6c187d90982 0x6840d8874900de)))) (q (q (q (w 0x2fe26585ed0bc6 0x1edc1a182c90825 0x1d8c21180bf0bd6 0x6bc04a85e30fb6) (w 0x25428b87cb012a 0x2f3404b8d48812b 0x178c27d87da812f 0x2cfa05fc095151a)) (q (w 0x1f5a091c9f91436 0x6dc04f415b8bba 0x6660c8850c813f 0x21608c80850019) (w 0x201213fc0a71519 0x159c1d242f58bc6 0x18f425c81b90c62 0x18dc31883a48627))) (q (q (w 0xe92045c1b90116 0x18f41f2804f04a2 0x7ee0ce81fa84a3 0xc5640c84630fc9) (w 0x106218dc8ad0ec9 0x122412884b1096e 0x3346bf42518862 0xe3a066c2bd0176)) (q (w 0x20bc103431d886a 0xd3a103c2bd147a 0x26020c6c1bd031a 0x22a111c1ed0446) (w 0x181a045c48b0412 0xa262f988cd0512 0x51a02bc0570ca9 0x46c0da8d39056e))))) (q (q (q (q (w 0x22f218fc0eb0366 0x522190c88b0bee 0x98c11b412f825e 0x10e40d981bd001e) (w 0x309c2a48762801f 0x1d8c061899c846f 0x98e3eb85df0efa 0x1f6a194cb170ef9)) (q (w 0x1f64194832d92da 0x12bc3a4432982b6 0x1f3c25287d50376 0x1f6c0ad82630f9a) (w 0x1f342ef823684c7 0x1f3c3ed87d702b6 0xd940b8810c846f 0x22ec1a180a70166))) (q (q (w 0x1f6c58781a90fae 0x1df403087d30faa 0x1f5c2ed815b0f9a 0x1f3c3be81a90652) (w 0x1f5c2ec8263046e 0x8de2ec87d6821b 0x30c44788350f6d 0x93a131c099034a)) (q (w 0x14145cf820d0286 0x5c431d84370912 0x1f640a987cb0a0a 0x349c43041438fae) (w 0x1f4c3db87630286 0x1f3408687d70bb6 0x1f5404c815b04c6 0xadc17b40998efa)))) (q (q (q (w 0x2a605487ce821b 0x6142cb819d03e1 0x1f3405488608287 0x4320f8c15b0fae) (w 0x1d8c13d817101d6 0x2643e6815310ae 0x4360ad81f10fae 0x93e0da811304f1)) (q (w 0x1dcc22e80eb0876 0x1f5c04c81f1021a 0x106a086c7cf14e2 0x215c24b876301d6) (w 0x1f34086809902a6 0x1f32086c7d902b6 0x4340ad81f1853e 0x5e407d410d8faa))) (q (q (w 0xd2c0a140fb8646 0x267c1af840b0a12 0x73c3088c5509ce 0x3ec26b866d02f2) (w 0x10dc13d863b0922 0x83207dcb9f07ee 0x2e7c07d80eb0bbe 0x4343e587d90a0a)) (q (w 0x1f5c0ad87cd02a6 0x119c6b940998132 0x1f5c078809881f7 0x2663ea87d710c2) (w 0x1edc0ed8bcb111d 0x1eda078c7d70bbe 0x14143e7410d8dfe 0x50e0a987d90f96)))))) (q (q (q (q (q (w 0x93a0bcc1250e71 0x10ec0b940eb81d6 0x3ae075877a82e7 0x1f620e7c15b0659) (w 0x264078876304be 0x3c43b1420d8fae 0x73c288820c849f 0x3aa12fc0f110ae)) (q (w 0x1d8c0b885df1336 0x215c0e7820d04be 0x17643e580f10fae 0x23743ed40eb8fae) (w 0x584075815b0f9a 0x2182075c7d7161e 0x3ae3eb80eb0c36 0x2643eb83e1049d))) (q (q (w 0x3ae3e580eb0f9e 0x56c3e6868302a5 0x1f3c3eb85d901d6 0x93c27d821281d7) (w 0x3c607580990fae 0xec43e88865117d 0x1f6c07887b7060a 0x1f5c1278213087a)) (q (w 0x1f5c2ec80eb0132 0x3ae25982d08133 0x3c62c584a70c45 0x204a05fc0bf0131) (w 0x284c1fb41618432 0x20bc44c82d482e3 0x148c2db8524839f 0xd8414d85b1041b)))) (q (q (q (w 0x1e1a093c5d5024e 0x21c3c24213810e 0x181c2aa82130332 0xb542e981c913c2) (w 0x1b5c071419985a2 0x71424584bf06ae 0xcdc04485fc81c7 0x20c1a58caf00f2)) (q (w 0xc4a041c4bf0372 0x7fc40a41c58982 0x1eec2f187c883ff 0x86617a87ec8427) (w 0x2eb2127c2bd1a59 0x3ae15e834301d6 0x1f1a12fc26b1005 0x120c42c42638046))) (q (q (w 0x9e61a182c884d7 0xbba13dc65d1785 0xaf41a38d2f0d12 0xec13c808e8537) (w 0x2ebc29b88bb11d6 0xd409f42798686 0x14bc3e940358272 0x1fcc2f1881a856f)) (q (w 0xbd654187cc85df 0x58217bc5e70fa5 0x26415b842303ea 0x6bc4a987da83eb) (w 0x262182ca8d0bc6 0xc1618281f108f2 0x23ac12a833d049d 0x6bc45d836906c6))))) (q (q (q (q (w 0x271212ac2bd1666 0x504249419d833a 0x18a42e883cc8627 0xca61a18ba50cbe) (w 0x834605858f0711 0x4088821b0baa 0x1acc37086570006 0xe2b586ab0d46)) (q (w 0xe454e80370a4d 0x17541608655006f 0x15ac359800305a2 0x28e44a7813a8007) (w 0x175416081d5006e 0x167c0d582d105aa 0x108c07580038006 0x1f3c50187ca806f))) (q (q (w 0x7d418280370166 0x12b436e8708806f 0x17e429183d305d2 0xd1431286290ba2) (w 0x21e410340398b22 0xe41a1827b1256 0x32c00180eb8196 0xc142118039006e)) (q (w 0x40402b403783ea 0xd609c813f006a 0x26402bc1f90f99 0x3ac01c80028223) (w 0x126c08880470196 0x7d41828099006e 0x1f440ac87d48007 0xc1404987cf0efa)))) (q (q (q (w 0x26400185350a62 0x5c0f8400383ea 0x26413f8056806f 0xc13f849b02fe) (w 0xe04c81f5060a 0xe604c8a8300ad 0x1034049c1410fb5 0x1f6404c80030072)) (q (w 0x42411089028007 0xe6505882d1162 0x1e02075c6590005 0xbd2088c78f0bc6) (w 0x5043f5413b81d6 0x3ae0758e3882b3 0x13620bfc467048d 0x5fa0eac4a31292))) (q (q (w 0x75405b80c71b5e 0x7d63338608818f 0x15ac53b81af018d 0xea412a82751476) (w 0x19640d7890b14ae 0x31e00180eb0276 0x3ae1d785631559 0x249c21381050715)) (q (w 0x73a082c39b0952 0x41423a80cb01a6 0x21c2ae86e10e06 0x29cc691825d121e) (w 0x21e2f98125119a 0x32bc041817b02e1 0x34e424580e30696 0x1edc3a482090372))))))))) (q (q (q (q (q (q (q (q (w 0x18043e987db0efa 0x26402381590556 0x59406181988107 0x20e04387cf0106) (w 0x21e04c85350c05 0x15ac135812705a1 0x34e04c853510b2 0x1e4165808909d5)) (q (w 0x34e4245834b195e 0x1edc3a484bf0412 0x2cc30087db0efa 0x56406987cf0186) (w 0xaac041867f010e 0x308c65a40798132 0x9a041c341057a 0xa942258dc50b0e))) (q (q (w 0x20c29a822d049e 0x25ac10d8643016e 0x20c445d833d0682 0x23ac1e38ced020e) (w 0x9e04c8079057a 0x1e671c8bcb1c45 0x20b409983a91ac9 0xa2406284a9124e)) (q (w 0x348c1da812d0186 0x20e04c8047119a 0x222c25482650e6d 0x9ac16a8b3f03b2) (w 0xed409682af0ad6 0x1f3a043c8cd1a46 0x20e01380870106 0x1df4043c4bf0115)))) (q (q (q (w 0x56406187db0faa 0x1f3c0398099008e 0x31c01380790106 0x10c41eb40278006) (w 0x2cc3e6877d0f96 0x1f3c01380cb0186 0x17ac4ce4073818e 0x9e03980270f9a)) (q (w 0x9c3e681eb1519 0x1e6135819e80e7 0x20e6c4826b02f1 0x4cc4938dcb0511) (w 0x181c1da80c5104a 0x196406185f3119a 0xc03980830196 0x7ac71e4003804e))) (q (q (w 0x1d8c01380030fb6 0x9e0a982388007 0x632039c41d0f6d 0x20e31e804f809e) (w 0xc09880cd05a1 0x2261a1803b057a 0x3432045c5e703fd 0x1eec19d81b3042e)) (q (w 0x1fc4001841d04ee 0xc00787b6816f 0x17a430a40c38f9e 0x26415b84230186) (w 0x107430287d8818b 0x38e4062861b056e 0x6ec1f440c58fa6 0xc0988004818f))))) (q (q (q (q (w 0x5c3ec8005818a 0x9a404c840d0a2a 0x23c16840cb85ea 0x3360018131059e) (w 0x210c18380d38076 0xaf42068515018a 0x32e06582690686 0x332071c53b0491)) (q (w 0x912082c2bd0216 0xb3c00c80030262 0x105a085c2bd05a2 0x1fe2093c0990282) (w 0x3140a08127016e 0x7c404c80cb0a2a 0x31406580950196 0x26205bc0990a2a))) (q (q (w 0x360c3dc41278126 0x32c05b85e90267 0x32c0938515018a 0x10a205bc0cb03e2) (w 0x49e252850304e6 0x3140658095016d 0x15a205bc0990a2a 0x127c35a86e502fe)) (q (w 0x42c19e82a10946 0x2ccc15d822904fa 0x134c15e80030262 0x5c3ec840d000a) (w 0x2ec0ee40058132 0x1f54071844b19b6 0x137c27083eb0c6e 0xaf404c840d0262)))) (q (q (q (w 0xc0de88bb0872 0x279c35940cb897e 0x122c0fa8a770efa 0x2ccc68c80cb08a6) (w 0x23ac45d8019057a 0xef459e84e08033 0x12fc00c82350c6e 0x31405b87db037a)) (q (w 0x1f6404c80030872 0x125200cc099002e 0x1f3a062c6370872 0x1617a80050032) (w 0x1edc00cc31f0ef9 0x30c00280030156 0x3c3e74005800a 0x5c00287d8801f))) (q (q (w 0x1eda002c7cd0132 0x32e00280c3935e 0x12ac254807f19ad 0x23344168363076a) (w 0x103403fc3431a46 0x1f6400280cb0f6e 0x62002c099002e 0x1400780030156)) (q (w 0x26400b87d90006 0x26bc09940058f9a 0x2ebc29b8104801f 0x3c3e78615008e) (w 0x2dc002806d0fb6 0x3e00281f10132 0x18a200cc41d0f81 0x2a1a065c9590c9a)))))) (q (q (q (q (q (w 0x54c3e7852d057e 0x1b43f58471000e 0x1b604c80b7000a 0x143e5812711e1) (w 0x3e036800f05c6 0x3c3e780470f95 0x163e680050132 0x9e43db400f9506)) (q (w 0x1421180030262 0x2240698bae80db 0x108c20682bd0686 0x3e00787b7000a) (w 0x26400780950009 0x89415e80cc81a7 0xd0c0448baf0076 0x13a01dc0050846))) (q (q (w 0x93419d8257199e 0x10d408e81bd0972 0xc01d87c70f7a 0x108c06982b7016e) (w 0x1421182f5000a 0xcec097403b80da 0x70c164811d0972 0x22ec21a81110166)) (q (w 0x1fac109821911be 0xc00780d30076 0x3e00285e30846 0x2543be8bb70fb1) (w 0xc1c00280030132 0x8d404187ce8077 0x26401d886d0fb2 0x1421180b70006)))) (q (q (q (w 0x282a01dc7b7001e 0x241400c83430a32 0x3e01d800f016e 0x66236845b0a51) (w 0x178c3ed800f0f6d 0x1600285eb000a 0x143bd80a70f0d 0x2246598812801f)) (q (w 0xc09880a704f2 0x2fc3db8423000a 0x474063403b8bce 0x22ec1cc80b30eb2) (w 0x17b4001803b0426 0x26400285e30846 0x1ef427d82188077 0x2fa036c0050846))) (q (q (w 0xc036803b0866 0xa5c06f403b8bd6 0x1471f8739000a 0x17b41078b6080db) (w 0x70c21a8099000a 0x1902041c0030076 0x138426f83a50802 0x2642f185ed1366)) (q (w 0x12e4001834f086a 0x20e2f58082812b 0x33a40b78c9b0129 0x1241d28197091e) (w 0x4841a784b904ce 0x36c073800d063a 0xec21a81c30106 0x182c00240498006))))) (q (q (q (q (w 0x42ea8d328107 0x38fc16887c10146 0x224006806d0ad6 0x278c00780450166) (w 0x83c2f388510296 0x47402484350bda 0xc1a78383037a 0x26421180050076)) (q (w 0x2f4c0a540018bd6 0x17b4001820f0426 0x42f580050132 0x10d4211811d037a) (w 0x27ba000c0030076 0x404c80050bce 0x103402b87d88003 0xee04c8001001f))) (q (q (w 0x116001813104f1 0x32024c03b135e 0x35c05188290782 0x72408c80ab0222) (w 0x3604475874d0fde 0x4c45e988bb0732 0xcd420680010006 0x89c6c7406d800a)) (q (w 0x1b8425185c712d6 0x2ac150810b011e 0x4c422488bb059e 0xaf453383350006) (w 0x1034024806d000a 0xec00285ed041e 0x227c0bf40498132 0x10a44788dcb007a)))) (q (q (q (w 0x115c08481230582 0x2334691839d067e 0x17cc33a8c41094a 0x14001813102fa) (w 0x12602487b6807b 0x2ecc0de837b0d61 0x45e9823d0fde 0xc21c8099000a)) (q (w 0x2824006406d857a 0x2ec27a8b5f02a2 0xcf447581550146 0x112445d8bd30682) (w 0xc3e78439000a 0x142f6820f00da 0x1243e780990076 0xfa4413815080db))) (q (q (w 0x1d1c0e38b5b118a 0x1b4310877b0106 0x83c02487cf0872 0x26400285ed0006) (w 0x4c414d856a8093 0x8bc025406d8006 0x239c1758507085a 0x341435788bb0c9e)) (q (w 0x305433a84a500da 0xaf453383350692 0x114c20d404b800a 0x10e42b58a770166) (w 0x724140406d8006 0x4c4053850b00ee 0x50424980050006 0x1f6400087dd0132))))))) (q (q (q (q (q (q (w 0x2e40e8850a8113 0x4c43ee87f30112 0x124c16180050006 0x43ec80990282) (w 0xf5447840898092 0xd0c51086291332 0x224252827b014e 0x143ec84930692)) (q (w 0x1243e782c30282 0x1fe2044c0990002 0x2240a0813104f2 0x402482c30006) (w 0x12c3f5408f8132 0x1f3c044808f000e 0x402482c30282 0x43e6404b8132))) (q (q (w 0x29c03b86050113 0x132c16180050fb2 0x1240a0804b08e2 0xb0a03bc0010132) (w 0x5040258471008a 0x1dc00080990092 0x114003807e808b 0x12c265847100ee)) (q (w 0x402482c30282 0x13ec00240458132 0x1240a087f90586 0x1faa025c0010132) (w 0x14025867909f6 0x402482c30282 0x1f62022c0450132 0xf47164049802e)))) (q (q (q (w 0x2243e7804505c6 0xc310803d8076 0x2b1c59f404b8efa 0x11cc03c816900aa) (w 0x1469188cd024a 0x1dc06287da80ef 0xec01e8439072e 0x1f5400180050096)) (q (w 0xdc419f823280ef 0x352469188cd024a 0x2e4203cc0050552 0x1b41d98097167a) (w 0x1e43ed84bf0e92 0x288c19d81a10236 0x11417180831a92 0xa1c001803d0872))) (q (q (w 0x14025803b00ee 0xee00080568007 0xc04c82cd0111 0x103401d80988007) (w 0x1f6429c80728077 0x26400280030076 0x1404c89ef0bd2 0xc4f78a6b0006)) (q (w 0x1f3a01dc0050132 0x3cc2f98c8903a6 0x1f343e587db008e 0x14001853903e2) (w 0x404c803b0282 0xe24e83b88003 0x1f4c54783830785 0x16f44b784330f6e))))) (q (q (q (q (w 0x1f6c4f780010fb2 0x13416e40058bc6 0x444281e90077 0x17ac2f38005007b) (w 0x116007800582b6 0x21543eb863904b5 0x96a025c001081a 0x1b600086390876)) (q (w 0x1f5c2ed86c5161d 0x12e3e681db0096 0x22140258c530f9d 0x1f6400280450002) (w 0xbcc01f8722800b 0xd0c14e8961147a 0x15041548059020e 0x4e40f18b44807f))) (q (q (w 0x9405988c106c6 0x95a022c0090396 0x16141a1829d01fa 0x1600287628097) (w 0x16600082b30fb1 0xbd4039c4090f9d 0x1f4a03cc01700ef 0x179c11a807f8096)) (q (w 0x5c17a80790862 0x143ec80590faa 0x1e63ec8479151a 0x178c12880730fb5) (w 0x5c20482f48107 0x10c402582f68113 0x22454187d50f9e 0x1f640028083141a)))) (q (q (q (w 0x3e0078a8d00f2 0x3c3eb404b82b6 0x141416b84d6801f 0x1f3a03cc001173e) (w 0x2a40024083821a 0x3c03c804b0f9a 0x1600788610fb2 0x7a43b188850075)) (q (w 0x26bc002400f8002 0x1461585bc8077 0xc62025c7cd0002 0x137a03cc3431a26) (w 0xfec0de84bd1856 0x22141ef82c7074a 0x22600080050872 0x283403c82a91785))) (q (q (w 0x1401d87cf0112 0x1d8c007804b0fae 0x19cc0e083fe8097 0x21244c3800d00c6) (w 0x6d444285bf00d2 0x1d22031c0010412 0x2ac3be80630732 0x4c71b4069800a)) (q (w 0xbd43ed80690faa 0x1a6002804b007a 0x524424837b0061 0x80c0e48053037a) (w 0x180428a83a11452 0x1f541548439110a 0x31471b8001000a 0xf403487cf0fb6)))))) (q (q (q (q (q (w 0xc63b187d70096 0xd44094834b0339 0x6fc25f80f70916 0x1dc018403d8002) (w 0x1df419381808097 0x1f5400081e905be 0x35745278c8703ee 0x4f400880b300a6)) (q (w 0x10340d780ab16fe 0xc40258107000a 0x9ba034c7cf0002 0x141c0d783031b4a) (w 0xc40258005020e 0x1df2025c7cf00d2 0xbd412583431776 0x12c034c0010f9a))) (q (q (w 0x14843e940778062 0x2e9405e842b05e6 0x22608385f30686 0x19543598ca3129d) (w 0x1a6c12c80b51aba 0x6945df813d0022 0x2243ed80870efa 0x1f5400281070316)) (q (w 0x1de025803100ee 0x18b404481910fa5 0x32bc01e408f820e 0xaac3a4403d8412) (w 0x2443ed877d007a 0x1a4047803d820e 0xc40258077000a 0x2b1c117826c8097)))) (q (q (q (w 0xbd43e98a8f0516 0x1a64b2805513de 0xa2c56386851359 0x145402a82f50be6) (w 0x2802034c00500d2 0x1d243e7877d080e 0x6940d781ab0f9a 0x1ffc125878880ef)) (q (w 0x6bc0d280770fe6 0xbd2034c00100d2 0x1de03482a9119e 0x1df43e7824b0f99) (w 0x1dc0d7808f8002 0x12c03482a9136a 0x36946cc40698062 0x1b743278c8713e6))) (q (q (w 0x1c4c02a86af020e 0x1de12c869b0022 0x150c3e94091820e 0x21c3ed83bb0112) (w 0x6bc00287cf0efa 0x4d2044c091034a 0x2243ea803f807e 0x1a404881af000a)) (q (w 0x2bb2018c04b0062 0x402e404b875a 0xc601887d680bb 0x7a43db83e70ec5) (w 0x17ac3e640698002 0x84c61585728113 0x14f2048c0010ec2 0xc43db40958062))))) (q (q (q (q (w 0x114c2f28b04812f 0x2660008005023e 0x1f6c6b282f106f9 0x1540ea802f06c6) (w 0x400280090bca 0xc404b87cf00d2 0x2643b1402f812a 0x102017c097005e)) (q (w 0x72c0f6823f04c2 0x112018c00103c6 0xa1469140458002 0x13b41458ac7119a) (w 0x4002800900aa 0x244ba85af1c5a 0x40178097008a 0x1db4345876e805f))) (q (q (w 0x177401740458ec2 0x15fc2e1822280d3 0x143407b8377011a 0xb642f882dd0a1e) (w 0x18040f481e7030a 0x401785db000a 0x1a603487cc812b 0x20c04bc861005d)) (q (w 0x25421b800f00d2 0x122c26e400f805e 0x96c3b140958002 0x44d787cf0c7e) (w 0x28e08381a28133 0x1a404c80a78fa6 0xd0c002800f0bb6 0x20c42b4099805e)))) (q (q (q (w 0x17b42068099086e 0x112041c069005e 0x176c01d87cf00ea 0x142f98069005e) (w 0x29a002c0010106 0xd0c017803b8bb6 0x25c0078069000a 0x3e00084f6800b)) (q (w 0xba002c0050f6d 0x240a002c0050bbe 0x1f6418d802f85a6 0x1dc40a087751752) (w 0x62c0f48005009a 0x415940458002 0x20e17087ea80d3 0x62c0f480050059))) (q (q (w 0x1f5a022c0450002 0x1343b140978282 0x6a418640998002 0x22c4053c7d50efa) (w 0x143e587b70686 0x7a43ec85ef05ea 0x2d600080450132 0x233430983250629)) (q (w 0x2d400282f50c02 0x20b2022c763008a 0xee2001c3430006 0x2d61a182011a3e) (w 0x1b8a05bc0050f95 0x2a741c4810f0cfa 0xbcc2c7851d058a 0x8041e88a8f11a2)))))))) (q (q (q (q (q (q (q (w 0xffc48f40b98686 0x3a40dd895b03c2 0xbd205dc0010662 0x179c3e989ef0172) (w 0x3a42ff8084817f 0x2fc3db40858002 0x1163e680450fae 0x334426d8add160d)) (q (w 0x265c3ad846512be 0x31e0d48786817f 0x240c5058a770211 0x179c40840cd88c6) (w 0x12944d784fc81a7 0x1a43ec83db0106 0x5040f4818b0086 0x10e0008045000a))) (q (q (w 0x108c00289af03e1 0x17cc07984f28107 0x1ee413180230c26 0x108c00284ed0106) (w 0x20544d58af88047 0x1c208853906d6 0xc4c3f5839f0fb2 0x50421180430046)) (q (w 0xa7a011c045000a 0x2052021c0c3000a 0x206c1cf867f0142 0x140a080430fd6) (w 0x19e43e140438002 0x19e440d40a18f72 0x10c05080830fd6 0x140a080450046)))) (q (q (q (w 0x1dd44d780268047 0x140a080230ec2 0x1872011c7d7008a 0x5ac19540438002) (w 0x10240028092808b 0x12a011c0230f6e 0x2b0c26a84db0942 0x40db86728097)) (q (w 0x8e01187d68107 0x2dc2ec86690fb5 0x1edc01185dd0f9a 0x24e21e83b08047) (w 0xb6a050c00105b9 0x407b40c38002 0x36e00082d681af 0xcc206fc00101f1))) (q (q (w 0x42bd40e38002 0x3ce000857c81cf 0x162207bc0010b05 0x42ca40f98002) (w 0x2c600080b0820b 0x168a084c0010d59 0x4567410b8002 0x36600080d8821b)) (q (w 0xaa087c0010b59 0x42d9402b8002 0x46600085b48223 0x1212090c0010b7d) (w 0x408b41238002 0x49600085c4822f 0x1732093c0010b95 0x401641298002))))) (q (q (q (q (w 0x4be00085ee805b 0x272099c0010bfd 0x4307409d8002 0x1d60008074826b) (w 0x1c209dc0010b75 0x42fd40718002 0x55600085b88293 0x26320adc00105fd)) (q (w 0x413841658002 0x3a600080e882d3 0x187a0b5c0011109 0x4329416f8002) (w 0x5e6000818682e3 0x7a20bdc00103cd 0x402641818002 0x61e00081a6809b))) (q (q (w 0x47a004c0010011 0x40e5411f8002 0x60e0008182831b 0xf7206ec00101b9) (w 0x401241918002 0x666000819a804b 0xae20cdc0010519 0x4121419d8002)) (q (w 0x3fe00080fe833f 0x1f52000c0010621 0x13a034c7d900d2 0x68631e804f886a) (w 0x2dc0a987cd0f9e 0x68e3b187d90046 0x10d405a85dd102d 0x68c3ff876f0fe6)))) (q (q (q (w 0x2dc0a9802300d2 0x178c02788048347 0x8c14881530f9a 0x11f42f18774809f) (w 0x2dc3ec8005009e 0x54c0d182ef0346 0x14016404f816e 0x62c0c0804d0347)) (q (w 0x5ec01641a78ec6 0x6a601187ce805b 0xbd20d5c0e90671 0x1f5c21a8423016a) (w 0x132410841b38bba 0xf442c8858f11a2 0x11c23885f30686 0xec20ddc2010282))) (q (q (w 0x8c42d87d702ca 0x6a40d980050376 0x13e05b804f034e 0x1d8a049c1650125) (w 0x1f62027c7d5009e 0x1f342f3876d0342 0xd0c18c416582a6 0x13c0d48165034f)) (q (w 0x11c027808b016e 0x11c3e681a9016e 0x28ca045c0b70352 0x1f5a0b2c0e91092) (w 0x22e04581a90126 0x1dc402385e70ecd 0x2dc045876d0bb6 0x1fca045c1a9009e)))))) (q (q (q (q (q (w 0x176c40b80470bce 0x13c0d4808b1022 0x55c209404f816e 0x64017408b843e) (w 0xd0c01180050f96 0x108c0c0818b00b2 0x22c3e540199506 0x163c4ac82f301fe)) (q (w 0x1427683d10a72 0x8041a184230046 0xbd417b85dd0fae 0x6602780190846) (w 0xbe0d48005031d 0x1401640598032 0x1f5c016c18b0302 0x28c3e6408b80b2))) (q (q (w 0x176c3e98343009e 0x6402c808b0fae 0x10c2cd81288117 0x1f2c337877d097e) (w 0x18fc3e687db000a 0x16404587d70a96 0x1f540d4804f0032 0x6040d140198f6e)) (q (w 0xca2021c17b030a 0xd0c0c48d57040a 0xdba027c0190b0a 0x1c1c387864b0d92) (w 0x148c1e9828f095a 0x2d7408185d10bf2 0x161441d8625147a 0x8d4211804e80b3)))) (q (q (q (w 0x1f5c3e980190b5e 0x1f5a027c5e70bba 0xba03ac76300ea 0x21fa017c7d7009e) (w 0x2dc240802f0bb6 0x1f9a00cc04f0032 0x6417a402f82b2 0x5040238804809f)) (q (w 0xbc011804f0fae 0x6443080050032 0x1dc40a087748033 0x13e0a084708047) (w 0xc200cc0190f6d 0x1d9409d808b8316 0x6440c080050fca 0x24e00c818d004a))) (q (q (w 0x1204051c5eb0031 0x49406e800c81ff 0x37600c818d0302 0x14b404d80310046) (w 0x17b402380070f9e 0x640c88181000a 0x22c06e40238f9a 0x6440c08771102e)) (q (w 0x37465f408b8032 0x8c04581850062 0x60417180930146 0x22e00c80090322) (w 0x117c0968ac702b9 0x17cc466836908e6 0x1f7400484ed02b2 0x642f480050fc6))))) (q (q (q (q (w 0x24c01687e68127 0x62c01880710146 0x940c080050fca 0x1a400c8191031a) (w 0x62c0798300805b 0x14c17d8981039a 0xa541b1813f0676 0x60409c836901fa)) (q (w 0x63401280b30322 0xb404580190012 0x140c400402d80d2 0x3fc05b40318fea) (w 0x17a449e82ec80d3 0x640c680250166 0x2dc034802d0146 0x63401280b30062))) (q (q (w 0xc605b80a30032 0x23343a6805113b1 0x1904098820b0b0a 0x8c023847b009e) (w 0x16bc2f480050282 0x28c00c8009005a 0xc40348601016e 0x78c0f7822a8047)) (q (w 0x60409280dd00ce 0xb600c8191031a 0x3cc0b783530455 0x1406a86350232) (w 0x2dc0c8818d004a 0x28c3fa80190062 0xd54115404f8046 0x94088811902de)))) (q (q (q (w 0x13c40f8019031a 0x19bc31a40258046 0x1fd40168771004a 0x28c00280310046) (w 0x62011c043016e 0x240a012c0230336 0xb62f984630096 0x207a018c9cf0f15)) (q (w 0x642f488150cf6 0x10e002802f0046 0x18aa025c0a30f99 0xa625280290506) (w 0x17a43b6867b0ee1 0xc2027c0230032 0x594046403181d2 0x2b402082fb03e6))) (q (q (w 0xc406180f9028e 0x1f3c0238115037a 0x2401185e90136 0x56c092806102a6) (w 0x179402140318032 0x6405b804f0062 0xb40b140318096 0x24276800700aa)) (q (w 0x2dc0a980230032 0x11440040238096 0x12c05b80310046 0x8c02387d68047) (w 0x10a011c0b70096 0x140258023012e 0x1601280190bbe 0x1940cb815f013d))))))) (q (q (q (q (w 0x660db812b0102 0x64006806b01e9 0xc2c3a08195036e 0x2c44d68ae1093a) (w 0x22f4026876f0eb6 0x663ec85f30686 0x1f4c3be838d09fd 0x8e002843302d6)) (q (w 0x2e8c010859301d9 0x4219811d06fe 0x22f400c8c3901ee 0x141a187d90be6) (w 0xa4c07283628033 0x42198bb706fe 0x141a1816b01ee 0x6600c87630003))) (q (q (w 0x10cc08e814d1605 0x86002816b01ee 0x663db80190ec6 0x3a40da818705f1) (w 0x13408e812f0162 0x1f3400c87ca804b 0xb600287d08033 0x64018c4090f6d)) (q (w 0xac00640198f9e 0x61c050402b826a 0x17ac00c404181be 0x78c082802a8033) (w 0x67405682fb039a 0x643e6402b831a 0x355c6a880388033 0x349c01140398aae)))) (q (q (q (w 0x43ec85f3117a 0xc400c87630f6e 0x63e787cd0f96 0x45401540238bd6) (w 0x29cc0cf87d90087 0x1fbc00487671446 0xd1407d4045800a 0x2db44878ac701e2)) (q (w 0xac3fb85f30072 0x3640c6804116e2 0x1fb4004853b008a 0x8c3ee87f50fde) (w 0x600280190002 0x1f6401283070ef9 0x663b180011b06 0x2e40d340238f6e))) (q (q (w 0xe9424c80ba8073 0x2140d584c5028a 0x164c08e87490fa6 0x11143ec84c10162) (w 0x11618387d50efa 0x22d403d81790015 0x13040db84c5074a 0x2fc3a0876d01c6)) (q (w 0xe43ec80450ede 0x420684450172 0x2e3db80050046 0x1400587350031) (w 0x5c7cf0f6e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1117015861413724244),(1,534855081420124576277575688233),(2,229),(3,66527433515093),(4,1499169),(5,5030592243829692106654902190260248),(7,16711950360),(8,17593863946245),(9,2535600816101920735309386653966360),(10,653664985577188064356934426630),(11,139102516093015),(13,5755942663878540451868),(14,139104865656919),(15,1116978479696379937),(16,118211795681433),(18,1139528913762066472),(19,684615321202122776),(20,38386973832953235251658781),(21,1139527815995244584),(22,100),(23,136353669955668),(24,100064081747993),(25,2576175541549400078886664677982240),(26,14942254530466181971985),(27,1139528361791397975),(29,9186870395963489722393),(30,557137397627404063873306001433),(31,309521583996784965312349282329),(32,117110337478696),(33,9335011868633245712424),(35,123703179010133),(36,117106310848599),(38,12416393256),(42,3020234784),(43,139102583201876),(44,21103786602893413674482235455205466137),(45,3837138962656239230993),(46,257516917126375170616282202118),(49,9408924962210593317009),(54,1139547611097374873),(55,84122371432488),(57,123153825587225),(58,15100477464),(59,3209981189347103416342),(60,38388006963243242393886761),(62,38386604690896831077466116),(63,69521204589624766529077303),(65,9408924959461814182024),(67,1148550411231862941),(68,1499222),(71,117104431513628),(72,65289853391889233133092888),(74,123709555384477),(75,17114792148),(76,12415467544),(77,572010484829167648),(78,139104932765853),(82,9445872508401712857260),(83,8855139770254809014327),(84,1121519461041102873),(85,8389402653),(86,12819292332),(87,455617247499285302854078414935),(90,65289926931165350583525417),(94,8560329651539981819929),(96,1823973793681547270),(98,1148550411231862937),(99,1035913683048079393),(100,1139536064413335652),(101,38387195238944507204976695),(102,38388006967742993932132414),(103,1318974),(104,468429893160804397),(105,131955824656486),(107,14295474325),(108,1026874047126118425),(109,12685090965),(112,4685941425715099918383),(113,16980091037),(115,139100570230917),(116,10537345173),(117,4612235514763444789325),(119,959350843404001413),(132,1787960941527588882),(133,140204713058477),(134,3099179117818564100100),(135,1026922426577371176),(137,65288783381669163702583336),(139,7969961814928219381907),(143,123709823819929),(144,1148550408010178705),(145,140754468692125),(147,1148557009375445212),(151,1139511871801630873),(153,139100570230931),(155,824227458869207081),(161,1121497470607294551),(164,139102516609181),(169,8322211925),(170,1139534415213011097),(173,12416639129),(176,1035945570361876582),(179,62126098341920),(180,972878684850651281),(181,14295441557),(182,4464575992126815543303),(184,77077913263409232224592005),(185,9445854489604149944360),(186,136905372803112),(187,508960090045734941),(189,16711622696),(190,572025878663061551),(191,1837537373954220110),(193,11611185192),(198,12416639016),(201,132506789404712),(204,1148513573028438056),(205,12281847849),(206,139100503253032),(207,959367336212602920),(208,1139543211977138329),(214,436871705521192977),(221,306289691377912221174751376405533972307992),(226,9335137992517053243549),(234,53332153065504),(235,131955824656438),(239,563012083211083817),(241,100616522227752),(242,4685981958661636284457),(253,6457081081462711713832),(254,38387195193890916597440534),(260,140202431127709),(264,1416262035383727805107924779632974452584947736),(266,38388006963242143821783062),(268,123153758814294),(270,463918594066161671),(283,2089080),(285,689131016531509288),(288,1783494178089844768),(297,4685981958111746252841),(303,1008874494372872279),(305,963870384137904182),(321,53332421566493),(325,69822142816288),(332,5838544903),(335,14228095063),(337,65289853238766847614845029),(343,69827377815599),(344,2576175536109455283082613892792364),(346,9445818456958974992544),(370,69827377799213),(371,15053106176229601189969),(378,1032278),(379,1761382),(382,10470006881),(388,68726725288027),(389,572025878662987793),(391,15033663613),(395,4686036006804967432240),(396,572025879669817406),(400,309514329593235979305451094045),(401,1153060607929000124),(438,436871705521209361),(442,468430992873742368),(451,21103786600412696970192212868498522151),(460,6509895697),(462,563017030140936269),(508,101553901355202208690978892),(511,1085487370991141009),(526,69827377807415),(530,1148557009375371469),(550,1139542655241158743),(552,1080932088410931287),(571,8301998720048258031644),(572,139102583955577),(573,8486515701484524347494),(576,14362312789),(582,1139547059529613432),(599,62128917299217),(611,314474553005990655443782287404),(632,76473450434699700372865184),(636,1139528367697264668),(639,8412688192242881634452),(642,1139547610023633080),(660,38388006891177951707627582),(688,17531121683041232512786438),(692,68726255485005),(725,184665178854596613),(778,7896161326732369723446),(784,123709353599129),(793,37782068160772248602787884),(803,184665178586120197),(804,53327991848968),(807,218254266122244),(816,3252489),(818,3350793),(820,572010484829167671),(840,2555893129226071174217474496626729),(841,855785096552431751),(845,3959873568),(853,216057927548972),(855,217707194990636),(857,222105241501740),(858,224854020571180),(882,222657145061452),(891,3318097),(905,391835709717291015),(906,9335174030110970544312),(916,122406949154115208255578133),(922,125352446599209),(968,508966138500735024),(985,125351909728297),(1046,69827377741886),(1053,572017629976780822),(1061,707149264271319181),(1067,119305065365528),(1076,119307280056404),(1089,1153061708514320556),(1093,3320765255823988736044),(1094,2039894),(1105,9445872508949925167261),(1112,69825498669118),(1123,572019278774345760),(1126,8523849820),(1127,69822679744544),(1128,69822679760934),(1156,572010485164728345),(1165,2039910),(1166,131956697178221),(1179,70126220505421030774784055),(1189,468400752277233669),(1193,8523276320),(1200,47833453879321),(1207,139103053717710),(1208,4169464113549619372064),(1239,572025878663061559),(1242,3221463065),(1257,572019281996062758),(1260,69827377872990),(1265,7969822190145161576581),(1273,47833453633555),(1285,69827377872958),(1297,7583637536),(1312,1117018059497611305),(1329,572019281996062790),(1336,62128916865049),(1337,69827377897573),(1342,4132476041012858945552),(1345,1761406),(1350,1761334),(1354,68726255484973),(1363,3837386691975785865248),(1377,572024229395554336),(1378,68727664844845),(1379,8523309088),(1386,68725651120160),(1409,1026939476591673476),(1415,2039862),(1416,4612194982366664065072),(1418,563003284902903825),(1435,3020161041),(1444,572025879736934494),(1464,12282159236),(1468,563003285842878496),(1487,1139547610023633044),(1501,4160987161),(1503,15944596504596),(1511,72845344589573134576918664),(1515,6510067741),(1519,68010047175511386971357332),(1528,30829748465705265861550086),(1557,14832099453),(1564,1116994424628510761),(1584,544996034964398118),(1587,68726255427661),(1599,51682885181459),(1605,13503584176538181550119),(1617,3020103697),(1621,38386900045993434027507756),(1624,53332622811168),(1631,136899398647832),(1640,222105040134176),(1659,572025879736934462),(1668,572010482681380889),(1682,572017632325853239),(1700,7583809577),(1714,222109872152620),(1722,240189082819664412155060797484),(1746,5839118358),(1772,8389353557),(1809,835638),(1814,1499262),(1820,1032294)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2751601 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x3343ec8025014d 0x661a188b10b5e 0x8e52081e505ed 0x14000800b0032) (w 0x63e787b70ec6 0x600080310f9d 0x13409781830149 0x1f5a005c00501c6)) (q (w 0x56c3b140018002 0x62f580008033 0x3609980e70019 0x1f342ee80010f99) (w 0x32a012c01d0003 0xc600084a50686 0x24da01cc9af0001 0x43f183430326))) (q (q (w 0x54c3ec8031004a 0x113440b40258002 0xe400087d9004a 0x1f642118036804b) (w 0x1f140cf80428063 0x54c01887710fce 0xde01280010fb2 0x359426386f707f1)) (q (w 0xcfc2c782e5073a 0x17cc252882d13b2 0x401b8e23005a 0x328c53e4037804a) (w 0x1a4a014c2830052 0x13e2021c18d03c6 0x1364021800d0052 0x2b40ea83751962)))) (q (q (q (w 0x3240ce8531035e 0x129421180490fb2 0x582006c005031a 0x98c00680298bd2) (w 0xac246400d8846 0x1045b880010846 0x4211848d031a 0x94006881d0f8a)) (q (w 0x29f2006c001006e 0x242426c830b08ae 0x12940d7839d1586 0x3401b85f30002) (w 0x5ec0ba8714801b 0x1f643ea85ed10ae 0x4211800d0902 0x5cc65f402580e6))) (q (q (w 0xae3ec81750c72 0x1f2c01585df0f85 0xde05480008057 0x108c24080250056) (w 0x9601c8001001a 0xae00086690f95 0x360128b0f0019 0x12943db800909a9)) (q (w 0x1f62012c7cb08c6 0xa7c00ec001003a 0x15401940418002 0x12942f9839d02fa) (w 0xcc00487b68067 0x360068001135e 0x1b43b140338082 0xcc020c7d90faa))))) (q (q (q (q (w 0x360068033006e 0x19a43db80090135 0x3600680010f96 0x205a019c2630f89) (w 0x25c4692403788a2 0x425281af1a12 0x35240054043801a 0x10c013817709f2)) (q (w 0x743f387d90686 0x342d786450846 0x2e00081530c36 0x108c0c680af0051) (w 0x743f380091446 0x108c0a9800b0066 0x2e0068001094a 0x17a4403401d8072))) (q (q (w 0x202c3df810f015e 0x745398005094a 0x9e005800d0002 0x29cc002819b0f7d) (w 0x2c0068027003a 0x94c06388c68017 0x5ac0b48748803b 0x215c257876302f6)) (q (w 0x10342f68001094a 0x9e021800b001a 0x1f6404e801d0059 0x9c00585db001a) (w 0x2d2200ec00b161e 0x742ed87d3094a 0x2e000800d0016 0x36005829f0001)))) (q (q (q (w 0x4012800b0055 0x63e7800d0016 0xe2a005c1090bad 0x1c4c08089f31b4a) (w 0x760d08000801b 0x52a012c1a512a5 0x33c15a40278226 0x1dba014c63d0f9a)) (q (w 0xa601487f302aa 0x1f32015c53101d5 0x863b1804d0042 0x804070821111a1) (w 0xd0c4168a0b07b2 0xb42f9853f158a 0xa43ec80210632 0x1d82010c0010686))) (q (q (w 0x1f643e681550bd6 0x1eec21880908053 0x1d9c615811e8067 0x8401480330bd6) (w 0x278c11d40218002 0x6f408e8117029e 0x4014c435009a 0x34a01cc7630067)) (q (w 0x421a80b50342 0x11624881c48087 0x1f6401c80430ec5 0x740eb40398f9a) (w 0x1f643e680390ec6 0xce01987cc803b 0x741a180030631 0xcc0008435151a)))))) (q (q (q (q (q (w 0x40dd841c8007 0xc3ee8033003a 0x163c31940398042 0xbec3f881f718c2) (w 0x319c1b1833b0bd2 0x56c1458ac70236 0x1f7401c86150012 0x132c0198ac50006)) (q (w 0x17cc010802d0002 0x2001c763003a 0x3a45ef401d80ea 0xe001801c8043) (w 0x943ec80450ef9 0x14a2012c0030002 0x42658c671bb2 0x23a019c343005a))) (q (q (w 0x9401987cb1776 0xc00084cb0686 0x48c2784003951a 0x1f32012c63d0922) (w 0x9a001c7d50006 0x9e0de843902d6 0x117c2f482b108f5 0x1f2a019c8cd08e6)) (q (w 0x1d8c0008047004e 0xe63eb80030132 0x14840b081930179 0xd0c41d82f312c2) (w 0x10e2118263020e 0x41c1a181fd0429 0x1edc022c02d0006 0x30401a82ac8097)))) (q (q (q (w 0x34435586b30d72 0xc1b18369067e 0xdd40b684e9005a 0xd601685310012) (w 0x18f407188a30049 0xd400d81b90fb2 0x108c02185e902c2 0x2a00dc0030002)) (q (w 0x32ac357800b98fe 0x114274802b055e 0xc56385f3158a 0x242f487d3005a) (w 0x1f5c01c801b0096 0xbcc2908a0a8037 0xc1a181070856 0xd60188002804b))) (q (q (w 0xc016853f00f1 0xd400c87b70073 0x3bc58140198036 0x5ac0de81510296) (w 0x643b180050872 0x21a401040198002 0xc00080470996 0x8401984768043)) (q (w 0x56c004811b158e 0x643b280390c2a 0x402384230996 0x14fc01a85f3158a) (w 0x66001802d0036 0x13a40158cab0015 0x1abc00185f3005a 0x1c4c2d5807c8017))))) (q (q (q (q (w 0x193c02e86468043 0x1abc5f886e3001a 0x8400587130d6a 0x11c004828b158e) (w 0x14fc2f98ac50002 0x1edc0228003005a 0x6c01a8019008a 0x3c000400b8fae)) (q (w 0x132c0a1400d8016 0x943e9400f82f6 0x342ef85db0f6e 0x4001800b001e) (w 0x3c01d800a801f 0x1edc00683430006 0xc2ef800a8007 0x2e02680268007))) (q (q (w 0x1f52006c0db0645 0x8c01440038006 0x1d8c00280010006 0x3e04487b70f9a) (w 0x3a00cca730005 0x10c403f400f911a 0x1f4a00dc0030002 0x132c00d87cb00b2)) (q (w 0x3c00183430002 0xc016853b0bce 0x3e2f587d70f6e 0x6e1a18cf70005) (w 0x3e3e685dd001d 0x143e880190062 0x840bd87d68043 0x8c28287d68047)))) (q (q (q (w 0x72011c0210002 0x843eb401d8042 0x421b8094804b 0x6c5dd8786804f) (w 0x33da00dc7d90686 0x274c18b8a63070e 0x176c013801b0f82 0x8c3ec801d004a)) (q (w 0x6e016800f0006 0x30e45cf863b0019 0x7c467400d8002 0x3428281490f8a) (w 0x6c15480010042 0x600e81310006 0x401680190fb1 0x3614f800e8003))) (q (q (w 0x340018a730059 0x177c01240018002 0xe17a80018002 0x25bc1d284c3024d) (w 0x1094317810b1106 0x3e0248002801b 0x3c017815305e9 0x222a007c7d70002)) (q (w 0x35d200cc457166e 0x2c5400c84d515aa 0x13a434d8375154e 0x51a00cc1b10a62) (w 0x1d2403781fb1096 0x1f3c0da81990032 0x1d8c3ed804d0c42 0x1c01780d7001e))))))) (q (q (q (q (q (w 0x4001802d0a62 0x1f3c00587628037 0xbc007801b05fa 0xb42988003000e) (w 0x902005c7b70002 0x17c332866102fe 0xdd409e80110032 0x41c27481af154e)) (q (w 0x1f52008c531043a 0x1f6c3e78087007a 0x1582008c0010022 0x2efc1ba869b01a2) (w 0x14c427481a5136a 0x41c10e80110efa 0x1c017800b0f6e 0xc016800f0a62))) (q (q (w 0xc82003c7d70002 0x2e2b4846b152a 0x1e00380011c59 0x38e2007c0010fb5) (w 0x3a003c0070002 0x1fca003c0070bb2 0x3401b4011801a 0x3c3ec85e30022)) (q (w 0x18c3a440118082 0x641cc80068033 0x663ea87630f96 0xc3a00dc34117ad) (w 0x3c3e580110032 0x3143ea40118f9e 0x1f2c3b1800f0022 0x41c0d780768023)))) (q (q (q (w 0x66002800701b2 0x7600382a700b5 0xdb4153894b0219 0x2efa00fc007035a) (w 0x13fa010ccd10e52 0x2c0a011c00501ae 0x1d240db802302e2 0x2ac06b8713003e)) (q (w 0x643db82fd0012 0xbd439a84430fb2 0x4c42f685e300ae 0x1f3c3ea800f0022) (w 0x660008007000a 0x4840418bcf07fd 0x41c324401f836e 0x8e002800701b2))) (q (q (w 0x2a00fc209003d 0x7c3be846b0036 0x1f645bc802300a6 0x741c28749001a) (w 0x14cc3db820112c2 0x4406c81af0fa2 0x643eb891b0f9e 0x1400387d5001e)) (q (w 0x2e00c87d70bbe 0x21c3be81a50041 0x1c3db82f5020e 0x3c3ea80110002) (w 0x1f2c00785e50016 0x42ec802e8017 0x8c414c8014801b 0x1cbc2cc8c8b02ce))))) (q (q (q (q (w 0xfc417386e50cca 0x2c440ef83090f22 0x16bc00987d1123a 0xc00b87d90552) (w 0x400385410f9e 0x8dc00587b7000a 0x29c40034003801e 0x86401f825e8023)) (q (w 0x4600080070022 0x1c0088a710f79 0x143d980068023 0x24511800a8027) (w 0xe3e580070006 0x5ac21c82a30fb1 0x4c3e8876300ae 0x140018a830016))) (q (q (w 0xe00180750002 0x4001800d0fd5 0x440cd80068007 0x3a006c0030016) (w 0x11e2006c00d046e 0x17643ec87d70bc6 0xd9a008c0010fb6 0x1edc09b80090d22)) (q (w 0x24743eb82f5007e 0x443ed87d10bb2 0xaa42d7800d0996 0x1c00080030016) (w 0x620687cb000a 0x17640008097001d 0x1e 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h32 h36 h41 h44 h58 h59 h64 h79 h100 h122 h123 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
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
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2751601 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4138,(R u1 Z3 1),(R u1 Z3 1)⟩,Z945,Z2051,Z3158⟩,⟨(R u79 Z331 79),(R u21 Z1144 21),Z2361,Z3443⟩,⟨Z516,Z1424,(R (R Z2565 u58 58) u178 178),Z3746⟩,⟨Z719,(R (R Z1762 u97 97) u100 100),(R Z2804 u117 117),Z3951⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4167,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z985 u81 81),(R Z2169 u122 122),Z3231⟩,⟨Z405,Z1195,Z2385,Z3498⟩,⟨Z547,(R u85 Z1481 85),Z2613,Z3814⟩,⟨Z777,(R u101 Z1891 101),Z2840,Z4032⟩⟩,⟨⟨(R u65 Z116 65),Z1040,(R Z2273 u100 100),(R Z3312 u96 96)⟩,⟨Z470,(R u57 Z1245 57),(R u79 Z2421 79),Z3561⟩,⟨Z600,(R u32 Z1558 32),Z2665,Z3895⟩,⟨Z814,(R u101 Z1937 101),Z2896,Z4058⟩⟩,⟨⟨(R Z165 u36 36),(R u85 Z1104 85),Z2340,Z3353⟩,⟨Z491,(R Z1340 u122 122),Z2484,Z3649⟩,⟨(R u79 Z660 79),(R (R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64) u160 160),Z2769,Z3924⟩,⟨(R Z908 u17 17),(R u101 Z1986 101),(R u123 (R u121 Z3036 121) 123),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4144,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z957 u17 17),(R Z2058 u100 100),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u79 Z344 79),(R u85 Z1158 85),Z2367,Z3469⟩,⟨Z528,Z1435,Z2586,Z3753⟩,⟨(R u79 Z751 79),(R (R Z1787 u33 33) u36 36),Z2813,Z3957⟩⟩,⟨⟨(R u65 Z68 65),Z992,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z417 1),(R u32 Z1200 32),Z2394,Z3506⟩,⟨(R u79 Z555 79),Z1533,(R (R Z2619 u59 59) u179 179),Z3821⟩,⟨(R u32 Z793 32),(R u37 Z1906 37),Z2851,Z4039⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1050 21),(R u37 Z2284 37),Z3318⟩,⟨Z474,(R Z1256 u17 17),Z2429,Z3611⟩,⟨Z613,Z1571,Z2682,(R (R Z3906 u36 36) u100 100)⟩,⟨Z883,Z1957,Z2908,Z4064⟩⟩,⟨⟨Z178,(R u85 Z1109 85),Z2344,Z3375⟩,⟨Z497,Z1355,(R u57 Z2490 57),Z3665⟩,⟨Z684,(R (R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64) u160 160),(R Z2776 u53 53),Z3931⟩,⟨Z924,Z2009,(R u123 (R u121 Z3040 121) 123),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4150,(R u1 Z37 1),(R u1 Z37 1)⟩,Z968,(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),(R (R Z3205 u122 122) u125 125)⟩,⟨Z371,(R u85 Z1171 85),Z2371,Z3473⟩,⟨(R Z538 u15 15),(R Z1442 u96 96),(R (R Z2592 u113 113) u122 122),Z3765⟩,⟨(R u79 Z764 79),(R (R Z1813 u97 97) u100 100),Z2824,Z4017⟩⟩,⟨⟨Z87,(R (R Z1014 u28 28) u148 148),Z2250,Z3293⟩,⟨(R (R Z455 u89 89) u105 105),Z1215,Z2409,Z3522⟩,⟨Z565,Z1545,Z2649,Z3825⟩,⟨(R u32 Z797 32),(R u37 Z1911 37),Z2863,Z4046⟩⟩,⟨⟨Z139,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z2325 u105 105) u125 125),Z3322⟩,⟨Z478,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2444,Z3633⟩,⟨Z617,(R u79 Z1595 79),Z2691,Z3910⟩,⟨Z898,(R u37 Z1961 37),(R u57 Z2923 57),(R (R Z4106 u36 36) u100 100)⟩⟩,⟨⟨(R Z191 u100 100),Z1129,Z2348,Z3418⟩,⟨Z501,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2547,Z3689⟩,⟨Z704,Z1732,Z2791,Z3937⟩,⟨Z929,Z2025,(R Z3104 u122 122),Z4126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4163,(R u1 Z43 1),(R u1 Z43 1)⟩,Z972,(R (R Z2164 u105 105) u122 122),(R Z3210 u122 122)⟩,⟨Z400,Z1188,Z2375,Z3491⟩,⟨(R u79 Z543 79),(R u21 Z1461 21),Z2601,Z3774⟩,⟨(R u79 Z773 79),(R u37 Z1875 37),(R Z2832 u53 53),Z4025⟩⟩,⟨⟨(R u1 Z92 1),Z1036,Z2262,Z3301⟩,⟨Z463,Z1224,(R u79 Z2415 79),Z3546⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R Z1550 u96 96),Z2656,Z3868⟩,⟨(R u79 Z807 79),(R u101 Z1932 101),(R (R Z2884 u64 64) u184 184),Z4054⟩⟩,⟨⟨Z155,(R u21 Z1082 21),Z2333,Z3327⟩,⟨Z484,(R (R Z1336 u89 89) u122 122),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3642⟩,⟨(R (R Z644 u5 5) u15 15),(R u79 Z1599 79),Z2765,Z3917⟩,⟨Z903,(R u37 Z1972 37),(R u123 (R u121 Z3026 121) 123),(R (R Z4112 u36 36) u100 100)⟩⟩,⟨⟨Z287,(R u21 Z1140 21),Z2354,Z3427⟩,⟨Z505,(R u123 Z1385 123),Z2557,Z3696⟩,⟨Z709,Z1756,Z2796,Z3944⟩,⟨Z941,(R Z2034 u36 36),(R u57 Z3117 57),Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4139,(R u1 Z5 1),(R u1 Z5 1)⟩,Z946,Z2052,Z3166⟩,⟨(R u79 Z334 79),(R Z1154 u151 151),Z2362,Z3445⟩,⟨Z520,Z1428,(R (R Z2567 u58 58) u178 178),Z3747⟩,⟨Z720,Z1765,Z2806,Z3952⟩⟩,⟨⟨(R u65 Z64 65),(R Z988 u81 81),Z2170,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z406,(R u32 Z1196 32),Z2387,Z3500⟩,⟨Z548,(R u85 Z1487 85),(R (R Z2615 u59 59) u179 179),Z3816⟩,⟨Z788,(R u101 Z1895 101),Z2841,Z4033⟩⟩,⟨⟨(R u65 Z117 65),Z1041,(R Z2274 u100 100),(R Z3314 u96 96)⟩,⟨Z471,(R u57 Z1248 57),(R u79 Z2424 79),Z3606⟩,⟨Z603,(R u32 Z1560 32),Z2674,Z3896⟩,⟨Z816,(R u101 Z1938 101),Z2900,Z4061⟩⟩,⟨⟨Z172,(R u85 Z1106 85),Z2341,Z3357⟩,⟨Z492,Z1341,Z2485,Z3651⟩,⟨(R Z669 u69 69),(R (R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64) u160 160),Z2770,(R (R Z3928 u36 36) u100 100)⟩,⟨Z920,(R u101 Z1987 101),(R u123 (R u121 Z3037 121) 123),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4145,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z959 u17 17),(R Z2060 u100 100),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u79 Z346 79),(R u85 Z1166 85),Z2368,Z3470⟩,⟨Z532,Z1436,(R (R Z2588 u113 113) u122 122),Z3754⟩,⟨(R u79 Z752 79),(R (R Z1788 u33 33) u36 36),Z2814,Z3958⟩⟩,⟨⟨(R u65 Z69 65),Z1001,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),(R Z3261 u125 125)⟩,⟨(R u1 Z420 1),(R u32 Z1202 32),Z2399,Z3517⟩,⟨(R u79 Z556 79),Z1536,(R Z2643 u113 113),Z3822⟩,⟨(R u32 Z794 32),(R u37 Z1907 37),Z2852,Z4041⟩⟩,⟨⟨(R u65 Z128 65),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z2290 37),Z3319⟩,⟨Z475,Z1288,Z2435,Z3612⟩,⟨Z614,(R Z1579 u15 15),Z2684,Z3907⟩,⟨Z894,Z1958,Z2909,(R (R Z4103 u36 36) u100 100)⟩⟩,⟨⟨Z179,(R u85 Z1110 85),Z2345,Z3412⟩,⟨Z498,Z1358,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3666⟩,⟨(R (R Z695 u30 30) u142 142),Z1712,(R Z2777 u53 53),Z3932⟩,⟨Z925,Z2011,(R u123 (R u121 Z3041 121) 123),Z4123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4152,(R u1 Z38 1),(R u1 Z38 1)⟩,Z969,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),(R (R Z3206 u122 122) u125 125)⟩,⟨Z372,Z1180,Z2372,Z3475⟩,⟨(R u79 Z539 79),(R Z1445 u96 96),(R Z2593 u122 122),Z3767⟩,⟨(R u79 Z765 79),(R (R Z1814 u97 97) u100 100),(R Z2827 u53 53),Z4018⟩⟩,⟨⟨Z88,(R (R Z1015 u28 28) u148 148),Z2253,Z3295⟩,⟨Z459,Z1218,Z2411,Z3524⟩,⟨Z566,Z1546,Z2651,Z3854⟩,⟨(R Z799 u15 15),(R u37 Z1912 37),Z2869,Z4048⟩⟩,⟨⟨Z141,Z1076,Z2329,Z3323⟩,⟨Z479,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3635⟩,⟨(R (R Z639 u5 5) u15 15),(R u79 Z1596 79),(R Z2698 u100 100),Z3911⟩,⟨Z899,(R u37 Z1969 37),(R u57 Z2925 57),(R (R Z4107 u36 36) u100 100)⟩⟩,⟨⟨(R Z269 u5 5),(R u21 Z1130 21),Z2349,Z3420⟩,⟨Z502,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2548,Z3690⟩,⟨Z705,(R (R Z1734 u33 33) u36 36),Z2792,Z3938⟩,⟨(R Z930 u81 81),Z2026,(R u57 Z3106 57),Z4129⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4164,(R u1 Z44 1),(R u1 Z44 1)⟩,Z979,(R (R Z2166 u105 105) u122 122),Z3211⟩,⟨Z401,(R u32 Z1191 32),Z2377,Z3493⟩,⟨(R u79 Z544 79),(R u21 Z1462 21),Z2604,Z3810⟩,⟨(R u79 Z774 79),(R u37 Z1879 37),Z2837,Z4026⟩⟩,⟨⟨(R u1 Z102 1),Z1037,Z2265,Z3302⟩,⟨Z465,Z1227,Z2416,Z3553⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1553,Z2658,Z3870⟩,⟨(R u79 Z808 79),(R u101 Z1933 101),(R (R Z2885 u64 64) u184 184),Z4055⟩⟩,⟨⟨Z158,(R u21 Z1083 21),Z2335,Z3328⟩,⟨Z486,(R (R Z1337 u89 89) u122 122),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3644⟩,⟨(R u79 Z645 79),(R Z1601 u96 96),Z2766,Z3918⟩,⟨(R Z904 u17 17),(R u37 Z1973 37),(R u123 (R u121 Z3027 121) 123),(R (R Z4113 u36 36) u100 100)⟩⟩,⟨⟨Z288,(R u21 Z1141 21),Z2356,Z3428⟩,⟨Z507,(R Z1388 u89 89),Z2560,Z3742⟩,⟨Z714,Z1758,Z2797,Z3945⟩,⟨Z942,Z2045,(R u57 Z3118 57),Z4133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4140,(R u1 Z9 1),(R u1 Z9 1)⟩,Z954,Z2053,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z335 79),(R u85 Z1156 85),Z2365,Z3447⟩,⟨Z521,Z1430,Z2579,Z3749⟩,⟨Z721,Z1782,Z2811,Z3953⟩⟩,⟨⟨(R u65 Z65 65),Z989,Z2188,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z408 1),(R u32 Z1197 32),Z2388,Z3501⟩,⟨(R u79 Z550 79),(R (R Z1496 u89 89) u125 125),(R (R Z2616 u59 59) u179 179),Z3817⟩,⟨(R u32 Z789 32),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2842,Z4034⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1044 21),Z2276,(R Z3315 u96 96)⟩,⟨Z472,(R u57 Z1251 57),(R u79 Z2426 79),Z3608⟩,⟨Z611,(R u32 Z1562 32),Z2677,Z3900⟩,⟨Z818,(R u101 Z1939 101),Z2901,Z4062⟩⟩,⟨⟨Z173,(R u85 Z1107 85),Z2342,Z3359⟩,⟨Z495,Z1352,Z2486,Z3661⟩,⟨Z671,(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),Z2771,Z3929⟩,⟨Z922,(R u101 Z1997 101),(R u123 (R u121 Z3038 121) 123),Z4120⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4146,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R Z962 u17 17),Z2117,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z349 u69 69),(R u85 Z1167 85),Z2369,Z3471⟩,⟨(R Z533 u15 15),Z1440,(R (R Z2589 u113 113) u122 122),Z3756⟩,⟨(R u79 Z753 79),Z1808,Z2815,Z3959⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1011 u28 28) u148 148),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3291⟩,⟨(R (R Z429 u41 41) u137 137),Z1205,(R Z2404 u15 15),Z3519⟩,⟨(R u79 Z557 79),Z1543,Z2647,Z3823⟩,⟨Z795,(R u37 Z1908 37),(R Z2855 u117 117),Z4042⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1060 85),(R (R Z2299 u41 41) u173 173),Z3320⟩,⟨Z476,Z1296,Z2437,Z3613⟩,⟨Z615,(R u79 Z1591 79),Z2686,Z3908⟩,⟨Z896,(R u37 Z1959 37),Z2910,(R (R Z4104 u36 36) u100 100)⟩⟩,⟨⟨Z181,(R u85 Z1111 85),Z2346,Z3415⟩,⟨Z499,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2541,Z3668⟩,⟨Z702,Z1729,(R Z2778 u53 53),Z3933⟩,⟨Z926,Z2019,Z3052,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4153,(R u1 Z39 1),(R u1 Z39 1)⟩,Z970,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),(R (R Z3207 u122 122) u125 125)⟩,⟨(R Z375 u136 136),Z1182,Z2373,Z3488⟩,⟨Z541,(R Z1446 u96 96),Z2594,Z3769⟩,⟨(R u79 Z771 79),(R (R Z1815 u97 97) u100 100),(R Z2829 u53 53),(R (R Z4022 u36 36) u100 100)⟩⟩,⟨⟨(R u1 Z90 1),Z1018,Z2256,Z3296⟩,⟨Z460,Z1220,(R u79 Z2412 79),Z3525⟩,⟨Z567,(R Z1547 u96 96),Z2652,Z3866⟩,⟨(R u79 Z804 79),(R u37 Z1913 37),(R (R Z2880 u64 64) u184 184),Z4049⟩⟩,⟨⟨Z149,(R u21 Z1077 21),Z2330,Z3325⟩,⟨Z480,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3639⟩,⟨(R (R Z640 u5 5) u15 15),Z1597,Z2753,Z3915⟩,⟨Z900,(R u37 Z1970 37),(R u57 Z2927 57),(R (R Z4110 u36 36) u100 100)⟩⟩,⟨⟨(R Z272 u5 5),(R u21 Z1131 21),Z2351,Z3424⟩,⟨Z503,Z1373,Z2551,Z3692⟩,⟨Z706,(R (R Z1735 u33 33) u36 36),Z2793,Z3939⟩,⟨(R Z932 u81 81),Z2031,(R u57 Z3111 57),Z4130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4165,(R u1 Z45 1),(R u1 Z45 1)⟩,Z980,(R (R Z2167 u105 105) u122 122),Z3226⟩,⟨Z403,(R u32 Z1193 32),Z2382,Z3495⟩,⟨(R u79 Z545 79),(R (R Z1470 u30 30) u157 157),Z2606,Z3811⟩,⟨(R u79 Z775 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2838,Z4027⟩⟩,⟨⟨(R u1 Z103 1),Z1038,Z2268,Z3304⟩,⟨Z466,(R u57 Z1239 57),(R u79 Z2417 79),Z3557⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u32 Z1554 32),Z2660,Z3871⟩,⟨(R u79 Z810 79),(R u101 Z1934 101),Z2888,Z4056⟩⟩,⟨⟨(R Z163 u36 36),(R (R Z1102 u30 30) u150 150),Z2336,Z3351⟩,⟨Z488,(R (R Z1338 u89 89) u122 122),Z2482,Z3645⟩,⟨(R u79 Z647 79),(R u32 Z1614 32),Z2767,Z3922⟩,⟨(R Z906 u17 17),(R Z1983 u167 167),(R u123 (R u121 Z3028 121) 123),Z4114⟩⟩,⟨⟨Z290,(R u21 Z1142 21),Z2358,Z3430⟩,⟨Z512,Z1422,(R (R Z2562 u58 58) u178 178),Z3743⟩,⟨Z716,(R (R Z1760 u97 97) u100 100),(R Z2802 u117 117),(R (R Z3949 u36 36) u100 100)⟩,⟨Z943,Z2046,(R u57 Z3124 57),Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4141,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z956,Z2057,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u79 Z343 79),(R u85 Z1157 85),Z2366,Z3449⟩,⟨Z522,Z1434,Z2583,Z3752⟩,⟨Z723,Z1785,Z2812,Z3954⟩⟩,⟨⟨(R u65 Z67 65),Z990,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z414 1),(R u32 Z1199 32),Z2390,Z3505⟩,⟨(R u79 Z551 79),Z1532,(R (R Z2618 u59 59) u179 179),Z3820⟩,⟨(R u32 Z791 32),Z1905,Z2850,(R (R Z4038 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1046 21),(R u37 Z2278 37),Z3317⟩,⟨Z473,(R u57 Z1254 57),(R u79 Z2428 79),Z3610⟩,⟨Z612,Z1566,Z2680,Z3902⟩,⟨Z821,(R u101 Z1941 101),Z2907,Z4063⟩⟩,⟨⟨Z175,(R u85 Z1108 85),Z2343,Z3372⟩,⟨Z496,Z1353,Z2487,Z3663⟩,⟨Z672,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R Z2774 u53 53),Z3930⟩,⟨Z923,(R u101 Z2000 101),(R u123 (R u121 Z3039 121) 123),Z4121⟩⟩⟩,⟨⟨⟨⟨Z35,Z4147,Z35,Z35⟩,Z967,Z2135,Z3199⟩,⟨Z370,(R u85 Z1169 85),Z2370,Z3472⟩,⟨(R Z534 u15 15),(R Z1441 u96 96),(R (R Z2591 u113 113) u122 122),Z3757⟩,⟨(R u79 Z761 79),Z1809,Z2823,Z3960⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1013 u28 28) u148 148),(R Z2218 u105 105),Z3292⟩,⟨(R u65 Z434 65),Z1214,(R Z2406 u15 15),Z3521⟩,⟨Z558,Z1544,Z2648,Z3824⟩,⟨(R u32 Z796 32),(R u37 Z1910 37),Z2859,Z4043⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1066 85),(R u101 Z2317 101),Z3321⟩,⟨Z477,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2439,Z3632⟩,⟨Z616,Z1592,Z2688,Z3909⟩,⟨Z897,(R u37 Z1960 37),Z2911,(R (R Z4105 u36 36) u100 100)⟩⟩,⟨⟨Z184,(R u85 Z1112 85),Z2347,Z3417⟩,⟨Z500,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2544,Z3670⟩,⟨Z703,Z1730,Z2790,Z3936⟩,⟨Z927,Z2020,Z3097,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4162,(R u1 Z42 1),(R u1 Z42 1)⟩,Z971,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z3209 u122 122) u125 125)⟩,⟨(R Z376 u136 136),(R u32 Z1187 32),Z2374,Z3489⟩,⟨Z542,(R u21 Z1458 21),Z2600,Z3773⟩,⟨(R u79 Z772 79),(R u37 Z1873 37),(R Z2830 u53 53),Z4024⟩⟩,⟨⟨(R u1 Z91 1),Z1031,Z2261,Z3298⟩,⟨Z462,Z1221,Z2413,Z3545⟩,⟨Z576,(R Z1548 u96 96),Z2654,Z3867⟩,⟨(R u79 Z805 79),(R u37 Z1914 37),(R (R Z2881 u64 64) u184 184),(R (R Z4053 u36 36) u100 100)⟩⟩,⟨⟨Z152,(R u21 Z1080 21),Z2332,Z3326⟩,⟨Z481,Z1326,(R (R Z2459 u64 64) u176 176),Z3641⟩,⟨(R (R Z642 u5 5) u15 15),(R u79 Z1598 79),Z2764,Z3916⟩,⟨Z901,(R u37 Z1971 37),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185),(R (R Z4111 u36 36) u100 100)⟩⟩,⟨⟨Z284,(R u21 Z1133 21),Z2353,Z3425⟩,⟨Z504,(R u123 Z1376 123),Z2553,Z3694⟩,⟨Z707,Z1755,Z2794,Z3943⟩,⟨Z936,(R Z2033 u36 36),(R u57 Z3112 57),Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4166,(R u65 Z62 65),(R u65 Z62 65)⟩,Z981,(R (R Z2168 u105 105) u122 122),Z3227⟩,⟨Z404,Z1194,Z2383,Z3496⟩,⟨Z546,(R u85 Z1475 85),Z2610,Z3813⟩,⟨(R u79 Z776 79),(R u101 Z1889 101),Z2839,Z4030⟩⟩,⟨⟨(R u1 Z104 1),Z1039,(R Z2270 u100 100),Z3307⟩,⟨Z469,(R u57 Z1242 57),(R u79 Z2418 79),Z3560⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u32 Z1557 32),Z2662,Z3872⟩,⟨(R u79 Z812 79),(R u101 Z1936 101),Z2889,Z4057⟩⟩,⟨⟨(R Z164 u36 36),(R u85 Z1103 85),Z2339,Z3352⟩,⟨Z489,(R (R Z1339 u89 89) u122 122),Z2483,Z3647⟩,⟨(R u79 Z648 79),(R (R u32 (R (R Z1627 u28 28) u30 30) 32) u160 160),Z2768,Z3923⟩,⟨(R Z907 u17 17),(R u101 Z1985 101),(R u123 (R u121 Z3029 121) 123),Z4115⟩⟩,⟨⟨(R Z298 u69 69),(R u21 Z1143 21),Z2359,Z3441⟩,⟨Z515,Z1423,(R (R Z2563 u58 58) u178 178),Z3745⟩,⟨Z718,(R (R Z1761 u97 97) u100 100),(R Z2803 u117 117),Z3950⟩,⟨Z944,Z2047,(R Z3129 u53 53),Z4137⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
