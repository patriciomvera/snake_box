import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2753566 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 9002857885867424645268) (lf 123709823778976) (lf 141838207991812)) (node (lf 10403094675) (lf 11806208975238779502624) (lf 139105067049149) (lf 10403094675)) (node (lf 828750302635278472) (lf 16040845519) (lf 3473717) (lf 828750302635278472)) (node (lf 19864518664) (lf 1810525) (lf 3539303) (lf 19864518664))) (node (node (lf 13221798021) (lf 1548349) (lf 1957999) (lf 13221798021)) (node (lf 83417800140907063963435012) (lf 1459212463857246212) (lf 1148555360443678910) (lf 83417800140907063963435012)) (node (lf 51131384569877) (lf 15101206673) (lf 3547567) (lf 51131384569877)) (node (lf 11611185293) (lf 121510733455517) (lf 3416479) (lf 11611185293))) (node (node (lf 9731907719) (lf 103916399665309) (lf 2056437) (lf 9731907719)) (node (lf 6641530511650192507012) (lf 114362498449544) (lf 3514795) (lf 6641530511650192507012)) (node (lf 4362346521) (lf 1531274456545771588) (lf 3342673) (lf 4362346521)) (node (lf 4362477615) (lf 69825498701915) (lf 116558433779736) (lf 4362477615))) (node (node (lf 113809185431687) (lf 69823350956091) (lf 8389615707) (lf 113809185431687)) (node (lf 117657878806662) (lf 14832738501) (lf 3522847) (lf 117657878806662)) (node (lf 106113677861009) (lf 135804653068439) (lf 3318163) (lf 106113677861009)) (node (lf 483379) (lf 140202699579599) (lf 139653010145376) (lf 483379)))) (node (node (node (lf 9798992004) (lf 20804255766) (lf 23891312676) (lf 9798992004)) (node (lf 15944596496403) (lf 1441187618913386528) (lf 1139548161054572732) (lf 15944596496403)) (node (lf 6107144219) (lf 53331750395921) (lf 3408183) (lf 6107144219)) (node (lf 1433773) (lf 68725718605909) (lf 3309935) (lf 1433773))) (node (node (lf 9666409158693288476679) (lf 35738221977629) (lf 17114718415) (lf 9666409158693288476679)) (node (lf 117108257235091) (lf 116561924366468) (lf 3162371) (lf 117108257235091)) (node (lf 8117414155484147122316) (lf 6107603027) (lf 3342661) (lf 8117414155484147122316)) (node (lf 1433647) (lf 123709890928797) (lf 3539325) (lf 1433647))) (node (node (lf 10268844169) (lf 106115557138589) (lf 2023635) (lf 10268844169)) (node (lf 1677910035) (lf 1695949) (lf 3178761) (lf 1677910035)) (node (lf 6510092321) (lf 121510330671253) (lf 3424597) (lf 6510092321)) (node (lf 4362477585) (lf 69825498701903) (lf 116558702215196) (lf 4362477585))) (node (node (lf 113261375774854) (lf 4362592303) (lf 8255135803) (lf 113261375774854)) (node (lf 1261025489527685140) (lf 1695823) (lf 3457321) (lf 1261025489527685140)) (node (lf 864779649611399312) (lf 1108003719927611542) (lf 3514795) (lf 864779649611399312)) (node (lf 1482805) (lf 1843297) (lf 1482805) (lf 1482805)))) (node (node (node (lf 2483200005) (lf 12886417560) (lf 2932806) (lf 2483200005)) (node (lf 29139004497941) (lf 869299194305118384) (lf 1720444884832075838) (lf 29139004497941)) (node (lf 102265051635858) (lf 14027448465) (lf 3522871) (lf 102265051635858)) (node (lf 1417261) (lf 68725987057693) (lf 3506547) (lf 1417261))) (node (node (lf 10134610055) (lf 68723839311901) (lf 16040960177) (lf 10134610055)) (node (lf 99516339658901) (lf 5839052807) (lf 3252619) (lf 99516339658901)) (node (lf 10551960982613844508686) (lf 12470404365078758055954) (lf 3195211) (lf 10551960982613844508686)) (node (lf 7449468943) (lf 139103053717709) (lf 3441023) (lf 7449468943))) (node (node (lf 112710479126669) (lf 139100905971885) (lf 1728691) (lf 112710479126669)) (node (lf 47830433718279) (lf 1679437) (lf 3408153) (lf 47830433718279)) (node (lf 53328528744465) (lf 1098995421161226388) (lf 3359063) (lf 53328528744465)) (node (lf 11879702673) (lf 8523604059) (lf 116560312827956) (lf 11879702673))) (node (node (lf 7674638247921714299016) (lf 8523341883) (lf 17114816731) (lf 7674638247921714299016)) (node (lf 88520954929289) (lf 5436465167) (lf 3244331) (lf 88520954929289)) (node (lf 434213) (lf 6376087579) (lf 3424613) (lf 434213)) (node (lf 1387141674136010772) (lf 1585320401457250336) (lf 1387141674136010772) (lf 1387141674136010772)))) (node (node (node (lf 11074084997) (lf 94905178124558541550665754) (lf 1639378441399271468) (lf 11074084997)) (node (lf 46732801155093) (lf 869298094524989600) (lf 14093884496544365527102) (lf 46732801155093)) (node (lf 1286173) (lf 1712333) (lf 3408193) (lf 1286173)) (node (lf 7315365933) (lf 123709890978005) (lf 3187075) (lf 7315365933))) (node (node (lf 1677795335) (lf 95509714830349899919622172) (lf 1007667) (lf 1677795335)) (node (lf 117110136316053) (lf 118211393151111) (lf 3350935) (lf 117110136316053)) (node (lf 2214830097) (lf 14698602707) (lf 3342667) (lf 2214830097)) (node (lf 16040468655) (lf 8265136760400524181660) (lf 123154966773776) (lf 16040468655))) (node (node (lf 3154255887) (lf 9298023808194401632412) (lf 16443416757) (lf 3154255887)) (node (lf 712727) (lf 7315497029) (lf 3522841) (lf 712727)) (node (lf 106113677893785) (lf 1540278906820018198) (lf 3490135) (lf 106113677893785)) (node (lf 864788446912544912) (lf 123710025162959) (lf 139652204838996) (lf 864788446912544912))) (node (node (lf 1543675923) (lf 140200686117051) (lf 1711436586065690684) (lf 1543675923)) (node (lf 101715094446217) (lf 16040730831) (lf 3178801) (lf 101715094446217)) (node (lf 1425575) (lf 14832853147) (lf 3408231) (lf 1425575)) (node (lf 9002857885867424759972) (lf 1013431976714698912) (lf 9002857885867424759972) (lf 9002857885867424759972))))) (node (node (node (node (lf 1106053) (lf 20804255794) (lf 7315431461) (lf 1106053)) (node (lf 10403111059) (lf 1441187619047702576) (lf 139104127525053) (lf 10403111059)) (node (lf 828750302635262088) (lf 14966972559) (lf 3506485) (lf 828750302635262088)) (node (lf 19864616968) (lf 53332555817045) (lf 3178861) (lf 19864616968))) (node (node (lf 1006706695) (lf 35738222026781) (lf 8523735119) (lf 1006706695)) (node (lf 83418980840616371454885892) (lf 14295867589) (lf 1148555360443547838) (lf 83418980840616371454885892)) (node (lf 85837127663781805736280076) (lf 1712273) (lf 3178821) (lf 85837127663781805736280076)) (node (lf 15906218149) (lf 139103053766813) (lf 3441021) (lf 15906218149))) (node (node (lf 10268778631) (lf 139100906021045) (lf 2007251) (lf 10268778631)) (node (lf 7822122132367603810436) (lf 745549) (lf 3547567) (lf 7822122132367603810436)) (node (lf 6509830169) (lf 1531274456545771540) (lf 3277139) (lf 6509830169)) (node (lf 3288719377) (lf 6510338139) (lf 1245208) (lf 3288719377))) (node (node (lf 113811198713999) (lf 4362592303) (lf 8389615675) (lf 113811198713999)) (node (lf 1253401) (lf 15906480325) (lf 3375401) (lf 1253401)) (node (lf 123705863905425) (lf 1108007568553951430) (lf 3375457) (lf 123705863905425)) (node (lf 417811) (lf 1008928926708973774) (lf 2064508) (lf 417811)))) (node (node (node (lf 1089541) (lf 170428463464470) (lf 195720318058532) (lf 1089541)) (node (lf 46730922074131) (lf 106115691389089) (lf 1139548160517701820) (lf 46730922074131)) (node (lf 6107127827) (lf 1513254010252525584) (lf 3424567) (lf 6107127827)) (node (lf 1532077) (lf 53332555767885) (lf 3342703) (lf 1532077))) (node (node (lf 9597689991) (lf 68723839311925) (lf 17114718383) (lf 9597689991)) (node (lf 117108525670547) (lf 1630279) (lf 3187075) (lf 117108525670547)) (node (lf 8117414157133615890572) (lf 5704933395) (lf 3211591) (lf 8117414157133615890572)) (node (lf 4228259887) (lf 139103322218701) (lf 3359103) (lf 4228259887))) (node (node (lf 684626317392527492) (lf 139101174472885) (lf 2023603) (lf 684626317392527492)) (node (lf 204823) (lf 1794253) (lf 3178773) (lf 204823)) (node (lf 53328528777241) (lf 1098999269653364932) (lf 3473749) (lf 53328528777241)) (node (lf 11215908654132681342992) (lf 6510338127) (lf 123155772080156) (lf 11215908654132681342992))) (node (node (lf 44533509398537) (lf 69823350956079) (lf 17114833147) (lf 44533509398537)) (node (lf 1261025489527685128) (lf 5436465223) (lf 3522857) (lf 1261025489527685128)) (node (lf 1008911880453062800) (lf 1108007568553853078) (lf 3539297) (lf 1008911880453062800)) (node (lf 1387141674136125476) (lf 12986944728738600452128) (lf 1387141674136125476) (lf 1387141674136125476)))) (node (node (node (lf 4630683653) (lf 4228358203) (lf 1941613) (lf 4630683653)) (node (lf 46731190542357) (lf 869299194305118368) (lf 1720444884831944766) (lf 46731190542357)) (node (lf 119857237680274) (lf 15101206735) (lf 3522875) (lf 119857237680274)) (node (lf 4094042157) (lf 68725718556749) (lf 3539315) (lf 4094042157))) (node (node (lf 13355901063) (lf 68723570810925) (lf 1958065) (lf 13355901063)) (node (lf 117108525703317) (lf 1468220762757849094) (lf 3260675) (lf 117108525703317)) (node (lf 10551960982613844475918) (lf 14430150867) (lf 3244363) (lf 10551960982613844475918)) (node (lf 11879702695) (lf 121510330736797) (lf 3506559) (lf 11879702695))) (node (node (lf 112710479093893) (lf 139100905971869) (lf 1126035163149123762) (lf 112710479093893)) (node (lf 5838675991) (lf 5436448837) (lf 3424537) (lf 5838675991)) (node (lf 53330676293657) (lf 1098999269653250196) (lf 3408215) (lf 53330676293657)) (node (lf 12953460909) (lf 8523604055) (lf 1474612) (lf 12953460909))) (node (node (lf 7674638256168252850316) (lf 8523341883) (lf 17114816699) (lf 7674638256168252850316)) (node (lf 101715631349911) (lf 7449731143) (lf 3260715) (lf 101715631349911)) (node (lf 303109) (lf 104576584825608357357961242) (lf 3457381) (lf 303109)) (node (lf 103915996995749) (lf 1585320401323032608) (lf 103915996995749) (lf 103915996995749)))) (node (node (node (lf 11074117765) (lf 12819341499) (lf 16980484301) (lf 11074117765)) (node (lf 29139004465157) (lf 1613893) (lf 140204578824415) (lf 29139004465157)) (node (lf 33537051025429) (lf 15101206733) (lf 3440961) (lf 33537051025429)) (node (lf 11879686309) (lf 139103322218715) (lf 3219847) (lf 11879686309))) (node (node (lf 1677795333) (lf 95509714816837451367415836) (lf 679987) (lf 1677795333)) (node (lf 117108525670533) (lf 117661570228358) (lf 3416479) (lf 117108525670533)) (node (lf 4362346525) (lf 14430134419) (lf 3178833) (lf 4362346525)) (node (lf 16040583343) (lf 9298167940976811278492) (lf 1179664) (lf 16040583343))) (node (node (lf 5301739535) (lf 1564735) (lf 17114783959) (lf 5301739535)) (node (lf 118207768879251) (lf 14027432133) (lf 3522845) (lf 118207768879251)) (node (lf 123705863938201) (lf 1540282755446259734) (lf 3539287) (lf 123705863938201)) (node (lf 1466419) (lf 140202833862871) (lf 1753174) (lf 1466419))) (node (node (lf 1812111379) (lf 140200686117039) (lf 1711436586065559612) (lf 1812111379)) (node (lf 720660063086346376) (lf 14027448463) (lf 3375413) (lf 720660063086346376)) (node (lf 1368198) (lf 14967070931) (lf 3424615) (lf 1368198)) (node (lf 9002857885867424759956) (lf 123709958095008) (lf 9002857885867424759956) (lf 9002857885867424759956))))) (node (node (node (node (lf 1204357) (lf 170428463464470) (lf 23891640388) (lf 1204357)) (node (lf 7748434236364146507923) (lf 1441187619047702560) (lf 1139548161054703836) (lf 7748434236364146507923)) (node (lf 1946378259) (lf 8781650092566125265038) (lf 3522869) (lf 1946378259)) (node (lf 162730942431240) (lf 68725987057755) (lf 3342701) (lf 162730942431240))) (node (node (lf 4764803079) (lf 68723839311931) (lf 8523735087) (lf 4764803079)) (node (lf 86321931657363) (lf 13758931077) (lf 1148555359906676926) (lf 86321931657363)) (node (lf 88521223397525) (lf 15101206673) (lf 3227973) (lf 88521223397525)) (node (lf 15906349229) (lf 123709890928845) (lf 3473789) (lf 15906349229))) (node (node (lf 9731907717) (lf 139100906021021) (lf 2007219) (lf 9731907717)) (node (lf 7822230220957683957892) (lf 745551) (lf 3383707) (lf 7822230220957683957892)) (node (lf 4362346513) (lf 12544200348022960848916) (lf 3375445) (lf 4362346513)) (node (lf 4362477613) (lf 69825498701911) (lf 139648178307096) (lf 4362477613))) (node (node (lf 113259362508934) (lf 532543) (lf 8523833435) (lf 113259362508934)) (node (lf 10330320810210796666888) (lf 15906611405) (lf 3408169) (lf 10330320810210796666888)) (node (lf 123708011454617) (lf 999917328870719638) (lf 3408225) (lf 123708011454617)) (node (lf 12550840499) (lf 1144037465621479630) (lf 2080894) (lf 12550840499)))) (node (node (node (lf 1409359877) (lf 106115288703129) (lf 195720318058532) (lf 1409359877)) (node (lf 46731190509587) (lf 106115691323553) (lf 1139544861982818492) (lf 46731190509587)) (node (lf 120407060603027) (lf 15101206735) (lf 3473719) (lf 120407060603027)) (node (lf 1532079) (lf 68725987057749) (lf 3482023) (lf 1532079))) (node (node (lf 10134560903) (lf 35738221912093) (lf 16040714415) (lf 10134560903)) (node (lf 117110136283283) (lf 5839118407) (lf 3195139) (lf 117110136283283)) (node (lf 6375858203) (lf 6107619411) (lf 3342663) (lf 6375858203)) (node (lf 7449485359) (lf 123709890863261) (lf 3383707) (lf 7449485359))) (node (node (lf 86321394720901) (lf 139101174472877) (lf 2056403) (lf 86321394720901)) (node (lf 5838675991) (lf 1794255) (lf 3277077) (lf 5838675991)) (node (lf 35736342732817) (lf 990909030104334484) (lf 3490133) (lf 35736342732817)) (node (lf 106114751783057) (lf 8523620447) (lf 1277980) (lf 106114751783057))) (node (node (lf 6493974569610265067656) (lf 8523358271) (lf 16980599003) (lf 6493974569610265067656)) (node (lf 1261025489527668744) (lf 6376005711) (lf 3162411) (lf 1261025489527668744)) (node (lf 1351717) (lf 1794139) (lf 3375461) (lf 1351717)) (node (lf 1387141674136125460) (lf 1585320401457348640) (lf 1387141674136125460) (lf 1387141674136125460)))) (node (node (node (lf 78582687194285503361908741) (lf 4094124083) (lf 8389501005) (lf 78582687194285503361908741)) (node (lf 29138736029701) (lf 869299194305052832) (lf 14093884496544365527102) (lf 29138736029701)) (node (lf 119859250954395) (lf 123709085573265) (lf 3277117) (lf 119859250954395)) (node (lf 7315267629) (lf 68725718556701) (lf 3252619) (lf 7315267629))) (node (node (lf 7305658333200028598407) (lf 68723570810909) (lf 130857723101360) (lf 7305658333200028598407)) (node (lf 99516071190661) (lf 14430101703) (lf 3293443) (lf 99516071190661)) (node (lf 1318945) (lf 14698586323) (lf 3260747) (lf 1318945)) (node (lf 12819243183) (lf 139103053717661) (lf 3539327) (lf 12819243183))) (node (node (lf 918828892453707908) (lf 139100905906333) (lf 16980549845) (lf 918828892453707908)) (node (lf 188435) (lf 7315529805) (lf 3473689) (lf 188435)) (node (lf 53330676293649) (lf 1761367) (lf 3424599) (lf 53330676293649)) (node (lf 11879686289) (lf 123710025195735) (lf 1572928) (lf 11879686289))) (node (node (lf 7674638256168252850312) (lf 516143) (lf 2072701) (lf 7674638256168252850312)) (node (lf 88520954912905) (lf 7449731087) (lf 3309867) (lf 88520954912905)) (node (lf 99517413499013) (lf 14967087323) (lf 3539301) (lf 99517413499013)) (node (lf 134702859460773) (lf 123710025212065) (lf 134702859460773) (lf 134702859460773)))) (node (node (node (lf 11074183301) (lf 12685107355) (lf 16980484269) (lf 11074183301)) (node (lf 46731190509573) (lf 5704884293) (lf 140203773386943) (lf 46731190509573)) (node (lf 51131384569883) (lf 14027432081) (lf 3506497) (lf 51131384569883)) (node (lf 15906250925) (lf 123709890977949) (lf 3375485) (lf 15906250925))) (node (node (lf 1677860873) (lf 106115557187765) (lf 203417839091762) (lf 1677860873)) (node (lf 117110136348821) (lf 1630405) (lf 3449251) (lf 117110136348821)) (node (lf 6509830173) (lf 14698569875) (lf 3211601) (lf 6509830173)) (node (lf 8781505959783715618958) (lf 9298154428528259072156) (lf 85772107743256) (lf 8781505959783715618958))) (node (node (lf 5301723143) (lf 4362592315) (lf 2056315) (lf 5301723143)) (node (lf 118207768879239) (lf 14832771277) (lf 3359007) (lf 118207768879239)) (node (lf 106113677893777) (lf 122609976631447) (lf 3490139) (lf 106113677893777)) (node (lf 434227) (lf 140202833862863) (lf 139652339056726) (lf 434227))) (node (node (lf 5570207763) (lf 105565935583406) (lf 14020088513050138345532) (lf 5570207763)) (node (lf 828750302635278484) (lf 14966972615) (lf 3391797) (lf 828750302635278484)) (node (lf 3288637449) (lf 14967070875) (lf 3457383) (lf 3288637449)) (node (lf 9002839869819446395028) (lf 1013431976714698912) (lf 9002839869819446395028) (lf 9002839869819446395028))))) (node (node (node (node (lf 1204359) (lf 20804157462) (lf 23891640356) (lf 1204359)) (node (lf 1220629) (lf 1441187619047604256) (lf 1139548161054703804) (lf 1220629)) (node (lf 3959660571) (lf 1712209) (lf 3359031) (lf 3959660571)) (node (lf 163831125229612) (lf 53332555816989) (lf 3285391) (lf 163831125229612))) (node (node (lf 4764917767) (lf 68723570860085) (lf 1648386740299874350) (lf 4764917767)) (node (lf 99516071190675) (lf 14295801989) (lf 1148553160883421374) (lf 99516071190675)) (node (lf 8117288054694580748428) (lf 5839167571) (lf 3293509) (lf 8117288054694580748428)) (node (lf 15906218125) (lf 139103322218709) (lf 3506557) (lf 15906218125))) (node (node (lf 10268778629) (lf 106115557138605) (lf 2056439) (lf 10268778629)) (node (lf 1237015) (lf 181425459019852) (lf 3490055) (lf 1237015)) (node (lf 6509830161) (lf 1531274456545656852) (lf 3391829) (lf 6509830161)) (node (lf 3288702993) (lf 6510338135) (lf 98966515908636) (lf 3288702993))) (node (node (lf 113261375783055) (lf 8523358271) (lf 8523833403) (lf 113261375783055)) (node (lf 10330320810210796666888) (lf 14832738445) (lf 3424553) (lf 10330320810210796666888)) (node (lf 123708011454609) (lf 1108007568553951382) (lf 3490145) (lf 123708011454609)) (node (lf 12148170899) (lf 1144036915530088654) (lf 12148170899) (lf 12148170899)))) (node (node (node (lf 4630585349) (lf 12886417588) (lf 2932846) (lf 4630585349)) (node (lf 15944596496389) (lf 106115557105825) (lf 2089087) (lf 15944596496389)) (node (lf 120409073885339) (lf 1712335) (lf 3506487) (lf 120409073885339)) (node (lf 12483674284) (lf 53332555767837) (lf 3391859) (lf 12483674284))) (node (node (lf 13355786375) (lf 68723839311917) (lf 140203773255855) (lf 13355786375)) (node (lf 86321931657349) (lf 5302181895) (lf 3227907) (lf 86321931657349)) (node (lf 10551960982613844508694) (lf 6107586579) (lf 3162443) (lf 10551960982613844508694)) (node (lf 7449600047) (lf 139103322218653) (lf 3408255) (lf 7449600047))) (node (node (lf 95118293082253) (lf 139101174472861) (lf 2056371) (lf 95118293082253)) (node (lf 1677910023) (lf 14631420108) (lf 3375385) (lf 1677910023)) (node (lf 53330676293661) (lf 1098999269653364884) (lf 3539285) (lf 53330676293661)) (node (lf 12953460911) (lf 6376087639) (lf 139648446742556) (lf 12953460911))) (node (node (lf 7674566190327676371080) (lf 516155) (lf 16980598971) (lf 7674566190327676371080)) (node (lf 88520954929301) (lf 7449747535) (lf 3195179) (lf 88520954929301)) (node (lf 368677) (lf 6376087635) (lf 3391845) (lf 368677)) (node (lf 1387137825643986964) (lf 12986944728738600452128) (lf 1387137825643986964) (lf 1387137825643986964)))) (node (node (node (lf 10000343173) (lf 4094124059) (lf 8389500973) (lf 10000343173)) (node (lf 46730922074117) (lf 869299194036617376) (lf 1720444884026638398) (lf 46730922074117)) (node (lf 119859250946194) (lf 15101206733) (lf 3375425) (lf 119859250946194)) (node (lf 4094009381) (lf 105181121517887267174711324) (lf 3449251) (lf 4094009381))) (node (node (lf 1122313) (lf 68723570745373) (lf 1007699) (lf 1122313)) (node (lf 117108257235077) (lf 14430036103) (lf 3326211) (lf 117108257235077)) (node (lf 2214830105) (lf 14295916691) (lf 3293515) (lf 2214830105)) (node (lf 11879702671) (lf 139103053652125) (lf 85771570872336) (lf 11879702671))) (node (node (lf 1140973575) (lf 9298023808194401697964) (lf 16980549813) (lf 1140973575)) (node (lf 188423) (lf 5436448781) (lf 3490073) (lf 188423)) (node (lf 88521223381137) (lf 1540282755446358038) (lf 3473751) (lf 88521223381137)) (node (lf 12953460881) (lf 140202833862875) (lf 1736788) (lf 12953460881))) (node (node (lf 7674638256168252833928) (lf 1040447) (lf 1711436586065690716) (lf 7674638256168252833928)) (node (lf 101715631349909) (lf 14966989007) (lf 3326251) (lf 101715631349909)) (node (lf 11544076420) (lf 16846135515) (lf 3359079) (lf 11544076420)) (node (lf 6936804533563976614036) (lf 123709958095056) (lf 6936804533563976614036) (lf 6936804533563976614036)))) (node (node (node (lf 13221666949) (lf 9224227824150620029082) (lf 138554371571884) (lf 13221666949)) (node (lf 46732801187861) (lf 5704818693) (lf 1148555360443678942) (lf 46732801187861)) (node (lf 51129505521685) (lf 1843409) (lf 3522881) (lf 51129505521685)) (node (lf 12684992677) (lf 139103053766869) (lf 3391869) (lf 12684992677))) (node (node (lf 9739988966106397196292) (lf 139101174472891) (lf 2023669) (lf 9739988966106397196292)) (node (lf 117110136283269) (lf 1630345) (lf 3457285) (lf 117110136283269)) (node (lf 2214797329) (lf 1744981) (lf 3244369) (lf 2214797329)) (node (lf 1450033) (lf 1826911) (lf 98966247473176) (lf 1450033))) (node (node (lf 96216999387271) (lf 4362592315) (lf 8523849851) (lf 96216999387271)) (node (lf 83573018345606) (lf 15906513101) (lf 3490079) (lf 83573018345606)) (node (lf 123708011454621) (lf 122609976533143) (lf 3178845) (lf 123708011454621)) (node (lf 3557187603) (lf 140202699612375) (lf 1835104) (lf 3557187603))) (node (node (lf 10134659219) (lf 1581121) (lf 1711436585126035516) (lf 10134659219)) (node (lf 828746454143238280) (lf 16040714439) (lf 3424565) (lf 828746454143238280)) (node (lf 19864616996) (lf 9224371956933029675162) (lf 3506535) (lf 19864616996)) (node (lf 9002857884217955877012) (lf 123709957996704) (lf 9002857884217955877012) (lf 9002857884217955877012))))))
set_option maxRecDepth 65536 in
private def p2753566 : Prog := (q (q (q (q (q (q (q (q (q (w 0x179e09d82650509 0x7de0fb84450401 0x9dc222c45f0925 0x17ae19383568bd3) (w 0x17b623b84370681 0x17be13c827b031d 0x15ba2f8c4370925 0x110424545f38b42)) (q (w 0x2640f6448b891a 0xf841b1448d83ba 0x16b42a845f588b6 0x17e62d685068bef) (w 0xf342f445fb899e 0x17f62d0859e8bd3 0xec00045ff8aca 0x34c07446018072))) (q (q (w 0x15403080708c07 0x113424f4061859e 0x20408846058892 0x87408b4111824a) (w 0x133a092c1270256 0x10e410246078bee 0x143c305c4930c13 0x156425e84c10b62)) (q (w 0x10ec1ab45558aaa 0xd4c221834c8c1b 0xd4e226834e869b 0x812307c455090a) (w 0x1212308c0d903ba 0xd0a309c45508d6 0x16b42d54615864e 0xf4c2aa83568c2f)))) (q (q (q (w 0xdaa30cc32701b2 0xad41b2c3650892 0xd4230dc3d906d7 0x187e05f861d854e) (w 0x178a310c09103d9 0x111c242462388ae 0x189e23584888c4b 0x1512314c0b9069d)) (q (w 0x1462315c5510b5a 0xc7c1fb462d8b42 0x18c622b86268c5f 0x16b42b146338496) (w 0xd231bc5ab0c6b 0x17e427d4035856e 0x151e2d085468c73 0x159a2a8c6350aa1))) (q (q (w 0x165c2a445678ad2 0x18d6151834a8a93 0x18a231dc46b090d 0xadc1b2462988b2) (w 0x18fe13384928c7b 0x145a320c5ad0a2d 0x112c0fd46438bf2 0x191e151834c8c8b)) (q (w 0x1002283c5070405 0x7740f74649863e 0x174c05c85d68c97 0x193e22a85d68c9b) (w 0xb1c27a85610a6d 0x115c2e94651830e 0x195615b80088ca7 0x195e22b824b0911))))) (q (q (q (q (w 0x13de0c384b909ed 0xd3a32cc44306d1 0x115c244465b8666 0x66c0c7465d84a6) (w 0x13f62d084fc8cbf 0xedc330c41b0915 0x15cc2c6854a876f 0x115412981fa8a97)) (q (w 0x19042d54573817a 0x198e209848a8c83 0x124a2bbc5ad0aed 0xeac1fb446588ca) (w 0x13d627a81868ccb 0x199e22a83a70c4d 0xdfa334c3af0cb9 0xd5a086c33d021a))) (q (q (w 0x2c4081466b8be2 0x190c142466d82b2 0xdde1bb84528cdf 0x3ea338c3b30c8d) (w 0x99c10146738092 0x99c33782028ceb 0x18b6316859e8cef 0x2bc0814679850a)) (q (w 0x11ec26185a88cf7 0x19fe0a483ec8cfb 0x1a060a4826d050d 0x142a341c46b093d) (w 0x124c10185b10b2e 0x1a162ca84ae8a17 0x63a343c00109e2 0x165c273468984a2)))) (q (q (q (w 0x90e121868889cf 0xb1c00086850a65 0x12ec2cf847a8d0b 0x17fe2ff847a8b3f) (w 0x80a344c1dd03d5 0x9540c7468b83ba 0x5c42044245848a 0x1a3631b849284ab)) (q (w 0x101225bc4b9096d 0x17a225cc4bb0ade 0x12ee2ce84c50b56 0x143c2b7c5690ab1) (w 0x16ae23684528b3b 0x1a3e0ee82770405 0x142a348c45f08f5 0x142e22f83cd04ee))) (q (q (w 0xfb233cc67908f5 0x11cc0c745ff8bfe 0x1a562ce82068d27 0x171a26cc4c309b1) (w 0x15242d145c78126 0x11ec21b83428d2f 0x12f426085a30a9a 0x225ec4ff0a06)) (q (w 0x141a260c4b1095e 0xf407544c5898a 0x140e27b858a89ff 0x1442275c4c309d5) (w 0x26432545078986 0x130e26185048a23 0x7b2282c687030d 0x13c40c344bd897a)))))) (q (q (q (q (q (w 0x14ce29982c689e3 0x9f22a6c23d031d 0x67c0fd458b8316 0x26604c85c68c97) (w 0x18022e3c4390c7d 0x822257c4b1095e 0x10e424944b18196 0x1a1e2fd80ea8c03)) (q (w 0x234cc54709a1 0x12c2254c4ab0952 0x163427444ab84ee 0x3a234dc4d509d3) (w 0x3aa34cc3430d32 0x165c269469d819e 0x1a7e132820889a7 0x81a350c46b0941))) (q (q (w 0x19f428f46a383ba 0x117c13386788cfb 0x19be337868a8d4b 0x1862353c3b5069d) (w 0x27c25e461984ee 0x87412b44bd846a 0x16762ce835884af 0x9622a6c2470a99)) (q (w 0x190c104419f833e 0x17ec07446a9850e 0x1ab6275817e8d57 0x12f2357c33306a1) (w 0x1a1c25844bd872a 0xa4c0e6854c8d0f 0x1fc06141cd852e 0x113c0cd81f88187)))) (q (q (q (w 0xa5a0cec19d090e 0xe541a14297839e 0x41c08486508d63 0xa640cd81f68213) (w 0x17ac31583428337 0x39e26c80e68c57 0x7e2359c1d30531 0x1ad60c581e502ee)) (q (w 0x1ade21184250ca1 0x16c428686090931 0x15ec2be85970b1a 0x15a42bf84108c13) (w 0x1ae61ac85598ab2 0x1002359c2470d65 0x1af61d586bb862e 0x10122b8c5970ae1))) (q (q (w 0x16342be454b8a96 0x1afe18983fe8afb 0x1b0618983d907fd 0x1b0e1ea839d07f5) (w 0x42233dc0470cf5 0x16428246c580b2 0x4cc083810500ae 0x67a02bc139025e)) (q (w 0x1660fe81fb0436 0x6600b801903ed 0x8040f281b50cbd 0xd42082c29903f6) (w 0x17bc14b41078172 0x11641998106833f 0x6e60dc84a08403 0xd9214bc4b70001))))) (q (q (q (q (w 0x192c0fe44b787aa 0x1400180e08c97 0x147e290851e8cbf 0x7f2363c6930941) (w 0x165c2bd46c982ee 0x93411f818e8af7 0x18ae193862a8b2f 0x1a4a270c52109c1)) (q (w 0x1a4e25384a30856 0x41612581050525 0x12962528447094d 0x6e00d81a102ed) (w 0x41a0d0c20d0cd9 0x36434f410788b2 0x676128819c894f 0x225ac4b50001))) (q (q (w 0x12cc00044ad895a 0x5625f80148003 0x61a014c4c70051 0x13bc0c344b389da) (w 0x61e2798186897f 0xb1a10cc5130431 0x14c416344c78a5e 0x13be29a82c689db)) (q (w 0xb1a279c537058d 0x150c19842c78a72 0xdce2ae83728663 0x10f2289c58f0879) (w 0x164421e452f8b26 0x13762d684dc887b 0x52289c5a10a25 0x15a426b40158b1a)))) (q (q (q (w 0x137e2b484de89af 0xdca014c5690051 0x148426d43738ad2 0x866290821889b7) (w 0x131a259c5990965 0x166c25644c78b32 0x12fe2cd84be895b 0x1492276c59b09d9)) (q (w 0x161c00045218b2a 0x61e2c381868003 0x149a277c58709dd 0x158425a45258ac2) (w 0x13ce2b084f2896b 0x1820cec4570339 0x5c420340618006 0x181421482ce8a4f))) (q (q (w 0x184432182808a63 0xf74167453584ca 0xcd420d85310a6f 0x11541d3834f0c1e) (w 0x14e615380088a63 0xe9c1a7834d066e 0x17cc12a454388aa 0x99406c82048abb)) (q (w 0x15a628382048ac3 0x9640fd45878b6a 0x11ce22784730c96 0x10240ca82d90ca1) (w 0x6ec13e458d880e 0x9f623586830946 0xfda239c44108e5 0x1b14099458f8626))))))) (q (q (q (q (q (q (w 0x16e099805b025e 0x81229ac2290a69 0x76c10245918196 0x165600e81f88b27) (w 0x63c2ccc6b503ca 0xa64149819d036a 0x148c150419d820a 0x7dc00d812a8533)) (q (w 0xcac19486848a47 0x135427481828b37 0x11ac25145a181da 0x92c22b819c8b5b) (w 0x164e0658592833b 0x7ec00e81a302ed 0x122c244844f03f2 0x7942cc81fa8c1f))) (q (q (w 0x11961e084648b33 0x3b2336c44d06d1 0xf0c1f6408f811e 0x1b1627581828d6b) (w 0x25c04580cf052d 0x3a2067c0ed01d6 0xa5a365c0c90116 0x33c366c03b0072)) (q (w 0x18dc1f640cf8d96 0xe0c1e084650c6f 0x3240f182048d9f 0x1b4436681828da3) (w 0x16b622d85ac8d9b 0xd0a35ac3830d69 0x158c2a386170be2 0xb3a2f8c3ed0aca)))) (q (q (q (w 0x11bc24446d387be 0x61e0c385148dab 0x4266423b8476 0x32404480e88003) (w 0x1b1425784f08193 0x8b4143825d04c6 0x1364064851f0512 0x12be05e834e8193)) (q (w 0x17d2266c457076a 0xec431a4515856a 0x1b5e05f834e8d8b 0x116026804500ed) (w 0x124a026c3810685 0xe434e427384e6 0x141c30b860a8d3b 0x11ea305c56b0ac6))) (q (q (w 0x116430f46d988c6 0xece1d982ce8c3f 0xd3c28a86db8742 0x1b7622c80bd0666) (w 0x106236fc4210869 0x13e2370c4c70b06 0x10320e5c1cb0966 0x131c29d440d8026)) (q (w 0x65420c44f98616 0xa8414b85288833 0x64c23f453b8026 0x105414e84b88dc7) (w 0x1b6611286d88dcb 0x1042000c0010145 0x6b420740a3804e 0xec04b80ec835b))))) (q (q (q (q (w 0xd1c14e859a81db 0xb4c15043478686 0x1ba616a84188dcf 0xc2a206c1730819) (w 0x1222162c2c50586 0x124a375c1ff089e 0x1baa376c26108ce 0x85c09846eb88ae)) (q (w 0x1304278825f050a 0x98414241318d3a 0x116419984ae842f 0x1bc601080088ddf) (w 0x97e112825f0509 0x602379c41d02ed 0x4b409140118022 0x4b60ca86e28247))) (q (q (w 0x1b8e0b9803b0309 0x61237ac265050d 0x1408b41858d36 0x6e00d81770252) (w 0xc2c04584c10a7d 0x45e01c803d068e 0x4a616982d50971 0xbb407681170305)) (q (w 0x1a6e06582068973 0x1bde1a882e10775 0x115c128841d0c75 0x16662cc818e8df3) (w 0xb5616982d50bd9 0x1ad434e86cb0d09 0x1b2c28245ed81da 0x136412f80ed0d3a)))) (q (q (q (w 0x1bee0e281c10a3e 0x1b6416a82ed0ca1 0x16a41f983ed0d6a 0x70437d854f0ad6) (w 0x85a16ac38d038a 0x185c2494217844a 0xb542eb454f8a2e 0x18b412f42d58dba)) (q (w 0xa1212fc6510db2 0x16a428f84db0246 0x8c420a82d708fe 0x8bc134825e8247) (w 0x134c28d8289050e 0x1b6425f42698bda 0xc2c2a4853d0b46 0x45e01d803d022e))) (q (q (w 0x85e36c862d042d 0xe442eb86dd0b99 0x147c2f3447f871a 0x86226dc2310ad6) (w 0x12fc2d4825d03c2 0x11841b8853d08f6 0xbb4091825f0616 0x173411884db07e6)) (q (w 0x7242f285db05aa 0x179423f81c50382 0x12d2091c5db0baa 0x1b7427a85d70d96) (w 0x173436c8263045e 0xa1c144869d0dc6 0x136427580c90bfa 0x3262b585650a3e)))))) (q (q (q (q (q (w 0x17f423d84390d35 0xa2428b85190bf2 0x1b9428c86f48433 0x97e1f982ed04d2) (w 0x13040b681850d39 0x21c045809703ee 0x45e27881170b42 0x151c26984e70971)) (q (w 0x98c14385190a36 0x175c12f82c3022e 0x8c411785cd0dba 0xbb410c8221044a) (w 0x179423f80c907e6 0x8442ea81230bb6 0xb542e6411781c6 0x32423f83ed09b6))) (q (q (w 0x179408b847f07da 0x1732064c5d50bb6 0xe341c885d70dde 0x103400a41178702) (w 0xb4c16b81730076 0x1b4434e83f30982 0x141c26c85710ace 0x16a42d185a50b4e)) (q (w 0x13c4328841508ee 0xb1a00ac1c1038a 0x139c23b86cd082a 0x146428d85f90bfa) (w 0xf0400a82870a2e 0x85c133845f0792 0x5431b863e802b 0x176c064845f022e)))) (q (q (q (w 0x192c36440158baa 0x187c22c81e7015a 0xc6415182c08193 0xda41ef802d059e) (w 0xccc22d851506c6 0x153c1424123856e 0x119c1cb8223030b 0x131c328855f04c2)) (q (w 0x8663768650842f 0x121212fc2430b31 0xb3c20d843505ba 0x12841ef83e1036a) (w 0x1be412f842b0d06 0x188c2f1845b08d6 0x16d426c80ce84bf 0x70410c82c7042e))) (q (q (w 0x141c2c94217838a 0x175c2e685b50ae6 0x85c1c1838708ca 0x97c2f282670bc6) (w 0x866108825e842f 0xbd411d84670929 0x9b43658131050a 0x15ac27084d90a3e)) (q (w 0x7140e085630c2e 0x190424b425f83d2 0x13640764261850e 0x4c212fc56b04be) (w 0x136427080ed0d96 0x9b424b85b50a3e 0x97c1f882ef05e2 0xa12098c1c1038a))))) (q (q (q (q (w 0x137428d812f023a 0x32c07484cf09a6 0xccc1c0834f010e 0x18fc21c867484bf) (w 0x15ac2b185070c2e 0x13342e6825f07da 0x85a12fc2670666 0x175c1c7838b0262)) (q (w 0x4c62f1862304be 0x33c1f882ef058d 0x146c28e84d30ace 0xe2c098828704c2) (w 0x188c12f85d70d9e 0x8ea098c2670bc6 0x18fc0e081c508ce 0x147c30b8287050a))) (q (q (w 0x17c42b585630126 0x97c2eb813107da 0x7a41338211079a 0x8642f286230bc6) (w 0x175407185db002a 0x185c2e38204802b 0x17bc34941318bf2 0x73c2f786c6842f)) (q (w 0x9d40e5421983a6 0x104c36f41cb84de 0x15f4203825f881e 0x824284850d0be6) (w 0xb3a0bec17d0396 0x1944214847105a2 0x9bc13a84a50946 0xa2c03b41cb84b6)))) (q (q (q (w 0x110422781a703f2 0x108424f84a5086a 0x15f40bf840f02da 0x8240d3c50d09d2) (w 0xf0c1e5817d0396 0xf42dd83230196 0x91c0c8827f006e 0x9861df821703a6)) (q (w 0xf0c1e581cb0d0d 0x85c0c882610196 0x176c1df85e508b6 0x10420e5c015079a) (w 0x1412130c40f05e6 0x8240f081e304ea 0x69c131c0cb0d36 0xf42dd832302fa))) (q (q (w 0x9fc01b803b0072 0x85c0e982470322 0x11040ff417d8196 0x96c043816d0946) (w 0x824072818103b6 0x141c26c84eb0d36 0x96c34341a78196 0x16042078421094a)) (q (w 0x91c065817d034e 0x101a0bec45b042e 0x98c0b7817f032a 0x15e428384eb0be6) (w 0xdcc21e41a78b02 0xcbc23083850216 0x12b427685e303c6 0xacc21a852b0836)))))))) (q (q (q (q (q (q (q (w 0x103c20882610842 0x75c085c2d1034e 0xec01c803d0b76 0xabc01442638632) (w 0x6fc0b9810b00ba 0x15fc27581830302 0xa606582610b02 0x9d4213816f0a05)) (q (w 0x824207818103c2 0x17e42bb84e90d36 0xa406584cf09aa 0x32c18c826301d6) (w 0x5f41ef83e1059e 0x72c00a85db0bca 0x15dc12f84768053 0xfb42b285630bfa))) (q (q (w 0x2202ec45f022e 0x1074056846d00c2 0x1164245834f0912 0x1bcc0ff410b899a) (w 0x111c2258349090e 0xb3c15a83630582 0x92c362810b073e 0xccc30f805d0bc6)) (q (w 0xc8c0eb803708b2 0x1d208bc03d0b76 0x5740c782cf00c6 0x107420d846f08da) (w 0xe3c24584890b9a 0xaca0bec1d70702 0x33c13084110a5a 0x15ac2b184d90aee)))) (q (q (q (w 0x4a42bc84108307 0xb1429684f90566 0x69c13041298a82 0x13442a38346834f) (w 0x4a414b80cf0116 0x5f40c183eb034e 0x1742f186230496 0x72c08b80cf8bae)) (q (w 0xec01b80290bb6 0xc8c00a81d70072 0xb3a08bc03d0b76 0x17ec2554129856a) (w 0x45c0bec0cb01d6 0x107402a41178052 0xc04181843500e2 0x1334085839f07ca))) (q (q (w 0x1742f1824b0d8a 0xfa422c83330c3e 0xc8c0eb848f0bb6 0x176c0e58117019e) (w 0xe401d80370052 0x16ec191801503ae 0xc641674015807a 0x540be405d861e)) (q (w 0x130200ac1430052 0xa634e86cb01da 0x19e2067c5070b01 0x138a076c3910462) (w 0x73c0c7410b898a 0x1be42f7411783a6 0x60e22781fc82fb 0x69e28b85f90409))))) (q (q (q (q (w 0xa220e5c3330c3d 0x99c09841cf8c5a 0x74e2ca81fa8263 0x1aa212fc02d0581) (w 0x10ac250426384ca 0x106c1d8861284d3 0xace20a8404855f 0xb0e06582650409)) (q (w 0xb1606582650265 0x1a7a168c3df06c5 0x2d408142d38196 0x91c0cd42d5808e) (w 0x115c082419b8bde 0xb5e1fa8488820b 0xbb61f6855106ad 0x165c14884310c75))) (q (q (w 0x16ba179c6a10856 0x17bc14942f58b3e 0xb408143478d66 0x10dc176437181fa) (w 0x11640fd43738bfe 0xe1619983688707 0x189a0bec17d05e5 0xfb2179c24f076a)) (q (w 0x4b414443878d1a 0xc7c1ff412d845e 0xd660698358872f 0xf061a5801f069d) (w 0x7dc0fd81e70de1 0xf2621584a48787 0x3641e3813d05d9 0x2ec153834c8797)))) (q (q (q (w 0xfce18f83f88177 0x1292029c0530249 0xfe6214812587ba 0x19a2127c24f0911) (w 0x15a42ad440d88d6 0x10de35685748863 0x15d218ac31507fd 0x182c1f6443d8986)) (q (w 0x11fe0a982650196 0x164224ac3250801 0xb841a844ad83ba 0x1bdc1a744b9869e) (w 0x69e0d38284897f 0x19ba263c1c9050d 0x12b2266c2650456 0x50407544ad84ee))) (q (q (w 0xd8c019836689a3 0xc6c18982ce89a7 0x13661d683fa89ab 0xd92080c0430201) (w 0x52414342b98572 0x37431e44db84ca 0x13b626f850e89bb 0x32c1618265025e)) (q (w 0x140e22a86c48587 0x2cc353451d8666 0x7b2295c33308aa 0x10c07d452d846a) (w 0x4bc27682048a7b 0x14b60ee852c8a83 0xa122a4c3db072d 0xcec042454f8282)))))) (q (q (q (q (q (w 0x21606d80a703ce 0xae20dac1b50869 0x56c32442b981ba 0xbce22a82f28aa3) (w 0x157e17b82f90949 0xd2c2b2c44d0909 0xb6e22a82db05be 0x1da2b4c2670409)) (q (w 0xb0218ec31d00a2 0x3741b2804305ee 0x15c61e383ec8ad7 0xd9a2b9c0b90cb5) (w 0xb2c1f2457f8672 0x1606306820687cb 0x17e4069860d0409 0x86c0c745938bee))) (q (q (w 0x16562448485034a 0xb4622d833905a1 0x17aa2ccc3a50c69 0x15bc2f5459f878e) (w 0xe3417645a18a1e 0xbb61e38149064e 0x7f22d1c41b0c75 0x1a541ab45a588a2)) (q (w 0x16a606c82068b4f 0x1852198c4ef0661 0xcdc06444ef871a 0x1acc0cf854c8193) (w 0x57c200419f868e 0x15c21a3c31f0752 0x88433145718286 0x17b617b84008b8f)))) (q (q (q (w 0xffa2f8c14307e1 0x15ca2fdc163064a 0xb7416d457388b2 0x17fe22c86d685b7) (w 0x11ca29ac13b0a69 0x504162447388d6 0x3b60a780ec858b 0xb0a307c4570c1d)) (q (w 0x115c0be42c38282 0x2f41a9865c82fb 0x1412309c455076a 0x6ac10980790146) (w 0x81c0bf81ef03d6 0x141c27584c30d16 0x64c0f5450583ba 0x13ac261850502fe))) (q (q (w 0x42c0bf450583ba 0x42e20781ad035e 0x4c05180790969 0x17e40f78409040e) (w 0x139427184fd0be6 0x7ba051c17103ba 0x7742618505001a 0x1184195852e835b)) (q (w 0xb6420c84b50542 0x1024203858d001e 0x5fc01281ad0aea 0x14942c180a30302) (w 0x104413084f50966 0x28e0b881dd0216 0x42e234832f0a5d 0x118c150859b0a5d))))) (q (q (q (q (w 0xb6429986e10a42 0x12a41948298835f 0x6bc234810b0a5e 0x101c16c81950146) (w 0x9840d685750812 0x10440c0802502fe 0x42e069862a804b 0x65623683a30cb9)) (q (w 0x16020d6c2e30915 0x10220d7c5f90bee 0x17aa130c1ef087a 0xa8607482998c0e) (w 0x10ec23d86970d61 0x94424542d98872 0xf6c2fd4251883a 0x1c00180c48653))) (q (q (w 0x12a426580a0818b 0x36c05380fc8143 0xf341e385dc8657 0x10661c885cc865f) (w 0x51e09e81470b6d 0xd9220ec5ed07f5 0x82221ec02d005e 0xd5a230c27701b2)) (q (w 0xf8a1e7c0cd079e 0x9b42a7446386ea 0x294057800888d3 0x12a625484c8814b) (w 0x103a180c301059d 0xb840d644b38aee 0x7be0b881ee835b 0xb52264c1650801)))) (q (q (q (w 0x1e405042d5841a 0x28632185e680f3 0xd32265c265040a 0xb0205bc2a7016e) (w 0xa9e153834d002e 0x402282c0d90d71 0xf4435b410181ba 0x28a1e8c491088a)) (q (w 0x1a2c0f582710332 0x15dc2fc84fd03ba 0x13942f9840709c6 0x10dc20344e582e2) (w 0x11862838460886f 0x14860b884e502fd 0xd6a292c0d3035d 0x204004435b81a6))) (q (q (w 0x664203401f803e 0x12a401f4081832e 0x10fc22581f8807f 0x66626b8602832f) (w 0x161a254c0b301f9 0x153e2aa852f8c1a 0x10220f5c17103d5 0x10d20b9c173053e)) (q (w 0x18342b04409864a 0x16062fb83c701b2 0x131a254c1590951 0x105c23c44c782aa) (w 0x57c1d783f288f3 0x61e0c3823887e7 0x2211cc22f08f1 0x92429144798086))))))) (q (q (q (q (q (q (w 0x148e0ac820d0162 0x13c2008c00d0021 0x119c13941c38386 0x70e0e381c284e7) (w 0x13040e1803f0301 0x109c207403f82fe 0x70e21c847682ff 0xa4a0e3c20d03ed)) (q (w 0x66e10681650336 0x47e090811f0509 0x48622581e504f9 0x16fa149c43f0c89) (w 0x26604c85bd013e 0xaec17e82ff093d 0x173404985c28577 0xbf61e385de8127))) (q (q (w 0xa9618b82a50581 0xc4c17fc39d059d 0x109e1ff83fb09b2 0xf741eb83ad059d) (w 0x109e213840108cf 0xd6226cc0d90b3d 0x10b421a43598ab2 0xbb606c82ec885b)) (q (w 0x16522a5c54b0681 0xbfa0ddc6830376 0xf5c29b42ff875a 0x160e18b82ce8ab3) (w 0x1a622c3c3c70cfd 0xb3a2c6c395026e 0x504074459587ae 0x15142fb84d88b37)))) (q (q (q (w 0xac415686848b3f 0xf1c2d085608563 0x10c42f545a181b2 0xe6c1d582ce8863) (w 0xe6c17c82ce8b6f 0x177c35e83fb07fe 0x15a60ee856885f3 0x166a2dfc6bd0bbd)) (q (w 0x15dc012459b819a 0x10c613b84308bdb 0x15d42b684eb0bd9 0x17b60ee8171080e) (w 0x13fa10cc4330431 0x5c4288415182a2 0x10c2219c50909fa 0x10cc103443187a6))) (q (q (w 0x149a219c0d303ba 0x10c227fc1f10b8e 0x412218c1dd01b2 0x92082c1590162) (w 0x17cc274857d02e6 0x7740b885090a1a 0x149e0ee85a90a23 0x16a62e1820d0ba6)) (q (w 0xe042ef83270795 0x67430785cd02ca 0x16a429385d3020a 0x59417c41058b86) (w 0xefc1e384a50bbe 0x7742e180d90b4e 0x10c42f285ef064e 0x41412585d3049a))))) (q (q (q (q (w 0x41421985d2820b 0x17ac230855a849b 0x24a17cc10501a6 0xf4c17c43cb87e6) (w 0x60401b82c085f3 0xa6c0b682ab0622 0xd040ff84110b76 0x15140ed857d02a2)) (q (w 0x169c2ab84cf09c6 0x177c06985eb035e 0x24c0ca840d059e 0xe040718327010e) (w 0x18cc22b863b05ca 0x42e31983810216 0xbf61df83cb05f9 0xc461a184b30a89))) (q (q (w 0x82428781370331 0xc4421084a504b6 0xf1c2ef840d0b9a 0xc9c08583bf05fa) (w 0x34c319838101c6 0x41412682f90bca 0x414125824c820b 0x11c23c41058baa)) (q (w 0x1104087837e8217 0x14442b0410f8886 0x1444345419983ba 0xa143208600849b) (w 0x174a17cc2670cee 0x3aa0ccc1050332 0x164c26742fd8072 0xd0e2ca83fa8623)))) (q (q (q (w 0x185c27e860103d9 0x7b614185170a32 0xb62141c32d079d 0x5c401242d9872a) (w 0x16e09c805a804b 0xcb62bb84e90049 0x17921e5c1410b85 0x33c20843cf8c32)) (q (w 0x141c253810487e7 0xc9c06c83570ab6 0x151c02683f686af 0x177c18f84a70a12) (w 0xc9c1ab83bf078e 0x29407e404d820a 0x1d418185b6814b 0x1240b185fb092a))) (q (q (w 0xc7c0df81c90b76 0xd0e20e834286af 0xd0c2db83dd0d7d 0x7fa1a1c5df0b7e) (w 0x10dc0b681f901ee 0xb5c31d81210826 0x58c2dd81c908d6 0x3de22b81650baa)) (q (w 0x154c0b685f3080d 0x3640ed860d03fe 0x18ec20985a1078e 0x41422b804d010e) (w 0xb5e1e7819904a6 0x152c14e82b10a09 0x104c17283b906da 0xc9c19f86310c76)))))) (q (q (q (q (q (w 0x134046809d08ae 0x422046c5cd071e 0xfac0e2829d05e2 0xa0409781330682) (w 0x147c27085470ac6 0x18342ad85530bee 0x16841e3826501b2 0x23411082430352)) (q (w 0xe3c082814f064e 0xf3c0cc82d70b9a 0x68c00d408d8bbe 0x65424586eb08de) (w 0x21c1d7866904a6 0x6e0cc808d009a 0xa0428b85f9094d 0x4d407b82650442))) (q (q (w 0x2341f483570686 0x6c0498199020a 0x125a00dc3cf009a 0x1b540c7404d84ce) (w 0x13fa046c4570486 0x3de0b884fd0be6 0x16ea00ec01d0699 0xe9c200813f0642)) (q (w 0x16f2082c1350bbe 0xec41674195827a 0x8b427a4199873e 0x159428141a98446) (w 0x2ac00442d78836 0x34606882fc8643 0xbf616482cb07c5 0x18421a0c3a70c91)))) (q (q (q (w 0x8a414285170bf2 0xd5e0ee81ea8453 0x142408d84fd03dd 0x77c29d411b8a82) (w 0x26c01241df83e2 0x13f4274857d03de 0x26e0ee85090a1a 0x5420d7c0d9035d)) (q (w 0x17e42c0415181a6 0x78c03d82c283e3 0x78e0c4858a80f7 0x13ac261801103dd) (w 0x5c42f684070aea 0xed4127401183ba 0xfcc103424f88aa 0x103a161c3590876))) (q (q (w 0x5941a04359819e 0xec6226834a86db 0x8fc2cb81170859 0xee62fc84b0847f) (w 0x744020805f00e1 0x17e13d81248083 0x17a092c0d30585 0x1fc060405f885e)) (q (w 0x994188859a8587 0x236128808c8623 0x6561f685710329 0x19aa0e0c1c1050d) (w 0x9dc06c85550a5e 0x7c42b18586879f 0x70613581c087db 0xb02135c1d1031d))))) (q (q (q (q (w 0xec424443f78092 0x77c2ae43b188aa 0x23a0efc17103d6 0x714144403b8076) (w 0x115416b408f845a 0xf4c1e741eb874e 0xf3e0c6808c85af 0xd8a206c2d70bc9)) (q (w 0x87c08b442f8886 0xe6c31744318522 0x176c00d864e8867 0x115e15a8362886f) (w 0x115a230c3d90b1d 0x116c341445787b2 0xc561ec831488df 0x132223cc43f0c49))) (q (q (w 0xf5421944898636 0x10be21f842e8987 0xb3a264c09b0d1d 0x59426186bd0d82) (w 0x10f415482c089c7 0xb3c23083d9074e 0x130c094800909aa 0x12b407b850889ab)) (q (w 0x17442e4809101ef 0x3dc2e940918b82 0x179404880990b86 0xb416081ad0496) (w 0xc5c28e83ab09c6 0xb615b86bd02be 0x1212048c4470cd9 0x106c04884790cb2)))) (q (q (q (w 0x241d582b7005a 0xc06f402d89aa 0x3ac00680e88133 0xb1427684a681ef) (w 0x1b6427840238046 0x75403b412d825a 0x11441b141ad8646 0xe9435d44d58896)) (q (w 0x13ec196850089d7 0xea4377432d83ba 0x77411581a689db 0x22c04b84b489eb) (w 0x25e22c834a8117 0x134a25ac3d909a5 0x9ec12c44d387aa 0xe0a10dc21b0312))) (q (q (w 0x8400e427b8172 0x1dc17d806c803b 0x49c12b812a80db 0x95e21c867c824f) (w 0x536118814d0511 0x15fa144c17104c1 0xe841a742fb87aa 0xcdc056834e8707)) (q (w 0xeb402944ff88b2 0x2bc07d40538596 0x1b04079861a8597 0x12560b1849481e7) (w 0x15c2280c60b07dd 0x302281c5930ac6 0x15ec20740c18006 0xd661ac84b08a0b))))))))) (q (q (q (q (q (q (q (q (w 0x124624885050b61 0x17d2222c54f0889 0xf3402645058c0a 0x149e1e685f0809b) (w 0x11ba1f2c2c907c9 0x10d2237c42907c2 0x1f4198452f893a 0x116c10b407d86de)) (q (w 0xcc60eb8408842f 0xdfa060c0070181 0x18ba00fc34b003e 0x6ec251434b87b6) (w 0xdbe22a81bb88d6 0x152204c267098d 0x1c6038807502ae 0x56c00280af00a5))) (q (q (w 0x1d615f836880a7 0x16aa057c33d06ed 0x27c16c42bf8672 0x6c2ed42d9897a) (w 0x5321bbc5d7067b 0x59c18a414d8392 0xec06884c0862b 0xe641d282ce8077)) (q (w 0x34c2ce82088947 0xf5c21944bd864e 0xce619c84d28867 0xb62269c3e10a09) (w 0x77401242d9846a 0x6561e38194804b 0x77a281c3c70a05 0x6dc03441df89fa)))) (q (q (q (w 0xe5a037c07700de 0xdd4324450582ca 0xc1229dc1650a0a 0x8d431045458626) (w 0x85410982048a97 0x85605a81c68427 0xcb4007800d04c1 0x77427286890302)) (q (w 0xa0c299400d82e2 0x1b9426b856f0052 0xb2a007c5090a1e 0x2540124029808e) (w 0x13a428484fd03de 0x256103850d0afa 0x6b20b8c3a90175 0xa7c1964181809e))) (q (q (w 0xcd41cc8628835b 0xe9405c864684c3 0xb2e02e82c0853f 0x4520c1c4410305) (w 0x67a196c36706fa 0x7840d3419f841a 0x75413544e5844a 0x5241e6838684d7)) (q (w 0x8e21c3c45f04da 0x73e11781c5039e 0x174a11cc23f090d 0x27c296419f833e) (w 0x14b62a685d2847f 0xb3a125c24b0ba5 0x1b4a19cc339096a 0x11cc2e944b587c2))))) (q (q (q (q (w 0x7bc0d6828888e7 0x17e425641ad83ba 0x4fc072428989f6 0x2560ee809481cb) (w 0x11c41ef810d0ca9 0x116c1ef857e821b 0x12b61d28646827f 0x14ce22c83c30d5d)) (q (w 0x15361ff83750801 0x17220bac1750429 0x2210ac38d0722 0x8bc27b4017802e) (w 0x7b613681ec845f 0x178a00ac0150ba5 0x107a277c01b09de 0x2b40ff41a5834a))) (q (q (w 0x974272454f83ce 0x36413281a684bb 0x139629985d2834f 0x169219ac3350705) (w 0x762ff80bf003a 0x149a1c1c0cb09a1 0x32c1e682770c16 0x13d613284f489a3)) (q (w 0x262124c2490ba5 0xaec1534005800a 0xa9e05986708133 0x15aa0e9c1d30ba5) (w 0x13b42e942bb856a 0x2f605e85d289db 0x1282293c31b0cc9 0x174a0dac42b036a)))) (q (q (q (w 0x79c2e940b18162 0x83610685d283cf 0x174a0fcc1f90ba5 0x7ec2e941fd83fa) (w 0x8f611e85d283f7 0x174a123c2470ba5 0x7fc2e940b98172 0x7de0fb85d283ff)) (q (w 0x174a053c0a70ba5 0x2d42e940ad815a 0x2fe05f85d2816b 0x174a22cc4590ba5) (w 0x7942e941f383e6 0x90612085d283cb 0x174a107c1e9041d 0x94c2e941f583ea))) (q (q (w 0x14ce31485d284a7 0x174a2a9c6230ba5 0x642e941a18342 0x41e08385d28033) (w 0x174a100c2010ba5 0x1642e945558c96 0x90e12185d280b3 0x174a0e6c1cd0ba5)) (q (w 0x18cc2e940c98192 0x5f60be85d28abb 0x174a1e1c3c30ba5 0x2142e945618cae) (w 0x72e0e585d2810b 0x174a2b2c5730ba5 0xcac2e9425184a2 0x15ae30985d28657)))))) (q (q (q (q (q (w 0x174a062c1e90189 0x65c2e942d585aa 0x66e0cd85d2832f 0x174a291c5230ba5) (w 0xa4c2e941218242 0xf3e1e785d28527 0xb0a046c08d0ba5 0x71c2e942c383d2)) (q (w 0x9ee13d85d2838f 0x49a27fc4ff0ba5 0x25c2e9412783d2 0x3060f480c0812f) (w 0x174a0f4c2610ba5 0x6742e941838306 0x9862a785d2833b 0x174a0bac1750ba5))) (q (q (w 0x742e9429f853e 0x12be25785d2803b 0x7fa27ac0d909e9 0x5b623e816d0442) (w 0x7fe0f2824103fd 0x1002120c3790229 0x1b0417f86c30b06 0x86c14781bc86f3)) (q (w 0x8ba0c6c18d04b2 0x2ec19041bd844a 0x8960b282d48437 0xe12117c3330a29) (w 0x2212cc2b704be 0x152a12fc0b70152 0x1734144c1dd0512 0x178c2e185e50436)))) (q (q (q (w 0x97c1a580970a3a 0xccc2cc843f04b2 0x25e25683170546 0xb0c30d801f059d) (w 0xccc21f84470782 0x4a41b4401f812e 0x96619c80df05f6 0xadc30d84b7059d)) (q (w 0x97c1b0862e84bf 0x10fc1e08009056f 0xb0e04b833304b2 0xb3c1ea801f0afd) (w 0x1c27f807f0c36 0x97a00fc2c3012e 0x2dc054800901ba 0x25c15b40a9812e))) (q (q (w 0x7c05580bb0012 0x7c05582590152 0x7e04b83330152 0x10fc19c85390699) (w 0x25c199801f069e 0x15fc041837e8153 0x115c05482cf07aa 0x7c1a7843f0882)) (q (w 0x178a00fc333012e 0x170c2e685e50512 0x12640d881088107 0x105403e85410266) (w 0x1f613b845f082e 0x17f42f9816d0815 0x117c03e8512812f 0x2a622f83d080fb))))) (q (q (q (q (w 0x16d4355807d03c2 0xd54287850709be 0x4dc30d80c705d2 0x12ac20a841704ee) (w 0x20c26a833f012e 0xccc21783510536 0x170c1c0812907b2 0x1fc1d485cd01b6)) (q (w 0x186c1d385e308be 0xe64167822f0bca 0x12c203ec01f074a 0x36c2e1807d0a12) (w 0x8bc2f2861b04ee 0x7c1d28399059e 0xb0421e801680fb 0x9dc1ac40178692))) (q (q (w 0x1fe11785c30bca 0xccc00b861d0011 0x37a00bc2b5085e 0x1fc21085450062) (w 0xad41ec861b00fa 0xc415c80168063 0xc7c03e801f07b2 0x4a200bc01f0946)) (q (w 0x104200fc39b0756 0x5840cf40318aee 0x11c41ef849e80fb 0x79c12c407f88b6) (w 0x178a041c44b08a2 0x148c2e640978036 0x2de06b82068157 0xb2416683bd0839)))) (q (q (q (w 0x1b042db840081bf 0x10c06e80fa8213 0x15a4109823a8267 0x99c28f8507050a) (w 0x5b61338490826f 0x920d8c4bb0d21 0x7740f782550026 0x9617a85e88027)) (q (w 0x9ca0f0c3c70bb5 0x99411441ef879a 0xedc0da82448427 0x134a114c3190836) (w 0x1982122c1290852 0x199416742558756 0x17941ed825988de 0x2212fc4c3063e))) (q (q (w 0x30422483370132 0xb3c16d84ad0b32 0x15742cb843300be 0xddc1d3866705e6) (w 0x1794071843708d6 0xc7c12c405f84be 0xd0a04cc3db0986 0x3061f485c302ca)) (q (w 0x177400d83410bb1 0x3042e284e302ca 0xdb42eb405f80be 0xd8a060c5c3067a) (w 0x122c223844d07ea 0x138c2e14259890e 0x130c16740c18182 0x1c02582c084bf))))))) (q (q (q (q (q (q (w 0xad418a802d0552 0x1400b825f061a 0x123c20d825f0c36 0x1606080e300be) (w 0x123413b86390b21 0x8e2016c1dd0bae 0x118421782590902 0xad418683d90d82)) (q (w 0xb4125404b800a 0x97c1d5848b0442 0x17c00b80050096 0xb61bb80058182) (w 0x16ec2da803d01cd 0xf4c13b81670926 0xb3c08280d3083a 0x30402f83e90bb6))) (q (q (w 0xa8c236845d000a 0xd3c043824b0762 0x11541d38561089a 0x32c04a4005805a) (w 0x176a002c0050182 0xf54167402d881a 0x17e09d82128097 0x212060c4e10b69)) (q (w 0x24124823d0482 0x8042b284590786 0xeea073c0b9041a 0xe141ba82930496) (w 0x12a40b2802f087a 0x83406e837101fe 0x159410082e10172 0xd7c1ef82ca820b)))) (q (q (q (w 0x84e11285de8403 0x594112c32b0011 0x92c0fd4239841a 0x8e42ef42598ca6) (w 0xaea109c5db0426 0xb0211cc0030552 0x40212fc2e305be 0x84c2ef820d02ca)) (q (w 0x11440fd42138bb6 0x5640cf42738886 0x5d612381748513 0x83405c810509c9) (w 0x676106819c8537 0x892151c3f30415 0x41407341018202 0x17341c8802481cf))) (q (q (w 0x9622f82210492 0xc2413b823700b5 0x159c1f785bb08f6 0x173406384e10bfa) (w 0x16bc2d9813502c2 0xb540d080ff0b6a 0x175c1c683cd0bd2 0x117c012829b0032)) (q (w 0x2d410985db041a 0x16e067820a804b 0xc1c16082ab0545 0x1734063838f0a02) (w 0x6740d080ff026a 0xa6c2eb825903b6 0x83413b83cd0496 0x154c12583c30032))))) (q (q (q (q (w 0xc05a80250bc6 0x9610985db041a 0x2406e865506d1 0x110c22881f8820b) (w 0x65c0fb80a7020a 0xd20cbc5db041a 0xf9411c806702f2 0x29c00480dd09ba)) (q (w 0x176c073821307d2 0x179401281770312 0x36c06e800880cf 0x83403380fe81b7) (w 0x940cb85db01b6 0xe3c05540678bca 0xa4c19640ab8702 0xcec0428111041a))) (q (q (w 0x40402181590012 0x65c0bb818b00ce 0x179401280db041a 0x6c42f140678bb6) (w 0x2ac03382210496 0x179401280e70bae 0x402033c2130bb6 0x1794012806702c2)) (q (w 0x85a012c5db041a 0x19540484067848e 0x116c06d842b0942 0x21412385ef0a5a) (w 0xf7c11e8249022a 0x11c07f409180ce 0x3c40cf4047816a 0x39e0c182688157)))) (q (q (q (w 0x5ec229849b0319 0x19407381f503e6 0xd74055810302c2 0x24400180b5008e) (w 0x116c106806707c2 0x17bc124824b0a5a 0x11e2ed8025048e 0x21408a818b02ed)) (q (w 0xa2406d8009027e 0x85c10080fe80cb 0x1940ba80190042 0x2200cc20d038e) (w 0x6600c80b5014e 0x10c412f82190a5d 0x195402e844d096a 0x1c22d810509ba))) (q (q (w 0x114406e813f0006 0x116c10680f5020a 0x37409f81130006 0x11c00c80070512) (w 0xe2ed8025033e 0x3fc017827306d1 0x11c00c80dd0006 0x8342ed802508b6)) (q (w 0x110422781fa8007 0x63c0dc8290800f 0x138402b40198bde 0x1364315855b013a) (w 0xa440c8825b01b2 0x961e381170032 0x128417e837d0601 0x62c13c821f0d26)))))) (q (q (q (q (q (w 0x5642dd85cd004a 0x175c1c6819f00fa 0x96413d85e30bbe 0x1c149800306aa) (w 0x103a017c19b041a 0x14ca023c42100b6 0x127c21a82f708c6 0xe4401285d7008e)) (q (w 0xa442e681a304b6 0x178c0ac85bb0032 0x67c03e811701b2 0xc1aa85df02fa) (w 0x66c10680070526 0x79422881db038e 0x3642224007805e 0x9616b80028033))) (q (q (w 0xbe00182d70bc1 0x1e00380250bc9 0x3240cf80df07cd 0xc1aa820d01c2) (w 0x14140b282490496 0xdc400380fd0a76 0x10d2023c20d02ca 0xfac1838057883e)) (q (w 0xbf426c85f70ac6 0x10ac1e48135077e 0x14b42f78117033e 0xc1aa85df042a) (w 0x178c11e82470492 0x11c003833f0496 0xdec29985d680b7 0x15c2af846307c6)))) (q (q (q (w 0x17bc21583c905fa 0x91c00183550a5a 0x16c02380070496 0x15e003823d022e) (w 0x51c2e581390b71 0xcbc00c85e480b7 0x8340e6802f04b6 0x92c2f1800306aa)) (q (w 0x58402b8047000e 0xe4406c83728033 0xd5419780250b9e 0x178c12482210006) (w 0x16c02b802f0496 0x1c12480470032 0x5940cf85e4800f 0x167c2774019804a))) (q (q (w 0x6400380870bbe 0xe003864d0006 0xa52003c3ad0911 0xc8c1fb40198bde) (w 0xbe00185c2804b 0x12ba023c45904c1 0x116400e405788b2 0x16e1e6847e803b)) (q (w 0x1ca025c3d90095 0x2ea015c0770056 0xe8408640658db6 0x196117806505a2) (w 0x121412182dd0369 0x194c235841b0b46 0x9f408781ba80cf 0x1de22d83df0746))))) (q (q (q (q (w 0x76203ec3c7035d 0xf5c1fe4091836e 0x1c167409d8732 0x1e0b286c10d86) (w 0xc7c04e853707fd 0xb94167409d89d6 0x29e360854d0802 0x1664224844d0941)) (q (w 0xfe425283d7059e 0x1dc11482ce8157 0x1de22d846b08de 0xeb41ce8245059d) (w 0xb3a05ac3db0c5e 0x1fe237806700fe 0x31c1b282ab0061 0x9bc13a84f08177))) (q (q (w 0x19c36940c98412 0x38622d85ad08de 0x12e2073c087024d 0x3d622c83330172) (w 0x12d207ec0d50981 0x3fe22d836f055e 0x19410d8671059d 0x40619981230a2a)) (q (w 0x5e2081c1570ce5 0x8ac0f6410d8366 0x16ec0a28184821f 0xfec18d804a8223) (w 0x62409341138212 0xac03980f900d2 0x43a034c051063a 0x9fc0df81d501ce)))) (q (q (q (w 0xac03480a480e7 0x178c13f805100e6 0x117c13680db0222 0x12c2f280530636) (w 0x8ac1df83d907b6 0xfec0ad81130bc6 0x1184167402b82b6 0x42028c5270986)) (q (w 0x1941d940538826 0x3fa032c101045e 0x170a034c46f0332 0x1ce2e180950196) (w 0xde201ec03d01c9 0x4ec352409582be 0x179426485cc814b 0x9bc2bc80a281cb))) (q (q (w 0x105c34580b703be 0x4404d8235082a 0x173419f80690bc6 0x27c0d6401183ba) (w 0x173407280110bae 0x64c13881868023 0x1484126800d0356 0x4642f1852b0bae)) (q (w 0x179428580730022 0x6b2006c1dd0bbe 0xcec03a409b810e 0x26c09980fb0012) (w 0x116c03981590052 0x3403285d70baa 0x144435140298022 0x1942eb8029018e)))))))) (q (q (q (q (q (q (q (w 0x3f2006c011001a 0x15f4009402981ae 0x143427e85f309d2 0x17940ee86750a12) (w 0x5242664013801a 0x9fc00980770bc6 0x3600885df001a 0x4400680070ba9)) (q (w 0x83c33d400780e6 0xac17f861b01b6 0x340ad800704fe 0xd4a003c01100e6) (w 0x1c0f0400d8882 0x4e003802c8023 0x176c0d784fb06ad 0x812008c011000e))) (q (q (w 0x36413b813d0236 0x176c2f283c50022 0x93a015c1dd000e 0x361da80b3001a) (w 0xddc006802b0b99 0x1cc2ea85e3000e 0x34029863a801b 0x176c2f180970c9e)) (q (w 0x360088221000e 0x36405180cf0d45 0x89c11980070bb6 0x69a006c011001a) (w 0x193c1da86270442 0x178c2ed801b06ee 0x4c02f84f50b9a 0x340ee80070bb6)))) (q (q (q (w 0x25a006c00d0292 0xe9c1bb401185da 0x13ac2ac85fa8037 0x142ea402b82c6) (w 0x17e4103402d8bc6 0x2742eb823f09f6 0x17540b280050bc6 0x176c0ee80d90a6a)) (q (w 0x342ef8073000e 0x5942ea81c90026 0x173400685df00e6 0x178c16c85d6800f) (w 0x4c0038343013a 0x1e2e6800d0bbe 0x9406280330a79 0x156417382e100de))) (q (q (w 0x12542fd834301be 0x16ec02481630056 0x4c039831f000e 0xe5a003c00d0bbe) (w 0x960ad855108ce 0x342ef8013000e 0x56c089400780e6 0x1b436d400d875e)) (q (w 0x4e02781d50256 0xb4a019c2310149 0xea402b404f8142 0x1f42b14053800e) (w 0x10e42624057832a 0x9942f380ed0a2e 0x1c0fe405f8462 0x1be00381fa80db))))) (q (q (q (q (w 0x2f2039c00703ed 0x1c0564075800e 0x26e00380be80ef 0x194a04fc00703cd) (w 0x1c22c40a1800e 0x29600382528147 0x14b2056c0070aa5 0x1c08340b3800e)) (q (w 0x2f60038554816f 0x90a02cc00700b1 0x1c23940bf800e 0x33e003823a818b) (w 0x206bc0070ab9 0x1c00a4001800e 0x37e00381d2802b 0x72a042c0070109))) (q (q (w 0x1c2b240e5800e 0x3b6003825081cf 0x1e207cc0070ad5 0x1c0174079800e) (w 0x3f60038120805f 0x23207fc007079d 0x1c276408d800e 0x11e00380468203)) (q (w 0x7a2083c007053d 0x1c058410f800e 0x2e600380b88163 0x92200ec0070039) (w 0x1c0414111800e 0x44e00381fe8107 0x19a001c0070005 0x1c0704067800e)))) (q (q (q (w 0x1fe003807e81c3 0x422003c00701e9 0xca07ac163064a 0xa41044117872a) (w 0x11a432184b08053 0x108c16381bd04ce 0x46e1c98389084a 0x1632090c3770bc5)) (q (w 0x48407185cd0126 0x145a093c5db064e 0x62403040bb8176 0xd40b58179021a) (w 0x11a01ac1330086 0x9040c5821d02ee 0xd2021c0e7010a 0x2406e82b90606))) (q (q (w 0x2e4072830f0086 0x39c1cf8199000e 0x178c1c385d4800f 0x39c1c083b5006b) (w 0x10c00380348087 0x176c2e180e70702 0x177c00a85d70bbe 0x1dc04d8008800f)) (q (w 0x14242f98080806b 0x109417c8675019e 0x99c02681ef0c02 0x10e08c85df079a) (w 0x16ec09b80c70205 0x1a0420481c1038a 0x177c02185b50a3e 0x10e2e180b10232)))))) (q (q (q (q (q (w 0xa4081800b01b5 0x10240e0812d0b76 0x16bc28f85070bfa 0x10c1c685e90b6a) (w 0x170c13385df0162 0x1a0437484048017 0x145c14e858507de 0x13cc27b85f30ace)) (q (w 0x8b4284850f0bf2 0x108c17c86750352 0xe3c08b83cd084a 0x119402681ef0c02) (w 0x17342ef83cd04ce 0x13c40b980288087 0xa140e0808f0446 0x16bc28f85070be6))) (q (q (w 0x2c2e680430b6a 0x1c2ef814904ce 0xa606082c48017 0xfc4143806b01d5) (w 0x4c43058517099e 0x125a021c15304ce 0x13e417782f10052 0x99c06584d10086)) (q (w 0x54c367838b079a 0x2c2ef805b04ce 0x1e2ed85d5000e 0xc2ef80150b85) (w 0xfcc1044007800e 0xd9c1b180c70556 0x1e16b80068017 0x10b2014c0bd02ed)))) (q (q (q (w 0x2fc2db84830626 0xb2c010806c8087 0x135406d80ef01e2 0x16dc00f836b01e6) (w 0xc7c08484c300a2 0xc415582a4803f 0x21428b81050216 0x11e408a8281089a)) (q (w 0x106c07f8221090a 0x7c02583f504aa 0x130c006831f0212 0x51407a85bb0392) (w 0x99c00380f50b76 0xca006c5e3015a 0x40407385cd0702 0x56c1bc401f800e))) (q (q (w 0x7c2eb81170b9a 0x10a006c00d000e 0x170a00fc0bf03a2 0x1752006c5db001a) (w 0x34010c5c30006 0xce01a8542801b 0x2941db804b0c5d 0x30c1b24043875e)) (q (w 0x20c094806f01be 0x130c00b82550096 0x11e2f180ad0086 0x10d42108609081d) (w 0x18bc1df804b0836 0x11c05f801f03a2 0x844084804302d2 0x1c2f18005063e))))) (q (q (q (q (w 0x3407182670196 0x1c2f180050baa 0x105405440058bb6 0x46c2fe85b508ee) (w 0x12c40b685090a0e 0x73c12e826708be 0x175c22f83cb0196 0x7e0718007002e)) (q (w 0x16ec0b380a70661 0x135c207803d0842 0x12c4286850f0afa 0x175c04a8093063e) (w 0x9dc06580e3002e 0x14003801f0baa 0x1616b85db001a 0x740b480550081))) (q (q (w 0xc7c0f580330c92 0xddc04680ed01f2 0xa403640078036 0xa3c0d2842c801b) (w 0xa64075401b8166 0xa8401c808a803b 0x1a42f2401d803a 0x1c200fc0050bb6)) (q (w 0x3f415f402980c6 0x11bc033849d059e 0x116c050807f01c2 0xc4428b811e8067) (w 0x9941e3850303e2 0x1ec07b80008073 0xe40f88311099e 0x60a980d3078e)))) (q (q (q (w 0xd3c25f809f015d 0x2605180350012 0xac201ac41907d9 0x15bc07b86cb0506) (w 0x142428786e509ae 0x50406984a7097a 0x1942ed403984ca 0x133c01183828083)) (q (w 0x61e3800103e2 0x7a011c0050bc9 0x4742c3401f86aa 0x159c28b812f0bce) (w 0xf1c28785f909be 0x53c13284a701b2 0xbc2ed85d50b9a 0x3e42f1801f0bbe))) (q (q (w 0x724131401f8bc6 0x9ac014402f82aa 0x197c0bb8113031e 0x55c024818101f6) (w 0xb3c06c802f0b76 0x8419a82a700ba 0x10403280750146 0x22014c5c30bae)) (q (w 0xccc22d812301ca 0x8c2eb84750bb6 0x177c01a80208013 0x175c00f80290012) (w 0xc12004c5df0046 0x107c15e84350122 0x10a430281e3016e 0xc7c001802b07f2))))))) (q (q (q (q (q (w 0x43c08382cf07ba 0x8c00480b90a62 0x844228800c8013 0xd1c03a805302e2) (w 0x96c055400d8146 0x242e1401f8842 0x400a40098bae 0x4c00c40018012)) (q (w 0x16ec01b815d03ae 0x1d4069815101d6 0x133a009c1110286 0x4e1e380130a4a) (w 0x178c06b838100ad 0x6bc2b640198baa 0x8620b816f080e 0x1b9c17582b30615))) (q (q (w 0x15bc2b3835b07d6 0x324284850f0be6 0x2406983c70042 0x14a400c83910a7e) (w 0x3a4044803b052e 0x38c0a880d101ee 0x4c2e6814b01a6 0x4e00480230baa)) (q (w 0x4009807d099d 0x62ef8009002a 0x127a009c0170bb5 0xfe421480590896) (w 0x3142ac862f0946 0x133a00cc0a3095a 0x64043859b0772 0x34009800704ca)))) (q (q (q (w 0x8c00480e30422 0x1e13f8001002e 0xa3421a81a300e5 0x10a400d85ef0516) (w 0x156431784a307f2 0x3604e831f095a 0x17e4259801f0961 0x34043803d099e)) (q (w 0x34c23a81670b76 0x176c04e802d0baa 0x8c0518009000e 0x62eb8001002e) (w 0x2003c0150bbd 0x11406d4009867e 0x16ec08181570646 0x99426d84c7037e))) (q (q (w 0x100c1a2400d8162 0x10ec0e18079007e 0x5cc36c802701aa 0x17f427382090406) (w 0x17e401885470be6 0x3428b85190a36 0xe34132805f0b9a 0xcc2f180010b86)) (q (w 0x1c2ed80230baa 0x177c2ea80110bbe 0x2ec354400d8002 0x16ec0e4814d04ca) (w 0x178c05a85cd0652 0xf6c2a481350132 0x4402785c28023 0x2642e685e30462))))) (q (q (q (w 0x8c00685d5016a 0xa1412b84ca8023 0x36411883950276 0x176c01285cd04ca) (w 0x4e00480010242 0x4c2e180390001 0x4e00481210bb6 0x42ed80cd024d)) (q (w 0x4400940098012 0x3601185d5001a 0x49425882ad001d 0x96c005400f8002) (w 0x5fa005c4a50c0a 0x7413a857d0b12 0xf1c0a1800f0aae 0x49415680d309b2))) (q (q (w 0x32007c001000a 0x133c01e40038006 0x32c21085bb0966 0x1524049800b02ce) (w 0x1c22d80b507b6 0x342f285c30bb6 0x1e00280030002 0x170c003800f012d)) (w 0x1792000c0030002 0x14006815f084e 0x2400085df063e 0xc2e1800706aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2753566 : (runProg 5 (evenMask 217) (s2753566,get4 s2753566 0) p2753566).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h27 h28 h44 h58 h59 h60 h64 h91 h100 h108 h116 h120 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u115 := (R u120 (R u116 (R u100 Z2679 100) 116) 120)
  have u114 := (R u120 (R u116 (R u100 Z2685 100) 116) 120)
  have u124 := (R u120 (R u116 (R u100 Z2690 100) 116) 120)
  have u84 := (R u120 (R u116 (R u100 Z2692 100) 116) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u20 := (R (R (R Z4031 u60 60) u84 84) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u50 := (R (R (R Z4145 u60 60) u114 114) u124 124)
  have u51 := (R (R (R Z4151 u60 60) u115 115) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have u19 := (R u51 (R u27 (R u20 Z945 20) 27) 51)
  have u49 := (R u57 (R u51 (R u50 Z2490 50) 51) 57)
  have u113 := (R (R (R (R (R Z2537 u81 81) u97 97) u114 114) u115 115) u117 117)
  have good : Claims4 f s2753566 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1340,(R (R Z2487 u108 108) u128 128),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u65 Z437 65),(R Z1627 u28 28),Z3194,(R u65 Z437 65)⟩,⟨(R Z616 u108 108),(R u101 Z1998 101),Z3568,(R Z616 u108 108)⟩,⟨(R (R (R u20 (R Z1013 u19 19) 20) u28 28) u52 52),Z2329,Z3792,(R (R (R u20 (R Z1013 u19 19) 20) u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z71 65),Z1500,Z2806,(R u65 Z71 65)⟩,⟨Z480,(R (R Z1734 u33 33) u36 36),(R Z3259 u128 128),Z480⟩,⟨Z690,(R u100 Z2055 100),Z3620,Z690⟩,⟨(R u85 Z1108 85),Z2362,Z3875,(R u85 Z1108 85)⟩⟩,⟨⟨(R u100 Z174 100),Z1532,(R u121 Z2931 121),(R u100 Z174 100)⟩,⟨Z506,(R (R u100 Z1866 100) u108 108),Z3337,Z506⟩,⟨(R u15 Z783 15),(R (R Z2138 u44 44) u58 58),Z3696,(R u15 Z783 15)⟩,⟨(R u20 Z1187 20),Z2385,Z3929,(R u20 Z1187 20)⟩⟩,⟨⟨Z333,Z1557,(R u57 Z3111 57),Z333⟩,⟨(R (R Z564 u79 79) u91 91),(R u101 Z1936 101),Z3467,(R (R Z564 u79 79) u91 91)⟩,⟨Z820,Z2215,Z3756,Z820⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2425,Z4140,(R u57 (R u27 Z1248 27) 57)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R u27 (R Z1366 u19 19) 27) u28 28) u59 59),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z460,(R (R Z1632 u28 28) u64 64),(R Z3207 u128 128),Z460⟩,⟨(R u15 Z622 15),Z2026,Z3574,(R u15 Z622 15)⟩,⟨(R u85 Z1060 85),Z2335,Z3824,(R u85 Z1060 85)⟩⟩,⟨⟨(R Z113 u19 19),Z1512,(R u120 Z2840 120),(R Z113 u19 19)⟩,⟨Z489,(R (R Z1763 u97 97) u114 114),Z3317,Z489⟩,⟨Z722,(R u57 Z2070 57),Z3641,Z722⟩,⟨Z1129,Z2368,Z3879,Z1129⟩⟩,⟨⟨(R u100 Z185 100),Z1538,(R u121 Z2937 121),(R u100 Z185 100)⟩,⟨(R u27 Z515 27),(R u101 Z1889 101),Z3351,(R u27 Z515 27)⟩,⟨(R u15 Z787 15),Z2161,Z3710,(R u15 Z787 15)⟩,⟨(R u20 Z1199 20),Z2390,Z3950,(R u20 Z1199 20)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R u15 Z1561 15),(R u57 Z3124 57),(R (R Z352 u69 69) u79 79)⟩,⟨(R (R Z588 u28 28) u44 44),Z1958,Z3512,(R (R Z588 u28 28) u44 44)⟩,⟨(R Z824 u79 79),(R Z2220 u108 108),Z3763,(R Z824 u79 79)⟩,⟨Z1288,Z2435,Z1288,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z1445 u84 84) u91 91) u124 124),(R (R (R u51 (R (R Z2618 u19 19) u49 49) 51) u52 52) u59 59),(R u1 Z43 1)⟩,⟨Z471,(R Z1654 u128 128),(R (R Z3233 u59 59) u64 64),Z471⟩,⟨(R (R Z665 u69 69) u79 79),(R u100 Z2044 100),Z3579,(R (R Z665 u69 69) u79 79)⟩,⟨Z1076,Z2345,Z3840,Z1076⟩⟩,⟨⟨(R u65 Z125 65),Z1516,(R u120 Z2889 120),(R u65 Z125 65)⟩,⟨Z497,(R u51 Z1785 51),Z3322,Z497⟩,⟨(R u15 Z748 15),(R Z2086 u33 33),Z3663,(R u15 Z748 15)⟩,⟨(R u21 Z1145 21),Z2372,Z3883,(R u21 Z1145 21)⟩⟩,⟨⟨Z288,Z1544,(R u121 Z2944 121),Z288⟩,⟨Z521,Z1905,Z3433,Z521⟩,⟨Z795,(R Z2167 u108 108),Z3716,Z795⟩,⟨(R u120 Z1218 120),(R u15 Z2398 15),Z4039,(R u120 Z1218 120)⟩⟩,⟨⟨Z402,(R u27 Z1566 27),(R u121 Z3143 121),Z402⟩,⟨Z596,(R u37 Z1962 37),Z3521,Z596⟩,⟨(R u50 (R u20 Z898 20) 50),(R u37 Z2291 37),Z3778,(R u50 (R u20 Z898 20) 50)⟩,⟨(R (R Z1314 u28 28) u58 58),(R (R Z2460 u44 44) u64 64),(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1470,(R (R Z2777 u53 53) u56 56),(R u65 Z64 65)⟩,⟨Z475,(R Z1658 u128 128),(R Z3237 u59 59),Z475⟩,⟨Z671,(R u120 (R u100 Z2049 100) 120),Z3615,Z671⟩,⟨(R u21 Z1085 21),Z2356,Z3866,(R u21 Z1085 21)⟩⟩,⟨⟨(R u20 Z149 20),Z1524,(R u57 Z2925 57),(R u20 Z149 20)⟩,⟨Z501,Z1809,Z3328,Z501⟩,⟨(R u15 Z779 15),(R u121 Z2102 121),Z3670,(R u15 Z779 15)⟩,⟨(R u85 Z1159 85),Z2377,Z3909,(R u85 Z1159 85)⟩⟩,⟨⟨(R u15 Z308 15),Z1550,(R u121 Z2982 121),(R u15 Z308 15)⟩,⟨(R u27 (R u15 Z531 15) 27),(R u37 Z1911 37),Z3439,(R u27 (R u15 Z531 15) 27)⟩,⟨Z815,(R (R Z2194 u44 44) u59 59),Z3722,Z815⟩,⟨(R Z1229 u84 84),Z2413,Z4123,(R Z1229 u84 84)⟩⟩,⟨⟨(R u1 Z408 1),Z1583,(R (R Z3180 u58 58) u64 64),(R u1 Z408 1)⟩,⟨Z605,(R u101 Z1987 101),Z3545,Z605⟩,⟨(R (R (R (R Z984 u81 81) u84 84) u91 91) u115 115),(R u101 Z2311 101),Z3786,(R (R (R (R Z984 u81 81) u84 84) u91 91) u115 115)⟩,⟨Z1336,(R Z2483 u108 108),Z1336,Z1336⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R u27 (R Z1363 u19 19) 27) u28 28) u59 59),(R u50 Z2560 50),(R u65 Z19 65)⟩,⟨(R u65 Z443 65),(R (R Z1628 u28 28) u64 64),Z3204,(R u65 Z443 65)⟩,⟨(R Z617 u108 108),(R u101 Z1999 101),Z3569,(R Z617 u108 108)⟩,⟨(R (R (R u20 (R Z1014 u19 19) 20) u28 28) u52 52),Z2330,Z3810,(R (R (R u20 (R Z1014 u19 19) 20) u28 28) u52 52)⟩⟩,⟨⟨(R u1 Z89 1),Z1503,(R u51 Z2823 51),(R u1 Z89 1)⟩,⟨Z484,(R u100 Z1749 100),(R Z3260 u128 128),Z484⟩,⟨Z695,(R u120 (R u100 Z2056 100) 120),Z3632,Z695⟩,⟨(R u85 Z1109 85),Z2365,Z3876,(R u85 Z1109 85)⟩⟩,⟨⟨(R u100 Z176 100),Z1533,(R u121 Z2933 121),(R u100 Z176 100)⟩,⟨Z507,(R u37 Z1875 37),Z3339,Z507⟩,⟨(R u15 Z784 15),(R (R Z2140 u44 44) u58 58),Z3703,(R u15 Z784 15)⟩,⟨(R u20 Z1188 20),(R u15 Z2386 15),(R (R Z3937 u60 60) u124 124),(R u20 Z1188 20)⟩⟩,⟨⟨Z336,(R u27 Z1558 27),(R u57 Z3112 57),Z336⟩,⟨Z565,(R u101 Z1937 101),Z3508,Z565⟩,⟨Z821,(R Z2217 u108 108),Z3758,Z821⟩,⟨(R u57 (R u27 Z1251 27) 57),(R Z2430 u79 79),(R (R Z4165 u60 60) u124 124),(R u57 (R u27 Z1251 27) 57)⟩⟩⟩,⟨⟨⟨Z35,(R (R u27 (R Z1367 u19 19) 27) u59 59),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z35⟩,⟨Z463,Z1638,(R Z3208 u128 128),Z463⟩,⟨(R u15 Z631 15),(R (R Z2034 u36 36) u56 56),Z3575,(R u15 Z631 15)⟩,⟨(R u85 Z1062 85),Z2340,Z3825,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z115 65),Z1513,(R u120 Z2841 120),(R u65 Z115 65)⟩,⟨Z492,Z1765,Z3318,Z492⟩,⟨Z723,(R u57 Z2074 57),Z3644,Z723⟩,⟨(R u21 Z1131 21),Z2369,Z3880,(R u21 Z1131 21)⟩⟩,⟨⟨(R Z188 u84 84),Z1539,(R u121 Z2938 121),(R Z188 u84 84)⟩,⟨(R u27 (R u15 Z518 15) 27),(R u101 Z1891 101),Z3412,(R u27 (R u15 Z518 15) 27)⟩,⟨Z790,(R Z2164 u108 108),Z3712,Z790⟩,⟨(R Z1206 u56 56),(R u15 Z2391 15),Z3952,(R Z1206 u56 56)⟩⟩,⟨⟨Z372,Z1562,(R u121 Z3132 121),Z372⟩,⟨(R (R Z590 u28 28) u44 44),(R u37 Z1959 37),Z3515,(R (R Z590 u28 28) u44 44)⟩,⟨(R Z827 u79 79),(R Z2221 u108 108),Z3764,(R Z827 u79 79)⟩,⟨(R (R Z1310 u28 28) u58 58),(R Z2457 u44 44),(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1449 21),Z2753,(R u1 Z44 1)⟩,⟨Z472,(R Z1655 u128 128),(R (R Z3234 u59 59) u64 64),Z472⟩,⟨(R (R Z666 u69 69) u79 79),(R u120 Z2045 120),Z3596,(R (R Z666 u69 69) u79 79)⟩,⟨(R u21 Z1078 21),Z2346,Z3841,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z129 65),Z1518,(R u120 (R u116 Z2892 116) 120),(R u65 Z129 65)⟩,⟨Z498,(R (R Z1787 u33 33) u36 36),Z3323,Z498⟩,⟨(R u15 Z749 15),(R u121 Z2093 121),Z3665,(R u15 Z749 15)⟩,⟨(R u85 Z1156 85),Z2373,Z3885,(R u85 Z1156 85)⟩⟩,⟨⟨Z291,Z1545,(R u121 (R Z2945 u113 113) 121),Z291⟩,⟨(R u27 Z522 27),(R u37 Z1906 37),Z3434,(R u27 Z522 27)⟩,⟨Z796,(R Z2169 u108 108),Z3718,Z796⟩,⟨(R u120 Z1223 120),(R u15 Z2401 15),(R (R Z4047 u60 60) u124 124),(R u120 Z1223 120)⟩⟩,⟨⟨Z403,(R u15 Z1569 15),(R u121 Z3144 121),Z403⟩,⟨Z597,(R u37 Z1970 37),Z3522,Z597⟩,⟨(R u50 (R u20 Z899 20) 50),Z2299,Z3780,(R u50 (R u20 Z899 20) 50)⟩,⟨Z1319,(R (R Z2461 u44 44) u64 64),Z1319,Z1319⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u85 Z1475 85),(R u120 Z2793 120),(R u65 Z67 65)⟩,⟨Z476,Z1712,Z3251,Z476⟩,⟨Z677,(R u120 Z2051 120),Z3616,Z677⟩,⟨(R u85 Z1103 85),Z2358,Z3868,(R u85 Z1103 85)⟩⟩,⟨⟨(R u20 Z155 20),Z1525,(R u57 Z2928 57),(R u20 Z155 20)⟩,⟨Z503,(R (R Z1817 u97 97) u115 115),Z3331,Z503⟩,⟨(R u15 Z780 15),(R u121 Z2106 121),Z3689,(R u15 Z780 15)⟩,⟨(R u85 Z1170 85),Z2379,(R (R Z3915 u60 60) u124 124),(R u85 Z1170 85)⟩⟩,⟨⟨(R u15 Z309 15),Z1553,(R u121 Z3037 121),(R u15 Z309 15)⟩,⟨Z542,(R u101 Z1932 101),Z3458,Z542⟩,⟨Z816,(R (R Z2195 u44 44) u59 59),Z3724,Z816⟩,⟨Z1235,Z2414,(R (R Z4130 u60 60) u124 124),Z1235⟩⟩,⟨⟨(R u1 Z411 1),Z1588,(R (R Z3181 u58 58) u64 64),(R u1 Z411 1)⟩,⟨(R Z613 u108 108),(R u101 Z1988 101),Z3563,(R Z613 u108 108)⟩,⟨(R (R (R (R Z986 u81 81) u84 84) u91 91) u115 115),(R u101 Z2313 101),Z3787,(R (R (R (R Z986 u81 81) u84 84) u91 91) u115 115)⟩,⟨Z1337,(R (R Z2484 u108 108) u128 128),Z1337,Z1337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),(R u65 Z21 65)⟩,⟨Z455,(R (R Z1629 u28 28) u64 64),(R Z3205 u128 128),Z455⟩,⟨(R u15 Z619 15),Z2009,Z3570,(R u15 Z619 15)⟩,⟨(R (R (R u20 Z1015 20) u28 28) u52 52),Z2332,Z3817,(R (R (R u20 Z1015 20) u28 28) u52 52)⟩⟩,⟨⟨(R u1 Z92 1),Z1504,(R u51 Z2824 51),(R u1 Z92 1)⟩,⟨Z486,(R u100 Z1751 100),(R Z3261 u128 128),Z486⟩,⟨Z698,(R u120 Z2057 120),Z3635,Z698⟩,⟨(R u85 Z1111 85),Z2366,Z3877,(R u85 Z1111 85)⟩⟩,⟨⟨(R u100 Z180 100),Z1536,(R u121 Z2934 121),(R u100 Z180 100)⟩,⟨Z510,(R u37 Z1879 37),Z3341,Z510⟩,⟨(R u15 Z785 15),(R Z2142 u58 58),Z3707,(R u15 Z785 15)⟩,⟨(R u20 Z1193 20),Z2388,Z3939,(R u20 Z1193 20)⟩⟩,⟨⟨(R (R Z348 u69 69) u79 79),(R u27 (R u15 Z1559 15) 27),(R u57 Z3117 57),(R (R Z348 u69 69) u79 79)⟩,⟨(R Z586 u28 28),(R u101 Z1939 101),Z3509,(R Z586 u28 28)⟩,⟨Z822,(R Z2218 u108 108),Z3759,Z822⟩,⟨(R u121 Z1268 121),(R Z2432 u79 79),(R (R Z4166 u60 60) u124 124),(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1432,(R (R (R u50 Z2567 50) u52 52) u58 58),(R u1 Z37 1)⟩,⟨Z466,Z1640,(R Z3210 u128 128),Z466⟩,⟨Z651,(R u100 Z2042 100),Z3577,Z651⟩,⟨(R u85 Z1066 85),Z2341,Z3830,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1514,(R u120 Z2842 120),(R u65 Z116 65)⟩,⟨Z495,(R u51 Z1782 51),Z3319,Z495⟩,⟨(R u15 Z740 15),(R u57 Z2076 57),Z3651,(R u15 Z740 15)⟩,⟨(R u21 Z1133 21),Z2370,Z3881,(R u21 Z1133 21)⟩⟩,⟨⟨Z284,Z1541,(R u121 Z2940 121),Z284⟩,⟨(R u15 Z519 15),(R u101 Z1895 101),Z3417,(R u15 Z519 15)⟩,⟨Z791,(R Z2165 u108 108),Z3713,Z791⟩,⟨Z1216,(R u15 Z2392 15),(R (R Z3958 u60 60) u124 124),Z1216⟩⟩,⟨⟨Z400,(R u15 Z1563 15),(R u121 Z3137 121),Z400⟩,⟨(R (R Z591 u28 28) u44 44),(R u37 Z1960 37),Z3517,(R (R Z591 u28 28) u44 44)⟩,⟨Z883,Z2276,Z3775,Z883⟩,⟨(R (R Z1311 u28 28) u58 58),(R (R Z2458 u44 44) u64 64),(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨Z61,(R u21 Z1452 21),(R u50 Z2770 50),Z61⟩,⟨Z473,(R Z1656 u128 128),(R Z3235 u64 64),Z473⟩,⟨(R (R Z668 u69 69) u79 79),Z2046,Z3602,(R (R Z668 u69 69) u79 79)⟩,⟨(R u21 Z1080 21),Z2348,Z3854,(R u21 Z1080 21)⟩⟩,⟨⟨Z139,Z1519,(R (R u120 Z2909 120) u128 128),Z139⟩,⟨Z499,(R u100 Z1796 100),Z3325,Z499⟩,⟨Z777,(R u121 Z2096 121),Z3666,Z777⟩,⟨(R u85 Z1157 85),Z2374,Z3886,(R u85 Z1157 85)⟩⟩,⟨⟨(R Z298 u69 69),Z1546,(R u121 Z2978 121),(R Z298 u69 69)⟩,⟨(R u27 (R u15 Z524 15) 27),(R u37 Z1908 37),Z3436,(R u27 (R u15 Z524 15) 27)⟩,⟨Z797,Z2170,Z3719,Z797⟩,⟨(R u120 Z1224 120),Z2409,(R (R Z4076 u60 60) u124 124),(R u120 Z1224 120)⟩⟩,⟨⟨Z404,(R u27 (R u15 Z1570 15) 27),Z3158,Z404⟩,⟨Z602,(R u37 Z1974 37),Z3524,Z602⟩,⟨Z926,(R u101 Z2304 101),Z3783,Z926⟩,⟨Z1332,Z2465,Z1332,Z1332⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u85 Z1481 85),(R u120 Z2794 120),(R u65 Z69 65)⟩,⟨Z477,(R u50 Z1729 50),Z3257,Z477⟩,⟨Z681,(R u120 Z2053 120),Z3618,Z681⟩,⟨(R u85 Z1106 85),Z2359,Z3873,(R u85 Z1106 85)⟩⟩,⟨⟨(R u20 Z158 20),Z1527,(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59),(R u20 Z158 20)⟩,⟨Z504,(R u116 (R u100 Z1847 100) 116),Z3333,Z504⟩,⟨(R u15 Z781 15),(R u121 Z2109 121),Z3690,(R u15 Z781 15)⟩,⟨Z1180,Z2380,Z3918,Z1180⟩⟩,⟨⟨(R u15 Z318 15),(R u27 Z1554 27),Z3105,(R u15 Z318 15)⟩,⟨Z547,(R u101 Z1933 101),Z3460,Z547⟩,⟨Z817,Z2209,Z3739,Z817⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2416,Z4132,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z1600 u79 79) u91 91),(R Z3183 u58 58),(R u1 Z415 1)⟩,⟨(R Z614 u108 108),(R u101 Z1995 101),Z3564,(R Z614 u108 108)⟩,⟨(R u20 Z1001 20),(R u101 Z2317 101),Z3789,(R u20 Z1001 20)⟩,⟨Z1338,(R Z2485 u128 128),Z1338,Z1338⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R u27 (R Z1365 u19 19) 27) u28 28) u59 59),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),(R u65 Z25 65)⟩,⟨Z459,(R (R Z1631 u28 28) u64 64),(R Z3206 u128 128),Z459⟩,⟨(R u15 Z621 15),Z2011,Z3572,(R u15 Z621 15)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2333,Z3823,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u1 Z103 1),Z1507,(R (R Z2830 u53 53) u56 56),(R u1 Z103 1)⟩,⟨Z488,(R u100 Z1753 100),(R Z3262 u128 128),Z488⟩,⟨Z719,(R u57 Z2067 57),Z3639,Z719⟩,⟨(R u85 Z1112 85),Z2367,Z3878,(R u85 Z1112 85)⟩⟩,⟨⟨(R u100 Z182 100),Z1537,(R u121 Z2935 121),(R u100 Z182 100)⟩,⟨Z512,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3347,Z512⟩,⟨(R u15 Z786 15),(R (R Z2143 u44 44) u58 58),Z3708,(R u15 Z786 15)⟩,⟨(R u20 Z1194 20),(R u15 Z2389 15),Z3944,(R u20 Z1194 20)⟩⟩,⟨⟨(R (R Z350 u69 69) u79 79),(R u27 Z1560 27),(R u57 Z3118 57),(R (R Z350 u69 69) u79 79)⟩,⟨(R Z587 u44 44),(R u101 Z1940 101),Z3510,(R Z587 u44 44)⟩,⟨Z823,(R Z2219 u108 108),Z3762,Z823⟩,⟨(R u121 Z1271 121),(R Z2434 u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z1442 u84 84) u91 91) u124 124),(R (R (R u51 (R (R Z2616 u19 19) u49 49) 51) u52 52) u59 59),(R u1 Z39 1)⟩,⟨Z470,Z1646,Z3211,Z470⟩,⟨Z654,(R u120 (R u100 Z2043 100) 120),Z3578,Z654⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2342,Z3835,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u65 Z118 65),Z1515,Z2852,(R u65 Z118 65)⟩,⟨Z496,(R u51 Z1784 51),Z3321,Z496⟩,⟨(R u15 Z747 15),(R u57 Z2083 57),Z3661,(R u15 Z747 15)⟩,⟨(R u21 Z1144 21),Z2371,Z3882,(R u21 Z1144 21)⟩⟩,⟨⟨Z287,Z1542,(R u121 Z2941 121),Z287⟩,⟨(R u27 Z520 27),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3432,(R u27 Z520 27)⟩,⟨Z793,(R Z2166 u108 108),Z3715,Z793⟩,⟨(R u120 Z1217 120),(R u15 Z2395 15),Z3960,(R u120 Z1217 120)⟩⟩,⟨⟨Z401,(R u27 (R u15 Z1565 15) 27),(R u121 Z3138 121),Z401⟩,⟨Z592,(R u37 Z1961 37),Z3519,Z592⟩,⟨(R u50 (R u20 Z896 20) 50),(R u37 Z2287 37),Z3776,(R u50 (R u20 Z896 20) 50)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z2459 u64 64),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u21 Z1455 21),(R u50 Z2771 50),(R u65 Z63 65)⟩,⟨Z474,(R Z1657 u128 128),(R (R Z3236 u59 59) u64 64),Z474⟩,⟨(R (R Z670 u69 69) u79 79),(R u100 Z2048 100),Z3614,(R (R Z670 u69 69) u79 79)⟩,⟨(R u21 Z1081 21),Z2354,Z3861,(R u21 Z1081 21)⟩⟩,⟨⟨Z141,Z1520,(R u57 Z2924 57),Z141⟩,⟨Z500,(R u100 Z1800 100),Z3327,Z500⟩,⟨(R u15 Z778 15),(R u121 Z2100 121),Z3668,(R u15 Z778 15)⟩,⟨(R u85 Z1158 85),Z2375,Z3896,(R u85 Z1158 85)⟩⟩,⟨⟨(R u15 Z305 15),Z1548,(R u121 Z2979 121),(R u15 Z305 15)⟩,⟨(R u27 (R u15 Z529 15) 27),(R u37 Z1909 37),Z3437,(R u27 (R u15 Z529 15) 27)⟩,⟨Z814,(R (R Z2193 u44 44) u59 59),Z3721,Z814⟩,⟨(R u120 Z1228 120),Z2411,(R (R Z4121 u60 60) u124 124),(R u120 Z1228 120)⟩⟩,⟨⟨Z405,(R u27 (R u15 Z1572 15) 27),(R (R Z3179 u58 58) u64 64),Z405⟩,⟨Z603,(R u101 Z1986 101),Z3525,Z603⟩,⟨(R (R (R Z932 u81 81) u84 84) u114 114),(R u101 Z2310 101),Z3784,(R (R (R Z932 u81 81) u84 84) u114 114)⟩,⟨Z1335,(R (R Z2482 u108 108) u128 128),Z1335,Z1335⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1496,(R (R Z2804 u114 114) u117 117),(R u65 Z70 65)⟩,⟨Z478,(R u50 Z1732 50),(R Z3258 u128 128),Z478⟩,⟨Z684,(R u120 (R u100 Z2054 100) 120),Z3619,Z684⟩,⟨(R u85 Z1107 85),Z2361,Z3874,(R u85 Z1107 85)⟩⟩,⟨⟨(R Z163 u36 36),Z1530,(R u121 Z2930 121),(R Z163 u36 36)⟩,⟨Z505,(R u116 (R u100 Z1854 100) 116),Z3334,Z505⟩,⟨(R u15 Z782 15),Z2117,Z3691,(R u15 Z782 15)⟩,⟨Z1182,Z2382,Z3923,Z1182⟩⟩,⟨⟨Z332,(R u15 Z1556 15),(R u57 Z3106 57),Z332⟩,⟨(R (R Z559 u79 79) u91 91),(R u101 Z1934 101),Z3465,(R (R Z559 u79 79) u91 91)⟩,⟨Z819,Z2214,Z3742,Z819⟩,⟨(R u57 Z1245 57),Z2420,(R (R Z4138 u60 60) u124 124),(R u57 Z1245 57)⟩⟩,⟨⟨(R u65 Z434 65),Z1606,(R (R Z3184 u58 58) u64 64),(R u65 Z434 65)⟩,⟨(R Z615 u108 108),(R u101 Z1996 101),Z3566,(R Z615 u108 108)⟩,⟨(R (R (R u20 (R Z1011 u19 19) 20) u28 28) u52 52),Z2325,Z3791,(R (R (R u20 (R Z1011 u19 19) 20) u28 28) u52 52)⟩,⟨Z1339,(R (R Z2486 u108 108) u128 128),Z1339,Z1339⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2753566 ok2753566)
