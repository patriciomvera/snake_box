import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
import Mathlib
namespace Q7.Orbit344456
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 17 z).toNat + (adjacent 33 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 17) +
      (l.filter w.contains).countP (adjacent 33) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 17 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 33 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 17, 33, 62], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 17, 33, 62]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 17 (by decide)
  have h2 := bound 33 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit344456
namespace Q7.Orbit344456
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
    (ports : Ports p a b c d e len = [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit344456
namespace Cert344456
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
end Cert344456
namespace Cert344456
open Q7.Orbit344456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 17, 33, 62]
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
end Cert344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 17 33 62 = [3, 4, 4, 4, 5, 6] := by decide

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
end Q7.Orbit344456

namespace Q7.Orbit344456
open Cert344456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit344456


open Q7.Orbit344456 Cert344456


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
private def s2261234 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16107724912) (lf 90119) (lf 90119)) (lf 12685090997) (lf 136904298930391) (lf 3293461)) (node (lf 5436219409) (lf 581699) (lf 106390194929471084095537232) (lf 3440975)) (node (lf 1400995) (lf 113813212455051) (lf 1630362445917470762) (lf 3375485)) (node (lf 7315234859) (lf 8855446076609772716176) (lf 136905641074869) (lf 11677319203))) (node (node (node (lf 13355786375) (lf 126458199326806) (lf 13355786375) (lf 13355786375)) (lf 66524279136309) (lf 52233044189267) (lf 3195173)) (node (lf 117110136348821) (lf 1630279) (lf 1089997568896155810) (lf 3539291)) (node (lf 30239724199943) (lf 14832771277) (lf 7584194605) (lf 10939924496)) (node (lf 3154468903) (lf 981902380739748034) (lf 136905574121656) (lf 15435874339))) (node (node (node (lf 2885787659) (lf 133055940280416) (lf 2885787659) (lf 2885787659)) (lf 136901614280857) (lf 53332555817037) (lf 3162419)) (node (lf 10330573028832560971784) (lf 118211393151111) (lf 128108608413863) (lf 3457383)) (node (lf 1384489) (lf 13960339658) (lf 132507057660081) (lf 10200834072)) (node (lf 132503030849709) (lf 14832803989) (lf 1711438234930479164) (lf 11677769774))) (node (node (node (lf 112711552868493) (lf 136355683172466) (lf 112711552868493) (lf 112711552868493)) (lf 499741) (lf 123709890863261) (lf 3547567)) (node (lf 12684861581) (lf 15638077641) (lf 66527500509225) (lf 3391859)) (node (lf 58827026571307) (lf 132505178595533) (lf 16443662515) (lf 10469269532)) (node (lf 7717969971) (lf 66526426882133) (lf 3293443) (lf 133053121708086)))) (node (node (node (node (lf 1138823) (lf 117661569302606) (lf 1138823) (lf 1138823)) (lf 16443220149) (lf 136903762043033) (lf 3473689)) (node (lf 114358941221000) (lf 1630403) (lf 123709890961617) (lf 3342675)) (node (lf 10773348927599370633250) (lf 129207314768011) (lf 15906726091) (lf 3473789)) (node (lf 11879686315) (lf 47834460741651) (lf 66528306077785) (lf 1597475))) (node (node (node (lf 13745036271623) (lf 136353804124246) (lf 13745036271623) (lf 13745036271623)) (lf 66524279119897) (lf 1558297154291458130) (lf 3326245)) (node (lf 1499289) (lf 47833655336967) (lf 893029) (lf 3440993)) (node (lf 88859811120682653817520134) (lf 14832738445) (lf 132507057873101) (lf 13087408144)) (node (lf 96768768688294) (lf 1744981) (lf 1990891) (lf 16107044899))) (node (node (node (lf 1155211) (lf 16107044965) (lf 1155211) (lf 1155211)) (lf 136901614182553) (lf 51133398294557) (lf 3473719)) (node (lf 14564139161) (lf 8486430125394151096454) (lf 1044962122311188646) (lf 3506539)) (node (lf 7046897705) (lf 62127843434573) (lf 132506990543024) (lf 10201096216)) (node (lf 11879702673) (lf 52232775721031) (lf 1056831) (lf 133052584837166))) (node (node (lf 5301739531) (lf 103915929829532) (lf 995415378645057692) (lf 3293509)) (node (lf 18143888220177) (lf 1663051) (lf 136904835915977) (lf 3277173)) (node (lf 58827026554891) (lf 132506252353743) (lf 16309313715) (lf 10469531676)) (node (lf 133602945179827) (lf 66526426882121) (lf 3482023) (lf 14362001475)))) (node (node (node (node (lf 1597579) (lf 126457662455886) (lf 1597579) (lf 1597579)) (lf 1396149973103861810) (lf 136904298930377) (lf 3391773)) (node (lf 5570207763) (lf 11953940565911115726914) (lf 15101264080) (lf 3473751)) (node (lf 1417385) (lf 5436448843) (lf 129207851638955) (lf 3383707)) (node (lf 11879686285) (lf 63227757748243) (lf 13872528070710125199416) (lf 13825761358))) (node (node (node (lf 40134926016521) (lf 128657491050586) (lf 40134926016521) (lf 40134926016521)) (lf 12416639157) (lf 14832853203) (lf 3162411)) (node (lf 14429905049) (lf 56630687883271) (lf 57731273482279) (lf 3539297)) (node (lf 127005875314855) (lf 44535523139655) (lf 131957301805228) (lf 123154966773776)) (node (lf 1450033) (lf 7852499029) (lf 8658002029) (lf 16644333688))) (node (node (node (lf 15944059559947) (lf 131956831289446) (lf 15944059559947) (lf 15944059559947)) (lf 1414164371881738282) (lf 6510321741) (lf 3309881)) (node (lf 1286283) (lf 7047028807) (lf 1908841) (lf 3375473)) (node (lf 15637749927) (lf 53331750412305) (lf 64329148555347) (lf 119856968712216)) (node (lf 11879653521) (lf 1540282755513507910) (lf 1056881) (lf 113261912113206))) (node (node (lf 5301985291) (lf 12685090993) (lf 6376087639) (lf 3342663)) (node (lf 1297089471455658000) (lf 50033081278475) (lf 132506789159081) (lf 3408249)) (node (lf 129204361732267) (lf 123709085556881) (lf 66528306159701) (lf 119857237147676)) (node (lf 3825639475) (lf 66526426865689) (lf 3211529) (lf 15033172035)))) (node (node (node (node (lf 581639) (lf 136353267253326) (lf 581639) (lf 581639)) (lf 12416639143) (lf 8265118743802991411352) (lf 3244321)) (node (lf 46731190542357) (lf 1679561) (lf 106994141352965631956762658) (lf 3391835)) (node (lf 1368103) (lf 7315628109) (lf 7584194667) (lf 3506559)) (node (lf 1433647) (lf 120410953392339) (lf 136905641238713) (lf 14631067738))) (node (node (node (lf 900812294115631238) (lf 15033213024) (lf 900812294115631238) (lf 900812294115631238)) (lf 16711622839) (lf 1810651) (lf 3408175)) (node (lf 117659959230598) (lf 127007486189767) (lf 1612345848116068390) (lf 3342691)) (node (lf 127005875298439) (lf 12322848423588720623686) (lf 13577380161132188991568) (lf 131951059927056)) (node (lf 62125695672337) (lf 14832836821) (lf 7852630077) (lf 113261375242286))) (node (node (node (lf 95117487743115) (lf 133056611369066) (lf 95117487743115) (lf 95117487743115)) (lf 1548349) (lf 123709890978005) (lf 3473723)) (node (lf 1286173) (lf 14564270279) (lf 66527500754985) (lf 3482023)) (node (lf 12416524425) (lf 62128917192777) (lf 1666395641519685682) (lf 128653061865496)) (node (lf 1466419) (lf 14430134471) (lf 8657969249) (lf 12214640694))) (node (node (lf 1140957193) (lf 1540272) (lf 53332555800657) (lf 3244363)) (node (lf 352291) (lf 99740291179273090748661770) (lf 1117024664621220008) (lf 3506553)) (node (lf 1053937981793255562) (lf 132505178546321) (lf 8121131061) (lf 128653330300956)) (node (lf 7852204085) (lf 123709622509781) (lf 3522833) (lf 15436636262))))) (node (node (node (node (node (lf 286727) (lf 16241279043) (lf 286727) (lf 286727)) (lf 12416622741) (lf 123709622509721) (lf 3375385)) (node (lf 82209907429036952849055752) (lf 614467) (lf 106390194929471084095537184) (lf 3457359)) (node (lf 1466531) (lf 129207314800843) (lf 1630362445917274154) (lf 3391869)) (node (lf 4094042157) (lf 1728595) (lf 134706416484532) (lf 11678277678))) (node (node (node (lf 1368199) (lf 128657222615126) (lf 1368199) (lf 1368199)) (lf 31339772715033) (lf 52233044189259) (lf 3227941)) (node (lf 116560313385109) (lf 47834058006599) (lf 1089999767919411362) (lf 3318163)) (node (lf 56628540203047) (lf 15906513101) (lf 62129722466349) (lf 95667175669776)) (node (lf 11142112670088899674150) (lf 1089988771796639938) (lf 136905573990584) (lf 15436374118))) (node (node (node (lf 352267) (lf 136354475212896) (lf 352267) (lf 352267)) (lf 12416524441) (lf 6510321755) (lf 3359031)) (node (lf 10330573028833030774792) (lf 127007486173319) (lf 127008828350631) (lf 3359083)) (node (lf 3825541159) (lf 13960339654) (lf 132506789224625) (lf 10939990040)) (node (lf 11879702697) (lf 1761367) (lf 1711438234930348092) (lf 126455514972206))) (node (node (lf 918828891648401546) (lf 4094009373) (lf 1008927827197329612) (lf 3178821)) (node (lf 14832607389) (lf 14027399305) (lf 136905372803303) (lf 3424627)) (node (lf 7181017131) (lf 114912858316945) (lf 134706483716307) (lf 10940022812)) (node (lf 63225610002451) (lf 53332287348809) (lf 3326211) (lf 136351656640566)))) (node (node (node (node (lf 1335431) (lf 119860592590926) (lf 1335431) (lf 1335431)) (lf 1499191) (lf 136904298930389) (lf 3490073)) (node (lf 114361021636748) (lf 1663171) (lf 123709823844560) (lf 3359063)) (node (lf 1384611) (lf 8043708269824413548682) (lf 15906726059) (lf 3506557)) (node (lf 12684992683) (lf 63228026200147) (lf 66528306077753) (lf 1335363))) (node (node (node (lf 40133315338247) (lf 123159932829786) (lf 40133315338247) (lf 40133315338247)) (lf 66524279021593) (lf 1558297154291458122) (lf 3162407)) (node (lf 1761433) (lf 56630687948871) (lf 958565) (lf 3473761)) (node (lf 100617059377319) (lf 15906480269) (lf 132507057873069) (lf 113259361976336)) (node (lf 11812593834) (lf 5973385299) (lf 1990875) (lf 16107462768))) (node (node (node (lf 1400971) (lf 16241279077) (lf 1400971) (lf 1400971)) (lf 9150418326558640242840) (lf 6241869901) (lf 3506487)) (node (lf 119309428007061) (lf 8486466154191170060422) (lf 1044962122311188646) (lf 3244397)) (node (lf 11879653543) (lf 62127843434569) (lf 132506722107568) (lf 13087473688)) (node (lf 16174686383) (lf 52232641470535) (lf 778303) (lf 136351119769646))) (node (node (lf 3154255879) (lf 516151) (lf 6510338139) (lf 3342661)) (node (lf 53328528777241) (lf 50033081294923) (lf 136904835915945) (lf 3309941)) (node (lf 7181000715) (lf 123709085573265) (lf 1099011914909499570) (lf 13087506460)) (node (lf 100067639189666) (lf 66526426882073) (lf 3514795) (lf 14362894422)))) (node (node (node (node (lf 106663500660870) (lf 128656685744206) (lf 106663500660870) (lf 106663500660870)) (lf 1396149973103861798) (lf 123709622395033) (lf 3490077)) (node (lf 5570453523) (lf 1646787) (lf 1859683) (lf 3490135)) (node (lf 1482921) (lf 6241755211) (lf 15772246187) (lf 3408255)) (node (lf 15906250925) (lf 63228026183699) (lf 13872528070710125068344) (lf 14362001443))) (node (node (node (lf 9740205152083120300038) (lf 131956025983066) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 136901614297269) (lf 14832853203) (lf 3244331)) (node (lf 1499271) (lf 98530627489893313900199942) (lf 57731273252903) (lf 3162467)) (node (lf 100617059360903) (lf 5436465227) (lf 1974385) (lf 9664503824)) (node (lf 62125695688749) (lf 14564368595) (lf 8657936477) (lf 100067235512366))) (node (node (node (lf 24740957921293) (lf 133056342933606) (lf 24740957921293) (lf 24740957921293)) (lf 172627486801970) (lf 6510321693) (lf 3359035)) (node (lf 1794205) (lf 5973352521) (lf 66528037642343) (lf 3408241)) (node (lf 12416589993) (lf 62127843434513) (lf 64329148424243) (lf 123155503644696)) (node (lf 16174686377) (lf 1540282755446358086) (lf 1056865) (lf 117659958689846))) (node (node (lf 5301985287) (lf 12617973936) (lf 6376087631) (lf 3424585)) (node (lf 1297089471455625232) (lf 58829174300683) (lf 1117024664621465768) (lf 3424633)) (node (lf 129204361715851) (lf 132505178579089) (lf 66528306159669) (lf 123155772080156)) (node (lf 4094074931) (lf 66526963769417) (lf 3227913) (lf 15033983072)))) (node (node (node (node (lf 4765048839) (lf 119861129461846) (lf 4765048839) (lf 4765048839)) (lf 12282388647) (lf 9150562459341049888920) (lf 3293473)) (node (lf 10182981059645284720658) (lf 1745097) (lf 106994141370980030466244642) (lf 3440987)) (node (lf 30239724216359) (lf 14027432139) (lf 7315742797) (lf 3539327)) (node (lf 3288719403) (lf 133605092925651) (lf 136905641107641) (lf 15033172003))) (node (node (node (lf 900812294652502150) (lf 126458870415456) (lf 900812294652502150) (lf 900812294652502150)) (lf 136901614297241) (lf 14698569931) (lf 3440943)) (node (lf 1253401) (lf 113812943986823) (lf 1612345298024710182) (lf 3359079)) (node (lf 6715398561535624495238) (lf 114912858300615) (lf 13577380161132188991536) (lf 133050571571216)) (node (lf 62125695639569) (lf 16443449557) (lf 7852499005) (lf 117659421818926))) (node (node (node (lf 112709673787531) (lf 136355146301546) (lf 112709673787531) (lf 112709673787531)) (lf 499765) (lf 123709890977997) (lf 3506491)) (node (lf 10478020867438799912972) (lf 15638012103) (lf 66528037642313) (lf 3506545)) (node (lf 15637881001) (lf 62127843385361) (lf 1666395090623021106) (lf 131951596797976)) (node (lf 3691421747) (lf 118761685926086) (lf 3162371) (lf 126456051843126))) (node (node (lf 5435957261) (lf 1507504) (lf 53332555800609) (lf 3342667)) (node (lf 417827) (lf 99740291233316286277107722) (lf 1925227) (lf 3539321)) (node (lf 1417261) (lf 132506252353681) (lf 112434528969722038816768052) (lf 131951865233436)) (node (lf 12416622771) (lf 136903762043093) (lf 3178773) (lf 15704342595))))) (node (node (node (node (node (lf 548871) (lf 16241942642) (lf 548871) (lf 548871)) (lf 16443187381) (lf 136903762043081) (lf 3408153)) (node (lf 114910844559497) (lf 680003) (lf 106390194929471084095471648) (lf 3490127)) (node (lf 1859747) (lf 120410416439435) (lf 1630361895557480490) (lf 3416479)) (node (lf 7315365933) (lf 50033618231379) (lf 136355885252788) (lf 12214255651))) (node (node (node (lf 1630343) (lf 131955757547606) (lf 1630343) (lf 1630343)) (lf 66524279136297) (lf 51133398278219) (lf 3260709)) (node (lf 116560313417877) (lf 56630151028807) (lf 827491) (lf 3375457)) (node (lf 56628003266567) (lf 14027432077) (lf 7315497005) (lf 100065222246416)) (node (lf 97318524510375) (lf 1089990970819895490) (lf 136904768684216) (lf 15704342563))) (node (node (node (lf 614411) (lf 15435874405) (lf 614411) (lf 614411)) (lf 16711622825) (lf 53332555816989) (lf 3408183)) (node (lf 12416393353) (lf 127008023044231) (lf 127558852821190) (lf 3391851)) (node (lf 7046766631) (lf 13893189830) (lf 132506990739664) (lf 95667712540696)) (node (lf 97318524493969) (lf 52232775721043) (lf 1711438234393477180) (lf 128654538260526))) (node (node (lf 918828892453707914) (lf 12685058205) (lf 1008927827197329564) (lf 3195205)) (node (lf 121508719730837) (lf 15638143177) (lf 132506789404873) (lf 3506547)) (node (lf 3154468875) (lf 123709085573321) (lf 134706483716275) (lf 95667980976156)) (node (lf 7717937171) (lf 66526963769431) (lf 3350935) (lf 13825065027)))) (node (node (node (node (lf 1597575) (lf 123159127523406) (lf 1597575) (lf 1597575)) (lf 31339772796967) (lf 123709622493337) (lf 3522841)) (node (lf 114361021636744) (lf 1728707) (lf 15101296856) (lf 3408215)) (node (lf 1417379) (lf 8634058123378647646346) (lf 15772442827) (lf 3539325)) (node (lf 15906218155) (lf 63228026216531) (lf 66528305946681) (lf 1597603))) (node (node (node (lf 22541666230281) (lf 14630559834) (lf 22541666230281) (lf 22541666230281)) (lf 11511025036863824265240) (lf 1558297154224275530) (lf 3211559)) (node (lf 12282175623) (lf 47834057990151) (lf 1892455) (lf 3490145)) (node (lf 127005338443943) (lf 8707854109071898132620) (lf 132507057627309) (lf 117657408552976)) (node (lf 11812593830) (lf 7852433491) (lf 1925339) (lf 16241279011))) (node (node (node (lf 1663115) (lf 16643981413) (lf 1663115) (lf 1663115)) (lf 4228358195) (lf 6241869853) (lf 3522871)) (node (lf 119309428007049) (lf 1646665) (lf 127558852591782) (lf 3309933)) (node (lf 12416524455) (lf 44535523123217) (lf 1085497268139327664) (lf 113259898847256)) (node (lf 11879686289) (lf 12617996333166656897094) (lf 210015311609918) (lf 12214362166))) (node (node (lf 5301739527) (lf 516143) (lf 6510338135) (lf 3211591)) (node (lf 53328528777233) (lf 58829979623499) (lf 136905372803273) (lf 3252619)) (node (lf 90068884478223274941366282) (lf 132505178595473) (lf 2007157) (lf 113260167282716)) (node (lf 133052988022946) (lf 66526963769429) (lf 3547567) (lf 14630469699)))) (node (node (node (node (lf 1105927) (lf 131955220676686) (lf 1105927) (lf 1105927)) (lf 1396149973036711974) (lf 136904298930329) (lf 3522845)) (node (lf 15944596496403) (lf 1679555) (lf 63229100089443) (lf 3539287)) (node (lf 1482925) (lf 7315497035) (lf 1062978719843958954) (lf 3441023)) (node (lf 12684992653) (lf 102157552558725185994768402) (lf 13872528070709319761976) (lf 14362632278))) (node (node (node (lf 84122371432583) (lf 133055537627226) (lf 84122371432583) (lf 84122371432583)) (lf 12416639145) (lf 14832853195) (lf 3326251)) (node (lf 1761415) (lf 98531217785703672605851654) (lf 1612345848116297798) (lf 3260771)) (node (lf 127005875364007) (lf 5436465223) (lf 62129722695761) (lf 126453501706256)) (node (lf 62125695688745) (lf 14832804051) (lf 8657936445) (lf 11677491246))) (node (node (node (lf 42333143965709) (lf 136354877866086) (lf 42333143965709) (lf 42333143965709)) (lf 172627486801962) (lf 6241820701) (lf 3391803)) (node (lf 1794187) (lf 99135754527527676485877768) (lf 62129454243913) (lf 3441009)) (node (lf 11879653513) (lf 62128917192781) (lf 1666395641519816786) (lf 10201374744)) (node (lf 16174686353) (lf 14564384979) (lf 8658034801) (lf 119858981978166))) (node (node (lf 1216014781417340934) (lf 12617973936) (lf 6376054863) (lf 3490121)) (node (lf 1335331) (lf 58829979607051) (lf 1080992019110232232) (lf 3449251)) (node (lf 783720904639398026) (lf 132506252353737) (lf 7852679221) (lf 10469810204)) (node (lf 7852171315) (lf 53332287234073) (lf 3211535) (lf 1597541)))) (node (node (node (node (lf 1122439) (lf 123159664394326) (lf 1122439) (lf 1122439)) (lf 101167352135846) (lf 9150593986187708924056) (lf 3326241)) (node (lf 10182981059645553156114) (lf 1745101) (lf 133606435250403) (lf 3473755)) (node (lf 56628003282983) (lf 14832738507) (lf 7315742765) (lf 83572547584016)) (node (lf 3288719399) (lf 133605361361107) (lf 136904835801273) (lf 15033720928))) (node (node (node (lf 1138699) (lf 128657893703776) (lf 1138699) (lf 1138699)) (lf 12416622745) (lf 1794251) (lf 3457327)) (node (lf 10330573015638421438472) (lf 127008023060679) (lf 128108608643271) (lf 3408231)) (node (lf 8486285992611741450374) (lf 114363102478534) (lf 13577380161132188794928) (lf 136349106503696)) (node (lf 11879702701) (lf 14564368533) (lf 7315628093) (lf 119858445107246))) (node (node (node (lf 95118293082253) (lf 133057014022256) (lf 95118293082253) (lf 95118293082253)) (lf 4094009373) (lf 123709890977949) (lf 3522875)) (node (lf 10478164998020239958036) (lf 13490512009) (lf 66528037642281) (lf 3539313)) (node (lf 1400875) (lf 62128917192721) (lf 16443662563) (lf 133051108442136)) (node (lf 7717953587) (lf 1777753) (lf 3187075) (lf 128655075131446))) (node (node (lf 3288604689) (lf 12617973936) (lf 53332555735073) (lf 3359055)) (node (lf 811043) (lf 120410416455883) (lf 59930564976683) (lf 3187075)) (node (lf 3288703019) (lf 8265082710607389065360) (lf 136905641320661) (lf 133051376877596)) (node (lf 12685058227) (lf 119311441764505) (lf 3227925) (lf 15705071722))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16644595832) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12685058197) (lf 119311441666201) (lf 3424537)) (node (lf 96766755176584) (lf 811075) (lf 106390194929471083827036192) (lf 3162451)) (node (lf 434221) (lf 129206509461643) (lf 15906726115) (lf 3441021)) (node (lf 90673421238059478307651596) (lf 63227757764691) (lf 2039929) (lf 12215148598))) (node (node (node (lf 13356032135) (lf 133055269191766) (lf 13356032135) (lf 13356032135)) (lf 66524279136281) (lf 12765570287955625001034) (lf 3309861)) (node (lf 1253511) (lf 56630687899719) (lf 860261) (lf 3408225)) (node (lf 56628540137479) (lf 15906611405) (lf 110016382146554406048989228) (lf 9664225296)) (node (lf 96768768688294) (lf 1089990970954113218) (lf 1121530463204868280) (lf 15704809578))) (node (node (node (lf 5033517067) (lf 15704342629) (lf 5033517067) (lf 5033517067)) (lf 16711622809) (lf 6241869909) (lf 3424567)) (node (lf 14563877001) (lf 7896134315035445444742) (lf 127558852821158) (lf 3457387)) (node (lf 3825606697) (lf 1712209) (lf 132506990739632) (lf 100065759117336)) (node (lf 132503030849705) (lf 48934106587207) (lf 1056863) (lf 131953073193006))) (node (node (lf 3154255883) (lf 12684992669) (lf 1008927827197264028) (lf 3260741)) (node (lf 990895282651824268) (lf 14564270217) (lf 132506789404841) (lf 3178869)) (node (lf 7181033515) (lf 132505178595529) (lf 16309313747) (lf 100066027552796)) (node (lf 92487031301390908245950482) (lf 53332287348761) (lf 3449251) (lf 13826023502)))) (node (node (node (node (lf 1335435) (lf 13825253454) (lf 1335435) (lf 1335435)) (lf 11437260579666835947558) (lf 136903762026649) (lf 3375389)) (node (lf 936845489248239752) (lf 1859779) (lf 15101296848) (lf 3424599)) (node (lf 1482915) (lf 1679437) (lf 15772442795) (lf 3359103)) (node (lf 12685025453) (lf 50033618214931) (lf 13872528070710125199448) (lf 13825064995))) (node (node (node (lf 40133852274697) (lf 126458467762266) (lf 40133852274697) (lf 40133852274697)) (lf 11511308765289750364200) (lf 121510733439179) (lf 3326247)) (node (lf 14429659271) (lf 56630151012359) (lf 57731273482311) (lf 3514795)) (node (lf 100616656707719) (lf 1695823) (lf 130307833036972) (lf 119856431841296)) (node (lf 11745444006) (lf 7852466261) (lf 16242262234) (lf 16241680498))) (node (node (node (lf 13624500363) (lf 128658296356966) (lf 13624500363) (lf 13624500363)) (lf 4228358187) (lf 6510321749) (lf 3211577)) (node (lf 972878684850651272) (lf 5973286983) (lf 127008761233574) (lf 3285391)) (node (lf 11342766217) (lf 62128917192783) (lf 1990771) (lf 117657945423896)) (node (lf 16174686381) (lf 1540282755513507922) (lf 1056889) (lf 13087719478))) (node (node (lf 5301985297) (lf 4228309039) (lf 6510338127) (lf 3293511)) (node (lf 53328528744465) (lf 58829979639883) (lf 136905372803241) (lf 3375481)) (node (lf 96218878664843) (lf 132506252353741) (lf 8121131123) (lf 117658213859356)) (node (lf 1482805) (lf 53332287332377) (lf 3383707) (lf 14631329882)))) (node (node (node (node (lf 319495) (lf 133054732320846) (lf 319495) (lf 319495)) (lf 12416639155) (lf 136903761928345) (lf 3178785)) (node (lf 29139004497941) (lf 1745091) (lf 106993846205060452603936802) (lf 3359067)) (node (lf 98967590600866) (lf 7315529805) (lf 1941613) (lf 3473791)) (node (lf 15906349229) (lf 102158438002440724053245970) (lf 136905641238745) (lf 14630469667))) (node (node (node (lf 110512261177481) (lf 136354072559706) (lf 110512261177481) (lf 110512261177481)) (lf 12416639129) (lf 14832853195) (lf 3457325)) (node (lf 1761463) (lf 118211393167559) (lf 1612345848116297766) (lf 3309923)) (node (lf 127005338427527) (lf 5302214727) (lf 62129722695729) (lf 128652524994576)) (node (lf 62125695688721) (lf 16443416787) (lf 7852630109) (lf 13087653934))) (node (node (node (lf 86321394720907) (lf 131957099724906) (lf 86321394720907) (lf 86321394720907)) (lf 172627486720042) (lf 6241755165) (lf 3440955)) (node (lf 14631010442) (lf 14027399367) (lf 66527500755017) (lf 3457393)) (node (lf 15637815465) (lf 62127843418129) (lf 1666395641519816754) (lf 126454038577176)) (node (lf 8855234388183685070992) (lf 14564384967) (lf 8658034785) (lf 123157516910646))) (node (node (lf 1187857) (lf 1540280) (lf 1843297) (lf 3162443)) (node (lf 319523) (lf 99739700883462732043010058) (lf 1117020816129196200) (lf 3473785)) (node (lf 1053936882281627786) (lf 123709085524113) (lf 8121131093) (lf 126454307012636)) (node (lf 4094107701) (lf 66526963769369) (lf 3457297) (lf 15435874371)))) (node (node (node (node (lf 11208302727) (lf 14362124374) (lf 11208302727) (lf 11208302727)) (lf 1515577) (lf 1794139) (lf 3178789)) (node (lf 99516339658901) (lf 116561924391106) (lf 1053968771877191842) (lf 3490139)) (node (lf 56628540153895) (lf 15906480331) (lf 7584194637) (lf 85771570872336)) (node (lf 34637770743847) (lf 133605361377491) (lf 136905574121688) (lf 1335397))) (node (node (node (lf 106507) (lf 131956428636256) (lf 106507) (lf 106507)) (lf 16711622837) (lf 1810525) (lf 3522863)) (node (lf 10330573028833030774804) (lf 127008023109831) (lf 128108608643239) (lf 3424615)) (node (lf 8486322021408760414342) (lf 114363102478534) (lf 13577380161131920359472) (lf 85772107743256)) (node (lf 97318524526737) (lf 16443482325) (lf 1711438234930479196) (lf 123156980039726))) (node (node (node (lf 112710479126669) (lf 136355548954736) (lf 112710479126669) (lf 112710479126669)) (lf 499757) (lf 123709890928797) (lf 3350935)) (node (lf 10478164998020239958028) (lf 14564335817) (lf 62129453998121) (lf 3359091)) (node (lf 3154485291) (lf 123709085573325) (lf 16443662547) (lf 136349643374616)) (node (lf 3691405331) (lf 53332287348821) (lf 3195139) (lf 131953610063926))) (node (node (lf 5436088337) (lf 1597507) (lf 53332287299617) (lf 3408207)) (node (lf 1368227) (lf 129206509478091) (lf 1630362445917470794) (lf 3219847)) (node (lf 3020251149) (lf 8855378520966094717072) (lf 136905641320629) (lf 136349911810076)) (node (lf 16443154611) (lf 123709622509769) (lf 3277077) (lf 16107044931))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1efa431c39f07b5 0x12da432c731036e 0xa7a433c0f701fa 0xd1c1a0486985be) (w 0xd1416b834090d7 0x1aee38886ba90db 0x210a437c6f50c75 0x1d5a438c83b09a6)) (q (w 0xfdc3ad487387ee 0x20ea43ac85f107e 0x1bca439c85510e6 0x1bd436a48778dea) (w 0x21ee29f88798de6 0xa7a43ec49d0989 0x1bd43544407880e 0x163a43fc4870de6))) (q (q (w 0x1c3c2e6488189a6 0x1c4437745ef8bde 0x179c37985929107 0x221e38886a4910b) (w 0x1a94444c7110e1d 0x2236243888b8b9a 0x220425a86bb0ddd 0x1c44329488f89a6)) (q (w 0x21441ae87348ca7 0x19a435186269123 0x1b02449c2910212 0x222437748958bd2) (w 0x220444bc5cd1113 0x220e44186429133 0x13e244dc2a10689 0xc6c434489d82a2)))) (q (q (q (w 0xc6c1a1489f8686 0x1c3c38886d09143 0x22962e6853f1147 0x68a453c301053d) (w 0x21ec44048a98246 0x22ae1a3834290f7 0x22b641984450ef5 0x1c6a457c7190b99)) (q (w 0xd0a458c5cd0bda 0x22d61e688b38542 0x22de1ae80ef090d 0x22e6235846d1035) (w 0x22e440e84711055 0x227e44f83449173 0x190245dc1030025 0x130427b46418dfa))) (q (q (w 0x8142c248bd85b6 0x15e412d85c0917f 0x137429d48c18b9e 0x7c01d48c3836a) (w 0x165443c853a803f 0x23162e7851909a6 0x7aa463c1c10355 0x1bb42fe41fb83f6)) (q (w 0x232609a84c68bfb 0x1242465c415019d 0x1c1435348cd8826 0xda424848cf8e06) (w 0x234e123827491a3 0x23563f587950025 0x1a0a46bc6af0d59 0x74c13d46838db2))))) (q (q (q (q (w 0x236e1ba849091b3 0x191a342c6af0d09 0x237e10988dd8bce 0x1a9434bc7110d2d) (w 0x238e2f5865a91c3 0x1a7a472c7050ca9 0x1e6400948e391c6 0x1a5c38047998fde)) (q (w 0x1e743f9801291cf 0x23a60c782688f3b 0x19aa475c27704f6 0xd9414f48ed8bca) (w 0x23c615f833c91df 0x1732477c45b11dd 0x22c432647158e2a 0x23ce0c982789163))) (q (q (w 0x206a1fec3fd080d 0x18f2203c47308ea 0x11d440e463d8bd2 0x87c10948f588de) (w 0x23e61af829e91ef 0x23ee3e984710fa9 0x206c47ec0d50025 0x11cc23a87eb0f2a)) (q (w 0x190e388864291ff 0x1a3a2f5c5eb0c95 0x1c44345468f8dea 0xf44481c6ef1203) (w 0x1e1c00949058b26 0x1b6438b47878f9e 0x18fe2f6863e920f 0x1a061e8868f0d01)))) (q (q (q (w 0x9e2484c16f0355 0xf943f1490b837a 0x1c0a486c7d70fa6 0x6f408b490f8e0a) (w 0x1e563ca81169223 0x18a2489c6630521 0xf422f2c1090bca 0x70c48846298d16)) (q (w 0x24460e582748d17 0x94c48ac8e50c89 0x4d40d64917842a 0x19f248dc1cb1233) (w 0x1c1434c467d8e22 0x10a448fc68d123b 0x248e15f83429243 0x232a492c2b70685))) (q (q (w 0x138c41048cb848e 0x173c4214927904a 0x225434849298ba6 0x191a495c3d10972) (w 0x87c2d1464790de 0x8240ab811690df 0x24b60c785a30b4a 0x24be1a0831d091d)) (q (w 0x73c13c493186be 0x24d62e8875a9267 0x24de07f81030439 0x9dc13d8415125a) (w 0x394052492d846e 0xb2a052c2070782 0xc7414f40e58512 0xb2e247833d0516)))))) (q (q (q (q (q (w 0x4d434581fd0439 0xd7c1a0468b926e 0x4d40d749378602 0x24ee1c6882e9273) (w 0xa3c267493d90a6 0x134c25c493f8512 0x1e0c3db80129283 0x1f9c3c880129287)) (q (w 0x4f607f813c8f23 0x15242a382e109ed 0x7fc2b081ec928b 0x1c663578718928f) (w 0x252616f82e50a95 0x14fc36bc5e90dad 0x1eec1f287ca9297 0x1dcc226882a929b))) (q (q (w 0x25461918530929f 0x1bbc361c7110d85 0x255643c859492a7 0xb0c1a149578a72) (w 0x256e0b3825492b3 0x454125495d84c2 0x1bd4371495f8222 0x1b7a4b0c6570dc7)) (q (w 0xc8c29746df8e22 0x56c4b1c54b0a8e 0x259e160834292cb 0x25a63ea8123105d) (w 0x19124b5c6df0da1 0x25be370896d8e0a 0x1bba4b8c20104d1 0x179c38349738ca6)))) (q (q (q (w 0x4a2f3c6f30b86 0x134c4ab46f3816a 0x1bc24abc5c70a32 0xba444d4975921e) (w 0x2034239882a9137 0x25e637e85da92ef 0x25ee08480070c3e 0x1b820b4c16102d2)) (q (w 0x1b7c377497d8e0a 0x25be4b7821092ff 0x25ba4c0c5cb0aae 0x220c2c9496f8b96) (w 0x15641e289838422 0x25be2e585c712de 0x1af637087050d79 0x176e2ee85db000d))) (q (q (w 0x1c1a2eec2d701c9 0x243c3694885910a 0xd0a4c3c5c5130b 0x15bc2ac4989804a) (w 0x16524c6c1e11317 0xd024c7c2131106 0xc142eec3450bba 0x264e0c481769323)) (q (w 0x19544cac7050c71 0x265e13482748cab 0x444089899983a6 0x26760b387ca9337) (w 0x25dc235846f1015 0x267e1b3829e92ef 0x26862e581e104ad 0x170a2f6c5ed0cb9))))) (q (q (q (q (w 0x48c25d465d8ade 0x128608284a09347 0x19224d2c6530e01 0xc1c1a245e98bd2) (w 0x26a61818344934f 0x20224b7c56f12dd 0xc0c4d5c80d08da 0x14fa4d6c8f51172)) (q (w 0x16524d7c35d036e 0x5740d749b189a6 0x25564aa853e9367 0x156a4dac2270e9d) (w 0x23d44d549b783c2 0x1b864ca86e091eb 0x1964363c6d90d8d 0x62c0c781aa932b))) (q (q (w 0x26e60a581aa9357 0x94a2f4c5e90d81 0x59c28149bb83c2 0x140c4ca8254937b) (w 0x1c14362499582ce 0x1e7423787908d8b 0x27060e88086937f 0x6b24e1c3670685)) (q (w 0x17b412841c5838a 0x271e2728544938b 0x20ba4e4c5170a89 0x1a1a4e5c83b08d6) (w 0x273633186878dfa 0x4a33bc6fd0ced 0x116447749cf900e 0x2746246849111df)))) (q (q (q (w 0x16524e9c3690915 0x14f24eac54b09a2 0x171c4d849d78362 0x276e08c821293b3) (w 0x167a4eec5190b89 0xae41a149df89a2 0x278e28c853c93c3 0xd1235fc6f50d7d)) (q (w 0x116c14f49e5857e 0x27a61fc848c93cf 0xa7a4f5c04b0355 0x55c27b49ed8772) (w 0xa7a4f7c5450a92 0x68a4f8c3f907fe 0x1522323c2130c8e 0x104414f49f386d2))) (q (q (w 0x27de4bf859293eb 0x156234cc96d0d31 0xed414f496d92fe 0x1694102858292ff) (w 0x11644f349f98b3e 0x27f61f5859293f7 0xadc1ed842f067d 0x245648a8210885f)) (q (w 0xd024ffc33b07b5 0x17a41094a01809a 0x280e26885a48bd3 0x167c2d1815b09e9) (w 0x281e0ab85a4940b 0x12c0d74a0982a6 0x28360b981ae9417 0x167c507c3bf0919))))))) (q (q (q (q (q (q (w 0x284e36385029423 0x124450ac2d90685 0x2866258853a942f 0xd1247cc36511f1) (w 0xdac19f4a1b8512 0x23ce0cb88f2943b 0xda419e4a1f92a2 0x1e6423888d49443)) (q (w 0x1d2c3a180129447 0x28960d8827a8e87 0x2452513c28b1435 0x26862e589a103c2) (w 0x28a613d820104f1 0x28ae089811503ae 0x22c0e8803b0111 0x1c4bc8662945b))) (q (q (w 0xbc01486638522 0x2fc0618099012a 0x59c4d0497981d2 0x28be0fe82769343) (w 0x25ea518c1fb03d6 0x1612519c1db03be 0x11cc41b4a358412 0xed42464a379032)) (q (w 0x42e08580129473 0x28ee3cc84730f21 0x9e413b81530495 0x28fe1ba829e947b) (w 0x29063ea84730fa1 0x290e3a684730ea1 0x291624883210919 0x291e14c829d0836)))) (q (q (q (w 0x101c40584711011 0x1e4423a88d4880f 0x292e11a82769493 0x9ec526c18f04ed) (w 0x25ce4b989d8949f 0x276624782df0919 0x29463f584750fcd 0x294e40984751045)) (q (w 0x295639684750e55 0x295e3dc84750f75 0x296641284751029 0x20ba52dc2e10921) (w 0x1ef252ec82108e2 0x1d4252fc7bb08e2 0x1712530c74f08e2 0x171c28c8a63889a))) (q (q (w 0x2094238883294cb 0xde01b829e94cf 0x29a63dc846f0f7d 0x119a535c2d9058d) (w 0x121a232c465053a 0x1abc36d446786ba 0x167c0ad85a294db 0x29c626184a094df)) (q (w 0x164a539c371091d 0x15bc444c5cd1112 0x29de445848294eb 0x109c53cc91d0e25) (w 0x174c2218a7b8b9a 0x8ac0614a7d88d6 0x1a641084a7f805a 0x9ac1c681e10852))))) (q (q (q (q (w 0xbac17886628d33 0x2a0e193852e9503 0x13fa542c1d30a8d 0xb7401d4a878a32) (w 0xb760ac80218042 0x198a544c4e30a95 0xa7a545c38f070a 0x27d2546c413081a)) (q (w 0xdbc51f49f58816 0x15140c98a82947f 0x21fc2ca4a8f8a96 0x10aa43fc4d307ee) (w 0x26e40d74a918886 0x2a4e17483409373 0x2a5621488e10905 0x1a7c2aa86af0dc9))) (q (q (w 0x178c32f867a8dcb 0x1ab254bc00705f2 0xd6429c4a6d94da 0x22c41084a9989aa) (w 0x17ae2f586929163 0x3443b24a9b8422 0x74413d4a9d81d6 0x2a860a5813c953f)) (q (w 0x1c662e687190d25 0x29da551c7130b99 0x1c443144aa588a6 0x1c0c3828aa28c53) (w 0x29da553c5bf0e23 0x1c143894aa98886 0x19ac14847038e06 0x18a631486a48cd7)))) (q (q (q (w 0x2340acc15904f5 0x173448386c08e27 0x1b063e384d3096a 0x122a483c0c5010d) (w 0xd1c2424aab868e 0x2abe1b48340955b 0x1c3e38788870901 0x1712349c6af0d25)) (q (w 0x283a381c5cd0e06 0x17b438d48878776 0x2ac62e68257141f 0x23f2559c9a50b89) (w 0x14e247ec7830f6e 0x1f1c269888110f2 0x19843264ab58f86 0x2ade11388b08c9b))) (q (q (w 0xd0a55cc2610ec9 0xd1c29c4abb86d2 0x2afe1308702957b 0x94a560c02507b5) (w 0xd043dc4ac384c2 0x2b1e0128344958b 0x9ea564c21f04f5 0x1c2c2e24acb82b6)) (q (w 0x123a356c6ad0d5e 0xf742464acd868e 0x2b463268214959f 0xb2656082c907b5) (w 0x4f2569c4011409 0x121256ac21d0046 0x228c2e648e191c2 0x28e61d98a389147)))))) (q (q (q (q (q (w 0xf3a56bc4d30969 0x87256cc6a90d1e 0x5342d24adb846a 0x1d1256ec4eb098e) (w 0x4c42634adf8156 0x14e44c285be95c3 0x131c01382c695c7 0x2b9e2688ae5898a)) (q (w 0x133a574c2c3099d 0x167a44ec4c5113a 0xc1c1a04aeb89c6 0x2bbe13587b295db) (w 0x1e0c3794af1816e 0xbfc1a046f38f6e 0x1202579c8f90f07 0x1232314c46d0c52))) (q (q (w 0x54427a4af5887e 0xa4257cc5a515ef 0x23b431746698cd2 0x2ac20e462f8522) (w 0x1c5e38b85cc91db 0x173257dc4010591 0x2734148470f8e1e 0x1a7e357869e939b)) (q (w 0x1f1a507ca0f0b99 0x1b043e14afd9132 0x2bf657e87c28d83 0x27ba455c8ab0901) (w 0x2a45774aff86d2 0xfe41644b018e8a 0x29a63db8a6914ae 0x1212507ca0f04a5)))) (q (q (q (w 0x29e42144b039116 0xee42484a798b9a 0xd1c3874b05891e 0x2c261558338960f) (w 0xf6a585c4d10b1d 0x138c2a24b0d857e 0x9ac11c87b2961f 0x2c4e522829e9623)) (q (w 0x168a58ac3d51489 0xa3c2504b178472 0x7e0a7801e8943 0x127a0a7c28914e1) (w 0x40c0f6449f820a 0x4ee07f813a83db 0x128a1d0c28d0741 0xa2416344a3820a))) (q (q (w 0xe9614683a4858f 0x5da0bac10102e9 0xa2c18541778202 0xe8e14683a28617) (w 0x4fa1d3c28d074d 0x40c0f5413f81fe 0x5e6080817883d7 0x7ea186c28b0619)) (q (w 0x40c4a341fb8206 0x264e0808992928f 0x28d2535c28914d5 0x3e40b64a71877e) (w 0x22062ea888082db 0xbe217dc28305f5 0xa0c17b42f98506 0x15ee255857a85ef))))) (q (q (q (q (w 0x149a0f3c0fb03cd 0xa141ca45278952 0xe5e1428396872b 0xad2094c0f70251) (w 0xa0415942b58502 0x126607e84988567 0x126a24bc0fd092d 0x11ac548449b81fa)) (q (w 0x22de2ec88b69523 0x223a461c5d51185 0x1ec44e7488f8baa 0x40e0818a308f63) (w 0x1a2a233c5d908cd 0x117c246468b84e2 0x28c61418a96939f 0x5a248bc26b122d))) (q (q (w 0xa0c540416981f2 0x2a5e2358aa89503 0x2a52545c2851515 0x175c43f4a9588d6) (w 0x17862f0800690ff 0x1a2f1c5e3000d 0x187c08440078bbe 0x187e31081088bbf)) (q (w 0x422310c6230211 0x189c08446238c4a 0x61e31b81868213 0xa42312c6650521) (w 0x19d416a42918cce 0xb5633982d48c4f 0x18422e6c71b0b99 0x1bd430346118e0a)))) (q (q (q (w 0xb5637a82d48c0f 0x61a2fbc6d90bed 0x1abc30541878db2 0x184e35786128c17) (w 0x17e2313c6af0c4d 0x198430645f98cc2 0x185633086148c1b 0x18aa31bc6fd0d65)) (q (w 0x1bf4318462b8dfa 0x1e37f80068c63 0x189230fc6ff0c3d 0x1bb42f946258dfe) (w 0x188637686208be7 0x188a330c6cf0d69 0x1b3c14846238d9e 0x180635186008523))) (q (q (w 0x19ba30dc6a30c35 0x1a8c2f046658d46 0x199e35186688bc3 0x18d230ec65f0c39) (w 0x197c2f146358cbe 0x3fe07f80128bc7 0x4a087c10f0025 0x3d40094105820a)) (q (w 0x406080801281eb 0x4a086c10d0025 0x1e7c009465f8f16 0x19be3d180128cd3) (w 0x4a339c7af0025 0x1d8c00946758f56 0x1abe3d380128d47 0x45a009c7210025)))))))) (q (q (q (q (q (q (q (w 0x3c08b400b8016 0x45e3c68116801f 0x125a24cc2870931 0xa1c24d4497850e) (w 0x126625284988937 0x126a24bc4a5092d 0xa3c24f449b894a 0x1ad60a888bc8d67)) (q (w 0x3d2082c28f0209 0x9fc32f40f58f12 0x197e3fa866884ff 0x19ca334c7f90cdd) (w 0x200433a466f900a 0x19d63b586a28ce7 0x4a351c7fd0d5d 0x9b44ae40138e52))) (q (q (w 0x1b3e2e98a968d5f 0x199a34cc4710d31 0x126a36cc3e907c2 0xbbc58446ed8d6e) (w 0x14e237ec7b90deb 0x1f1426986ff8a32 0x14644c347058b52 0x1c6e2d487c50e0a)) (q (w 0x1bd4215891d0cfd 0x1f1c1b487b905de 0x16a43e283470e36 0x117c3b282610922) (w 0x250a33fc43f0772 0x63c059826901a2 0x165410f827b04ee 0x1c1426986d510ee)))) (q (q (q (w 0xaac34086f48e37 0x1c6c3e383690f72 0x1ecc1ee834703d2 0x1f14135848d091e) (w 0x2b3438246818b52 0xd1c1b486fc8e37 0x44427b854a8e43 0x27bc3b1c52f0326)) (q (w 0x1c6c3e387210f13 0x1a0438b86830dae 0x1edc14f87cb0cfe 0x297c2d487c50f7a) (w 0x1d9233fc7c30f76 0x1c84245845f1586 0x1c5c551868311ca 0x102c50285a31622))) (q (q (w 0x1f0c3dd8a5f0cfe 0x1f143de87b7053e 0x2bfa33fc1d90b52 0x29942e287c70a2e) (w 0x23943298aa30e02 0x117c3b2826104a6 0x16a43e2848d087e 0x85c0fd468183b2)) (q (w 0x1a04390c5a30e37 0x19fc1fc82c915e2 0x127c2b587bd053e 0x1c8233fc5a90f6e) (w 0x19fc2e787cb0816 0x1edc14f849f0ad6 0x1edc14f88870b52 0x19fe3db829f1472))))) (q (q (q (q (w 0x19fa340c9a50b81 0x2bc420d467f8b56 0x291413587b30152 0x22ea390c67f053a) (w 0x63c3c5c00f0016 0x9ec2d081e902ae 0x9ac58887b304ee 0x10041d087b70ad6)) (q (w 0x1edc24f8a450e42 0x1c8633f829d0b52 0xd1c1b787050f8d 0x2b0c3b28461091e) (w 0x1c5c55186d711ca 0xd023c6ca5f0e0b 0x24dc4a1479f8602 0x1e8e3db8ac10592))) (q (q (w 0x1ee41af83d70595 0x76414e870508e6 0x15ac0ec878d0f46 0x1ef433f87b7093e) (w 0x1c163e187210b52 0x19fc14e8b150741 0x10fc21447058e0a 0xd0a3d1c48f0f1b)) (q (w 0x1c143e547a787b2 0xd1c1af86fc8e0b 0x1d9423086fd891e 0x2a8c34188e51586) (w 0x10043dd8a5f0e2e 0x1f0c2b581d9148a 0x1ef433f87b7093e 0x1c1439085a90f8a)))) (q (q (q (w 0x1eae48e8aa28e43 0x19fa3d7c2ef14f5 0x10041d047f5948a 0x1c1439088878fea) (w 0x9a2382c67f053a 0x16740e7827703fa 0xc9c2308a8f0a92 0xdbc522848f06de)) (q (w 0x17442e787c70f96 0x221c3e547218ad6 0x127c38287210b9e 0x16a433f829d0f6e) (w 0x2bf423987b88e0b 0x2202390c36f06be 0x1364449488792ea 0x82413b44d989ae))) (q (q (w 0xa742c288bf117b 0x9da49bc7050cfe 0x2cc550495d84d2 0x1ecc13d8975843a) (w 0x2ae42e1498784d6 0x1bf421f846114cb 0x17bc38b87010d06 0x166c3dd8a5f130e)) (q (w 0x24dc2b087f50802 0x1f143de867f0f86 0x1bf6382856d0b52 0x1f2a3fac8a30a79) (w 0x166c47549378b9e 0xdbc2478461148a 0x24dc2bf85d10f8e 0x19fe38286fd0cfe)))))) (q (q (q (q (q (w 0x123a37ec3011285 0x16ac33f47058636 0x164c48183ce8cff 0xdbc2e887c69207) (w 0x29ee17e8340926f 0x2a5e457869f0855 0x2c343dc4ab985de 0x2c262398a5f15ff)) (q (w 0x15142a581930a5d 0x2a1c3638716962b 0x297a58cc7c50f8e 0x1d121cec39d0736) (w 0x2a2c05483cf07d6 0x1c8c15682a300d2 0x1ecc1a3837b0672 0x1eec551826b0922))) (q (q (w 0x2c6e3e587810f82 0xce458ec3470921 0x2bac58d83db0542 0x171428c851b0f8e) (w 0x1a5c341868f0e02 0x10ac34e869b123a 0xed41df876504c2 0xbbc21f83b908be)) (q (w 0x1714473842a9637 0x9ea58fc261089a 0x6c42668b218432 0x14e429e82a109a2) (w 0x1b1434286d30672 0x9453546c98d92 0x1b245438493113a 0x14643dc826b0f66)))) (q (q (q (w 0xa8444e46c98f8e 0x2c6434284930672 0x27d43648b23915e 0x1d9456689cf07f2) (w 0xbbc3e38519163e 0x16ac3de87b91636 0x1f1433f87b7053e 0x15f457546c98b52)) (q (w 0xab41518662964b 0xce404a803f164f 0x185434180dd01be 0x3a421586a10d3a) (w 0x41201fc261089a 0x99c13c4b298166 0x139c2a1800b1657 0x15ac57281e91176))) (q (q (w 0x2cb624780d11652 0x1d9458f851b007d 0xd1c1bd8723165a 0x1edc135848f0f66) (w 0x19fc3c087b50f82 0x16ac3de87b905de 0xfe3dd85a90f8a 0x10ac216844b1515)) (q (w 0x1c8c15682a300d2 0x123c1a3837b0672 0x247434287810f82 0x1d1401f8aa3115e) (w 0xecc20683bb0f76 0x2c6c364848d07f2 0x16a43e287b905de 0x1edc14f83a90cfe))))) (q (q (q (q (w 0x25e201fc5ab0f7a 0x87c11b874507d6 0x6c42cf827b0f96 0x14e429e872309a2) (w 0x12443d9834706d6 0x1e043da87c104d6 0x243c30686d71546 0x14642e2870d0e12)) (q (w 0x2c343dd82610f8e 0x23443e282f505da 0x1d941da83bf087e 0x23443e346c988be) (w 0x1d943648b1f0a32 0x1b2624687c508be 0x25c26e84db1125 0x37c06e853900a6))) (q (q (w 0x1c3438486150dae 0x98422680e90b8a 0x227416189429637 0x1ecc33f80d11652) (w 0xbb458d4b2984d6 0x1c8c5948765163e 0x1f04247834706d6 0x16ac3de87810f6a)) (q (w 0x1f143e385190f96 0x112c2e24b1b8b52 0x179413c866b04b2 0x137426d81b10372) (w 0xdac29c853d0e46 0x1ed43e0848f068e 0x1b444608b298f02 0x2c6c55185ef121e)))) (q (q (q (w 0x16a43e287c70a32 0x2c6e3e585ab0f7a 0x1d1458d8369091d 0x1b241dc840d13ea) (w 0xea433f85a9007e 0x16ac3de87b7053e 0x11cc1fc8afe807f 0x1ef401f839d14be)) (q (w 0x1edc14f867f0b56 0xe764518538807f 0x2b9a364c31d0681 0xbbc21548a38926) (w 0x1eca57fc7c515cf 0x2cc3d94b1b8152 0x2cb6068894304d6 0x11845394b2f8eca))) (q (q (w 0x2cce4c285c09663 0x250a59ac2ef1589 0x2ce60078b378016 0x9e4121823d039e) (w 0xa8c5454b3b84ee 0xa8c545842c967b 0x1a1419c801900d2 0x2a8c45782ef123a)) (q (w 0xdc41af87230f72 0xc3c3c087c1068e 0x2a45234b3f8f8a 0x2d0613587b3016e) (w 0x14643814b43807e 0x1f12381c7c50f8e 0xc8418e85a9166a 0x10fc5a18a97007e))))))) (q (q (q (q (q (q (w 0x1ee41778b22968b 0x19fc1a3836f06be 0x2d0c2d487c5007e 0x9a2591cb45091e) (w 0x2cb40eb8b438226 0x2d160c7837106de 0x15ac2d084bf0439 0x1184134857f03fa)) (q (w 0x63c1d08b45091e 0x100411c827704f6 0xa741358a450f66 0x100459f87ba968b) (w 0x107c5918b45148a 0x2cfe2d4803f0cfe 0x2c7a5a2c4e3151d 0x2d143e38519166a))) (q (q (w 0x123c18e84610eca 0x14643e34b358f8a 0x2c8c59f8b34968f 0x2c8e01f867f0b52) (w 0x2cd64578693079d 0x1ef23fac5190fe9 0x2c8e5918b3f8b56 0x1d925a4c383079d)) (q (w 0xd7c4914b4b81a6 0x297c23987b9169b 0xfc59185ab0f7a 0x102c592403f8cfe) (w 0x173c3e387cb1647 0xfc3db829f0ba2 0x2d143e54b4f8cfe 0x16a42e887c70b9e)))) (q (q (q (w 0xfc5a789370cfe 0xfc5a78937091e 0x24de12c8278807f 0xe4c5404b518362) (w 0x2d56473842896a7 0x247e214891f079d 0x1ef25abc7110b85 0x87c13b4b099612)) (q (w 0x8fc1228b3896b3 0x2d760d88ac896b7 0x2d561308b550b85 0x1f2c2b78b5f871a) (w 0x1c0457885ee96c3 0x1eec5b1c2610b86 0x1f2c2b7843f16c2 0x2d5a5b0c03f0f92))) (q (q (w 0x9842e14b6584c2 0x1ecc113859096cf 0x2ac05b84d30e8a 0x2d8452f8b090f86) (w 0x1f1c5b3870710ee 0x1d941da83b9087e 0x15bc22c87bd08be 0xa7c01f87c90f96)) (q (w 0x44427b47078f6e 0x2d864f78b151506 0x2d845b4c5090681 0x1eea5b0c36913de) (w 0x117c3b2843f16be 0x1f2c2b784590f7a 0x1edc14f803f0f92 0x2d7c2b78b6296bf))))) (q (q (q (q (w 0x1f2c22f8765087e 0x1edc14f803f0f92 0x2c245b08a6896bf 0xed41dc870716be) (w 0x1c1e3db829f08b2 0x2d7e00480e50685 0x170c56185530851 0x1c04472891d0aa7)) (q (w 0x2d8613085ef1546 0x1d9401f87c91622 0x1ef422f843f0b46 0xee41df870708b2) (w 0x28125b1c7b7053e 0x2d8c5848a6911a2 0x11641da83bf0e0e 0x1c1e3db829f0772))) (q (q (w 0x1f0a502c0b31285 0x1c1c2464a69913a 0x2d8e10f82749613 0x2ad25b5cae50f85) (w 0xf3a55ac56f0a32 0xe3459a4b6d9202 0x2dc63dd83dd16df 0x2a022f3c5e70b25)) (q (w 0x163a5b9c2ad0546 0x1b32451c5551146 0x614366c5270cce 0x13fc363869096eb) (w 0xbbc1558495079a 0x2ad43e34691871a 0x22044a98a86956b 0x250a4a9c56f092a)))) (q (q (q (w 0xaac5344b779582 0x2bc4a14a698542 0x13e40ab8aca815f 0x2de618a8a309597) (w 0x2cda5aac44d16a9 0x7440c78b3784ca 0x29a25bdc27b04ee 0x1b7c1e685550926)) (q (w 0x87c2c986ef1202 0x1ee43e5837f16f6 0x73c0e98b3694d3 0x240a59bc27b04ee) (w 0x3445348b37043e 0x1eec383848f071a 0xf743db829f07f2 0xfc3e4856f1612))) (q (q (w 0x9642e149038f96 0x240c5aa876494d3 0x1eec1c687cb0ade 0x1edc14f8b0907f2) (w 0xf3a481c03f0f92 0x147c4494b37871a 0x136c5948b7b8a42 0x164c2c782290456)) (q (w 0x1f0436886ef0e02 0xda43e387810f6a 0xea42b78b6d091e 0x10343a283dd0f96) (w 0x2c241fc87bb071a 0xfc3e487b7053e 0x14fa481c7071206 0x87c2c5827b0362)))))) (q (q (q (q (q (w 0x9dc0c781d69653 0x2ca42ca4b6d84f6 0x1bbc2c786d10dde 0x2df612c82769653) (w 0x1edc55a8acb15c9 0x7f40f64b7f8f96 0x87c5728277130e 0x1edc2c7859309a2)) (q (w 0x7642ab4b81807e 0x2b943e18987092a 0x1f243db827b0a86 0x8642674987807e) (w 0xf4415082ab0f86 0x1bbc48086df130e 0x9ac3d98b7f1702 0x1f242b783470f76))) (q (q (w 0x1b7e3dc87cb007e 0x135c28d851d1125 0x2b9412c87c30b82 0x8ac2c784d104ee) (w 0x1bbc380821f0452 0x1edc36f85ef1112 0x15bc3c087b50f82 0x1b7e3e5803f0f92)) (q (w 0x2ad444e82c311f9 0x128c36f8369130f 0x240c3de85ad0f8a 0x1c1c1d4848f068e) (w 0xf7401f87c90f96 0x2c24206874507f2 0x261a36fc7b7053e 0x16b41b487c50946)))) (q (q (q (w 0xfe41a38a5f14ae 0x1f24246848f07ba 0x1c1c3db829f007e 0x9ea36fc6df0f96) (w 0x102c58447078a86 0x240e3db829f0dbe 0x168a4c3c52b0a8d 0x11342a94ab58ada)) (q (w 0x2c26205848c8aa7 0x240a5bfc2390b49 0x1b942134b81948a 0x2e0e11b82768dcb) (w 0x2d525c2c1b104f1 0x15bc3dd8b87871a 0x18344bc4b898f92 0x2d065a089029717))) (q (q (w 0x170a5c6c43f14f1 0x29d4487821f16fa 0x228a5c7c56f1546 0x1c843db87bb071a) (w 0x1c5443b86e307ba 0x1c8601f87c91206 0x123c2308b890ec9 0x1f242b789030e42)) (q (w 0x10fc5c74721807e 0x111c29088929147 0x9dc12c85c30b82 0x87c115822909b6) (w 0x17bc53a8b29121e 0xd1c1b787c71546 0x100c3a288a3091e 0x1ed43e0856f0e42))))) (q (q (q (q (w 0x1f2c481830f0f02 0x2d041ee803f0f92 0xf6a390cb810f7a 0x228e21382a10706) (w 0xe5a5a0c2ad0cc5 0x2dbc3dd49cd939a 0x109c19884809713 0x1a3c48e88d7079a)) (q (w 0xcc638a8aa3115e 0x2e3e2688119098d 0xcc25c8c34f0e1d 0xfdc56f4331871a) (w 0x1f2c5cac94d1727 0x1eec4a68b6e972f 0x2e6e48785be9733 0x137429f81470b21))) (q (q (w 0x16442698496973b 0x4240f981f70aae 0x147c33386b7173a 0xfb42df85c30a42) (w 0x21dc48786d707e6 0x2a8c38b8b910dc6 0x2e7e1a7856f0e2a 0x2e7c5d0c5190b7d)) (q (w 0x2a8c48784430ade 0x1f043da87810f96 0x2e8e1d283da973f 0x1b2c2934ba5857a) (w 0x16fc26889c88a4f 0x21dc2b786cb8b1e 0xd1c551890f0e2a 0x2e5c45788d70902)))) (q (q (q (w 0x2e7e5cf87c70f96 0x4ea5d3c3830851 0x2eae0118ba98162 0x2e7a5d6c1d504f1) (w 0xaf42624b9f8886 0x2ebe11e8b38857b 0x2ec62a482e10a8d 0x1f125d9c1d50a95)) (q (w 0x16a43e44bb59572 0xf425cfcbb5173e 0x110c5cf4bb5855a 0x2ede1328b38973f) (w 0xe525dcc2ab07a1 0xe562ab85550126 0x9ea5ddc265001d 0x11417d4bbd83aa))) (q (q (w 0x114c5a542fb8672 0x2e7c5e0c7bd177f 0x2cee12c8b3a9787 0xc4e18c831309fd) (w 0x9f612c81d504f9 0x9f25e2c2a107a1 0x243c44485c3043e 0x16ac3e4427d9546)) (q (w 0x1c8c13e856f178f 0x22bc46b848106a2 0x2f0c3e58b910f8e 0x120a13ecb9f0f7a) (w 0x9f2467c5c3119e 0x2e8213ec7cb172a 0xb6c2634b9f8ade 0x13445d94ba1899e))))))))) (q (q (q (q (q (q (q (q (w 0x2f0e546848c9767 0xa745e4ca3f091d 0x2f2e13e87bf0f6e 0x299621f845d14c9) (w 0xdd424582e51629 0x9f43df8bcb0dbe 0x275c13c46df8b5a 0x170412c8acd13af)) (q (w 0x1efc36f87c70a32 0x1f2c3e4856f04fa 0x1c5c36b8aa3121e 0x299436fc5ad0f8a) (w 0x9f43df8aa3121e 0x29963e587c90ade 0xe343908b8d13b1 0xcbc3e48a650f7a))) (q (q (w 0x2f2e3dd827d0f7e 0x16a45e54bcd8b56 0x24745e687bd15fe 0x10fc4ec4aff9546) (w 0x1efc5e5803f15fe 0x145c2a64aff84fa 0x2f3615583cc9797 0x1c0c28c825913ad)) (q (w 0x1c5c36b87c70f8a 0x2f3e31b849893af 0x33a43ec87d0f85 0x14e25e8c277014a) (w 0x2f561a48bd38a3e 0x240a4f4c9e91791 0x2f5e245837506de 0x2f6614d82d71745)))) (q (q (q (w 0x12425d2c29b1749 0x139458a4bdb97b2 0x21dc36544e58532 0x1b7c39046cb921e) (w 0x1b7e13e87bf065e 0x240c36f845b0e41 0x1b7e13e87bf065e 0x1b7c1ff8a6517b5)) (q (w 0x1b7e13e87bf15fe 0xe0c1cf8b8d0f79 0x123424882d707b6 0x2bfc36f803f07fe) (w 0x29e213ec27d0f7e 0x91c5de439f871a 0x3b407587230e8a 0x5b2390cb4b0dbf))) (q (q (w 0x1ef2319c6210c66 0x8e413a4a658b5a 0x2e360ca808a95ff 0x75413d827916b6) (w 0x9f41a383510e46 0x2efc242834f0f8e 0x2f6e3de88af11ae 0x114c13086ad0909)) (q (w 0x2f6e5ed87be97bb 0x9f41a787210f8d 0x1d9436f89d68e43 0x9f43908bbf01a6) (w 0x29943df87bd17b6 0x1314013813a8dbf 0xfec14f4721898e 0x12c0ba4405880a))))) (q (q (q (q (w 0xaf627482bc93af 0x2efe26282d915c9 0x27e25edc24704f5 0x138c5758bdf877e) (w 0xee4190886897c3 0xa6c27689f890d3 0x2f96294854497c7 0x27e25f3c2470b49)) (q (w 0x1b7a5f4c29b05c2 0x2fa42484beb891a 0x1ef45f5845b1206 0x15525f5c27d0dbe) (w 0x13125f6c7150dc6 0x14643e1853909a2 0xf443e382a10556 0xf742478347147e))) (q (q (w 0x17bc368840b0f6e 0x1eec3e288af0d26 0x128c22d827d0802 0x1ef43db89f50b5a) (w 0x1b7e36f827d17d6 0x1f2436f8443073d 0x134425c4beb8f7e 0x2fc611985a297df)) (q (w 0x1f225f9c2090b05 0xe0c5bb439f873e 0x1d94068842916ef 0x110c4578b610d3e) (w 0x2fac36f87c90f76 0xaac1e94b618f7e 0x1a7c3c68bd697d7 0x1f241c68b61115e)))) (q (q (q (w 0xa74481478d8dbe 0xa8c1e94bd78536 0x125a5fac6b70cce 0x16dc2aa8bf517d6) (w 0x10fc2238aab0a72 0x2f541c687b50f82 0x1a4c34f86e30852 0x17bc45787150da2)) (q (w 0x1e344fc87c709a2 0x2d845eb827d09f6 0x1e3636f87c9071a 0x2e8c4fc82db1701) (w 0x1e343dd8bd7083e 0x1e3636f8b6104fa 0xbbc457869f1521 0x2fae36f8b818f8a))) (q (q (w 0x16fa555c43f1555 0x14e455587af0aa2 0x17bc58c86d10e02 0x2d8436f82ef0f92) (w 0x1e343e287c70a32 0x9f44fc84d109c6 0x1eea5facb6117ae 0x2fde15082ab1746)) (q (w 0x2fdc25a84d113f1 0x1f0c24a87150d7e 0x1f143e4841f17ea 0x2f5c13e86df0f1a) (w 0xe2c5a9478d96c2 0x14a40ea854896a7 0xd1c1a884050e46 0xcc424087c70f76)))))) (q (q (q (q (q (w 0x9f43db84431722 0x1a943df878d07ba 0xcc63e486df0bde 0x2faa5b0c38d1799) (w 0x2dc2198c7bf0662 0x1e3413e83310802 0x2f92198c6df0f92 0x15fc5f846df947e)) (q (w 0x2b7656e87208f1b 0x2ce25b8c2df09c9 0x10fc2e2452d8a5a 0xcc42d48b80979b) (w 0x2cfe1988b3f0f7e 0x27225c0c3b30741 0x1c0424085bf068e 0x1f124e4c4430d4a))) (q (q (w 0xbbc5484be58b52 0xa84155887c97d7 0xfc2088a5a90fb 0x296e13e8331167e) (w 0x12425f8ca8b07a5 0x2e9c1ed4bf585ae 0x1ef413e803f0822 0x2cfc19888af0d3e)) (q (w 0xcc401f841117ea 0x2fc25d3c27d167e 0x12441bb872300da 0xfc16687810f82) (w 0x1eec43e833905e2 0x147c28c87c5174e 0x1c0434286930b7e 0x15b43de85ef115e)))) (q (q (q (w 0xfc2088a5b0b3e 0x16ac13e8331167e 0x1044248487d8662 0xcc459f803f14b7) (w 0x21f643e834704fa 0x104443e88db0f8d 0x9f459f8331007e 0xcc401f841115ea)) (q (w 0x177a13ec27d167e 0x9842a943318c6e 0x1a6c34788b48aa7 0x22d6181834090fb) (w 0xa7a57ac0eb1695 0xa7a207c40f14f6 0x9f45624b3f8a52 0x2d2e15f84c4958b))) (q (q (w 0x1b3c54eca9d0de5 0x2e241ee84090e8a 0x105c2074b8987ba 0x1ee43db8af50e8a) (w 0x12041a38a7704fa 0x2e243de85ef0d4a 0x1d12207c3dd0f92 0x103c3df441781de)) (q (w 0x2b6656c8480881f 0xa843e184950969 0x2e9e19e88f11713 0xe0c5868b8907b5) (w 0x2e265d382e914fa 0xba41838b7714f9 0x1f1413e87b9158a 0x9f43dc8b8917e3))))) (q (q (q (q (w 0x1f2438a86bf09a2 0x2fd62c085a29713 0x15143e3851917e1 0x17bc38085bf0a2e) (w 0x2e265c4859f0ada 0x2b7a5f8c2e90689 0x1a942428adf953a 0x103c5c483470bde)) (q (w 0x2eac2674b898f7e 0x2eae15f8b4b09d6 0x109a5fbc4d117cd 0x2fc61ed838317e2) (w 0xcec28a804b1285 0x1a9434b8bf10582 0xd1c13e87b9090a 0x1a9c28b8b9a8583))) (q (q (w 0xb061a384850582 0x2e6e489867705f1 0x2fe627784e30279 0x8e45fdc1e10f65) (w 0x15542ad856d0b46 0x2ffe12385a297fb 0x1d145f382470e0d 0xe7c3dd4c0181de)) (q (w 0x26a43dc439f9712 0x2ab45d349a984fa 0x1a9435f8af505fa 0x1c543a2829f09a2) (w 0x2eac15e8b4b0bde 0xe644d487c50946 0x1edc3dd8b0d057e 0xaf613e87b90f92)))) (q (q (q (w 0x29921ccc3e7079d 0x6c446949a9873e 0x1c0c28c853b04b2 0x1f1426884e30f8e) (w 0x2b72469c5ef0da2 0x2ffa11dc5a50476 0x1f1c28c85bf0ada 0x29963a2823b09c6)) (q (w 0x1f142f7870107ce 0x29dc57a8a64955b 0x1f142f78701155a 0x1edc15e89a90946) (w 0xe7c3de840f0f7e 0x16fc58a8b46857b 0x167c4fc856d053a 0xc144a149a98f8a))) (q (q (w 0x26a2532c967174e 0x1f243e28a6509a2 0xf40f185e294cb 0x1bcc338855b0f66) (w 0xf6c15983830162 0x12dc15082cf0036 0x1eec3c087b5096a 0x120457a874517ee)) (q (w 0xd1c53240b1890a 0x1c0435f86e30162 0x12542f787150d4a 0x1ee43dd85ad0f8a) (w 0x2c63e487bd04fa 0x26a426888b30969 0x1c0424a827d0f72 0x1f1438a86bf0bde))))))) (q (q (q (q (q (q (w 0x1ef43e185ad0f92 0x8e45fd855683c7 0x13442cf85a50ada 0x12045fe83c7096a) (w 0x1afc37181e3068e 0x12542f787150d4a 0x1f0c05885ad0f8a 0x1efc1cf87bd057a)) (q (w 0x169a058c40f0f92 0x29b429e41e38ada 0x9f449187b8857b 0x1efc4918b98859f) (w 0x1f2413e87b90162 0xd1c1ee870e873f 0xba42b786e4881f 0xe0c44e8493068a))) (q (q (w 0x1f2c58682bf174a 0x2b62338c7bd0f92 0x19c43dd894d071a 0x1ee41cf8347081e) (w 0x1ef405887bf04fa 0x1e0c1fe439f8f92 0xd1c3dd8a9d0e8a 0xf742408b6f14ee)) (q (w 0x235c13e87b90f6e 0x109a1fec7c9115e 0x2b14174830716ee 0x22bc34f827d0f72) (w 0x15bc5348278881f 0x103c1a3853f0362 0x1c5c36b8aa3121e 0x134c1fe8b990f92)))) (q (q (q (w 0x1efc3e3839f0f86 0x1ef43e480b10f96 0xb3e58382ce873f 0x1a7c5f843fd87ba) (w 0xff413e87b9115e 0x1ef413e87b9057e 0x21dc58589c887fb 0x1aa2207c7150bde)) (q (w 0x103a338c6a70d96 0x1f2c1ee87c90ade 0xa6c15b8ba2881f 0x1ee45b489ee8d97) (w 0x2b7c16046e584fa 0x1f2c3e4856f0dca 0x103c365840f0942 0x1ef413e87b907fa))) (q (q (w 0x1efc3de839f1732 0xb062d687c90162 0x2be1fb80af0e89 0x2bc3a280091751) (w 0x15bc2c740af87ee 0xd1c24086a910ee 0x13440a880af1246 0x1efc15f8b4b099e)) (q (w 0x128c3e480b10f96 0x9f43dc87b70582 0xba443e8426815f 0x9f43dc8341071a) (w 0x226c213439f8f7a 0x1a944808697079a 0xe341cf83470902 0xe7e13e87b90f7a))))) (q (q (q (q (w 0x1f1c2f78701173d 0x2cec2e143fd8f8a 0x1bc457a890f0e8a 0x1344338858f0906) (w 0xbf41fe8b150ade 0xe7c13e87b9158a 0x253458387c90f76 0x2c43e587bf015e)) (q (w 0x19b415940af8582 0x15c425b86250036 0x2bf4269835906aa 0x1ed43e087c70d82) (w 0x1c5435f87c304fa 0x145c54984fe8567 0xacc1a182b713de 0x125413e87b90902))) (q (q (w 0x2a8c36285ef0d4a 0x2e4c1e187cb0f86 0x1202159c7c90f96 0x1a9415983471726) (w 0x22aa159c7cb0bde 0xacc3dd894d178a 0x17bc352827d0f72 0x2bc3e288af0d26)) (q (w 0x2be05887bf0582 0x8e413b40b18b52 0x199c375857a8567 0x1c041c285bf056f) (w 0x1c0c2f78b3504b6 0x14642a787b50f82 0x16ac3de87c70f8a 0x55c2bf8b388583)))) (q (q (q (w 0x2f9c2d18277031e 0x1d14204824704f6 0x1f2c16087bb153a 0xe7e12382768583) (w 0x12041aa83590581 0x1efc058888b0906 0x27b2058c7c7015e 0x13742f242c1863a)) (q (w 0xd6410f866b0b2a 0x1bbc240827706aa 0x96412d825f0d4a 0x2cd438185ef070a) (w 0x1e043da87c10f76 0x2e1429d43fd8f8e 0x1c0c2f782590da2 0xff416787c309a6))) (q (q (w 0x16a43de87c50a32 0x2bc05887c70b56 0x134426640b18f7e 0x121454e8744859f) (w 0x248c2b383471756 0x157411d43fd961a 0xf9c3a288d30b3e 0x16a444583fd0f76)) (q (w 0x1f2c13e87b907ba 0xebc17682b68477 0x1a7c54c85bf0856 0x22bc12d86d10e02) (w 0x1f1428c87030bde 0x1f042d585a90f7a 0x1f0c3e3854f0f6a 0x1efc05780b10476)))))) (q (q (q (q (q (w 0x2c42c38b948477 0x1512058c23b0f7e 0xba4215423b863e 0xd1c34f834105db) (w 0x1ef43528481115e 0x9f43dc85ab0bde 0xff61b0899e875f 0xebe05783af0f7d)) (q (w 0x2bac58685631695 0x85c2b5440f89c6 0x109e1cd857d0b46 0xa7c1b384ed1629) (w 0xd0418086f289ff 0x15fc0a9852c8ac7 0x16942a2854b162a 0xc32296c4e315d6))) (q (q (w 0xa6c1a08b5f0b56 0x1e7c27f456789fe 0x1edc24f84271286 0x259c3e585a9081e) (w 0x15c613e87b907ba 0x158e13e85630f71 0x19c62d181fb0ad5 0x158c27f839b0afa)) (q (w 0x1edc2d4849f0ae2 0x1ee43e583dd081e 0x109c338456384fa 0x13fc213c39b0afa) (w 0x16a424f856306c2 0x9f43dc87b7081e 0x1ef2207c3dd0f96 0x159c53d834105da)))) (q (q (q (w 0x16a429688af0d3e 0x1f2c1ee840f0f6e 0x2c0a176c27d0f72 0xd1c1b687231802) (w 0x1efc1d783dd05da 0x1f2c13e87b9015e 0x1341a242ed8162 0x10ac1748ac4875f)) (q (w 0x2a8c48e8485068e 0x1ef42f786a515be 0xc7c3b1440f8b56 0x14b64f78341093f) (w 0xd022b1c1fd03d5 0x159e1a182c30dfa 0x159c1a08a010619 0x16ac2d4827d0f72))) (q (q (w 0x8ee11d8b148acf 0x14b224fc49f13dd 0x161c13e87b90ace 0x139c542452d8b52) (w 0x2534583852c8acf 0xb6c58a452d8b0e 0xd9c14c85a90686 0x2bc3df840f0a5a)) (q (w 0xbb413e87b90162 0x2c618e897e815f 0x121a176c1cd175d 0x5ac282436787ca) (w 0x14b62218bc0881f 0x2c62057c7bf015e 0x22722b8c34105d2 0x163a338c4c505ca))))) (q (q (q (q (w 0x13418646c18dde 0x13ac12485a48d97 0x1b964f0829e8493 0x119c375ca6d0a7d) (w 0xbb43a246f386ba 0xf361c683cc85db 0x2bf237ec8970b29 0x23e424747038ade)) (q (w 0x9f43dc80af17ae 0x23e450b470f8f6e 0x1edc13e87b917ae 0x2bc38784611206) (w 0xa8438c83cc8e1f 0x23e41a147638686 0x1f2c4f787028f3f 0x2f5c47c8401057e))) (q (q (w 0x1edc13e87b9015e 0x1b24234470387ba 0x1c0c28b8aa690fb 0xffc3e5856f0686) (w 0x2bc5eb88f90802 0x11343db827d0f72 0x1c0e38787650f7a 0xf7438187630f75)) (q (w 0x1ee40578bd711f2 0x1c0e3de87b704fa 0x122a3b1c8e304a9 0x2f5c47c870310fa) (w 0x2bc13e87b90f6e 0x10d419e47038e1e 0x116c48182d910fb 0x1ee40578bd711f2)))) (q (q (q (w 0x123c38187b704fa 0x1ee40578bd711f2 0x249244bc7b704fa 0x9f43dc8bd711f2) (w 0x2bc22d89030f6e 0x1f1424a85709137 0x2f5c47c87c30b5a 0x2bc13e87b90f6e)) (q (w 0xae443e45718e06 0x122c22d89030ae2 0x1edc5eb88f9112e 0x2bc381827d0f72) (w 0x1edc45a84fe8573 0x2f5c47c88b489ff 0xf1c2c745718f6e 0x1b8c43b84b50aaa))) (q (q (w 0x134424a87150d7e 0x1f142728a8f0f86 0x13fc3e5856f0ae2 0x240c15c889b0f76) (w 0x1c0c44b848b08b6 0x1ee40578bd711f2 0x122a15cc7b704fa 0x2f5c47c8469142a)) (q (w 0x1c3c3db827d0f72 0xae43e4803f0532 0xae43e485ab015e 0x9f60ec821c815f) (w 0xa7a15cc2e9067d 0x174c3df43c7877e 0x1a3448e87a289ff 0x10043dd838d16c2)))))))) (q (q (q (q (q (q (q (w 0x19fc3e487c307ba 0x173c3e584ed09c6 0x124405785d10f8e 0x2bc27f87b90f7a) (w 0x128c3488b6a8ae3 0x1b7c3dd87c90f8a 0x27d4200840b0afe 0x16942d083dd0822)) (q (w 0x73c0e98b5b1672 0x15c42a2854b0a2e 0x13fc3dc87bd0f6e 0x173c3e585d10f8e) (w 0x1a643dd4571815e 0x87c11c8afb0f66 0x10fc1da87b704f6 0x1ef42a184e3091a))) (q (q (w 0x1f2c3db8a3f0816 0xdbc5a787c90b9e 0x1f1c27f857106ea 0x284233fc0af0ba2) (w 0x2bc2e787cb0816 0x1f1c2b88a3f0cfe 0x2bc27f87b70ba2 0x15c62f6825489ff)) (q (w 0x19fe14f83270a89 0x27d2348c5d3015d 0x173c3e587b7125e 0x2bc2e887c706d2) (w 0x124434887bf09fe 0x13fc2e887c706d2 0x13fe34887bf015e 0x1312381c1e1122d)))) (q (q (q (w 0x116c5e4470f89c6 0x1f1c3e589f50816 0x1efc3db85d10b9e 0x1a4627f80af0d22) (w 0x27e23d1c35f13e9 0x12443df48978b56 0x226e34880af0ba6 0x1f1c51f84590919)) (q (w 0x1edc2e985d10f7e 0x226c34884ff015e 0x13fe12285a4815f 0x168c13b83bf17e5) (w 0x226e28a85ae8d23 0x15ac06a804d0096 0x106414e83b30a62 0x4e457880a91286))) (q (q (w 0x9ac3d9821d097e 0x63c27a8b3903fa 0xb9413d827702ae 0x9d2455c5970b3a) (w 0x1ab424148d38362 0x22ac05746ad88a6 0x22ac1728aca9157 0x238e1dd85829157)) (q (w 0xaf4233492f8b42 0x8242d042bd86ba 0x267e0f6821c929b 0x3b446749a98f66) (w 0x1c8c59788cf88a6 0x9ec0c78b3903a2 0x9644a685a10ada 0x1efc05785c904ee))))) (q (q (q (q (w 0x2bc58888ab07ba 0x9ac0a589a89157 0x26a60c782651672 0x120c4e4c0eb1601) (w 0x114c2e1870b11ae 0x1f242b789a90eca 0x16a412c80af0b92 0x21ea4d4c27b07ba)) (q (w 0x105c15e487b89a6 0x7443d987230152 0x17241328b3904d6 0x105e0c781b1015e) (w 0xd0c1618a011285 0xd1c1a787c30f72 0x1b5c29d853d09a6 0x1d9422985c50e12))) (q (q (w 0x26a43e28519082e 0x2bc2e4827b0362 0x1efc13b825907ba 0x2bba20bc7c70f96) (w 0x32c07349a98462 0x22dc2408745087e 0x7340c8872306ba 0x1724065c9a91672)) (q (w 0x2bc13c815307ba 0x1d942298b6693c3 0x235c05785c913c2 0x164c37886f9121e) (w 0x87c1ee85c90ade 0x58c28049e1815e 0x19ac31b85e50932 0xd542bc85771226)))) (q (q (q (w 0x14f42c984dd09b6 0x1b0c36b88770a76 0x1f0435286ab0d52 0x14642e487810f6a) (w 0x1f1406589ed918a 0x87c1ee85c90b52 0x2bc13c81530362 0x1d12065c9e10f92)) (q (w 0x235c24180eb0192 0x3ac176872293f3 0x1f144f6848301da 0x32c3b284530b52) (w 0x6c40a989e10f92 0xf7405785c904f2 0x8d43d940cb843e 0x8041338b3904d6))) (q (q (w 0x17242b785e685db 0x17144fc870a8bcf 0x1f242d487c50a32 0xbb43b284530bce) (w 0x2bc2e480cb04b2 0x1652065c21f07ba 0x105a29bc5c50a6e 0x1f1c45587cb0196)) (q (w 0x55c27c40cb8f7e 0x15dc5bd441785ca 0x2c6c3a248ab8af2 0xd645bd822b044a) (w 0x1f0429f853b0b2a 0x51c2e487810f6a 0x27862e484dd0b2a 0x172426e822b0b29)))))) (q (q (q (q (q (w 0xd6426d853e93f3 0x27844554a118b92 0x1f2c2bc85771422 0x170c2e2856d0b46) (w 0x1aa436b890f10ee 0x1ed43e086ab0d4e 0x9ec0d885c90f02 0x2786057827704b2)) (q (w 0x2ce413289c90ec9 0x12041ae872303a2 0x63c2e489e10906 0x2726057827704f6) (w 0x168c1048a071671 0x2e5c13b827b031e 0x1efc3e3852d1392 0x2c4405740cb8196))) (q (q (w 0x16a44f687c49393 0x21dc2c9856f0f92 0x278605785c90d52 0x1c8c0e689a91671) (w 0x1f2c4f0848106ba 0x9e40d881531392 0x26a610f80af0b92 0x278448788770a6d)) (q (w 0x2bc2e486a70d52 0x90c5c68b388a6f 0x3ac1a387230e8a 0x14dc241848101da) (w 0xbb43b28b110f96 0x26a412c82710402 0x14b410f80af0b92 0x27245cb42ed8f8e)))) (q (q (q (w 0x32e3df80cb05da 0x1d1a176c02301fd 0x1bc3d9452d8156 0x1a9e02581008a6f) (w 0x1f8c48683f70a59 0x7240d6490d88ee 0xd141b1830c9353 0x278613085c49393)) (q (w 0x27b626d84dd16f5 0xa7a508c0d10f0d 0x1e1a50bc46108be 0x111454a4a65801e) (w 0x2a4e0058a6494d3 0x6ba060c09d0181 0x24824dcc9b9027e 0x1d9a1e6c3cd071a))) (q (q (w 0x72c0d64921889a 0x279e1dc89e69533 0x2a760d68993035d 0x2ab620586df13e9) (w 0x163a562c12d098d 0xc6c1864acb90ee 0x2b7e1b5848e95b3 0x744577c24304f5)) (q (w 0x99c1328a6495eb 0x2bf611e827694cb 0x7345954b0184ca 0x280401287869617) (w 0x99413b4b198686 0x22c0aa8020965f 0x99454940218112 0x54409f4b3584ce))))) (q (q (q (q (w 0x2d1e03787d09677 0x106a5a7c12d0351 0x2d6e1dc8b71168a 0x2d7e3ef83530e49) (w 0x2a4a5b0ca010f0d 0x6ba5b4c23d0486 0x96412a4b6b8232 0x1abc4d289dc96df)) (q (w 0x2f7c2cf4b7784c2 0x2e260f08556970b 0x15524b5c96b0a71 0x4644c746bd8d7a) (w 0x263e26284cf09a2 0x25125c9c18d0355 0x2a720e0c1110382 0x26fc0118b958b5a))) (q (q (w 0x26fa5cbc97701aa 0x25dc47a80d5016a 0x2e6605a879c937f 0x2a725d3c0d50f39) (w 0x940118345135a 0x5da4d6c009016a 0x2a744dc813f0222 0x2e5c4d68ba69753)) (q (w 0x26e40258ba89757 0xd1456c83429753 0x6bc0258a9c95b3 0x2f0628e85c0975f) (w 0x12c1a282bf1371 0x2dc3ce8bc5809a 0x2e5c5d588b9135a 0x2eae0dc8108972f)))) (q (q (q (w 0x2f7e08080ff035d 0x26fc51380d5135a 0x2dc5e28798935b 0x26fc4d6881b016a) (w 0x26b65cb846d08d6 0xebc5cbc0b50f31 0x2f9e45c8977057e 0x131426781510275)) (q (w 0x2fde05b88b897e3 0x6c40cd8b6f04f1 0x25c413c419b8b96 0x145450f852b0a82) (w 0x68c0b3883116df 0x12ec24985cb0336 0x239450083af0542 0x1924322863d112a))) (q (q (w 0x48c2e5821f0426 0x13402580d10f7a 0x195632a825497f7 0x20c45fec1670346) (w 0x245c0f088350b52 0x9ec13b81b104b2 0x1f540918b9717f6 0x1ef45f389cb17ee)) (q (w 0x22e44bb89ad0b96 0x16a45fe883c97cf 0x96448b81e11082 0x172c13d82770362) (w 0x2f9c23589ad0f7e 0x28042508b6e97f7 0x2dbe026804b0b52 0x20f40b3819b0345))))))) (q (q (q (q (q (q (w 0x191431e88e516de 0x2fec10f82130c92 0x172c05a879d01a2 0x48c25689771172) (w 0x26b45f3846b0f7e 0x2dbe2d4883c8337 0x25dc15f83af1731 0x22e65f3846b1172)) (q (w 0x272c5fb819b0fad 0x66e5f3846b1172 0x26fa45cc5cb0c8d 0x66c5d38025068a) (w 0x133a4bbc19b087a 0x98448b49cb857e 0x34c33a81e117cf 0x10f456388d497ef))) (q (q (w 0x11b447a8ac781aa 0x2fc247ac19b12ee 0x48c3344977857e 0x1e1c33782bf17ee) (w 0x2dc05a8943068a 0x23d44df80d5087a 0x66e4d6819b0b56 0x1abc22682611565)) (q (w 0x4744bd443d8b8e 0x12542aa4125824a 0x26b62298b7691eb 0x5a24dfc1e10ab1) (w 0x5a62e581a300d6 0x68a559c97d0ab1 0x7841074bf78c7e 0x2ff6037873097f7)))) (q (q (q (w 0x23525ffc35d10b9 0x2405c4c018166 0x25be0f0896e9807 0x68c128811904f9) (w 0x22ea13ec63f0bda 0x20ea602c21d0166 0xaec4e14c078246 0x302627184c69387)) (q (w 0x44c088814b132d 0x265e10e80b3027a 0x9ac0ed825b04a1 0x124422f88f89817) (w 0x29c3cc4c0d891a 0x288a608c751181f 0x304e2038343004a 0x89c59486430425))) (q (q (w 0x2a3441b8a6109a6 0x172c2e383dd0f46 0xd7c1a384710fde 0x101c0cd836914ce) (w 0x305e286830c982b 0x30660b384950a01 0x20d2511c0b31445 0x30762d48c1b8ade)) (q (w 0x307e2d481e11069 0xc741948021067d 0x30544e74c2193ea 0x133c52e80d70246) (w 0x8c0128345182e 0x304c1af88f90f32 0x23ec23887ef080e 0x2cfa609c19b1446))))) (q (q (q (q (w 0x1e8c2474b3f9292 0x308e0cd848d182b 0x14f42ed85230bbd 0xd5c0148097012a) (w 0x171c4bc80c3017e 0xd141b280e48a47 0x392612c19b0682 0xefc4ef4c2785b6)) (q (w 0x12441a388f90a7e 0xf741f588371846 0x11c43f7819b0b8e 0x1e8c2d249df880e) (w 0x136c4554c298472 0x30a441b85931857 0xd1c29f853d09a2 0x182c37c8c031402))) (q (q (w 0x66c2e389df0a46 0x1fbc3f68797105a 0x101c60980bb007a 0x148e0db80e908e2) (w 0x5a4003862d0251 0x20c404b80950052 0x164c60e80bf0186 0x1e5c41685c707d6)) (q (w 0xa607484710fda 0x5a63d183bf0b45 0xa441b8c230472 0x82c61288f9095a) (w 0x21dc601804d1402 0x1b7436a863f0c1a 0x243f7819b0a46 0x101c60980bb007a)))) (q (q (q (w 0x23e2014c1b708e2 0xc044fa416982d2 0x308c0b484910682 0x2d0a0b4c4070336) (w 0x9dc13d8b6d031e 0x6642998029043e 0x229a014c07701b2 0x123c1a083b905b2)) (q (w 0x66c1b483430922 0x182c37c85948603 0x20dc1f58a7f09ba 0x11c42e3821f0472) (w 0xa40a08c0316da 0x299c0cc807701d2 0x304c05d87ef0602 0x2872014c471080e))) (q (q (w 0xa4397836b0042 0x66c05d804d0092 0xa62038c1308e2 0x20da291c2d901c9) (w 0x84432e821f02d2 0x195c32988dd0e02 0x16a441a81e104a6 0x23ec1308b771062)) (q (w 0x171c246843f0152 0x2a341808a670b96 0x101c0cd87ef06be 0xa43a8804d0682) (w 0xa62038c1308e2 0x304c01480d10ee1 0x15ac2d7402988e2 0x98448b81d9183e)))))) (q (q (q (q (w 0xefc1da81190986 0x123407281af0ee2 0xebc02580d111f6 0x303c05380a9151a) (w 0x23e41af802914be 0x66c1b284710fde 0x24e40724169880e 0x241d7804b1806)) (q (w 0x29744b982548603 0x39c264822704b2 0xf741de8417106e 0x18c22f848d1846) (w 0x5740b8851101ae 0x6bc0d6834515b2 0x1e6447d8023004a 0x5a453083011446))) (q (q (w 0xdac0148a5f0b96 0x11c43f788f906be 0x66c1b48a6706ca 0x943cc4029880e) (w 0x11c401483431402 0x14c4bd4029880e 0x12542ab405180a2 0x105e276854482d3)) (q (w 0x14fa264c06f0e71 0x301c3eb451186a6 0x229e22984828c5b 0x173247dc5d10a71) (w 0x23842154973938a 0x23862e585c9088a 0x19ba4bdc1c90e75 0x2a4e2c00f0016)))) (q (w 0x1e2a4efc1c3037a 0x5da50ec1c3037a 0x9ac3c34a5d8316 0x301e13587d49687) (w 0x303e05380d51685 0x8dc135826d0f65 0x1827 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14499438098204019736582),(5,98967590600839),(7,98967590600843),(9,79174099320848),(15,109962371203209),(16,936858134101762188),(20,119861129502807),(27,7822338328240803946633),(31,1094498417932353582),(40,16616688715103144019930474951534026758),(82,14832607381),(87,95663820357678),(88,995411529750347970),(96,46528578015425499835378630977015398408),(101,1080987067548942382),(114,1035945575462789254),(122,9262120995),(127,106663836205190),(128,106664104640646),(129,1491123),(130,15234842758),(132,14905419600110310195234),(133,106663970422918),(134,106664238858374),(135,106664775729286),(139,107214464712872),(146,17115838850114959986196219847254360074),(148,10847144912192706764806),(157,819750800968704134),(158,1035923583082487942),(159,1035927981128999046),(167,133056142303399),(172,11812544649),(180,13651113095330943262770),(182,10994736874783114616842),(186,95669055742090),(187,128654404575370),(188,128654538793098),(195,128452353101016640017219596),(205,1835103),(224,9150670557827942441133),(226,96218610188433),(241,1121523865061097589),(243,11289920813158069854226),(245,12215287987),(246,16241819827),(253,12416630963),(285,1085496168627699915),(292,1121523315305160857),(318,1072111691360629178147841368106),(319,9262121027),(328,14794739153262386675778),(345,16711647415),(346,12027736546106405347334),(347,2434178864865468816033824912195636),(348,114363102445643),(350,2596428236360868531539409442701329),(352,995414828285231298),(355,963883583378350214),(356,69521204589670402503540930),(357,8301989710653403234502),(359,127006881923177),(362,127243279833567804797796360),(366,109413823348873),(374,13020487818),(379,12175256455500821782538),(380,12175328513094859710474),(381,6775141880085588885621298107613254),(384,7896138818633461858443),(389,981897982156300426),(390,1053962173263995018),(393,1630361895557636173),(408,13097638680886774136866),(435,871548477747684348347026112544),(458,916177787583101432530488442964),(459,12470512451469814947858),(460,12618009847264073891865),(462,38689795678274732618809406),(463,16711647385),(464,119861130461395),(465,133055269994707),(466,133055538430163),(467,133055538446547),(471,13893157003),(483,1103503418432487618),(486,34760085716187645571948614),(510,1085484072456282306),(514,1121515618656944322),(515,119861130412127),(519,1630361895557480459),(523,1121528814205796553),(531,9187573047676118950101),(535,66801232180508277658476745),(542,3984978657314301403165),(562,123160135155868),(563,106389641527148872540094481),(587,194620672491619),(588,194621209362531),(589,194621209395299),(591,74962293200719307437859016),(592,16242229475),(593,133056612294850),(612,1080943082922958895),(620,20106703344301110340738612848971055138),(626,1085496168560591049),(639,136904768684201),(648,111225898279992691517685777),(657,1035947225669755014),(659,14610325769466728251436),(662,118209714241560),(667,819750794995089425),(681,7708172398800219968447085843824669),(689,12685066419),(691,132506990731433),(696,238048428654634),(701,13724918087124272185396),(742,237503102304318),(749,14351864145614343323654),(750,1035945575932575878),(751,14315123789751604543522),(752,14942159955973048975366),(753,15089733908562725388294),(754,15089887040847405711394),(755,36574249208859034189791288),(756,1616826354845016102),(757,2810167),(758,3547451),(759,227057741840446),(761,3252489),(763,3481873),(764,3547409),(766,3252501),(768,3318037),(771,3449113),(773,3514649),(774,3547417),(776,3416349),(777,3514653),(778,3547421),(781,3318049),(782,3350817),(783,14499591230488700059682),(784,14647165183078376472610),(785,14794739135668052885538),(786,14499591248083033849922),(787,129661131472797063147208712),(788,38689205310397983312445510),(789,3186983),(790,8486511180284925698087),(791,10884029409635961733186),(792,3186987),(793,2150183021712667094620374800023562),(794,3350827),(795,3187043),(798,3481903),(799,3547439),(800,3186995),(801,3383607),(803,18740416487087378616631334),(806,3547447),(809,3383611),(810,166580172849194),(814,14020102023299734405180),(815,9262121061),(816,3285347),(817,2028448957264014187361744988487686),(818,3318087),(819,14942313105852063088706),(820,126453099315302),(821,15052993570294320398402),(823,133050169081970),(824,9150666051479267909830),(825,131950657454192),(826,85771169087516),(827,3187019),(830,3383631),(831,72846340916443688849703106),(832,1418704259151396924),(833,3481935),(834,3514703),(835,3187027),(837,1040435430053781679),(839,3449175),(840,1121529362955043000),(841,3514711),(843,3383643),(844,4243165518152532951095),(847,3514715),(849,128652122570858),(851,13020520582),(854,316945294633278682409057124381),(855,172630506594333),(857,15705358563),(858,136355079839911),(861,3383655),(862,1616856045618741330),(863,3449191),(864,15200693644017212915800),(865,3383659),(866,3416427),(867,3481963),(868,121509995208909),(869,128657491853515),(870,2271899778577775247328590166507564),(871,436899197540089888),(875,3481969),(876,122408203798455938494070850),(879,72846451646454874102145218),(880,3039535),(881,3449203),(882,8523350639537917886658),(885,13023977838920633810992),(886,222109000089699),(889,2596428235151942711924780267995153),(890,826976288808761382545797021775),(894,38690090808160015501213752),(895,13577380161132121882704),(897,63225945579558),(898,123709823754443),(899,132506789224632),(903,1121528813870399686),(904,209465555796030),(905,114361021833361),(906,230906032537662),(907,233105055793214),(908,188574834868286),(909,1515699),(912,8560329705972183711912),(929,83572145831960),(945,190769428660266),(961,129206576603341),(963,100064820248630),(964,74962293200719307437867208),(965,873797295770271912),(966,1121529912375042229),(968,113258959781966),(970,963869287847886934),(972,119856029548634),(974,123154564431968),(975,1013426478284062914),(977,9187491977934554128578),(979,118211661660367),(981,190773858123838),(983,316944992291134308760995618878),(984,136348703965304),(1018,38689795673765634493628464),(1073,1094495120471548102),(1074,8264925050529462878257),(1075,196819561537571),(1076,121510599205058),(1077,13893189713),(1078,13893189833),(1079,136905573990457),(1080,9150621011627119288416),(1081,9150621011629736509529),(1082,9150666047626010296409),(1083,3449209),(1084,3088753),(1085,316949224343254281395974570032),(1086,995415928132460742),(1087,2454451367624149564049094705676313),(1088,13872496542763753201752),(1089,3088695),(1090,14056995511447220584504),(1091,14056963983500848717912),(1092,38690090862203211029659704),(1093,194072393007166),(1094,38689205319405182097276960),(1095,36574286196931022469922886),(1096,8855473062466563088465),(1097,2028448957264014187371642338213922),(1098,3481959),(1099,1121523865262686420),(1100,316949224343254281396377288766),(1101,8929287105446927745194),(1102,9150666051479267770566),(1103,977397681265098946),(1104,113813212455110),(1105,856719797112265680849350508615),(1106,38689795660254835611516976),(1107,106390194929471083826642973),(1108,91277699689437103546294314),(1109,2454461274167221145002836253540386),(1110,8855419025868775497821),(1111,235304079048766),(1112,4722789855323237048370),(1113,13960339527),(1114,129207314809039),(1115,106389641527148872540037137),(1116,28714054498908069307957286),(1117,106664641511558),(1118,16443179189),(1119,136355885252793),(1120,208915330334773),(1121,13577348635934796931113),(1122,36574175489444981777039408),(1123,132502896615594),(1124,1044962122311065775),(1125,1121520012542247048),(1126,123709018415257),(1127,316947712484917911667406512145),(1128,132506252411087),(1129,12617973809),(1130,117657006293078),(1131,3514721),(1132,16174743721),(1133,132506252411081),(1134,3449143),(1135,1896049531741986854),(1136,29319808793404828973006877),(1137,134706416525492),(1138,3416379),(1139,3121499),(1140,103915929870492),(1141,12349505692),(1142,9150593986187910349000),(1143,8302030249097497796802),(1144,1040449725382910154),(1145,1941677),(1146,13651113095330943262802),(1147,1396217593471623206),(1148,1013426478418354370),(1149,1657386792527921232),(1150,120408201281582),(1151,117656737538127),(1152,3383639),(1153,8301953677456122576942),(1154,316949224343168704756650131512),(1155,833262698355630220),(1156,96768768712843),(1157,12617900205),(1158,1116992769656299574),(1159,3416445),(1160,132503769120943),(1161,14315123807345938333762),(1162,1418667971240714290),(1163,32989040230438),(1164,127005875372207),(1165,132506654793903),(1166,3416411),(1167,3468402267056799146066),(1168,819740900330266678),(1169,127008023118031),(1170,118211460325577),(1171,9187528005075795230806),(1172,16644833409),(1173,31435871762646292033486886),(1174,136904298651801),(1175,9187568547375093317812),(1176,15101190349),(1177,16174776493),(1178,131951596937240),(1179,1441853),(1180,127005875364010),(1181,8486484121853924925523),(1182,8929260079443331440723),(1183,15503745190),(1184,13208413754460270542886),(1185,95666773737518),(1186,9150670557827942449320),(1187,2007219),(1188,132505715417264),(1189,15680308985534809243696),(1190,1121523863249158325),(1191,1008926173768187997),(1192,131957301846188),(1193,36574249303445074409619530),(1194,316949224232533276310196650032),(1195,299615645609533294567945273400),(1196,127007553347719),(1197,1414189111027662895),(1198,101167150760092),(1199,1116994424628682904),(1200,3039547),(1201,1085496168627437740),(1202,8892384587557446713513),(1203,118211460325511),(1204,8486484158686758821927),(1205,13688060625574446301264),(1206,1697920838911279154),(1207,4464630032027500347447),(1208,103916265373852),(1209,4722789855323505442858),(1210,8486331036855090684078),(1211,69823804979453883109982342),(1212,381132868086438622484051445136945460682762),(1213,1089968428347703312),(1214,3416435),(1215,995411529817456834),(1216,35063091961366193306525746),(1217,316949224343141668863154249778),(1218,3121521),(1219,1085496718383251629),(1220,13960339591),(1221,1666398390298755122),(1222,1666398390298755127),(1223,4685796227187843842207020829048887),(1224,8486488679886424727686),(1225,128654740119690),(1226,3984978645767483260975),(1227,8486331036855090659484),(1228,8892159404827030659228),(1229,132503500562588),(1230,1116988373153439787),(1231,1089972277175812262),(1232,4243233074343886381103),(1233,13208332681418425950255),(1234,3121467),(1235,129206509420683),(1236,11745411217),(1237,12685009069),(1238,4722875448457920110621),(1239,111225898279992692725637137),(1240,113643749955255696299327544),(1241,11745411115),(1242,7895891077217273716791),(1243,1666395090623021111),(1244,1035927981598785670),(1245,1414193509074174007),(1246,1630362445917274159),(1247,1666395641519685687),(1248,92918464479368),(1249,132505044328583),(1250,1089970077414260850),(1251,1085497268072218825),(1252,70730204169238078947467402),(1253,1040455773166624934),(1254,2312442308819152052944432278290450),(1255,123709555384477),(1256,1013430327178813634),(1257,1085491220020134095),(1258,931003754997875986706373214264),(1259,11678351531),(1260,15101296841),(1261,1396207697866981431),(1262,14020102018901151023164),(1263,98967926202503),(1264,1711438234393477149),(1265,13577380161132121686064),(1266,127008023109834),(1267,8302030249098034610370),(1268,1085491220020125890),(1269,11812593803),(1270,2454451369437833468400015279292450),(1271,9150670557827942711496),(1272,1013429227600052418),(1273,1085497267669557424),(1274,1121520016837673154),(1275,13688060629973029552184),(1276,113643491664796120766554137),(1277,1013431426891710658),(1278,113643749955257344492765209),(1279,7969961829225159319755),(1280,13960339595),(1281,136903694680169),(1282,100616992014382),(1283,1121515066820534441),(1284,136903694622889),(1285,11745411211),(1286,129204361674891),(1287,576512433511170098),(1288,100066095317046),(1289,1914089222441615402),(1290,119310971953353),(1291,1013431425616593053),(1292,911162558709718156508953706535),(1293,13893189827),(1294,873797295770312879),(1295,16108069073),(1296,1085491219147604166),(1297,981902378792992863),(1298,1507377),(1299,1695939),(1300,1482928),(1301,131953543463056),(1302,7674746338161263214726),(1303,12349513907),(1304,262466865186225991416331452422),(1305,2028404385074964498368057458114566),(1306,136355885252797),(1307,1117012568180719711),(1308,15101239507),(1309,981897977726550111),(1310,1116996073896181912),(1311,1085491219483205826),(1312,981897980679020598),(1313,981897978665754648),(1314,15101264077),(1315,1117016417008984216),(1316,963883579217068127),(1317,12617965737),(1318,12349481133),(1319,1507501),(1320,117661570195551),(1321,1053959974374162527),(1322,963883579619401744),(1323,963883581632667694),(1324,1080981572138434655),(1325,136904298856649),(1326,128655545426058),(1327,981902378188660782),(1328,981902376712265752),(1329,14020102016151297949725),(1330,6973689007363905863734),(1331,1080983771698561119),(1332,38689205305894383349137437),(1333,977398780709625990),(1334,3023201),(1335,136905573990569),(1336,136355885326525),(1337,123709823754385),(1338,38690090857699611402289208),(1339,38689205319407381657403424),(1340,4722789871818260496446),(1341,120410483581133),(1342,436899197137535038),(1343,84629271881429189285584913),(1344,2028466290842674116885172300431366),(1345,130307833176236),(1346,132506990739625),(1347,1630365194696540234),(1348,1121528813870252208),(1349,2028466291749516060052333485178886),(1350,1013429226861772953),(1351,1085496168627806416),(1352,190222021910602),(1353,819754099772031030),(1354,38689205310399632647012384),(1355,4722789871818260430910),(1356,16174669990),(1357,1544768760807088178),(1358,128654605861002),(1359,12349415569),(1360,1035925232752582790),(1361,228707009282110),(1362,38689205319405180889071645),(1363,4722888959806357078078),(1364,38689205319406831901589536),(1365,123709554401361),(1366,75264524660127665011499202),(1367,132506252337354),(1368,576512433511088170),(1369,1878064824006098994),(1370,136903694680181),(1371,38690090763106424826773529),(1372,38689574254288856049901630),(1373,132506252337350),(1374,13577744960948678787176),(1375,4722852923312622256157),(1376,118761685926023),(1377,172627486720029),(1378,1044962122311000233),(1379,120410886234198),(1380,1441849),(1381,15532735037343984844888),(1382,15101296721),(1383,15101296729),(1384,1950092727203282982),(1385,75264635363109005894017224),(1386,8486331036855090659496),(1387,13208413754460270772294),(1388,1053962173465280650),(1389,100617260703910),(1390,75264192600716640590938286),(1391,123709823770769),(1392,1044962122311065769),(1393,38689906381259372707414096),(1394,70126220951341723301773506),(1395,12765628835850359627855),(1396,1040455772629418119),(1397,1121530463808970968),(1398,129206576603275),(1399,11812544665),(1400,118209177444398),(1401,8670983141121773379778),(1402,11342651537),(1403,1080992019110232231),(1404,75264487744112721684529319),(1405,616563661100750440629039333570),(1406,12617949337),(1407,136901815623856),(1408,12147990681),(1409,38689205319407381120532512),(1410,15101239504),(1411,63171096878248091099791422),(1412,136904298954965),(1413,11611119761),(1414,1040450275608510671),(1415,1121528814205984976),(1416,1121498023718281262),(1417,1013428677642879170),(1418,1085496168627699916),(1419,136905573990583),(1420,114363102314550),(1421,95667779715118),(1422,15101263953),(1423,4722852923312555245597),(1424,12282364071),(1425,9187573055923462873301),(1426,9187573055923462799573),(1427,16617114724944771795730637837180223498),(1428,124524082331787358938792016),(1429,11812577437),(1430,95668048224302),(1431,12349513885),(1432,123708816728209),(1433,1661898639029403708),(1434,851280396406726710),(1435,12618090912057635045463),(1436,810743601982406702),(1437,1049465169229701254),(1438,16617195862012035674647215093927985158),(1439,72846525446937569775861936),(1440,136127403826747570550662301185919206703114),(1441,100064820248639),(1442,9187564044875917402320),(1443,927841582420713489),(1444,1540347077346394199),(1445,1044962122311327951),(1446,1040455223410811085),(1447,1040428282691272873),(1448,499761),(1449,2332724719933924086383570313297926),(1450,4722888952109574275101),(1451,4722888952109641220156),(1452,1540153),(1453,596757829619391925190934528152),(1454,466993),(1455,8855256889683039871030),(1456,936862534161449014),(1457,12617908281),(1458,4722888952109641220125),(1459,1711438234930348061),(1460,833265998165647414),(1461,11745443879),(1462,1080965077316993168),(1463,133605696028768),(1464,1085496168560664777),(1465,2028466291749552967052931537059858),(1466,2271899778577775247328590166507581),(1467,4722875448457584566301),(1468,269902967976462551764787347462),(1469,2292182186367447838471540521107490),(1470,1507389),(1471,136904768684215),(1472,119861331804371),(1473,12617965721),(1474,1121529363693281496),(1475,38689906390258874508304413),(1476,1666395641519816759),(1477,589385676642052962123636704885187606093834),(1478,936852638154465425),(1479,127008760471591),(1480,316946805790553202896428195902),(1481,130303940485293),(1482,120408268652682),(1483,119861196963930),(1484,123159731847264),(1485,2150183031385254387290908018622474),(1486,931042135440921994812029796393),(1487,114852675774871425656905820),(1488,127008761258150),(1489,8929206035155875692742),(1490,8929264583050610270409),(1491,123160000249952),(1492,1053968768857137286),(1493,1000289707586574404255930925073),(1494,16174776465),(1495,15704907942),(1496,132506990485680),(1497,132505110978665),(1498,12617996333166656872455),(1499,6973652980766648541230),(1500,12618036868861905264719),(1501,851274898848587915),(1502,16174743697),(1503,70126220951343373106135234),(1504,14020102020550418202669),(1505,1013430876129214617),(1506,7933032296885276205190),(1507,120408201117742),(1508,1085491220020101314),(1509,1085495067505197165),(1510,1711489363026477116),(1511,213862662848611),(1512,995414277253963912),(1513,13577380161131920359501),(1514,13577380161131920351309),(1515,1013427025824710702),(1516,8929206035155875668169),(1517,16711549081),(1518,38689611161288901124161565),(1519,106664373076102),(1520,9187568552323835470040),(1521,1121529364297220297),(1522,133602340585518),(1523,30239925518365),(1524,1121529362619441353),(1525,1558304301452582991),(1526,38689906390261073732845630),(1527,1612416766616059942),(1528,8523413684433464967302),(1529,134706416484541),(1530,1121515068766748853),(1531,15975159617400802197542),(1532,9187564044322335940742),(1533,11437499273745688616998),(1534,1008885487811289135),(1535,8929305058264664907793),(1536,117660026224726),(1537,117659959230603),(1538,873799495061913738),(1539,119858981978175),(1540,1121528813870399654),(1541,172627016982570),(1542,1013428677307285661),(1543,120408738308159),(1544,119856029188120),(1545,101716503765055),(1546,9187491979584358441154),(1547,1022436975872401546),(1548,13355960682703672369199),(1549,1089990964712218714),(1552,5050877131128102714185356990939281),(1553,1121517267387433055),(1555,1049465171377447046),(1557,2454461274167221167536227553181730)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2261234,get4 s2261234 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2261234 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x304c60ec18b0355 0x3fc0d44c1384f2 0x3c0058101183f 0xe3454a4c25822e) (w 0x8dc6098b689853 0x6f43d94c1384d6 0x8dc135826d16d2 0xed41d24c139826)) (q (w 0x4cc0d74c2d8866 0xbbc1a888e0985f 0x30ce5d082c69863 0x6a224ec49d098d) (w 0x2a7261ac153029a 0x6b261bc1af02e2 0x205261cc153029a 0x1d1261dc35106ba))) (q (q (w 0x29a261ec76501d6 0xfdc39f4a698b92 0xfdc3a84c3f8efe 0x30c43e24c41906e) (w 0x310e51f854a9863 0x1f1c077835d10fd 0x1d1439187c30f7e 0x9ac549487f8f96)) (q (w 0x5bc05a8b42988b 0x91462281bd034e 0x2422623c0b7047e 0x8c6228b43037a) (w 0x2dc11f8245188e 0x311c1368b10988f 0x164c4fc8c2a9623 0x1b5c37c853d0a7e)))) (q (q (q (w 0xc3c4bc86090c16 0x1f342e483dd13e2 0x1f8c3c287cf0fb2 0x11a237cc7df0362) (w 0x12441bf8c2b8536 0x1d9c37c848d148a 0x1c943ef87d106a6 0xbac5c586b08df3)) (q (w 0x1f5c1fb88e1116e 0x27943e883530df2 0x1f643e685cb027e 0x3a43ef87e30f0a) (w 0x7240d787670e4a 0x30d40d58c070396 0xf402580d5009a 0x87c05a8a111686))) (q (q (w 0x1ecc5888c130e8e 0x1be613580b704da 0x1262588c6671755 0xce25c5c5e50d72) (w 0xc940734bab85de 0x5da623c461091e 0x312e61a8c498096 0x313611f82450015)) (q (w 0x1c92627c06f0e49 0x30c43df4b47968e 0x1c8c3de87b90eca 0x110c22987709863) (w 0x1cbc037880a98a3 0x3156037873698a7 0x1cea62bc56f102d 0x29142344c598ade))))) (q (q (q (q (w 0x172c48f4c5b891a 0x25e262ec38d123f 0x12543ed4c5f8a36 0x318e2d087e298c3) (w 0x319617882eb1515 0x45a633c137035d 0xf742484c698386 0xcde19b850298d7)) (q (w 0x253a615c2991855 0x30ac4ec494f98a2 0x31be122827a98db 0x22dc2bb89ed0dd5) (w 0x3a41ae88cf057a 0x2b3e21f8ace8dd7 0xa7a638c1370359 0x6b2639c37106ee))) (q (q (w 0x16a42504c758046 0xb9457b4c778a2a 0x31e62d085a315ef 0x160c1dd829b15f1) (w 0xa741be4af998f2 0x31ee1a7848486fb 0x139263ec4d30a75 0x139614d8293147e)) (q (w 0x2c0a63fc4e30a8d 0x9142d04c81868e 0xde61bc829e9907 0x321624683bf18b5) (w 0xe7235ec6bd0969 0x13e21cec5d10a32 0x16740ad8c8785ca 0x322e0b385009913)))) (q (q (q (w 0x872646c36b0681 0x9b454b4c8f8472 0x1f8c1f58746952f 0x2cd44858a929923) (w 0xb842d28245047e 0x324e3e7845f053e 0xa6c17088971855 0x2914248848d1926)) (q (w 0x6f460e82789927 0x168c11f8a93192b 0x324c14f83bf14de 0x29be3e78a45091a) (w 0x8240ab818f1525 0x168c2d2827704f6 0x1f5c1f387d30df2 0x9b43d983dd14de))) (q (q (w 0xb8427c4c9384d6 0x30ac21983da992f 0x1a9c4dc443385ae 0xdfc1da80b5161a) (w 0x72459a8433053e 0x9dc13d81c30396 0x1be45228491091a 0x32441fb87d30fae)) (q (w 0x1ecc3a38c930fc6 0x9ac13683dd0f9e 0x9ec10c81a68867 0x72c0e4837e8d4f) (w 0xc04649c04b0d4e 0x2f7a64cc0b71802 0x35a64dca270602 0x326c64980e30872)))))) (q (q (q (q (q (w 0x123452284910166 0xfac3d84c9387ba 0xc040598c9b8e86 0x72c0e4823906fe) (w 0x3264649827904ee 0x29142488433016e 0x5bc3534c9387ba 0x99421c8c2a8d4f)) (q (w 0x1e5264cc23104ee 0x32644ef800f1936 0x327613b827b031e 0x1a9e00781bd0d4d) (w 0x2cc3538c9b11a9 0x2dc5bf8c9d0462 0x12442468c9305c2 0x3012649c43307ba))) (q (q (w 0x45c0078c9d81fe 0x8240c789df193f 0x8e42d1827704f6 0xf941f587529943) (w 0x1d7c1f388429947 0x2dc4144ca59946 0x20741fb874e994f 0x329465380b71953)) (q (w 0xf746498ca1194f 0x8d413d4c938866 0x324c656c1c31957 0xb841e34c938866) (w 0xf1e2488a45091a 0xb8427a85430355 0x32c606a80fe995f 0x32ce6528ca91051)))) (q (q (q (w 0x32d63a683e71011 0x14e265bc1ff0439 0xb6c1644cb98da2 0xf9c3ac42db87b6) (w 0xf9c4204cbb907a 0x2dc3dd4cbd8eba 0x2dfc3e583eb197f 0x2914248829f05c2)) (q (w 0x33063db83dd17ae 0x33043df83e7197d 0x17242198c930e8a 0x168c486443384da) (w 0x2a43eb8a930412 0x6f40e1827707ba 0x9b458d8c1304f6 0xe2486c43304d6))) (q (q (w 0x70c0e48c9385c6 0x1244246827b17a2 0x2c6c65fcc13014e 0x9ac13683dd121a) (w 0x5c40d544338866 0x2c6e0b981aa921b 0x330614c8a8d11b5 0x258c2d083bb167d)) (q (w 0x5440d64b3f8b4a 0x21b2661c15702a3 0x258a436c299061a 0x3c3514cc589de) (w 0x331e122823f189a 0x33261ee85a51965 0x332e07f8a270f21 0x22231ac6350cf5))))) (q (q (q (q (w 0xb041a0467b85ce 0x74c0e78a92999b 0x1f7c1a787d0999f 0x7340e88a9299a3) (w 0x123c1fc88f899a7 0x335e4f8849099ab 0x336651f8c7303ad 0x1f4c66dc3ff13cd)) (q (w 0x1f3c19784751482 0x29c3c34cdd8336 0x18c13280e699bf 0x1ecc0d68c3713be) (w 0xa3c2514c3784da 0xa61e180288947 0x3002670c3d51701 0x8dc5b44c01816e))) (q (q (w 0x328e6518ca896d3 0x2c2160c28b0581 0x2a466f40b1851a 0x278e2e889e29953) (w 0x277232ec5cf0cb9 0x11c459b49dd8ba2 0x1bd623986f4966f 0x32a5ecc2df17b1)) (q (w 0x176463d40cb8336 0x273614289cc98f7 0x2e6a15bc4ab056d 0x17445bb4b9b8506) (w 0x26b62ec89ac96ef 0x2262662c1111989 0x2451648998baa 0x29d62e78a7499bf)))) (q (q (q (w 0x2ed2571c5d115c5 0x17645c84bb588ea 0x2e762ea8b9c9723 0xaf25bdc4a916f5) (w 0x129c4f642bd8bb2 0x233e2e988ce93db 0x492455c4a91155 0x129c26c412581ee)) (q (w 0x21fe0cd887e89b3 0x9f2594c5d51651 0x45c3c5427d84da 0x2f562e88bd48f17) (w 0x31ea1ccc46d0731 0x17545cf4c7b88de 0x11be2378b90973f 0x2f723d7c4730f5d))) (q (q (w 0x11c41e64b918ba6 0x13421b830c879b 0x197422a8b7a886f 0x299449044718ece) (w 0x1f543ee8c3913ba 0x248612c85ab0b52 0x6ac2d489ab1891 0x2482532c1cb04f2)) (q (w 0x9ec13c81ad0046 0x16a43ee89e30362 0x9b43d98a650fbe 0x248638086d104d6) (w 0x1f3412c826508e1 0x2e2238c1ef0f0a 0x9ec0d68c130046 0x72c532c27b0df2))))))) (q (q (q (q (q (q (w 0x297652e81a697bb 0x1f8c26d84dd08e1 0x134413b82090b42 0x4dc01284cc88e3) (w 0x134c3ed86f90172 0x11c4609823f0fc6 0x14fc29e8c4509a2 0x29940d881bd0386)) (q (w 0x24843f08bdd0fbe 0x9ac13687b30b92 0x188a238c7010da2 0x26c2ff829109be) (w 0x29a406e8091075a 0x1f643c287cd0866 0x31140f781cb0fbe 0x1c9407681bd0386))) (q (q (w 0x9ac13687b30392 0x2446078c068123 0x1aac30a86d70a7e 0x148428f84870d62) (w 0x233c0768b9108a6 0x9dc12c8b350ece 0x172c2e480bb1826 0x72439281b10866)) (q (w 0x1ecc0e181cb0fbe 0x318a048c26b04da 0x2cd410487670dd6 0x1f342e4825904e2) (w 0x31140f787d90f0a 0x6c43a381bd0386 0x72439285cb0866 0x9b43d981cb0fbe)))) (q (q (q (w 0x22ac2c9409b84d6 0x8fc3f184db09ba 0x134404d8277043e 0x1aa436b88770a7e) (w 0x3bc45b82bd0d56 0x1f7c62280910e8e 0x72c0de81c30e4a 0x172c2e481b10392)) (q (w 0x1f3413687b30866 0x1ecc532826b0f0a 0x9ac3eb826b04da 0x244c187837e8123) (w 0x10fc04c89d9091e 0x20c06f80db005e 0x26e07485f90c2a 0x26c36e85210a79))) (q (q (w 0x17242ef805104ba 0x6c43ec87850f9a 0x72c3ef81c90e4a 0x6f40e18c4503de) (w 0x9ac13687b3065e 0x253413b409b8122 0x1f8c148c23f04bb 0x1bec29f89f909a2)) (q (w 0x6c421985c90dba 0x70c62281cb0fbe 0x9ac13687b3037a 0x1f4c2008a6e89bf) (w 0x1b6c31382a30bff 0x1f8c04c85111226 0x29fc05e80550292 0x17e430680830186))))) (q (q (q (q (w 0x176c04d802d09be 0x1e143e684330b92 0x72c3ef81b10fb2 0x3a4034806d0122) (w 0x9b43d981c90e4a 0x183405e409b84d6 0x1c94219802d09be 0x9ac13687b30392)) (q (w 0x87c5be80da805b 0x185405e80bf00f2 0x8ba26fc0e90c1a 0x115432785c31156) (w 0x9642908b7b0c3e 0x1f342e4821f04ee 0x72c3ef87d90f0a 0x6f40e18c4503de))) (q (q (w 0x8be135826d0f66 0x1814308826101b5 0xbc03c822f017e 0x1c9426f870d01d2) (w 0x9ac13687b30392 0xe24333402f8866 0x1f4c3f183cf09b6 0x10cc2e586f9047e)) (q (w 0x72c3ef87d90f9a 0x1ecc0de81c3188a 0x19aa03cc26b04da 0x113422a82fb05a2) (w 0x9dc12c80dd13c6 0x4242f2867700f2 0x20c02a80530bbe 0x182430285f70c22)))) (q (q (q (w 0x14f429f802f017a 0x25401684df0dba 0x172c2e480e90136 0x1f643c287cd0866) (w 0x6c423889010cfa 0x72c3ef81c90e4a 0x6f40e18c4503de 0xb6135826d0f66)) (q (w 0x2cdc54e85a90fc1 0x1f5405a80230fa6 0x10cc0698a1101a2 0xbe135826d0f66) (w 0x2404017802d0ecd 0xb6135874708e2 0x300c0118b9501ad 0x9dc1e182650172))) (q (q (w 0x70c622823f0bfe 0x9ac13687b3037a 0x28422f8c36805f 0x2a7418188f901ae) (w 0xa8401183450686 0xf4405c8c03148e 0x72421985cb0786 0x289c0de81c3188a)) (q (w 0xbc135826d0f66 0x2d45e28b42805f 0xb43e8802f0fa6 0x2404135826d0f66) (w 0x10aa016c09108e2 0xe3c22687d116e6 0xa843ea83af070a 0x32a41e783d1181e)))))) (q (q (q (q (q (w 0x100c13287d30ece 0xb46098cbf04ee 0x172c0de81c3188a 0x1e1413687b30866) (w 0x1a5c480826b0fb2 0x1ecc532809108e2 0x30a2016c26b04da 0x35a017c4330b92)) (q (w 0x257c13a40538012 0x13c289899280f3 0xd1c1a081ad035e 0x7240e58b5e809f) (w 0x13c3e8808394ca 0xb4135826d0f66 0x1ecc041802c809f 0x2d82041c26b04da))) (q (q (w 0x20c3e88343004e 0xb41a3826b009e 0x65c6128b38805b 0x9e451482350a92) (w 0xd1c016826d04f6 0x172c2e486ac809f 0x1c7c1a8876c8107 0x26e4fa8b168123)) (q (w 0x3092050c2990a5d 0x6aa05ec1ad0256 0xaac25c40db82ee 0x9ae28981aa845f) (w 0xb417dcb210359 0x8e42ca87ca8713 0x8c459c4471843e 0x13442a344df846a)))) (q (q (q (w 0x1aa443b85950bef 0x65c61e87cb090e 0x87c609823909be 0x172c2e4827b04f2) (w 0x9b4027802d0866 0x137a027c26d0f7e 0x17e613d827904ce 0x4452384691791)) (q (w 0x2cc502823911fa 0x2f5c13d80a915e2 0x17241c485f9009e 0x2512027c02d04da) (w 0x13da2ffc1350256 0x26ac13440a18142 0x182611c827a8c0b 0xb2311c13518f1))) (q (q (w 0x111401746278c12 0x1efc3e487bb0f7a 0x3fa017c26d0eca 0x1aae0078677822e) (w 0x128a356c5cb1255 0x2e8427c46db8a1e 0x193c11646eb898e 0x10fc566464f8c3e)) (q (w 0x2486160848e91fb 0x172c130856f119d 0xdfc245492b8866 0x299614d829d076a) (w 0x32a534cbe50f91 0x13e1c4826d009e 0x276421f85e7178d 0x964523890318da))))) (q (q (q (q (w 0x9e42fc8c130df2 0x10cc2e4804f04f6 0x189c1c487cb005a 0x2df2027cac904da) (w 0x9b40654389843e 0x32a2fcc4770a66 0x1402313c4770a66 0x2e7c12785df179e)) (q (w 0x1b0c48785c51182 0x14644f186d10da6 0x1e0402781b10b92 0x25b2127c26d0f82) (w 0x1ef42c9824d071a 0x1f242d6856f0bce 0x1f2c10f84330b52 0x240c4ec843f0f76))) (q (q (w 0x8e460986f9148e 0x93613685c9005a 0xd4c2488a150f71 0x9343e2824f068e) (w 0x276421f87cb095a 0x304c37c8a471206 0x9b42e4802d0472 0x1c8c11c87cb09ba)) (q (w 0x5ec0c781cd04ee 0x17e43df802d009e 0x4c45db424d84da 0xb642d584cd18da) (w 0x124426f8277007e 0xb644f3424f868e 0x4425184c50b5e 0x123c12780b31286)))) (q (q (q (w 0x1b5c29e83470922 0x1f1428c89dd0e12 0x9642e4804f0362 0x9b401684df04ee) (w 0xe3457887ba849f 0x250e13685cb0852 0x1f2c32e87010d2e 0x2fcc2d685a10f7a)) (q (w 0x2f5c12785a90f92 0x137c13b82590b92 0x267a127c26d005a 0x3364089896d8296) (w 0x276401f8903052a 0x137c127843f091e 0x17e43df8bd7049a 0xb4136804f0b92))) (q (q (w 0x16b4234424d89a2 0x291c51f8bc9162a 0x2bc450280a90022 0x9dc10482650b42) (w 0x137c26885c917ae 0x73c0e98b39005a 0x9b4027824d0f8e 0x183462f87c493cf)) (q (w 0x20c3e486b10b52 0xf43a2858b0906 0x114c46780ed1256 0x1d943e58a050152) (w 0x96410482650b42 0x10cc2e585c904ee 0x13443da87c10f02 0xb426f81d50e46)))))))) (q (q (q (q (q (q (q (w 0x1f1c0e781d31672 0x279c3df804f049a 0x3b4453408384da 0x1c8c21985cb0b92) (w 0x936136804f03aa 0x16b43e48c5d0f79 0x124421f8b5b0b52 0x1eec0088a3f1792)) (q (w 0x2f5c5788a050152 0x10cc2e4824d0f7e 0x337a126c02d04da 0x93c17287b58092) (w 0x10fc50280a9049f 0x189c3df8491091e 0x1f1c0eb853f068e 0x17240898115049a))) (q (q (w 0xb4136804f0362 0x93636886a50106 0x189e02788e904ed 0xb421985c908e1) (w 0x934313447184da 0x1d9404186ef08e2 0x17e43e3424d84da 0x2dc01745f984da)) (q (w 0x8742618344805f 0x16a40f4856b1862 0x172454a83830c4e 0x75439180ed0866) (w 0x1a5c2e5842b05d2 0x17e422987bd049a 0x13c01687650f7e 0xb4076802f04da)))) (q (q (q (w 0x9842e588cf0ada 0x1efc2fc81d50e46 0x10cc136804f0eca 0x1f1627185a0805f) (w 0x16ac3e4892b0f96 0x984467856d005e 0x75439184330b96 0x13c3b287bf0bf2)) (q (w 0x250c3de402f84da 0x2d6c2d485ad0f92 0x2a4578824d0d2e 0x3364247843f0922) (w 0x13c0168a050022 0x44c08a85c917ae 0x936136802f0c4e 0x9343e3824f03ad))) (q (q (w 0x3364248848f087e 0x2f5c50280a90022 0x189c0898115005e 0xb4136804f0b92) (w 0x19c421a8c16805f 0x123c16c83af067a 0x291c1a389030922 0x14443df853f0f72)) (q (w 0x1c8c3e385f90dae 0x11c40e681cf0dee 0x304c11c84df0df2 0x13c0d885c9005e) (w 0x2cb41368083005a 0x7f44cb402f84da 0x2cbc017808384ee 0x73c26f81d31672))))) (q (q (q (q (w 0x936136802d009e 0x20e1188b2f0105 0xc5415882a71515 0x2a5415e88e10c52) (w 0x172c2e4835d088a 0x1e0402781b10866 0x9b401787c30f82 0x1efc636803e849f)) (q (w 0x1eec3a280e9049e 0x301457880a9007a 0x7440a58723133e 0x20c3de87c70f6e) (w 0xb4027802f049a 0x2ce201fc26d0eca 0xbc041803f149a 0xfe136802d009e))) (q (q (w 0x52c127c0d11809 0x9dc0c78b39054f 0xbc04187b7007e 0xfe136802d009e) (w 0x124416c82b90855 0x144421f83470f72 0x1a5c36b89d90a7e 0x291c37786f71206)) (q (w 0x134c391887f08e2 0x137c37c87cb039a 0xfc10f8c130472 0x6c401685cb0b92) (w 0x1f1c01787c3009e 0xfe13687bd049a 0xac6136824d0195 0x20c59c82a704d1)))) (q (q (q (w 0x20e13b818f0f6e 0x9842f388c514d1 0x276421f845d0eca 0x1be452387cb1206) (w 0x20c10f8c130472 0x9343e3803f0562 0x6c401684330b92 0x9b401787c3009e)) (q (w 0x301409980fe805f 0x20e0598bde807f 0x7243958a271402 0x13c016835d069e) (w 0x20a099c347005e 0x2cc009424d944e 0x934059879084db 0xbc016826d06a6))) (q (q (w 0x936017804f0392 0x9dc27a894d0835 0xee40e182311932 0x2a402589390d4e) (w 0xb4248848f016e 0x9340e183470a66 0x2032136c04f005e 0x9b439883531402)) (q (w 0xbc027824d0392 0x2032099c133068e 0x1972126c73106a6 0x2834251426d84c2) (w 0xac60f4821c854f 0x7a42bf86230439 0x11c656586d48573 0x137e42984d310c1)))))) (q (q (q (q (q (w 0x179e42784d310b5 0x277c2fcc00f17bd 0x189e0de81c3022e 0x6c421985c910f5) (w 0x14fa314c133009e 0x6c421985c908e2 0x19a2238c133009e 0x70c0de89df001e)) (q (w 0x10cc2e489548d4f 0x1be6099804f0362 0x1ec2391c2310d4d 0x8e43b2c00b001e) (w 0x1e060a981bd0462 0xb23dbcc33099d 0x1efe017804f0f02 0x24e23e0ca27007d))) (q (q (w 0x343d847c38096 0x123c3ce47c7807e 0x277421f845310f7 0x1b4c1bf890f04c2) (w 0x1f042d686a313c6 0x72409985330362 0x2cbc33a82950526 0x35401f800d022e)) (q (w 0xbc0de81c30f7e 0x21ea43fc02d009e 0xe3448f843f088a 0x2cbc33786751802) (w 0x45c3cc837f0572 0x341498295144e 0xb421987c7007e 0x6f40e487bf0a66)))) (q (q (q (w 0x21fc027802f0386 0x13d434582768573 0xae40de800f04ba 0x14cc3df804f0386) (w 0x253212ec02d005e 0x974650827705ca 0x6f43df802d001e 0xae4027802f0386)) (q (w 0x1f1e2d486b284bb 0xe0c1c688610ad6 0x8240fe844d123e 0x2cbc13b877f0d16) (w 0x21fc41b87bf0866 0x3c01680b71052 0x70c15c81bd04ba 0x205a12ec04f005e))) (q (q (w 0x124c2a8856b075e 0x2cc15584b71996 0x1aec016821b0232 0xf4415083cf0706) (w 0x10cc2e586d11202 0xae612e84710ada 0xa8c2268b7b0b89 0x96406a8811105e)) (q (w 0x2cbc13b83af0eee 0x19a43d089f90c4e 0xeb40fc82b90eae 0x9742e484710df2) (w 0x13c09a80b30152 0x243c0168219005e 0xa1436a88770da6 0x24041e882a1079e))))) (q (q (q (q (w 0xae621985cb0da2 0x11c62e188ab0b89 0x96406a882f089a 0x189c59782770eee) (w 0x136c26e86690f42 0xf3c14282b909a6 0x1b443698901121e 0x97421985cb0b92)) (q (w 0xbc02781350166 0x22aa15cc02d0432 0x1e843fb84dd09b6 0xc24417455189a6) (w 0x27b4427838518ee 0x1e843fb851713c6 0x170a184c1ef09a6 0x35441789ed0892))) (q (q (w 0x2cbc13b877704b2 0xc241e7868d121e 0x1e8431381ef0aa2 0x14f426986690fee) (w 0x172c2e482b90a7e 0x97409981b10866 0x13c0d281350166 0xae60168219005e)) (q (w 0xa94184c8ab14c5 0x96406a88091036 0x2cbc13b83af0ede 0x1aec48789410542) (w 0x1be436886d30456 0x208431484d30a7e 0x23543a787930fd2 0x4d410c82b90f2a)))) (q (q (q (w 0x4cc0d885c90232 0x2dc05980a904ba 0xbc0e181bd005a 0x15bc4134133809e) (w 0x1126517821c8573 0xb412e86f9043e 0x282c01f45518266 0x70c0de8551022e)) (q (w 0x1be410f804f005e 0x1546099802d04ba 0x70c0de8a2f001d 0x4cc0278723043a) (w 0xb401780b30cd2 0x154612e855109a6 0x283411882b10945 0x15443758105001e))) (q (q (w 0x2cc0de81c30266 0xb4299825d0b0e 0x277a099c02f009e 0x72c339803f0462) (w 0x4d449f87c3007f 0xac6177850484bb 0xbc027825d0059 0xcac58a425d8266)) (q (w 0x8c43e0432b8a8a 0xb4027802f0c4e 0x13405b85dc8aa3 0xb412e85510012) (w 0xfc00686728aa3 0x13c01781cb005a 0xc544bc403f8266 0x170c2e2842b0b16))))))) (q (q (q (q (q (q (w 0x824311885f089a 0x2474487827704b2 0x1ab434a868d0c1a 0x1d6c41282ab07a2) (w 0x1dec08c80a9016e 0x34411881af1066 0xf4007804b01aa 0x21442a88815007e)) (q (w 0x1ce43d487ff1092 0x7240e581bd0386 0x10cc2e585c904ba 0x4cc017804f005a) (w 0xbe1188276805b 0x27c201fc38d0aa9 0xd6c5bd404f88c2 0x1ec42b789c48267))) (q (q (w 0x41212ec00b001e 0x205a18ac00b001e 0x2172219c73b06a6 0x113441b45518ade) (w 0x113441a46298efe 0x15bc3f146ad8efa 0x1f4a37cc7e10dab 0x134c2c847bf9922)) (q (w 0x25404b80508f87 0x278a028c0df01ba 0x21ee4ee8095930a 0x278a43fc3470115) (w 0xfac59b48cf94da 0xb8416f85a491c3 0x286050896291d3 0x2262480c1350439)))) (q (q (q (w 0x1c4432e490387d6 0xda42a5491f8b9e 0x24be4978b7e9257 0x70c5a7494389de) (w 0x168447185a492ab 0x261612284eb11c7 0x9ec246815517a1 0x279e1a3887a82ab)) (q (w 0x27e613d84910362 0xc52502c1e10421 0x282e2d08c83047e 0xffc517c2c10681) (w 0x29362448a4314c2 0x1d3c23a83430e99 0xed45868a6094c7 0x1d2c47c88ef10d2))) (q (q (w 0x29b64918a698336 0x298422c845b0dc9 0x66c3a58a6914da 0x29a6248819a8dcb) (w 0xa7c53482d914c5 0x66c22d874b08b2 0x298c4f8842e94c7 0x1d2c22c845b053e)) (q (w 0x1004248442f8336 0x66c526849094c7 0x16a43ae442f885e 0x98443d865d0eb2) (w 0x171c29f86d3121e 0x8c0258cca8da7 0x6dc3a281ab035a 0x1d7c26986d30362))))) (q (q (q (q (w 0x1c745308ad30e7e 0x23bc3ad83bf08be 0xd941b488f906d6 0x1b943ab842f068e) (w 0x66c21f874b065e 0x2d406a8742885f 0x1d3423a8a430e9e 0x2d43a1442f885e)) (q (w 0x2c00787428da7 0x3c00586a28dcb 0x29860058100949b 0x29b6007800b0f21) (w 0x29be40881230fa1 0x204a54ac06f0f21 0xb40574acb8682 0x155c37081a2959b))) (q (q (w 0x29b403780128dc3 0x2652578c00f0016 0x74c6374995805a 0x2cb627187209643) (w 0x25fe006897f1581 0x2ce639d806f102d 0x1e725a1c1670fb9 0x4a5a7c00f0016)) (q (w 0x1c725adc67501da 0x18a5afc0ed01d6 0x22325b9c0e70092 0xb45fd4b7d8bae) (w 0x2e5600780129723 0x2e861fb85d70901 0x2ede007800b0cd1 0x17325e2c1d915a9)))) (q (q (q (w 0xdb42a54bc797ee 0xb5c16f8862979f 0xb42e8871690c7 0x283e0168a0e97bb) (w 0x8525f2c3bb117d 0x13ac27f4bf383be 0x26fe1c689be97ef 0x19342c884b11721)) (q (w 0xb42f785cd0dde 0x168c1e385a497f7 0x48c4274c07882a 0x305e28c8c8a981f) (w 0x9e2614c1c904f1 0xaec1a14c31839a 0xd4c3fa42bb91f2 0x1d8c2154c338ba2))) (q (q (w 0x30de08c86ea8ec7 0x235261ec44f0ccd 0xd545e94c4581a2 0x1144227866a97a7) (w 0x30f62288c3c9893 0x31762b785791715 0x4a2574c13715d1 0x1792094c1a3002e)) (q (w 0x170262fc2250442 0x2e22631c53b0b16 0x1212641c8270572 0x14022dec53d0b7a) (w 0x110c2424c918d8e 0x328601685ee9933 0x149a65fc4150b45 0x6344b145278c42)))))) (q (q (q (q (q (w 0x32445ee4ccb98fe 0xdec2a44ce38a32 0x15c62b885cc99cb 0x31ca673c36b0921) (w 0x1244674c48d08be 0x33b65988a8d19d7 0x26e4004802715b1 0xd445814ad9835e)) (q (w 0x23fa677c76f08a6 0x46410a48ff814e 0x171427e842a99e3 0x33ce5918a3e89fb) (w 0x1e5267ac2670f29 0x9e413d82670486 0x4b40d64cf79602 0x29ee1af8a7a99f3))) (q (q (w 0x2094396835d10f5 0x33ee0d881cb0392 0x9e45148c6f19e9 0x70c0de879499fb) (w 0x16f267bccf71602 0x22bc1ae86d711ae 0xb40cd881d17ba 0x99467a45bd8ba2)) (q (w 0x9e413d8c3919eb 0xd742298b0299ff 0x2022680c19b103a 0x123c24888cd145e) (w 0x33ec1a38353103a 0x206c411844d10f6 0x1dbc13085ab0b52 0x72c41281b11602)))) (q (q (q (w 0x6f43ca81c90e5a 0x32cc5be4cfb8386 0x2df640e819b1052 0x31b4203830101ad) (w 0x15fc11f85a28603 0xaf45be83dd1a07 0xaf60cd881d06ba 0x2e4682c0231539)) (q (w 0x279a684c0d11a0f 0xbbc404834104c2 0xc042268b1f05d2 0x146415e8d090ede) (w 0x16ac2d4881b1046 0x1cb40d8802d19f6 0x70c0de87950392 0xaf60e588250ba2))) (q (q (w 0x279e2e8835d1931 0x2cba64cc5d11a01 0x1dbc5be8cfb847e 0x2df640e8c9906ba) (w 0x22c414f82bb080d 0x34c5b980b908be 0x87c11f8203148e 0x1f4c3f58cf5165e)) (q (w 0x17445074d018f2a 0x2b1c226881a9a17 0x20a440487010cba 0x94c60388ff0ca6) (w 0x1dbc1308c99141e 0xb43f58b01047a 0x98468548ff8ba2 0x300c6834ac78ede))))) (q (q (q (q (w 0x340456383010b5a 0x209c0f088ff16fa 0x1cb43ca85d1057a 0x70c0e481bd104a) (w 0xaf63e9802d0396 0x1812180ccb314ed 0x23fe13c8a2919fe 0x12c5b542bd857a)) (q (w 0x98405388d5122e 0x2072563cb010ede 0x3a4077876f1a02 0x20225bec72d0e9e) (w 0xd4c546848f0d92 0x207443d89f9068e 0x1dbc13080ed089a 0x6c43f58b01047a))) (q (q (w 0x6f43ca81c90e5a 0x206c0e588250386 0x34243b746c99046 0x16a4364874f01d2) (w 0x72439682bd0b56 0x7845638b7c8d93 0x1e542e886c9104e 0x70c0e481bd104a)) (q (w 0xaf43e9802d0396 0x31cc24842bd91fe 0x21ee1af8a8c8d93 0x6a247fccb31111) (w 0x10a24fcc15d0232 0x13b46214ac7888a 0x33fe5848bc896fb 0x39a47fc19b11fd)))) (q (q (q (w 0x123c0cd4d01877a 0x26ee01689ba9a0f 0x1234247840d18e5 0x342e0f08a0e9a13) (w 0x209a686cc0301ad 0x30e413d4d0f9a16 0x344e61c824a9a23 0x2c0a68ac23f04ed)) (q (w 0x11145814d1786ba 0x34543ca4d19805a 0x249c5918c429a37 0x2c8e41087eb104a) (w 0xb468ec1230425 0x2524193829e9a3f 0x12646454d218a92 0x124c2b68b889a47))) (q (q (w 0x16a456e859f104e 0x1f4c3f584e3155a 0x2e26016825495bb 0x83a5e7c1d5179d) (w 0x28ca107c2250236 0x57c0b281210236 0x349e49083409a4b 0x46c54880451465)) (q (w 0x34c0d1881b0242 0x97c13c876f0362 0x95c12a825904c2 0x1a7c3c9881f0fd2) (w 0x18fc55188e5115e 0x20742e9819b0b9a 0x16a44114d29805a 0x34a4696c1671a57))))))))) (q (q (q (q (q (q (q (q (w 0x34a615e87bb0fa6 0x87c31b8bfb092d 0x96412d82770bbe 0x2ac44dd816702be) (w 0x25f43268c83041e 0x78455185cd11ca 0x20a469488270572 0x1f4c0168793103e)) (q (w 0x174c0cd82bd0f76 0x33d468d420f903a 0x2fee67e81d3039e 0x73451980670e59) (w 0x68c3ca81210236 0x9dc0d8823f048a 0x98412f876f19fa 0x1fa4558825504b2))) (q (q (w 0x2a8c4728793103e 0x33f601685cd0c7e 0x74c0e78a0b0e41 0x145c412892718fe) (w 0x170c2e289dd0ada 0x1a5c54847219042 0xb40b389729a37 0x174c0cd8a0e92e7)) (q (w 0x34be41381e1103a 0x73439680ef0b79 0x91c12287950e9e 0x9dc41281b1047e) (w 0x9843b78bfb04f2 0x83c6948d2f04b2 0x952107c7d3103a 0xb455188e51a5a)))) (q (q (q (w 0xaf43dd88290b9e 0x6c447b827a8b7b 0x34a609188f78346 0x1c044ca84230b89) (w 0xb40b382550ca6 0xda469388d08847 0x108c28c882509ca 0x16ac411881b080e)) (q (w 0x237469488210847 0x95432c86570c7a 0x16f42d4882302ce 0x1eec10787d3005a) (w 0x16f641485cf057a 0x126451980450a09 0x46c2ef86370422 0x19340d181230242))) (q (q (w 0x2a8c2e686c50c7e 0x325a4cac167005a 0x944ac84cd06d2 0x16ac20380d111aa) (w 0x191c08c81231042 0x16a44118167132a 0x9dc3b781b102a6 0x97c12d8b5904f2)) (q (w 0x173c2de825904c2 0x1e4c40f87e91052 0x153c10787d3005a 0x9522dec2bd0f76) (w 0xb432a425591ca 0x23dc12a86448c8f 0x191c12ac167005a 0x48c2d4882302ce))))) (q (q (q (q (w 0x131c2ae8a0a8cab 0x20945918927039e 0x95408c8cfd0ba2 0x16a441181670c8e) (w 0x124212ac6551042 0x118447c864793ea 0x171c21148f788be 0x195441085a904aa)) (q (w 0x1fa44ca8d2a84ab 0x17442a78793103e 0x195647b8c228847 0x108c2d58995880e) (w 0x6c410f8bfb104a 0x96c13c82770ede 0x95412c826104be 0x6dc4f142558fd6))) (q (q (w 0xdbc1b888250e5a 0x123424789f5068e 0x1b5c3808721087e 0x1eec3f586590ca6) (w 0x124423089f48847 0x9542de4721891e 0x83c15e87bb0fa6 0x784091891684ab)) (q (w 0x343a2dec7d3104e 0x16b440d4a0b8b9e 0x1c042ac865d0842 0x26ec32b86530dc6) (w 0x108641381e11046 0x28fc2c9840d1369 0x1234247882507ba 0x19742e0843f0a32)))) (q (q (q (w 0x195c32988770e02 0xb43f5816704a2 0x282a2acc5cf03c2 0x1f4c41385590842) (w 0x2092210c8290572 0x101c1ee84d311a2 0x173406985930b22 0x2e44321864d0dde)) (q (w 0x20922acc02d0246 0x179422f84dd147e 0xf7435c848d0922 0x164c2c88167092e) (w 0x25f437782571906 0x2e44322864311ca 0xb43f58793103e 0x156412d825f03c2))) (q (q (w 0x9645ac82610ede 0x95e41385cf0572 0x209c0f0802d1161 0x268424b46438b9e) (w 0x179435c86431302 0x1dbc2ac82570236 0x98412f825b16b2 0x173c15c842104b2)) (q (w 0x7843c9881f1052 0x16f212bc7d3104e 0x108615e87bb04aa 0xe4c2f0803d01ad) (w 0x42435c84970ab6 0x20942ba85210bca 0x1c0456e85c50b86 0x2b0c32b86530dc6)))))) (q (q (q (q (q (w 0x308c21f88f70ede 0x16b440d8d0b080e 0x1e4c40f87e91046 0x4840f0802d0fd6) (w 0x108441087030236 0x83c12a882704ae 0xe4e15e87bb0fa6 0xe4c0b3842304a1)) (q (w 0x1f4c41381e1005a 0x83c12a82570842 0x12321c9c2bd0f76 0x131c2518aad170a) (w 0xe4c2e88825124e 0x108441087030232 0x95c3e988270fd6 0xaf410787bb04aa))) (q (q (w 0x1bc32a88088727 0x1fac5c8864d0b9a 0x16e429e4421805a 0x17bc37186d10aae) (w 0x16b44ca85d10e2a 0x1c841a38823092e 0x34c2d744238fd6 0x177c31b842309f6)) (q (w 0x1cb421081230236 0x1e5441281cd0ba2 0x87c11f824517f6 0x9e413b876f0362) (w 0x964130825f04b6 0x209c0f082570726 0x1e4c40f820f04aa 0xaf43dd87d3005a)))) (q (q (q (w 0x956016895a841f 0x42424b85730aad 0xb455842578d6e 0xe4e1bd848e857b) (w 0x208a210c3b91a41 0x2454129442392e6 0x15ce1238cbe8ab3 0x15aa1b9c37306f1)) (q (w 0x59c128437999c2 0x16f624a8ce28b73 0x2be2321cbc512e5 0x6a2329cc7903fe) (w 0x12542ad45ff8bfe 0x1eee26988a48cab 0x8722b8c02d0ae1 0xe5a452c1fd0402))) (q (q (w 0x13c414f43978d12 0x1a2617789bc89e3 0x33a247bc12b133d 0x2456598872113ea) (w 0x123c1b889f50919 0x117c51f8720924f 0x31e063808892b7 0x151a4c0c3771199)) (q (w 0x30c43ca4995967e 0x83c118823519ea 0x9ec0e88cf49343 0x2b524d0c9a104ee) (w 0x26d611c84e30396 0x20da4dec38d1315 0xd4440c4a0b8886 0x2ac6241848507ca))))) (q (q (q (q (w 0x2b76140828507a5 0x4640ce81ad015d 0x110c2e1419d8362 0x2cfe0df81aa9647) (w 0x31fa4d1c2ab1345 0x1cf25acc197031e 0x2ac6558848307ca 0x114c3bf809106cd)) (q (w 0xd3c39c43679562 0x29b2558cc3b0e56 0xf9442f4bc58556 0x2fee242848306ba) (w 0x20fa61dc4eb169d 0xd444054c838ba2 0x338624184870886 0x1cea5abc44316ad))) (q (q (w 0x3c5304cfd80de 0xd3c4464a61822e 0x3c07f821c9a1f 0x110c3974d218016) (w 0x1fb43d787fa9a53 0x1bc3b64d2b850a 0x267a697c71f1a5b 0x129c2c74d318262)) (q (w 0x138c2d24d338956 0x170c18b8b749a6b 0xa242624b758b7e 0xc442154d37851e) (w 0x11045518b03123a 0x2e560058b948883 0x348269cc039019d 0x267442d4d218f16)))) (q (q (q (w 0x341448bf0933b 0x27b429f4d3b851e 0x10ac5a984289a7b 0x8be091822e96a7) (w 0x205269fc2ab0975 0x168a6a0c8130a32 0x2c33a4d438412 0x2c3394d45801e)) (q (w 0xe342ad4d47801e 0x1fb44494d4983c2 0x27526a5c82d0f2e 0x34435149d5868e) (w 0x151c0cb89629a9b 0x354622188309a9f 0x198a6a9c57f0b41 0x65c2a34663870e))) (q (q (w 0x239e47385be9aab 0x1cb26abc18914c1 0x1bc39a4cef99de 0x216c357877e9ab3) (w 0x1fc19a872a9ab7 0x357e0b388569abb 0x3482677ccef1011 0x4540eb4d21822e)) (q (w 0x8c43b24d618226 0x9e413b81cd03a2 0x3c00587989ac7 0x359e15588509acb) (w 0x35a63a683f71031 0xd4439e83f70e39 0x35ae24184851ad2 0x2d7c39f80ef0e3d))))))) (q (q (q (q (q (q (w 0x1b940758d4496bf 0x11dc4a78a769adb 0x35c6229877e9adf 0x35aa6b9c4530ef5) (w 0x7546a34d758886 0x7446374d77839a 0x35ee4a783009af3 0x1db246cc23511b1)) (q (w 0x1d426bec74d01d6 0x34a40778d7f8886 0x360e53a89c49b03 0x36163ad80eb0ef5) (w 0x267a6c3cd7d08de 0x10ac6294d89914a 0x36366a085c49b17 0x363e41482b90b85))) (q (q (w 0x36463bc8b2b1499 0x21dc55385350b1d 0x31046704d938e2a 0x31066b58d751a52) (w 0xf562af83d5162d 0x33862d084bf0ad5 0x34a61ed85970989 0x34a41eb84c116fd)) (q (w 0xf546478ce10aba 0x86c1eb84ce87ab 0xf542b48561162e 0x73c6aa827487ab) (w 0x9dc13286aa8abb 0x14344f24561949e 0x35d66c187648a1b 0x1cea5ddc2671775)))) (q (q (q (w 0x21726c1c81706a2 0x16f442f4d9594ea 0x218442a885b133a 0x34c60898d308b7b) (w 0x1ce439d85191831 0x365442f4c198e6e 0x1ce462c88809b2b 0x34c26cbc73d1122)) (q (w 0x44c4a14d99846a 0x2c07f4943846a 0x1bf26cdc00f022e 0x134c37e4d9d89a2) (w 0x3686145889e9b3f 0x20426d1c2bf13ca 0x8e41ea4da589a6 0x17bc2db8cb887ab))) (q (q (w 0xd3c269889908de 0x74c27389629973 0x364c24044e78222 0x351a6c9c8af11ae) (w 0x29326d3cb0104ce 0x29aa6d4cb0104ce 0x75a6d5c02507ae 0x2eec1394dad8326)) (q (w 0x2f1c2498c369777 0xd1261bc16719c6 0x247c3be4da19b42 0x8241594daf8efe) (w 0x36ce13e85cc9b63 0x146412b4db582ce 0x8b408388c103ba 0x136c26e8c3d0ca2))))) (q (q (q (q (w 0x1bbc380897d0b1e 0x29d42f78aa31b26 0x1d6c3ae875f0ade 0x41e3aa87410e92) (w 0x2dfa116cd3d0a79 0x82457f465189c6 0x345c39e4d3d9ac2 0x293268bc85f1ae2)) (q (w 0x2be44cf4d939b6a 0x26be26989ae9b6b 0x25b65b6896d04f5 0x1cda6dbc1ed15a9) (w 0x25cc4274db992e6 0x36f64b9885a9b77 0x217442b855102d1 0x1bce0db86f282d3))) (q (q (w 0x131a6dfc519154d 0x33ba6e0c13102ae 0xd9e2f786a506ce 0x22346cb835d1ae5) (w 0x33be2f786ef14ee 0x1cb44128c990edd 0x161c23b8cef07ca 0x35ce02480869933)) (q (w 0x96413381b11b25 0x2cbc13b827b1b27 0x10626cbc5a909ce 0x1f141ea8b710afa) (w 0x35ea1eac5a90ca2 0x365c5af8dc388ee 0x11dc1ea80b70b56 0x190c52643d5805a)))) (q (q (q (w 0x9ec12c826703a6 0x190e0cc8b2f04ee 0x1cd46cbc06f1021 0x15244a78c809b8b) (w 0x73c57f81970b56 0x7a45af84770f16 0x6642d48643132e 0x2dc6e14c8187aa)) (q (w 0x190c5af8c810b56 0x2662640c5a907aa 0xb464049998222 0x190c4cb81e91332) (w 0xf560cc85a907aa 0x2cbc13b8267193d 0x271c283870e8c87 0x2dc20c88e905b2))) (q (q (w 0x141e32887c50776 0x209c3b785531035 0x141c2d68d7a9333 0x190c5af80b708ee) (w 0xb41ea80b31b32 0x9ec0168d928a0f 0x1062321cb2f04ee 0x1c3c5b883bb07ae)) (q (w 0x194625186510f8a 0xd0414583051939 0xd9c4468347060b 0x190c5af80b31966) (w 0x141c3288d990b5e 0xb405b847707aa 0xf740168d6e86cf 0x2cbc4a38b5f162e)))))) (q (q (q (q (q (w 0x6644a18db715aa 0x141e2d6836707aa 0x2cbc13d81d31b6d 0x19460168dc28c87) (w 0x141c3218b5f016e 0xd9c1ea81990b5a 0x24622980908a0f 0x2232182c0b30609)) (q (w 0xb4048ca770122 0xf742a185af060a 0x9d40ff8b170b42 0x265c4cd8db703fa) (w 0x30fa387c1990c86 0x2446b5894388a6 0x2462f786a516be 0xd1c58189431119))) (q (q (w 0x2d7c04885af060a 0x190c5af870f005a 0xd9c28383d50332 0xc162b48dc08123) (w 0x2db4098827b15b6 0x20921b3c1990122 0x1dea1eac75b07ce 0x2ac2283c71f06ba)) (q (w 0x208a321c3470686 0xa4c127470f9976 0x16845bf857d0832 0x357c13e424f816e) (w 0x17bc2e686d1135e 0x36ec6dc8dbd005a 0x2b6c0ec85a9049e 0x9640d881570296)))) (q (q (q (w 0x11dc13b827b16da 0x93e0cc809106ce 0xd9e4468aa50a0d 0x250e23c8b650a0d) (w 0x271e39f83e70edd 0x15b44a18b0308a6 0x2d7c1b383dd0b46 0x250e1278091016e)) (q (w 0x2d7c23b8cb306cd 0x2444a180b716cb 0x25b2127c02d049e 0x93c0488199165e) (w 0x235c32184849287 0x2d7c13085c30e16 0x34f44cf84c1138e 0xf7466485a30ada))) (q (q (w 0x93c5af80b71ade 0x11dc4a781990122 0x2dc18046439286 0x11dc2d6894f0c86) (w 0x9d2180c94316be 0x36d44cb8d6103fa 0xfdc4d7871c8c87 0x345c43988750dae)) (q (w 0xc043218cef0e2e 0x93c04884770332 0x1682180c94316be 0x1dea4b6c92f1a7a) (w 0x1bce552871f0de6 0xd7438e83e70e59 0x170c38588d7090a 0xf544e3845304c2))))) (q (q (q (q (w 0x160c26083b71a52 0x168c2b68d3d133e 0x25b426886f307ba 0xc042518b5f0332) (w 0x93c0488943005a 0x329c5af83668de7 0x250c01684770de6 0x26bc60c43678122)) (q (w 0x21cc43a86d70d8e 0x190c67785bd0e2e 0x2d7c016830106ce 0x664048824f1286) (w 0x2cc64e409188ee 0x2cbc0e88116849f 0x293c068824f04f6 0xecc27484188603))) (q (q (w 0x7a43c685a119c2 0x11dc4a7846e86cf 0x35c5838a008c87 0x370c6c286431afa) (w 0xb423b894f1966 0x2dc1b385ab0c87 0x7a44528209132e 0x9ec0e681d504d2)) (q (w 0xc0423b819904ee 0x4e460243018122 0x2cbc08b4367993a 0x132a379ca4f1af2) (w 0x19a42688d310ac2 0x1ec42b788990b1e 0xf9c38a88770de6 0x2dc64e89a10512)))) (q (q (q (w 0x2ef433981050cde 0x1bce05980d1005a 0x1d0a385c56f1131 0x24405980d10de6) (w 0x13444d46f38602 0xa7464e853101aa 0x13a425f8419052e 0x265c2d185a1016e)) (q (w 0x275c0fe88a50412 0x9ec0e681d504d2 0x247a20cc0b30566 0x19d43d8802d08a6) (w 0x3ac6d748738cde 0x253c659810714ee 0x21cc06a802d08ee 0x7f44cb80b7095a))) (q (q (w 0x9640e681d504d2 0x2cc105827704f6 0x24418086f30832 0x21ca048c19908ee) (w 0x29da083c67504c2 0x2a404843019b0e 0x16ac55487988123 0x4c1fb80ef005a)) (q (w 0x8e411b87430f62 0x106606880b30122 0x9e2379c04d0bb9 0x1942439c1cf1aaa) (w 0x8dc05b8b5f0b56 0x106604884190472 0x1d944b1802d1b39 0x356a328c1d51616)))))))) (q (q (q (q (q (q (w 0x1aa42f688770b2a 0x15241a384810d62 0x253c439819709a2 0x11dc659865112e2) (w 0x2dc0ea8bad043e 0x8dc11885a90b56 0x106404882350472 0x2c2c33b86ea8ca3)) (q (w 0x8e411880d1020a 0xea33bc0b3046a 0xee043808b05c6 0x1aa610c81050dd5) (w 0x19dc2d582370c85 0x24411c86510832 0xb437e4643816e 0x19a43d8867309a6))) (q (q (w 0x1ac601686ce8cef 0x7346b688759aca 0x19dc06880490076 0x190c05b8cb30ca2) (w 0x11dc20c80b30b56 0x8e411b8231043e 0x29d220cc091046a 0x19bc3d88643805a)) (q (w 0x1bbc4ea8d708ca3 0x226e2f78a77111a 0x226a4a1c2671265 0x11dc6598d75039e) (w 0x2d7c01682350462 0x87c11b82390832 0x344354489b8122 0x25b606886508d53)))) (q (q (q (w 0x97401683f71111 0x87c4a186e50eca 0x106411a82370462 0x226e44d80910472) (w 0xb45b280b312d9 0x11dc05b8cb31136 0x24411c8237043e 0x65401d489b8832)) (q (w 0x2cc653896c932f 0xec0e68d74935f 0x2cc65981070092 0x8d444d89af005a) (w 0x8e420c84770462 0x2dc048821f046e 0x1cf403788188123 0x106618e8436820f))) (q (q (w 0x35da21bc0ab0da5 0xb412946d383a2 0x946016825084a7 0x300244dc02d1585) (w 0x11cc5d549af8022 0x27562358ac6938f 0x2612554c2931981 0x90c0aa49858226)) (q (w 0x2b0e2e88bd282ab 0x31f24dac4ef1369 0x11ac4f34ac78baa 0x29961d98a6493cf) (w 0x3172366c4a90d99 0xb43b14b0781fa 0x149e25485268ec7 0x34925b2c29b16f9))))) (q (q (q (q (w 0x3ec5194b7d81f6 0x2d5e2e98b569467 0x24ba236c46d17f5 0xb42a9492f8472) (w 0x2eae0888c4a8aa7 0x29da15dc29b0575 0x173c1164bd38ba6 0x1460748050845b)) (q (w 0x281236fc2950dbd 0x174c5914a05805a 0x2b9e2398ae69647 0x2fa22dcc02d0b71) (w 0x12ac5834be985be 0x2d961498b64960f 0x2d5a3fac5d10fe9 0x11cc5a9446b88d6))) (q (q (w 0x2d5e23a8bb896a7 0x229a1bec29b06f9 0x2202453cd451ada 0x2ee640a881118ae) (w 0x5a642f816910a1 0x14ec1ae85190e6d 0x15444fe4bfb8a7e 0x30663ad885f104a)) (q (w 0x312e33a80eb0e85 0x204a62ec1670ae1 0x32aa63ec73700de 0x146441e4c8183a2) (w 0x163c4f685c0993f 0x8a443b890f08aa 0x29d438a8aa3123e 0x329e2b7802d04c2)))) (q (q (q (w 0x15e42bb822b0265 0x163c2ca853b0a7e 0x8ae2f686ae8267 0x1b8c2c784af0aa9) (w 0x10a41e6869b10ee 0x2e1c3a843cd871a 0x14040cf84b6895f 0x1aec36185ef092a)) (q (w 0x67e28c8ac70da2 0x1e722aacd3116d9 0x2d543b9869b81a2 0x2cc5d3882b071a) (w 0x210c40e88410ade 0x134c0cf46bb8122 0x1244582841a833f 0x19a40cf86a28d87))) (q (q (w 0x291c1bf86c290ef 0x2e1e016891e96ab 0x106c14b80d10215 0x1c62655c48d13b2) (w 0x208a38cc8e1005a 0x67e4108825033e 0x9a405980e31955 0x9ec5b6818f1ac2)) (q (w 0x66435d80a904ee 0x25604a8b9e91c3 0x1d6441883eb0799 0x2562b78095109e) (w 0x10fc24683dd0c85 0x9842b84095812a 0x2543bd8d5f079b 0x1b0c1a381990b7a)))))) (q (q (q (q (q (w 0x2b3c53a409598da 0xb412c8643923e 0x21da567c1b104f2 0x328437748778166) (w 0x34443b4b9f9832 0x2e7c567819f012a 0x1aec05488e1043e 0x35a04ac1990b7a)) (q (w 0x62443bc515060e 0x62c43b4c1983ae 0x287c60c827912e2 0x291c63686c306fe) (w 0x43243bc2350152 0x34428a828b0166 0x9e40eb8dad0312 0xb41f58a748313))) (q (q (w 0x99c67a86e50eca 0x2a404a88770312 0x87c0cc84a10d76 0x2564708231046a) (w 0xfac3ac8b1d13c5 0x2f7444486d707ba 0x2b3c0cf856f005a 0x16b40cc8b9f0b7a)) (q (w 0x87c35d80a9012a 0x137c37e409591c2 0x218442e83eb005a 0x87c04a875d104e) (w 0x194204ac0a911c2 0x2a406a81899936 0x6642aa821f0166 0x67c06a88d4833f)))) (q (q (q (w 0x1cfa0cfc5af0166 0x2414257c3eb095e 0xb453c45bd8ade 0x194641b8629071a) (w 0x86426682a10b7a 0x87c0688c6d09f2 0x2cc0c485ad046a 0x1c042a94189843e)) (q (w 0x17bc3b7869f0bda 0xb406888af0b9a 0x2a40c4881b11aa 0x15540cf85ad0166) (w 0x6260cc86bb012a 0x247a10cc56f095d 0x12be3b7802d089a 0x16f6414881b19ea))) (q (q (w 0x984184487784b2 0x1df426d84dd0e02 0x25b437e85ef1112 0x218442e83eb005a) (w 0x200c3d6875d104e 0x67c2d68189106a 0x2540598555043e 0x36da04ac1990152)) (q (w 0x2cc0cc813d114a 0x62604a82771902 0x9a408b80d106cd 0x1b5c3fd822c833f) (w 0xc260168bdd0fea 0xa141c6822d1065 0x1c5c5f680f90dae 0x19442b7802d0ae2))))) (q (q (q (q (w 0x96443b84c50926 0x2f7436b822c90ef 0x200c3d6886110ba 0x4414f83a910ee) (w 0xd1c1b582c701ae 0x2cbc63684f90d86 0x2cc0c4819f03de 0x2540548a471902)) (q (w 0x9dc13d818f0362 0x2cbc0cf41898d76 0x329c44c86750cd2 0x3d413f856f005a) (w 0x1d0c3d886731936 0x62406a866f11aa 0x2cc13b827b031e 0x3d604a80a91902))) (q (q (w 0x1e5401683eb1111 0x626372825d0eca 0x6220cfcc9b0ced 0x265c0c4427f9862) (w 0x8c413f82710166 0x2a464080f5043e 0x73c0c44095812a 0x9dc13c821f0462)) (q (w 0x3d604a80a911b2 0x1d946b287190f29 0x63c05488d90dca 0xe445a0427f84f6) (w 0xb4418c87971016 0x2b741e783d1007a 0x163c69985c1166e 0x1bbc380868f021e)))) (q (q (w 0x17bc38a82970752 0x10fc246802d0836 0x31b410c856f170e 0x206a27cc65104b2) (w 0xda427c8829095e 0x9fc5978c6d0d86 0x3d405982590152 0x2ce213fc6bb012a)) (q (w 0x2cbc63686c306d2 0x9ec0c7827f138a 0x1aec04a80a911b2 0xb4444427f81ea) (w 0x250c328856f0432 0x86612c85bd0312 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14499438098204019736582),(5,98967590600839),(7,98967590600843),(9,79174099320848),(15,109962371203209),(16,936858134101762188),(20,14630510679),(22,63),(23,12617965749),(27,7822338328240803946633),(29,6494010602255776055430),(31,13651113095330339184727),(39,8302030247998388715677),(40,386577386038278515699307387713842307014662),(41,14631010439),(60,9150431837357253959832),(65,106664910250122),(72,824229107063308335),(74,614091408353036327729782046767),(77,9187577550725185028279),(80,614091106010991057464523587752),(82,14832607381),(87,95663820357678),(88,121510196502728),(94,824257699667894444),(96,46528578015425499835378630977015398408),(99,977395478617530508),(101,131956429144110),(109,1053939081573400714),(114,1035945575462789254),(122,614091407393688542306573729839),(127,106663836205190),(128,106664104640646),(129,1491123),(130,15234842758),(131,1117005966950203439),(132,14905419600110310195234),(133,106663970422918),(134,106664238858374),(135,106664775729286),(139,107214464712872),(146,2089335797133173826439968242941962),(148,6126015639875800311292665824362536),(153,4193041014237967155953513137992385532415647761),(157,819750800968704134),(158,1035923583082487942),(159,1035927981128999046),(167,133056142303399),(168,128104917229737),(170,123709555024025),(172,11812544649),(180,916150591401302634678472015922),(182,10994736874783114616842),(186,95669055742090),(187,128654404575370),(188,128654538793098),(195,128452353101016640017219596),(196,41210976742349220586722679738147258424),(205,1835103),(206,51681207656487),(207,41210936217135630805244965640192319544),(224,9150670557827942441133),(226,96218610188433),(241,1121523865061097589),(243,11289920813158069854226),(245,12215287987),(246,16241819827),(253,12416630963),(263,14362787926),(268,22655974096866444953130709389411145316249111347256),(277,238051448447005),(278,7464226349788575595481029014847522),(279,108202698242195238399959087),(285,1085496168627699915),(292,1121523315305160857),(294,8265069165717538734161),(295,106664977424522),(296,172627352502314),(297,21072674866),(298,172630506700847),(299,549957784193497929607120731413282958934050),(302,9150675030637351862389),(309,129206240805039),(310,1711434386572541981),(318,130873009199294453656182826),(319,41210976752263017213261853650718539823),(328,16712007861),(339,1089995916138823819),(344,13355924648408021327914),(345,16711647415),(346,12027736546106405347334),(347,297140974714950986839901093940),(348,1089988765688963158),(349,1013423729102307463),(350,70375052820522),(352,121510599155912),(355,963883583378350214),(356,69521204589670402503540930),(357,8301989710653403234502),(359,127006881923177),(362,127243279833567804797796360),(365,70428415467721786926940354),(366,109413823348873),(374,13020487818),(379,12175256455500821782538),(380,12175328513094859710474),(381,12282364079),(384,39881018436209064592208930336062242878),(386,8966158051954092548265),(388,4746383462899620711575666624430114),(389,981897982156300426),(390,1053962173263995018),(393,1630361895557636173),(394,124806650757288),(405,1085496168627699853),(408,13097638680886774136866),(411,13355929156954645651498),(435,1040438178900009098),(441,1085484072456175761),(444,9003105606939157668018),(446,1008923428546789520),(452,499769),(457,132506252443793),(458,916177787583101432530488442964),(459,15053056621789152174098),(460,1540284404713799705),(462,4169446102999400841278),(463,16711647385),(464,119861130461395),(465,133055269994707),(466,133055538430163),(467,133055538446547),(471,13893157003),(483,1103510016911671490),(486,70375052754973),(490,8855401009271242760281),(510,1085484072456282306),(514,1121515618656944322),(515,119861130412127),(519,1630361895557480459),(523,1121528814205796553),(524,15705284811),(528,8892326058356624605360),(529,579420620639697219831281893423),(531,9187573047676118950101),(535,121506236194840),(537,8929151952371149840465),(539,14429536280),(542,3984978657314301403165),(544,38689205319406831163392032),(548,101167352160422),(562,123160135155868),(563,106389641527148872540094481),(565,522470889196339260),(566,7140022271285145518106149774426129),(567,4169401060405654708286),(568,63140926247828416432736445434893238306),(587,194620672491619),(588,194621209362531),(589,194621209395299),(590,1094503917638443174),(591,74962293200719307437859016),(592,16242229475),(593,16242262243),(612,1080943082922958895),(620,2454431560583041301546289728946210),(623,9150675058121249792105),(626,1085496168560730313),(627,132506856513705),(632,8892380098803105546409),(638,7708172342584394498539041732395051),(639,136904768684201),(643,8855139796093801996316),(646,1058472921260548303),(648,111225898279992691517685777),(657,1035947225669755014),(659,277331515939561726010775109666),(662,118209714241560),(667,819750794995089425),(680,1090003059340124272),(681,940939013525417476617075908637),(682,73148867564273126929186960),(684,279256166004351026),(686,132506721910957),(688,828754701621371014),(689,12685066419),(691,132506990731433),(696,70375052902442),(697,136905574064281),(701,13724918087124272185396),(732,1414189110893363247),(742,237503102304318),(749,14351864145614343323654),(750,1035945575932575878),(751,14315123789751604543522),(752,14942159955973048975366),(753,15089733908562725388294),(754,15089887040847405711394),(755,9150639029324163661929),(756,1616826354845016102),(757,2810167),(758,3547451),(759,227057741840446),(761,3252489),(763,132506990280809),(764,7158147444751044247686),(766,3252501),(767,74962293209700666021634218),(768,3318037),(770,103915929854108),(771,3449113),(772,16711606448),(773,3514649),(774,3547417),(776,3416349),(777,3514653),(778,3547421),(781,3318049),(782,3350817),(783,14499591230488700059682),(784,14647165183078376472610),(785,75264635363083714307678375),(786,14499591248083033849922),(787,12081045679),(788,1117012564825276509),(789,3186983),(790,8486511180284925698087),(791,10884029409635961733186),(792,3186987),(793,2150183021712667094620374800023562),(794,2711851),(795,3187043),(798,3481903),(799,3547439),(800,3186995),(801,68006541983354367144067128),(803,1121520016233693378),(806,3547447),(807,247605237042488134778759692312),(808,614084151698678291368086585431),(809,75264561576132708304052391),(810,13651108587333000773682),(814,1711434386572542012),(815,9262121061),(816,3285347),(817,156546505898354161178027518096747805097990),(818,3318087),(819,14942313105852063088706),(820,126453099315302),(821,15052993570294320398402),(823,133050169081970),(824,9150666051479267909830),(825,131950657454192),(826,85771169087516),(827,5030631862442797780429116401188920),(829,977395481838755980),(830,3383631),(831,72846340916443688849703106),(832,1418704259151396924),(833,3481935),(834,3514703),(835,3187027),(836,13355929156955451023407),(837,1040435430053781679),(839,3449175),(840,1121529362955043000),(841,3514711),(843,3383643),(844,4243165518152532951095),(845,123155839500384),(847,3514715),(849,128652122570858),(851,1035926882221416550),(852,614090803557954522701913890950),(853,810742502202335366),(854,1089990967061004381),(855,172630506594333),(856,53332421574688),(857,15705358563),(858,136355079839911),(861,614091407762740517371076395055),(862,35063091988392191936053318),(863,3449191),(864,15200693644017212915800),(865,9150598488137800417432),(866,3416427),(867,3481963),(868,1013428677642829969),(869,128657491853515),(870,277331515939597768003812868140),(871,436899197540089888),(873,98967925956720),(874,1116992770998689846),(875,3481969),(876,122408203798455938494070850),(877,16242204843),(879,8892389116998885998797),(880,2353044269853599608671035514503206),(881,3449203),(882,810742502202212376),(885,9150666051479267508390),(886,222109000089699),(889,1035945575932059782),(890,100949254004974105169363023),(892,1117025760709615670),(894,38690090808160015501213752),(895,13577380161132121882704),(897,63225945579558),(898,123709823754443),(899,132506789224632),(901,36574249303442874782384190),(903,8634085150470546735193),(904,209465555796030),(905,114361021833361),(906,230906032537662),(907,233105055793214),(909,1515699),(912,1121520016233611421),(913,8486335540454650929254),(929,83572145831960),(945,3468402267055859400746),(946,1116991675178483832),(960,833266548257185912),(961,129206576603341),(963,100064820248630),(964,74962293200719307437867208),(965,98968060395688),(966,1121529912375042229),(968,113258959781966),(970,963869287847886934),(972,119856029548634),(974,123154564431968),(975,1013426478284062914),(977,9187491977934554128578),(979,118211661660367),(981,190773858123838),(983,38689574245281106435366974),(984,136348703965304),(986,936858683857576075),(987,8523413693231168536710),(989,316949224232528776009104212016),(991,9150548930945954291766),(992,932346290217803914),(993,113643749955257346237980728),(994,1121530463808970936),(995,16309338339),(1018,4169446097500903030832),(1073,1094495120404390089),(1074,8264925050529462878257),(1075,196819561537571),(1076,121510599205058),(1077,13893189713),(1078,1053962173465305226),(1079,136905573990457),(1080,9150621011627119288416),(1081,16175136941),(1082,65893098771575326854807584),(1084,3088753),(1085,8302012229201295851673),(1086,995415928132460742),(1087,96766755176529),(1088,13872496542763753201752),(1089,3088695),(1090,14056995511447220584504),(1091,14056963983500848717912),(1092,38690090862203211029659704),(1093,194072393007166),(1094,38689205319405182097276960),(1095,36574286196931022469922886),(1096,8855473062466563088465),(1097,2028448957264014187371642338213922),(1098,3481959),(1099,1121523865262686420),(1100,36574286196931022201487422),(1101,21072592925),(1102,9150666051479267770566),(1103,977397681265098946),(1104,113813212455110),(1105,856719797112265680849350508615),(1106,103916131229862),(1107,58489683074167109863107218664197963864),(1108,91277699689437103546294314),(1109,299616854756740847033538379810),(1110,8855419025868775497821),(1111,235304079048766),(1112,4722789855323237048370),(1113,13960339527),(1114,129207314809039),(1115,106389641527148872540037137),(1116,28714054498908069307957286),(1117,106664641511558),(1118,16443179189),(1119,136355885252793),(1120,208915330334773),(1121,13577348635934796931113),(1122,36574175489444981777039408),(1123,132502896615594),(1124,1044962122311065775),(1125,1121520012542247048),(1126,123709018415257),(1127,1589832798050058288),(1128,132506252411087),(1129,12617973809),(1130,117657006293078),(1131,3514721),(1132,16174735529),(1133,132506252411081),(1134,3449143),(1135,1896049531741986854),(1137,1121529363692978356),(1138,3416379),(1139,1562819447227252828),(1140,136903225057464),(1141,12349505692),(1142,9150593986187910349000),(1143,8302030249097497796802),(1144,1040449725382910154),(1145,1941677),(1146,13651113095330943262802),(1147,8929052894624254124201),(1148,1013426478418354370),(1149,1657386792527921232),(1150,15100256337),(1151,5030592243526353851610422219096120),(1152,1040432681274720431),(1153,299616552525258933874517852185),(1155,833262698355630220),(1156,96768768712843),(1157,12617900205),(1158,129204428857517),(1159,3416445),(1160,132503769120943),(1161,14315123807345938333762),(1162,1121520015293784209),(1163,32989040230438),(1164,127005875372207),(1165,132506654793903),(1166,3416411),(1167,4464630031478080127036),(1168,1013429227130282184),(1169,127008023118031),(1170,118211460325577),(1171,1121520017038917777),(1172,16644833409),(1173,1085495068646301872),(1174,136904298651801),(1175,1121529363692970164),(1176,15101190349),(1177,16174776493),(1178,131951596937240),(1179,1441853),(1180,127005875364010),(1181,8486484121853924925523),(1182,8929260079443331440723),(1183,15503745190),(1184,13208413754460270542886),(1185,16174653597),(1186,9150670557827942449320),(1187,2007219),(1188,132505715417264),(1189,15680308985534809243696),(1190,1121523863249158325),(1191,123159933321309),(1192,131957301846188),(1193,36574249303445074409619530),(1194,127005338452137),(1195,299615645609533294567945273400),(1196,127007553347719),(1197,9187564039927443767453),(1198,101167150760092),(1199,1116994424628682904),(1200,3039547),(1201,1085496168627437740),(1202,8892384587557446713513),(1203,118211460325511),(1204,8486484158686758821927),(1205,13688060625574446301264),(1207,4464630032027500347447),(1208,103916265373852),(1209,4722848419710847303727),(1210,8486331036855090684078),(1211,69823804979453883109982342),(1212,381132868086438622484051445136945460682762),(1213,1089968428347703312),(1214,3416435),(1215,8154433776310325674119),(1216,123708548259985),(1217,316949224343141668863154249778),(1218,136905439895721),(1219,1085496718383251629),(1220,13960339591),(1221,1666398390298755122),(1222,1666398390298755127),(1223,4685796227187843842207020829048887),(1224,8486488679886424727686),(1225,128654740119690),(1226,75264524646595972656660652),(1227,57128239009920278980599942),(1228,517286693199920006495824208216887518740542),(1229,132503500562588),(1230,1117021362126258219),(1231,1089972277175812262),(1232,117658281451606),(1233,108202661326189092844003375),(1234,3121467),(1235,129206509420683),(1236,11745411217),(1237,12685009069),(1238,508965588274896925),(1239,13087727702),(1240,113643749955255696299327544),(1241,11745411115),(1242,9187564044322940010673),(1243,1666395090623021111),(1244,1035927981598785670),(1245,172631043571767),(1246,13651135613328006242354),(1247,13651113095329869389879),(1248,92918464479368),(1249,132505044328583),(1250,1089970077414260850),(1251,12322906976431257542726),(1252,70730204169238078947467402),(1253,1040455773166624934),(1254,282280555275775397087943393298),(1255,123709555384477),(1256,1013430327178813634),(1257,1085491220020134095),(1258,1558298803491717149),(1259,11678351531),(1260,15101296841),(1261,1396207697866981431),(1262,1711429987989159996),(1263,98967926202503),(1264,1711438234393477149),(1265,1657386792460615728),(1266,127008023109834),(1267,12987016787981838319633),(1268,1085491220020125890),(1269,11812593803),(1270,299615645683329272013247643682),(1271,9150670557827942711496),(1272,1013429227600052418),(1273,1085497267669557424),(1274,1121520016837673154),(1275,13688060629973029552184),(1276,96768767647783),(1277,1013431426891710658),(1278,113643749955257344492765209),(1279,7969961829225159319755),(1280,13960339595),(1281,136903694680169),(1282,170432020283447),(1283,1121515066820534441),(1284,136903694622889),(1285,1117012562409168989),(1286,129204361674891),(1287,70375052902450),(1288,100066095317046),(1289,1914089222441615402),(1290,119310971953353),(1291,1013431425616593053),(1292,911162558709718156508953706535),(1293,13893189827),(1294,873797295770312879),(1295,16108069073),(1296,1085491219147604166),(1297,981902378792992863),(1298,1507377),(1299,1695939),(1300,1482928),(1301,131953543463056),(1302,7674746338161263214726),(1303,995414828620832968),(1304,262466865186225991416331452422),(1305,247607957162471252242194317318),(1306,136355885252797),(1307,1117012568180719711),(1308,15101239507),(1309,981897977726550111),(1310,1116996073896181912),(1311,1085491219483205826),(1312,981897980679020598),(1313,981897978665754648),(1314,15101264077),(1315,1117016417008984216),(1316,963883579217068127),(1317,12617965737),(1318,1053941280395296874),(1319,1507501),(1320,117661570195551),(1321,1053959974374162527),(1322,963883579619401744),(1323,963883581632667694),(1324,1080981572138434655),(1325,136904298856649),(1326,8633927503594411835530),(1327,981902378188660782),(1328,98967590625448),(1329,136904298914000),(1330,8855450582408893153424),(1331,1080983771698561119),(1332,14497218655),(1333,977398780709625990),(1334,927840490828922958),(1335,8486430115490425069607),(1336,136355885326525),(1337,123709823754385),(1338,4464630031477811691576),(1339,38689205319407381657403424),(1340,4722789871818260496446),(1341,123709756661965),(1342,436899197137535038),(1343,84629271881429189285584913),(1344,2028466290842674116885172300431366),(1345,130307833176236),(1346,132506990739625),(1347,1630365194696540234),(1348,1121528813870252208),(1349,2028466291749516060052333485178886),(1350,1013429226861772953),(1351,1085496168627806416),(1352,190222021910602),(1353,819754099772031030),(1354,927817398533611537),(1355,4722789871818260430895),(1356,16174669990),(1357,1544768760807088178),(1358,128654605861002),(1359,12349415569),(1360,1035925232752582790),(1361,228707009282110),(1362,38689205319405180889071645),(1363,4722888959806357078078),(1364,132506252288153),(1365,123709554401361),(1366,75264524660127665011499202),(1367,132506252337354),(1368,1080977169931051089),(1369,1878064824006098994),(1370,136903694680181),(1371,38690090763106424826773529),(1372,38689574254288856049901630),(1373,132506252337350),(1374,13577744960948678787176),(1375,4722852923312622256157),(1376,118761685926023),(1377,1657386792259428429),(1378,1044962122311000233),(1379,13577348635934797389872),(1380,1441849),(1381,1053956675570843726),(1382,11677712430),(1384,1950092727203282982),(1385,75264635363109005894017224),(1386,8486331036855090659496),(1387,13208413754460270772294),(1388,70730646931628243549544618),(1389,100617260703910),(1390,188022797295683),(1391,123709823770769),(1392,1044962122311065769),(1393,4280153591239116816464),(1394,70126220951341723301773506),(1395,1558304301117038671),(1396,1040455772629491847),(1397,1121530463808970968),(1398,129206576603275),(1399,11812544665),(1400,7600869300870537412655),(1401,8670983141121773379778),(1402,11342651537),(1403,1080992019110371495),(1404,75264561576132708304060583),(1405,616563661100750440629039333570),(1406,12617949337),(1407,136901815623856),(1408,12147990681),(1409,38689205319407381120532512),(1410,15101239504),(1411,4464639043075850993704),(1412,136904298954965),(1413,11611119761),(1414,1040450275608510671),(1415,1121528814205984976),(1416,153824246902122092289668271055942659096593),(1417,1013428677642879170),(1418,1085496168627699916),(1419,136905573990583),(1420,114363102314550),(1421,129204428857483),(1423,4722852923312555245597),(1424,16712081577),(1425,1711431636585504828),(1426,9187573055923462799573),(1427,16617114724944771795730637837180223498),(1428,15200662114420969373776),(1429,11812577437),(1430,75264524642109965081100456),(1431,12349513885),(1432,123708816728209),(1433,1661898639029403708),(1434,851280396406726710),(1435,1540294300586934359),(1436,1089984369185931311),(1437,1049465169229701254),(1438,16617195862012035674647215093927985158),(1439,96218878656657),(1441,1053942371987087403),(1442,9187564044875917402320),(1443,927841588460568623),(1444,1540347077346394199),(1445,1044962122311327951),(1446,1040455223410811085),(1447,1008905284121591904),(1448,499761),(1449,7017998479299053705295269300813830),(1450,614090803336724210853124178064),(1451,1540287703315832911),(1452,1121528813870096557),(1453,5756032745219017154593),(1454,466993),(1455,702645114417979425),(1456,936862534161449014),(1457,12617908281),(1458,1121528813467541680),(1459,1711438234930348061),(1460,101716369547318),(1461,11745443879),(1462,1080965077316993168),(1463,133605696028768),(1464,1085496168560664777),(1465,66498447197157976588845200),(1466,517250467720795867750913541548476402827330),(1467,508965587939352605),(1468,269902967976462551764787347462),(1469,279807395206457740615961870370),(1470,30225580708309479234822183),(1471,136904768684215),(1472,119861331804371),(1473,12617965721),(1474,1121529363693281496),(1476,21072674858),(1477,282281160255261575416230772770),(1478,936852638154465425),(1479,127008760471591),(1480,1396179110161997862),(1481,130303940485293),(1482,810742502202146832),(1483,119861196963930),(1484,123159731847264),(1485,262473514573395310948597170186),(1486,113652604392412726822567977),(1488,106389936675054052161749017),(1489,8929206035155875692742),(1490,8929264583050610270409),(1491,123160000249952),(1492,1053968768857137286),(1493,128655277023401),(1494,16174776465),(1495,15704907942),(1496,132506990485680),(1497,132505110978665),(1498,1540279456911450119),(1499,1035926881885814886),(1500,931004058410165748341909684302),(1501,828759099734990987),(1502,16174743697),(1503,70126220951343373106135234),(1504,14020102020550418202669),(1505,1013430876129214617),(1506,62266321312731439733334087),(1507,38689094494803559316799526),(1508,1085491220020101314),(1509,1085495067505197165),(1510,1711489363026477116),(1511,132506722099345),(1512,995414277253963912),(1513,3579091739248066805792),(1514,1657386792259280973),(1515,1013427025824710702),(1516,1089990971021205705),(1517,16711549081),(1518,28455084126),(1519,106664373076102),(1520,9187568552323835470040),(1521,1121529364297220297),(1522,136355885293753),(1523,30239925518365),(1524,136905439715529),(1525,1558304301452582991),(1526,38689906390261073732845630),(1527,1612416766616059942),(1528,8523413684433464967302),(1529,1396149973036613651),(1530,1121515068766748853),(1531,136904701575337),(1532,9187564044322335940742),(1533,911194596387726154242517114928),(1534,1008885487811289135),(1535,8929305058264664907793),(1536,12282052694),(1537,117659959230603),(1538,873799495061913738),(1539,1121520015294005401),(1540,1121528813870399654),(1541,172627016982570),(1542,1013428677307285661),(1543,8634112112688173015079),(1544,119856029188120),(1545,12416393279),(1546,9187491979584358441154),(1547,1630365194696540207),(1549,1089990964712218714),(1550,103915661418669),(1551,7158129430352400302214),(1552,5050877131128102714185356990939281),(1553,1121517267387433055),(1554,810744701695393960),(1555,1049465171377447046),(1556,12617900177),(1557,121510666248348),(1558,16242155731),(1559,100617059385479),(1560,12617883793),(1561,34156102430726847872761873),(1562,101716571013289),(1563,337599989511097108218386154253936914464815),(1564,12416573609),(1565,75264229494203686082412640),(1566,14942313113000029519938),(1567,9150287705671201398812),(1568,58491062391922126438627389958469173280),(1569,8892375602350840627376),(1570,117658281361494),(1571,1013422628717961364),(1572,15052993577442286829634),(1573,5756068774016036118561),(1574,136901614207111),(1575,819734302320672815),(1576,119857237205085),(1577,981897978128842799),(1578,1053921484756082735),(1579,1089984367642452046),(1580,1089950282781990928),(1581,1013429777423040668),(1582,576519582484234287),(1583,123617129618052973334986786),(1584,8486321992267675230262),(1585,7708226811946639649682388093968432),(1586,2028466291749516073564784185065478),(1587,127005338452103),(1588,878300895263449260),(1589,15101198425),(1590,123709689503900),(1591,16711549097),(1592,127005405601927),(1593,1013426478418247825),(1594,11812593799),(1595,1062978720112394410),(1596,9187577558973266985127),(1597,12987016787981905813536),(1598,1053955572166901807),(1599,1121528814205984944),(1600,12282306705),(1601,131956428775520),(1602,1103505618395398300),(1603,1117024664621359272),(1604,131957033476281),(1605,1630362445917470767),(1606,123708951314577),(1607,136901480038566),(1608,1914089222441812010),(1609,941344690761965702),(1610,1433773),(1611,1117024664621293736),(1612,2698716878314095201803077863525008110537654304),(1613,9150269683578593550423),(1614,873799495061684358),(1615,1053965465691201632),(1616,27717009502),(1617,1008923974476701785),(1618,1117015863091470423),(1619,21270102388881060477008025993645105177),(1620,10268786742),(1621,614086269680433194912772718726),(1622,12282355881),(1623,8597218681173656813736),(1624,120409543729286),(1625,1117015867252736089),(1626,7896134288640320413774),(1627,1103483076057931942),(1628,2596448044912875746585078913425470),(1630,8929233021562488823895),(1631,1121530462734844057),(1633,15637799081),(1634,1121528814071316649),(1635,1121524962492252266),(1637,75264524655624065786445995),(1638,8154438276061863674050),(1639,1085467577835462710),(1640,8855364996965891448886),(1641,819754100107386934),(1642,8302025744398761451714),(1643,1013428127618662594),(1644,557137098458473517507625189544),(1645,8302030249098034733250),(1646,8154438261760695328822),(1647,7674746338161263214731),(1649,508965588342390826),(1650,1085497267669303441),(1651,123709555335313),(1652,8302007725600795762833),(1653,1013428676434567313),(1654,1013416579323601041),(1656,1396207697866973234),(1657,75264598474125007858049218),(1658,963874235381686358),(1659,963866538062061654),(1660,127005405601961),(1661,16711590045),(1662,1089950282311917615),(1663,1121528813467697346),(1664,8117544790661948219532),(1665,136905506881717),(1666,128654605631623),(1667,14765654111),(1668,1013430875457790097),(1669,576523980530745399),(1670,981902378726031512),(1671,316946805790553200696800821280),(1672,11812593833),(1673,9150418326558640300184),(1674,16711647413),(1676,38689205319406831364472861),(1677,227055661441098),(1678,11437445230550160171055),(1679,1396172513092231215),(1680,828762948831117480),(1681,109420847483397865003073583),(1683,1013429227130314952),(1685,70730203804383279225266238),(1686,927827288299634705),(1687,927827294809350172),(1689,1693423836756484184),(1690,1121528813870317752),(1691,15571148995),(1692,534850550051423518200243028102),(1693,127006680727726),(1695,13208332681419566997542),(1696,1080992567254687822),(1697,1121515067156136117),(1698,810742502202245148),(1699,1080962878159519856),(1700,13651108582384393183287),(1701,539769061058762446553242501160),(1702,128653397639274),(1703,1085496168627544240),(1704,1053962166686457949),(1705,1121529913448792245),(1707,98967926169768),(1708,1035907085978165295),(1709,11585672299650516713519),(1710,927820693511921697),(1711,1080992560945946667),(1712,1080963428250927248),(1713,1116996073963004024),(1714,981883686357368922),(1715,8855473044873370263623),(1716,9150512885652569923662),(1720,1116978477548707933),(1721,96766755168392),(1724,16711491729),(1726,7600761203479598972961),(1727,981868288160800792),(1728,8043465042452072341537),(1729,8929151952371149709393),(1730,8855139800492855271457),(1732,1089975026022015142),(1733,856720401243359275918113194031),(1734,940906974040069925068044091452),(1735,940909392186893088302765359164),(1736,8633886971197295247388),(1738,614091408352576911636838203448),(1739,1035941170838364177),(1741,98967590600871),(1743,316949224232528776009641082936),(1744,119311240388806),(1745,1040450825364340943),(1746,8486430081957669707854),(1747,8855288428079671877744),(1748,8633927499195157258346),(1749,14564311239),(1752,136905640829109),(1753,3732416491815380301997063769808938),(1754,75264561576132708304085172),(1755,73148498417721920294600872),(1756,579399464437853949526402261008),(1757,579425456343011711543046193199),(1758,614088986368903038662689046575),(1759,38689906381258822280511550),(1762,1035941173657387055)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2261234 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb40cb85f70df9 0x209c43089c507d6 0x8c413882190eba 0x25405488d9043e) (w 0x75413f40f581ea 0x3d604a80f504f6 0xa4c10cc0d5021d 0xa5c10c427f8d86)) (q (w 0x201220dc48d0836 0x116451f8807123e 0xdd4016841b087e 0x63c069826904fe) (w 0x9dc13d80b304b2 0xb94361427f8152 0x41a257c4910a9a 0x12bc1b4802d0c86))) (q (q (w 0xdec25783691672 0x9e412c8197095e 0x87c1188189039e 0x236405480f504fe) (w 0x123204ac6bb012a 0x62207ac45f1a02 0x1d9213fc21f046a 0x13e658584af84ca)) (q (w 0x2f222deca8d0921 0x1b0a2fbc48d081a 0x16b44154643942a 0x36d235dc7730aa6) (w 0x1aec132892f1876 0x247413e8167107a 0x2a8c2e6870111ca 0x244420802d0bde)))) (q (q (q (w 0x9ec0c781b104b2 0x1aee04a82b30472 0x1c660898157125d 0x9a44cf800b0ac1) (w 0x31cc02d8cde90ef 0x14fc419405b8136 0x26641e88b37066a 0x1c0434788e5123a)) (q (w 0x17bc38a8aa30da2 0x1fac02d8c0091c3 0x8e42d1840b125a 0x16b43fe8cb080b7) (w 0x1c2fa807511c2 0xf3c1e883910032 0x3e40b2816715ba 0x16c38a8bc70d1e))) (q (q (w 0x1dc35d81b1005a 0x134409c811904ca 0x22942d183dd09d2 0x7f456a82090b42) (w 0xacc0c78b6d10ee 0x66411c827b0e32 0x31cc3da4019812a 0x102c00c88050cde)) (q (w 0x16842d1813909d2 0x7f410488a515aa 0x1aec4968b6d10ee 0x1c64159818f0332) (w 0x6604a823904f6 0x7f410489b50b41 0x138c6db405b8472 0x1c6400c805b125e))))) (q (q (q (q (w 0x25411c82b304f6 0x162c29f40198332 0x19cc33483471132 0x201c3618c9b0cee) (w 0x1b4414980110fd6 0x21c204ac00d0bde 0x16a437e883d186e 0x210c41f8cb3005a)) (q (w 0xa1c31744e98362 0x305c28181290622 0xb428c816713c6 0xc442d48a4c8623) (w 0x137426984db0aee 0x1b5c31e86c7094e 0xb45ee86fd1112 0x1e546a386e507d6))) (q (q (w 0x87c00c820b0eca 0x1242317c2370462 0x15dc18846438c86 0x34cc26e84d309b6) (w 0x1bbc36886fd1112 0x18f455186c50bde 0xd1c3fa43118e2e 0x1aee18883dd0922)) (q (w 0x215428c8a19182d 0x1b440b38bc70d76 0x1aee55186c50bde 0x1d6442783eb1b3d) (w 0x2b1a35dc6bb10b6 0x208441188778a32 0x17bc36886bb1052 0x23042528b8a8d77)))) (q (q (q (w 0x230e28c8c171186 0x42411683570ccd 0x15e42bb84dd09b6 0x211c1f589fd0dfa) (w 0x1cdc3d287fb0eb2 0x1aec61b885b1046 0x17bc37786d10416 0x12cc16882b491c3)) (q (w 0x51408483d10cca 0x1bf42bc806f00d6 0x357c1f589fd178e 0x1ea4424875b0e72) (w 0x1a3c470885f104a 0x19962f787150dde 0x5ec0e6802d0b52 0x8dc27481b10c5e))) (q (q (w 0x292c13c8277043e 0x15aa274c0910032 0x1a3c10b88e19692 0xb444487150ada) (w 0x1d9418a879507d6 0x8c411b81cf0dca 0x13a413b8279043e 0x20f210bc0191496)) (q (w 0xfac09944e992e6 0x1fec3ac86d10dde 0xb44b985ef0f4a 0x6c42118dbb09a6) (w 0x7646408db91b7a 0x85c12c814b15b6 0x640a58adb060a 0x108e4b98856860b)))))) (q (q (q (q (q (w 0x76421180a90609 0x85c12c814b15b6 0xd1c1998aca860b 0x170c17485770612) (w 0x16ac418844d0856 0x29340f782650ef2 0x9f407c899d02ce 0x2a8c2e68701123a)) (q (w 0x6c412c802d0bde 0x63c0cc8271060a 0x36ca182c019042e 0x9641828d5f005a) (w 0x16a410b82710362 0x328c18843058032 0x82c3328843107a 0x328c4624311805a))) (q (q (w 0x1aec41d8843107a 0x3ec4614423805a 0x21fc184466592e6 0x1d644fe85790aee) (w 0x1b4433288230f4a 0x1b142f787010dde 0x108c256802d1546 0x24410583111ab6)) (q (w 0x6540bd821f0a9e 0x239411a862f04ce 0x8dc00c802d1546 0x85c12c830504f6) (w 0xc266af8b888417 0x2a8c47282590416 0x2782105c217005a 0x27b4333831188ae)))) (q (q (q (w 0x15dc37e810909b6 0x1d644fe83eb0af2 0x1e943fd88471b22 0x1c0437782551046) (w 0xb455188e50bde 0x1d941338d5a84ab 0x6d40d98255046a 0x8d410f8a2904b2)) (q (w 0xb455188e5046e 0x82c184821704f6 0x9640168aa311ca 0x1bf20dac217060a) (w 0x199a105cca310e2 0x6d212ac10908ae 0x2de20dac0190b52 0x10a454b89e1071e))) (q (q (w 0x20c4226806f00d6 0x1cdc13287790b56 0x59c0b28823149a 0x1c0448e827d01f2) (w 0x642f78aa30b9a 0x63c0d8802d04b2 0x85c13d81d504f6 0x640da88d90b52)) (q (w 0x7642b688e084fb 0x207465184e911fe 0xb438a868f1086 0xc262978944860b) (w 0xc24211c1971289 0x236400c85a9148e 0x9f41388237036a 0x2443598305042e))))) (q (q (q (q (w 0x642d4821704b2 0xc1613e8237043e 0x2d3c4a186af0ee5 0x3fc3db4309907a) (w 0x45c005800f09d3 0xfac3ac452f862a 0x1bf462e862f9046 0x250c4398d5b09a2)) (q (w 0x139436183690a5e 0x2a8c47283050612 0x16a446c82590122 0x87c0168019036a) (w 0x85c13e82370462 0x2c007819e8033 0x21e4440419f8f2a 0xd7446741b5958e))) (q (q (w 0x217c42d873d08da 0x6d210bc8431052 0x20f441d85190ade 0x1baa0dac841107e) (w 0x1c2c41d427d826a 0x24e2182c841107e 0x21dc35343098a1e 0x1bf453a84de88db)) (q (w 0x20841f587568a5f 0x1cfc136875c8ccb 0x1dbc1308d8e8d77 0x122c21f86bb07d6) (w 0x1b44380853f068e 0xf7401684d30bde 0x1d4c65387728d77 0x1fc43cd8841107e)))) (q (q (q (w 0x1c2e659802d1932 0x20a443085ad0ca1 0x21de48d8acc9043 0x1cfa050c0a11289) (w 0x1dba43cc3eb04c2 0x62243cc87904c2 0x6f40e1821f0462 0x1c2c5af81b48313)) (q (w 0x3ac10b41b59966 0x210c6b8877f0ebe 0x2d7c64c41b5836a 0x6d4410802d060a) (w 0x6d665981c90362 0x9f418a868b005d 0x6d2017c1bd0386 0x9e20dac02f0152))) (q (q (w 0x6d410bca290c0a 0x1a9c0168898836b 0x9946a3876504ba 0x6d4659818904ee) (w 0x9f601781bd0386 0x1a9c01683e51131 0x369c5a7876504ba 0x9f45c18cf71602)) (q (w 0x6d40e181bd005e 0x9fe11b827e84fb 0x28a413c827b04ce 0x6406581b504fa) (w 0xd1c3218bb8836b 0x1b442698b290a22 0x10fc32e427d8dde 0xf7435d848d10ba))))))) (q (q (q (q (q (q (w 0x226413e8c58860b 0x276420d427d8bde 0x19742a9843f1066 0x247413e885d0ef6) (w 0x17bc551870111ca 0xb40de82690392 0x9dc05981b104b2 0x64566802f0312)) (q (w 0x329c3bb427d836a 0x1fdc42988510eae 0x2b34017827d0f42 0x1c44182427d8032) (w 0x6d4016827d0cca 0x62413b82590362 0x6d600c8acd005e 0x194405980d50f61))) (q (q (w 0x6d60da88611052 0x1d9412e802d1205 0x33d435386e51a8e 0x62413b81b504ca) (w 0x2b3401781bd0386 0x324c06741898032 0x2a40c441b58922 0x9762978d948313)) (q (w 0x6456689ab04fd 0x62413d82791452 0x9f65148c248313 0x9fe46c8acd0396) (w 0x2b340cb818b0bfd 0x62413f81cf04f2 0x21c409941898032 0x1cc43a986d10dde)))) (q (q (q (w 0x17bc3f8879b107e 0xb42d5894f14ee 0x6246598acd0392 0x2772182c1b10032) (w 0xf7443c839d1556 0x14be6cf84d30c5e 0x24da2ffc35b0ccd 0x23f429c46058392)) (q (w 0x243c36b825913ba 0x6c437886f704f2 0x134c28c88c50b2a 0xbe01789188ca3) (w 0x1dda182c30504f5 0x87c6cf820b154a 0xc16659802d060a 0xc144218d7114ed))) (q (q (w 0x2fea182ccb3005a 0x9945a786a709a6 0x6c40e181c9037a 0x422345c27b04ee) (w 0x29dc61e819f02f6 0x137426d87a10fee 0x16546cf820b0af2 0x87c118823511fe)) (q (w 0x1bbc3688d330d16 0x20da353ccb30bde 0x1a9c42186cf0b56 0x6456685a9060a) (w 0xc16659802d0312 0x1b3c3bd80d31065 0xb4182883f154a 0x265c45343059966))))) (q (q (q (q (w 0x320413c80b31452 0x82a353cb5f0392 0x6c413d8843043e 0x20f443885190a76) (w 0x67a105c5ef0da2 0x1c2e39186bb9656 0x87c11882351b3e 0x32cc2f786d10d16)) (q (w 0x358c64084f88d17 0x1a2c3af88b70e7a 0x64566820b0d4e 0x16a465985ef0d4a) (w 0x82e182802d0312 0x32045858a291a8d 0x3bc6c287390392 0xc14105875b107e))) (q (q (w 0x2992105c019159a 0x35402683a10bba 0x8240f4810f0ad6 0x6f404a82690166) (w 0x9ec13b81b10392 0x2b342d486b3005a 0x25610581890032 0x67c4f0817b04a9)) (q (w 0x1e843fb87771156 0x137426d85790aee 0x8d42ca85931b3e 0x34cc04a821f0462) (w 0xb42f787010dde 0x27842d5862884ab 0xc1642d877f0a32 0x95410f852f0cc9)))) (q (q (q (w 0x1c042d48305012a 0x82c0c4802d0bde 0x9942368a4c84ab 0x9dc0d881c3037a) (w 0x87c385430584f6 0xe72236c2350462 0xf743178491068e 0x87c23684d31b3e)) (q (w 0x1b4400c8acd060a 0x6f4257446d8bde 0x12be13d82770386 0x8c411a87810d75) (w 0x95423684af043e 0x62400c8acd0b52 0xc42105c20b005a 0x15dc0bd84d90a36))) (q (q (w 0x27f40cf85950af2 0x25410f8231046a 0x17bc38086ef0ef6 0x21443ff87a9005a) (w 0xfac0c485a910ae 0x82c412885f0eb6 0x6f41328d46812b 0x95613d82770386)) (q (w 0x67c188c2671215 0x95410f8231046a 0x64566820b012a 0x2e0414d8d38812b) (w 0x2b42b585ab0742 0x9dc10481e9040e 0x8dc13d81c90386 0x2f7436b8304815b)))))) (q (q (q (q (q (w 0x2b46a3876504d2 0x9ec13b81c3037a 0xbc3598095046e 0x62400c8acd0b52) (w 0x258c0a880a0812b 0x2b45c981c0815b 0x16a400c8acd0396 0x6443b8189012a)) (q (w 0x20fa00cc0b7012a 0x6dc39a409590ca 0x15d4449415190a2 0x27842e083130762) (w 0xd5c2ff418984c2 0x82e0ec856a833f 0x124212ac1bd1219 0xc161ff8c6d10c6))) (q (q (w 0x23da189c1d91135 0x6f413a43578226 0xc2425143b184ce 0x11b60e189188613) (w 0x2aea257c231165d 0x113413644d9857e 0x13e611b827a84db 0x116422d84e5053d)) (q (w 0x65c4b8452f8b5a 0x25145c980ac8bff 0xd5e11a8356815b 0x1e543b283e5169d) (w 0x1a9e0e1827a8d17 0x31dc1a0819312a1 0x1aee0b983070356 0x2e22385c0d10ef5)))) (q (q (q (w 0x34433947238302 0x1e565138bde8f03 0x15aa3f8c21b034d 0x3443d847f797ca) (w 0x19561c686549043 0x3e607c80fb0579 0xcf20e0c52b0381 0xf94358486587fa)) (q (w 0x198e1c8866290e3 0x27d243bc9d10335 0xf2435e487985fa 0x27dc0b443c5878a) (w 0x20421e4c5c70aa2 0x20522a8c82f08e6 0x1cba35ec83308e6 0x11cc60d487f88e6))) (q (q (w 0x4542c2489398ae 0x2cc3798a22914f 0xcf2462c407116f 0x66c1cd83d911f2) (w 0x189c484800e919f 0x23de2be8ad291c3 0x23162d580b71189 0x1bdc1a086d71579)) (q (w 0xf744a9888105d2 0x220626985190b8e 0x23fe144828b0679 0x6c40db81ab17ad) (w 0xf6a481c19b0b8e 0x23d2482c28d0512 0x23d62e3851912d6 0x2062484c0d51491))))) (q (q (q (q (w 0x2422485c82908ea 0x15bc44049098166 0x1ec435186690cde 0xf2c47a48818ce6) (w 0x122c1e2888f068e 0x22042b784d3092a 0x1ec435186690cde 0x26440cd867311aa)) (q (w 0xf2e46285ad0166 0x134c24a83c5110d 0x19bc2b785190b7e 0x23543d886a30cd2) (w 0x2cc06a85c70ce6 0xf2c21f88c50b5a 0xf2e21a85dc878b 0x2dc48480b70789))) (q (q (w 0xf145138c22878b 0xf1605b80b30796 0x24221e5cbe906fd 0x22dc1e2c0b7078a) (w 0x2dc20345dd816e 0x8ea1e2c3c50bba 0xd04181849f05ca 0xa2c21a89d313ea)) (q (w 0x16b458a8c27067a 0x66c1b480b314f6 0xcf605b88b7078a 0xcf41e2c909080d) (w 0x10d60088a48867b 0x278224fca830a91 0x1776405876d089a 0x21e219ec0b70679)))) (q (q (q (w 0x2a432148798516 0x104451748818336 0x66c248848f1102 0x124453586709103) (w 0xcf42d585ad0946 0x66c0598881080e 0x116c22c829f14b6 0x10d4203819b1a0e)) (q (w 0x123a443c0b31102 0x101c21a88870a5e 0xcf4059819b1102 0xbb408289ca886b) (w 0x11cc1a9872e85db 0x1ee423987bc9103 0x1ef643f872a8f73 0x10d22eecd410bb9))) (q (q (w 0x11cc3b84435816e 0x2dc1e2487f8eda 0x221e246819a878b 0x32c410e8c89098d) (w 0x1034205841b03da 0xda405b80b3053e 0xf141af8365067a 0x66c21a85ad0946)) (q (w 0x66c24683c5144e 0x2214136421d8872 0x24e42aa821f0572 0x171c068876f0096) (w 0xf74413881b06d6 0x1fac6118829091a 0x10d40cd8369067a 0x2dc10e8029078a)))))))) (q (q (q (q (q (q (q (w 0xae610e80291802 0x1b5c06e80970459 0x20a438687090c2a 0x3a41308b171b1e) (w 0x2a4025842f1206 0x1fa43c983470b8e 0x299c1d4836b0e5a 0xefc244843f06d2)) (q (w 0xa7c15c845f0ede 0xf141af83650fd6 0xa405b819b086a 0x87401488d5043a) (w 0x16ac04bc0b3016e 0x32ac354824e843b 0x297c21e876f01a2 0x12346118a8d005e))) (q (q (w 0x206c41288230a32 0xf141b4835f016e 0x10d4059819b0b52 0x87401489af012e) (w 0xbc52f42b9867a 0xefc3b78b17087a 0x208c47c851908be 0xda405b881b104a)) (q (w 0x16a415c8489078a 0x25c10e8029135e 0xbe0cd833d086a 0x281204bc9611375) (w 0x9844dd421d843e 0xffc403829e8573 0x89c217433d8802 0x171c1ee8a8d0b26)))) (q (q (q (w 0x220c50243c58336 0x10d654a80128837 0x10f600680111475 0x28ea000c00112f1) (w 0x33743e8455581a2 0x11cc4184615805e 0x1af46a085190d53 0x1bc44878b668e13)) (q (w 0x220e2e385950f27 0x172c2e38d2b0fc9 0x220c2558978910b 0x172c01e821301ee) (w 0x165437d864d0c1a 0x35c306c2270b8e 0x15140ea84d10f7a 0x10bc21f83dd0842))) (q (q (w 0xc9c18786150806 0x10f44f8846110fe 0x11cc3cb46fb8336 0x182c48789790bba) (w 0x464109864b0c8a 0x171c25384d1099a 0x1544253c87f0b96 0xf741eb860d09a6)) (q (w 0x10f44f8830f044e 0x1af4442887f0336 0x20c2306c03d0f7a 0x177423988810dfe) (w 0x1bc437b890f0dae 0x1bfe35e85c70b2a 0x1834440c0b51475 0x183466f88808c1b))))) (q (q (q (q (w 0x10bc21f88850df6 0x11841948a370806 0x10e40cd843d13e2 0x164a37dcd070c2a) (w 0x1bec2d488930f26 0x89c21f83dd0b8e 0x21fc201842f146e 0x66c21e89f108c2)) (q (w 0x10e668386150872 0x1bee4f689dd0f49 0x29a2354c6a91025 0x2ac52144398872) (w 0x29444fd848e9103 0x10e4203819b1107 0x223e1f5874c8873 0x10e40cd8d270921))) (q (q (w 0x106620c83408873 0x3fe07f810b0dd5 0x22de4ac810512b2 0x11ce40b84731069) (w 0x101c462c3ff0921 0x249447ac19b0872 0x66c46686430872 0x66a321c8f50872)) (q (w 0x1db2462c439118a 0x19247ac76f08ea 0x11d440b40658322 0xf1430a4903904e) (w 0x190a1e2c2990526 0x1e4c1e246158b56 0x23d430a89030ade 0x29a44ec843f08ba)))) (q (q (q (w 0x190c21c819b0b8e 0x9da1e2c8c51216 0x190a30aca71117e 0xb644ec83c510fa) (w 0xf1621c819b0922 0xbc3e984750fa1 0x1d3423a874e8873 0x1f7435787668c87)) (q (w 0x1f4e2718bbe8f27 0x138c263814b1989 0x28bc203487d965a 0x124424784110802) (w 0x220a45fc3c50336 0xf1424884110802 0x106424743c58336 0x106645f83c50336))) (q (q (w 0x106445f88b50789 0x130c1058916878b 0x16bc0d782610232 0x21fc0178a410096) (w 0xf6c16483bf142e 0x10f414f83b51476 0x66c244840712fe 0x142105c3c50642)) (q (w 0x196c0378613101e 0x48408d82610d5e 0xbc52088b901ee 0x9ea20cc16710fe) (w 0x10640d88a290496 0x10fc44286a909ce 0x28dc0178a41044e 0xf140cd837b0f7a)))))) (q (q (q (q (q (w 0x2ac1648a171486 0x101c21e829f076a 0xf14190819b0912 0x1af220cc20b0f72) (w 0x10fc354841916ee 0x66c21e8a1710fe 0xc1220cc20b0f72 0x2f6405a8a3b01a2)) (q (w 0xf140cd84070832 0x14e411586dc860b 0x2bac26886bd0e12 0x82c57d859f0f72) (w 0xa7c43f83b5077e 0x1aa41a385c7142e 0xc840cd8489087a 0x82e2038305078a))) (q (q (w 0xb5c2cf855f07b5 0x82c5ec841985c2 0xf140cd8489060a 0x27a40cd420b880e) (w 0x352a182c43d080e 0x2d42aa44c389b6 0x2e5c203453990fe 0x29041eb84a68aab)) (q (w 0x27c418783dd005e 0x101c1fc8c730f7a 0xf40cd83c5087a 0x1bfc22687ed0aaa) (w 0x255c2a880d90c1a 0x89c1a386a907ba 0x31cc35e802f1482 0x101c105848d07f2)))) (q (q (q (w 0x14e40cd83c5087a 0x82c1828a37080e 0x1232182c4071102 0x2bea253c19b0806) (w 0x14e62008b250736 0xc142a8c4010919 0x82e10584070336 0xd9458680b1119d)) (q (w 0xf140cd8489144e 0xed41df856a8163 0x40c2aac29f060b 0xd7c01780b10d66) (w 0xf140cd8a2706ca 0x221a058c5af0416 0x66c1e2835f13e2 0x2c610580b1144e))) (q (q (w 0x83a105c9f10919 0x2c6014802f0162 0x2b4a306ca170919 0x10041da83bf161a) (w 0x1af618683448d53 0x27a237fc5ab0161 0xf140cd837513f6 0x78411389828e13)) (q (w 0x1e1c1ee84370ade 0x444828807100a 0xbc2e585c7001a 0x1ef616b83da8f73) (w 0x66c24489fb0862 0x3543394431878a 0x89c1e48671058a 0x221c25383dd0eb6))))) (q (q (q (q (w 0x217c42e81e10862 0xbc3dc87090fbe 0xf2605885ab0946 0xb14384c0d50cdd) (w 0x89c32888530ce2 0x1f8443088590eba 0x128c299802f0b8e 0x10c444383dd094e)) (q (w 0xb160cd80b10f72 0x1b5c2e08b5113c5 0x171c37886f7121e 0x194628c83c5068e) (w 0x6c412c8b3313c5 0x164c10f827b04ee 0xd1c2e385190ca2 0x3543514651878a))) (q (q (w 0x1bde3268a048de3 0x89c20dc41b0b25 0x15bc32887dd0eb2 0x1ec2440c02f0b8e) (w 0x220406a8883816a 0x221c25383dd058a 0xf2405887b90862 0x257c4b842c58dfe)) (q (w 0x27ea1e4c27b04f2 0xf140cd8365144e 0x27ec4318be88863 0x66c2008905078a) (w 0x66c1628401091a 0x369457142c58162 0x83c262856f08ea 0xbc2d584a31206)))) (q (q (q (w 0x14644fd82d705c2 0x11645288a3f14b2 0x2c40cd82c514a6 0x242c1e28347087e) (w 0x200414f44a7858a 0x23bc51384a6898b 0xf140cd80b1094e 0x89c4b7820e894f)) (q (w 0xbc2468a8d0c86 0x240c1b7890b0872 0xf14528819b0b56 0x190e16280b1094e) (w 0xf7437fc56f0ca1 0x66c2d5848d1206 0x129c1628a530162 0xb143218a591216))) (q (q (w 0x25bc113875a8c87 0x16ac43b885d151a 0xda43ef880106be 0x2c401783c50336) (w 0xda442f82c5104a 0x1ee60cd83c50c86 0x2e243bca270c85 0x255c429898f0586)) (q (w 0xbc2e585c710b2 0x190c16283c5068e 0x83c4b784a30f72 0x1d72440c02f058a) (w 0x220411387590dfe 0x190c1af8a8d0f72 0xf7405885ab078a 0x21dc253819b091a))))))) (q (q (q (q (q (q (w 0x1f7437c86508dff 0x16ac3dc802f0dfe 0x66c24683dd0162 0x344c3e54651894e) (w 0x6c40db8a2904f6 0x9dc12c89ba8df3 0x17b4108821f0dff 0x1be44f186dd0c9a)) (q (w 0x1cf44308a8d03c2 0x172c32887e310b6 0x190c1b5835f068e 0x2c42d587b9078a) (w 0x129c0cd848d005e 0xb8444b44a790ee 0xf14244845913f6 0x29440cd84a70162))) (q (q (w 0x30745364643858a 0x28a4637827914ae 0x171c29e81b1036e 0x102c6398a55068e) (w 0x66c1e28a51094e 0x26cc52b4651858a 0x9dc12c85b904a2 0x281410a821f0232)) (q (w 0x194436e864d0bda 0x172c2d5890303c2 0x296452984390162 0x129c246840b1792) (w 0x3504162819b14a2 0x190c246840b1792 0x83c23a84a714a2 0xb160cd802f058a)))) (q (q (q (w 0x286a218c4310161 0xf1405888f910f2 0x1234253819b0816 0x2c60cd82c50862) (w 0x1bdc38642c58b52 0xb1413084730cba 0xbc520843f10fe 0x285c1628bd88863)) (q (w 0x290451b82270862 0x66c0178407087a 0x10bc05885ad078a 0x21fc1308558885f) (w 0x7841e38a1710de 0xb142398b8517b2 0x172c203843d1482 0xf140cd8489005e))) (q (q (w 0x28a46378c24878f 0x10bc2d683c68863 0xf7420d43c78162 0xb142398893110e) (w 0xf1c2e38a37044e 0x15440178a411486 0xb161e3819b080e 0xb1616285ad0161)) (q (w 0x35c0258a1f18ed 0xed458683db0676 0xda405888f9142e 0xa41078a2706ca) (w 0x66c24482c5005e 0xd7c513820b078a 0x83c1e2819b058a 0x2c42d6802f0052))))) (q (q (q (q (w 0xbe017820f0156 0x2c401785ad0051 0x43c12582768053 0x2ac05b80b50216) (w 0x6aa017c0d701c6 0x66e02580b18396 0x2df2105c0290bdd 0x59c10987fb108e)) (q (w 0x1c542b88a0f11ba 0x2d1c2e782c58052 0xe5c214433b820e 0x4841418c530bc6) (w 0x24740ef82131b16 0x1c5455188b111ba 0x1e4a07cc02901f2 0x10fc55180f911ca))) (q (q (w 0x1dfa07cc02906f6 0xcec07c85cf04c2 0xf40cd80af06f6 0x3e6014802d01a2) (w 0x89c2b881670eb1 0x2bc0838b470b9e 0x9ec13b81cb04b2 0xb41bd80f9043e)) (q (w 0x7240d540f98052 0x217c5bb877e820f 0x2ddc3ef419b90b6 0x28ca19dc7dd0ece) (w 0x98412f87750ed2 0xb1445882130236 0xa4016871511ba 0x1d6c5bb873e858b)))) (q (q (q (w 0x1cc16282270eb2 0x173c10587010bba 0x41c057819b0676 0x2dc01680f906fe) (w 0x30ac62d80ab0752 0xbc01e80d10096 0x16a42a7843f0786 0xbe01484910642)) (q (w 0x167c1ed84bd084d 0x32141da853911ee 0xbc20c8a17053e 0xc12017c4910642) (w 0x1d6207cc8bb020a 0x174442f419b844e 0xa400c82c58b9e 0xf162e88814872f))) (q (q (w 0xa416287110bba 0x101e01687ae878f 0x1d346b480ef14ed 0x1066014880d0e56) (w 0x40c18286150ad5 0x2dc1ed82db097a 0xd440778b028837 0xa441e87370eb2)) (q (w 0x109c2038c52884f 0xe0c055802d0832 0x16a421f89290836 0x174c3d74407805e) (w 0x331c5368b4f1aca 0xe0c2af85a3047e 0x2b342038b4505b6 0x2a0c2a481d30396)))))) (q (q (q (q (q (w 0xbc232843f1286 0xa42d48a8f005a 0x250c0ea849e85b7 0x11942d482db080f) (w 0x34407c42db805e 0x2d416d832108c6 0x271a07cc02f08ca 0xbbc33e86971146)) (q (w 0xc842aa42db8052 0x101c18a8bb10f16 0x28a4541896302b6 0x16a40ea8b0b177a) (w 0x10660688790880f 0x106220dc34f0f01 0x2d444ee4419816a 0x1b44380853d084f))) (q (q (w 0x3443cc442f8a32 0x353405a842f05b6 0x1a6c2e9841b0f02 0x10fc20c85a9016a) (w 0xbe01780f908ca 0x1eaa07cc69715cd 0x3e438042db8052 0x173c1e640f993ba)) (q (w 0x204c40c876d02ce 0x9843b143cd8052 0x89c37e44198052 0x1dfc39f87670837) (w 0xbbc20c44398052 0x1d4420d87d4887b 0xb421c843d106e 0x10f43bf44398052)))) (q (q (q (w 0x59c21c85cf106e 0x1f742e7841a8873 0xf3421c885b0eb2 0x13440e58acd016e) (w 0xffc5478421142e 0x10fc24484010806 0xb401783dd0b52 0x167420e43cd8052)) (q (w 0x2d3c20dcb2f1602 0xc84547842103a6 0x119423189430532 0xbc1dc85a9079a) (w 0xb1401682da879b 0x1dc428c8abe85b7 0xa4162802d1066 0x171216dc2db15ce))) (q (q (w 0x1c040ed85770df6 0x17bc50786fd1112 0xe5c13087dd044e 0x216c3ac8779058a) (w 0xf1c16d87fb10ae 0xffc50b8029005a 0xf7421f84010806 0xe5e34f8ae685b7)) (q (w 0xa42e8802d1571 0x9343028acc878f 0x1c04217868913ba 0x203434e86970d8e) (w 0x2b9c01485190ba2 0x20ac406883d107e 0x16a421f83cd05b6 0x1ba42bd42db805e))))) (q (q (q (q (w 0x2b3420d8af0879b 0x10844a181570396 0xa642d48407151e 0x11941dc84630642) (w 0x2f4a203c02908ee 0x11dc476441b8052 0x33ec6bc8a6c8873 0x1d34077872b1616)) (q (w 0x10fc20d84390812 0x10e601683b907ba 0x2c043698aef1a8d 0x35e46a344739616) (w 0x2c2c239841d19f6 0x107623b834f1562 0x1074240802d1115 0x174c21c802907ba))) (q (q (w 0xa64232843f080e 0xee416d847708c6 0x109c4f1402f805e 0x101e113898e85b7) (w 0x89c20387890ced 0x173c3a580b70f0e 0xb424484010806 0x2414231833d07ba)) (q (w 0xa2414b8011052a 0xbc147800d0526 0x285a017c0290b52 0x59c21e440791b6) (w 0xc8419389ee883b 0x250c67d8b4e884f 0xddc24844399642 0x14644738ae688c7)))) (q (q (q (w 0x11d60c589d688e7 0x31ba24fc0291941 0x2c4a253c245140e 0x2c0a25ec2c9076a) (w 0x327c41f45398052 0x15560e18c6e8aa3 0x20ca2acc5190d11 0x2eda2afc80b069e)) (q (w 0x171e67d8d791616 0xc542e5c2430d4d 0x2a1a2eecb010622 0xa421445ef85de) (w 0x17ba302c91d0853 0x89c68e46158926 0x20542e885be8c87 0x48c39245bf9a82))) (q (q (w 0x2c2fc46518e6a 0x19f62e9880c8bf3 0x1d0a34bc02914f1 0x3504280469d81a2) (w 0xee416446a79026 0x174c64146dd876a 0x1bde01487148dd3 0x22c237cca2b1479)) (q (w 0x1b741d246fb8052 0x226a1d2c02f0592 0x2e9236ec26d134a 0x121a386ca17009e) (w 0xa424144878052 0x10ae014842a8907 0x1202242c0290909 0xa41e844818052))))))))) (q (q (q (q (q (q (q (q (w 0xf4e01483d287a3 0x10b21e7c029079d 0xa419c442d8052 0x1c460148a768673) (w 0x29d2233c02908cd 0xa455b47158052 0x1e0601488888ec7 0x2a8a2e6c0290b99)) (q (w 0xa445747898052 0x1c5e01487168f57 0x154a15ec0290579 0xa458f45538052) (w 0x2be01480ae8f5f 0x2a5a3dcc0291119 0xa41ce47cb8052 0x1fee0148bec873b))) (q (q (w 0x2a9a437c0291131 0xa456648778052 0x21fe014891e90f3 0x2e82440c029141d) (w 0xa461948858052 0x22260148bdc910f 0x13f2445c02919c5 0xa44b944fd8052)) (q (w 0x1fd601487f4911b 0x2f1a449c0291a31 0xa40ce48978052 0x11060148440833b) (w 0x342a2b8c0290ae1 0xa404848998052 0x976014825c8123 0x36fa451c0291b3d)))) (q (q (q (w 0xa465c48af8052 0x19de01486769163 0x9fa45ac0291881 0xa437e427f8052) (w 0x22e60148aa48dfb 0x62180c0290601 0xa468740198052 0xa601487ba917f)) (q (w 0xda44028ccd11a1 0x2f8a3ddc369091e 0x1f223ddc7bb0822 0x7540e588c59672) (w 0x2014248848f0842 0x33ec4e248cf8f76 0x23b6590894311cf 0x1bc47ac1ab015d))) (q (q (w 0x240e27784fe91ef 0x2712484c23f17e9 0x28a459082791356 0x1cec03780af0396) (w 0x205c2e488cf06f6 0x1a4c1e847bb8f76 0x172454d83ce919f 0x8e40e7827a9217)) (q (w 0x245e0f4878a921b 0x1684277890d06f2 0x15aa486c5ab0472 0x16ac2d486b31702) (w 0x1c1c247491b8802 0x243448d81fb0b42 0x1f4a0fdc5a90d66 0x21cc1b48315022e))))) (q (q (q (q (w 0x1f14273823f091e 0x16a420081fb09c6 0x1066226841883f7 0x258c0e981171791) (w 0x165c2bf85a90aba 0x2c2424681fb0b36 0x2a0c2a641fb8f76 0x236a2a6c11102a6)) (q (w 0x1dda383c9fb0822 0x40c2b547d384c2 0x2c5c57583b50d66 0x16a40fd8c8518b6) (w 0x316a081c9430f76 0x1e2c08b8305142e 0x236c4818103062a 0x16ac3dd81fb1a06))) (q (q (w 0x7f41bc41038f76 0x45a48dc27711d6 0x73c48d8a1704ca 0x165c2ce827b04ee) (w 0x2c845a28a8f0d66 0x122420887bb0b52 0x1eec2d581fb0206 0x2b540fe8db68207)) (q (w 0x91411f8c2483f7 0x206c11787d48f77 0x17b444d481b905e 0x17446a346a18d42) (w 0x247e122823f1237 0x2014386c45d0e19 0x34405a866e924b 0x1df40698834925f)))) (q (q (q (w 0x23e249bc4530886 0x168a354c3650d52 0xb1a49cc233196e 0xdc466f4945804a) (w 0x12424a9cc6d0136 0x64c54449578842 0x14ac63f4961961e 0x29c068866e92d7)) (q (w 0x1eac46b848092db 0x19ba4b7c5d707ca 0x346c3524973814e 0xd1c1a2888505d2) (w 0x89c451885312b2 0x221623788170bb2 0x21846bc8c3111cd 0x1d745d6885d110a))) (q (q (w 0x32f406987e1106a 0xb423b892f104e 0x3844e089c4910b 0x2214473c26704ca) (w 0x2cc00e8025126e 0x1d74077873b0cde 0x2ef2442c0d112e6 0x2182483c1d5120e)) (q (w 0x22c5ed834712de 0x235c1a38480926f 0x26b442c87ab15da 0xb423788170ba6) (w 0x147c1f182b692f3 0x17142e189790b1a 0x22042b88b7d0426 0x7bc401884b04b2)))))) (q (q (q (q (q (w 0x82c38085cd0c9a 0xe1457e802d0bb2 0x1f242ec89c50d2e 0x24dc0e481cd03a2) (w 0x1114016890710ba 0x209c06a88350092 0x2a405589730fc2 0x3ac076875d0e76)) (q (w 0x27122c6c8850efa 0x2712442c243047a 0xa841e84937953e 0x2c2c597893692f3) (w 0xcc1c280c0926f 0x77c26e84db079e 0x1bec37e860b0d26 0x21740f785d50f56))) (q (q (w 0x21845d68a3d07d6 0x313401687e111ce 0x19bc00a80b3003a 0x24bc0698827106a) (w 0x17cc2fe8937043e 0x3c406886191616 0x1dc06c875d0b1a 0x17ce632842a8183)) (q (w 0xb43d586970d3e 0x34440b866f002a 0x20d43d6884b0686 0x173c50b82cd08ba) (w 0x10fc402872110c2 0xb642c68841091e 0x123c0278a17104e 0x13e2c68841100a)))) (q (q (q (w 0x2dcc63a82650c4d 0x34404183bd0172 0xc44434835f11f2 0x33ec2aa89c48bfb) (w 0x17f45aa48e78622 0x2104473892f05be 0x13c29980c10b1a 0xb3c42945fd900a)) (q (w 0xa437e8023004a 0x3443f082270cde 0x1d7443085d50032 0x6dc027834707ba) (w 0x30439d85fd0f92 0x21043d18b388053 0x1f24402804f0b1a 0xa2027c0c10bfa))) (q (q (w 0x84a014c04f005a 0x17342b8864d16fa 0x2ba027c02d0ec6 0x87c0a6804f035a) (w 0x23642e7827b0fc2 0x99401689c503a6 0x291c1de8b7304b2 0x212c40289e91792)) (q (w 0x23b443089431006 0x1634420802910ba 0x1082027c75d0182 0xebc33743bd83a6) (w 0x72c3e48b391386 0xb641de89c51452 0x250c0278489142e 0x2104402802910ba))))) (q (q (q (q (w 0x209a014c0c10b1a 0x137c455892513fa 0x200c29e851109ba 0x201450b82cd0f5a) (w 0x11c2027c8610ba2 0x6c40dd827904b2 0x643f08227009e 0x2ce405788e710c2)) (q (w 0x82c36886ef0e02 0x10fc39d87ad1006 0x17444028a17059a 0x13e40b858d1082) (w 0x13a238cb7f0031 0xd1c1b2885d005a 0x12342488a17080e 0x210440280c10052))) (q (q (w 0x5b2014c75d0b1a 0x1b9c31885db00e6 0x7d4290857b05e2 0x170c21585710126) (w 0x984214889b13c2 0x17b4368870105b6 0x1eac2e6820b0d3e 0x1eb44018587005a)) (q (w 0x10fc1d48347102e 0x31cc2468459106a 0x1df4074873b100a 0x1634420875d0052) (w 0xa8c15685f2809f 0x8b2060c3d1079e 0x84410981db033a 0x1734105864d0da2)))) (q (q (q (w 0x643f0802d044e 0x1eb4401804f10c2 0x201463983a9068e 0xa43be80e90e76) (w 0x13e2c688410eba 0x2dec29e81b10791 0x1b4426e84db0af2 0x200c10586fd0f02)) (q (w 0x89c01680290f5a 0x21843ae80190fc2 0xea402783dd0816 0x2104402834718e6) (w 0x1df4074873b0b1a 0x14f2027c75d0052 0x4240d886670692 0x171412c826304f2))) (q (q (w 0x136c2bc857716f6 0x1e04368870109ba 0xb4113820b0dfa 0x212c43080190fc2) (w 0x3020cec7ad1006 0xb43d586930d3e 0x27d4413845b106a 0xf7421f819d0802)) (q (w 0x20140278491091e 0x163442087ad1096 0x205c014875d0efa 0x368c60188b6809f) (w 0xb411388a310a6 0x201443080190fc2 0x30841ee85330eba 0xdac6738adf160a))))))) (q (q (q (q (q (q (w 0x210440285d1009e 0x1df4074873b0b1a 0x2712027c75d0052 0x12441de80c1971a) (w 0xdec1c98bad1452 0x1cec027885d03aa 0x1d74014877d01d2 0xa62c68841100a)) (q (w 0x72c3e483411671 0xb04193854903aa 0x2014248848f151a 0xa42c688411552) (w 0x67605381b4809f 0x9e40c588c71189 0x5540ce8885039e 0xda4206848d0782))) (q (q (w 0x2014027837b147e 0x13e014858d1082 0x1f24090811b1465 0x46416d8859141a) (w 0x193436887010426 0xd1c37d85cd0416 0xf42468491087e 0x21842ea89730192)) (q (w 0x304c11b82470fc2 0x2104401884b043e 0x13c42e80290b1a 0x422064ca4f02f6) (w 0x84c07982250c36 0x75c0af8b7d00ee 0x1eb4401884b0f92 0x82c38041f583b6)))) (q (q (q (w 0x18cc0c085c5046f 0x6bc08c8213044a 0x94c0ed81f50332 0x212c32685ed1712) (w 0x1f8405d858d0f5a 0x175401e80a9005a 0xa44b9804f10ba 0x44c22685cd09f6)) (q (w 0x3543be88eb106a 0x96413d80d10096 0x3244428277005a 0x25cc027885d0baa) (w 0x2f3424741818052 0x146410583470e02 0x6c40c088590fea 0x221413b825904f6))) (q (q (w 0xb42c688410192 0x13c42e85d50052 0x2140ce404f90c2 0x12440aa8bd1014a) (w 0x9ec0278415091a 0xa4064888504ee 0x22a014c58d1082 0x59c15e404f98e6)) (q (w 0x3264968018814b 0x133a0c0c1830bc9 0xe3434b41f5826a 0x63c0ca808e84c7) (w 0xcae19580e6864f 0x2a2a04bc097137d 0x9042d343bd82d6 0x103600486f28483))))) (q (q (q (q (w 0x172409181e10dc1 0x16360f0890a8af7 0x1c8a2f9c4e31a6d 0x31cc2474185830a) (w 0xf4c302868c8bfb 0x186e48287ea8c0b 0x4a318cd3715c9 0xe3421446338022)) (q (w 0x1b861c683d28d1b 0x2fe401380090d79 0x1af610586d0804f 0x18d40b646e78a7e) (w 0x5c459f416d85f2 0x18d634983d285f3 0x1e22379c2370b81 0x13e410747239566))) (q (q (w 0x20a42e7801889f3 0x83c0ea827b0472 0x1d3c0e484f89053 0x83c04880eb015e) (w 0x17444d0876f005a 0x254a27cc829104a 0x2354104804901aa 0x2cc159823911d6)) (q (w 0x13e440e80190192 0x1fac10789a10ba2 0x1c5a064c829104a 0x31143b744f99426) (w 0x24600820e8edf 0x1d3c074876e9053 0x20a4064872d0152 0x285c2fb40a9841e)))) (q (q (q (w 0x110c24140c99552 0x1d3e100894c8e5b 0x1c5a3b7c23f1aa5 0x174437948298d8e) (w 0x22162b686f38a32 0x1eaa462c4450855 0x89c3c048e78d0a 0x242e10586ee91db)) (q (w 0x14e227cc2ef09f1 0x26c43ed49258886 0x1bd249bc7e30baa 0xd2433546f591ce) (w 0x54c6ab43498696 0x14e21a5c27904ee 0x123a4a9c5d308a6 0x233c3d549838842))) (q (q (w 0x1d9a4c7c2ab119f 0xb43dc499181a6 0x21de2b788769333 0xb021bac37513f5) (w 0xd041a182d985b2 0x123c16c8490933f 0xb1216cc3410686 0x188a4d0c8010e42)) (q (w 0x267c67349a58412 0x26be2268778935b 0x123a414c8290a09 0x2b442e649b1933e) (w 0x27060f082bc9367 0x270e38e82270e79 0x1f04500804b195d 0x13d2119c1130466)))))) (q (q (q (q (q (w 0x168408989d385ca 0x59c44b49f79b6a 0x40c43049fd90b2 0x281e2e885cf10ba) (w 0x10824d8c9b111a1 0x16ac1bc4a0f90d2 0x28561a787f49427 0x1b8250cc3e70e39)) (q (w 0xf5441f46e18556 0x2ac4126883e87ab 0x3961eb80e4849b 0x16600480590075) (w 0x210441582631039 0x286e0e4827a903b 0x1dca511c2391a41 0x20ac41e880d083a))) (q (q (w 0x23fc3f3441d929e 0x28be51f85449457 0x1c824b0ccf312c1 0x28de3e787d111f2) (w 0x7a42bf83790f19 0x1e362f9880086f3 0x227a51dc3e707a1 0x11c42d085230776)) (q (w 0x1f040048a270466 0x27aa119c0190472 0xf5c29143bb8392 0x323c442862287af) (w 0x62c2d488130fe2 0x246413a8db504b2 0x8e40168115037a 0x29b2238c8150032)))) (q (q (q (w 0x8e409586231b62 0x133a291c4710032 0x168417284f50612 0x245c49c81ff1b56) (w 0x1f9c11c81c3143a 0x148c13d8019191e 0xc2600c823908e2 0x1acc1bc89ab0179)) (q (w 0x9d448c85a90b56 0x36d205ec0190472 0x2f46c486230412 0x6411c891904ea) (w 0x36d405b8232817b 0x8ce00c8239026a 0x8e41198d890565 0x15fc31342338032))) (q (q (w 0x8cc48b8c8f0c46 0xc2405e81c3037a 0xd1205ec0190472 0x63c15942339142) (w 0x8c00c814b0d56 0xc2600c823904f6 0x44c00c823916d9 0xd0c1a386e686f3)) (q (w 0x1d3c0d884d10982 0x11c600c82b31452 0x148e1b589ad15bd 0x4f41bc8471107e) (w 0x2bc04883090226 0x63c355413d8046 0x3622184cc8104f6 0x7440e682b3122e))))) (q (q (q (q (w 0xde6647823904f6 0x9646c485b916dd 0x16e61bc801888e3 0x24423885510d01) (w 0x16a412c8c8f03b2 0x11c600c82391b12 0x1e8c40085190ff9 0x170c2e0843f091e)) (q (w 0x16842b68471046e 0x9646c481570b52 0xacc13d8b6d094e 0x6411c813d0b72) (w 0x63c3c5413d815e 0x9ec0a58b6c846f 0xdac58282ca88e3 0x32040fe82368597))) (q (q (w 0x8de11c82b304f6 0x6415982591101 0x11c464745b983b2 0x2f400c82390b72) (w 0x116c131880a88e3 0x29cc40b8809087e 0x26c25f8a130802 0x29b4104874f162e)) (q (w 0x320411b818f12ea 0x11c4159827b06f2 0x24409e87e7101a 0x6411c80bd015e) (w 0x130416540bd805a 0xc244ba84110e9e 0x286c159827b19ce 0x1ba464782390046)))) (q (q (q (w 0xb1411b80bd078a 0x23e44d0413d817a 0x102c1e285d11002 0x2f437484a711d6) (w 0x2f416282350226 0x8de16280bc846b 0x2292165c239149d 0x351c1598b6d134a)) (q (w 0x8d409e82390596 0x2bdc647413d846e 0x8d60f48d030ede 0x2f605e85d10279) (w 0x150c05980e50685 0x1f14059c8a515fe 0x251c2d084ed162e 0x39605e8239191e))) (q (q (w 0x323c0728a4f0f15 0x8c422440e58472 0x8de2e78764827b 0x123c21081cf027a) (w 0x24a41b48a2b11a2 0x2432072c0bd01ca 0x251c58b81ed0ad2 0x168427680b30032)) (q (w 0x323c4a387c5162e 0x2f407280190472 0xd04284823a8167 0x16041fe8b0f01cb) (w 0x25d44da878d0f8a 0x7b611c85330436 0x7f410487c515a9 0x7b611c81ed15fe)))))))) (q (q (q (q (q (q (w 0x2b540118b590d55 0x16ac1b0802683fb 0x65c0fd85490b52 0x7f43c5855d16b2) (w 0x366a013c23915fe 0x9e0f68027039e 0xd0c35a80e50a89 0x9c00c892906d2)) (q (w 0x62013c0bd0166 0x236401340b39252 0x173c40c4027817a 0x29b20f6c01901cb) (w 0xacc13d805b039e 0x2f40f6823911b2 0x72c17d4027804e 0x33e2013c0bd004e))) (q (q (w 0x13c462140bd838e 0x7b61f28482838f 0x7ee0e8824304e5 0x1b7a0fec0a70de1) (w 0xfe419e421b853a 0x5be0b788c68477 0x1cb2139c26f1151 0x17cc4b042fb8ba6)) (q (w 0xcf6226843c8613 0xb2202cc11100b1 0xa4c15d42c9920a 0xd8614c84268577) (w 0x17e21fec15b0a99 0xb42e64421822e 0x10f61e28d8c884f 0x22e2224c5d1115d)))) (q (q (q (w 0x24141d244718ba6 0x13c61428662874b 0x22c20f4c1e91425 0x174421745098bb2) (w 0x12f648284bc885f 0x972000c0030001 0x175409940038b9e 0x9762758ae08267)) (q (w 0xb121ebc02507ad 0x175445144eb923e 0x15362e788768a8b 0x11ca2aec5d9117d) (w 0x15fc0f444738ba2 0x6002800083d3 0x2a001c5870005 0x2652002c243047a))) (q (q (w 0x97c5e0456989c6 0x8c40e782368b03 0x8c6162827704f2 0x1cf22dcc5cf106d) (w 0x65411b45d98b9e 0x7545d6808b1452 0x2cc1628c8106f6 0x2ce03785d88117)) (q (w 0x9fe045802704fe 0x1bc0c588c7015d 0x236413f85d90462 0xb1404585c9004e) (w 0x22e51180198032 0x7c04483290bf9 0xb942058b6d19b2 0x1d3c58b809b0c46))))) (q (q (q (q (w 0x24b4089813d0412 0x9ec52786e911d6 0x3642e888010566 0x1dea00fc0190472) (w 0x22c257809b8ba2 0x8e413d8a4f0296 0x1322118c01f0032 0x9c65680af0ba2)) (q (w 0x6411883790b92 0x8c4527808a8463 0x8e400f809b095e 0x13c41e7401f8032) (w 0x1c5c19a894a8463 0x33643da427f919e 0x7c13f87eb06ce 0x9c26881b1125a))) (q (q (w 0x102c20083dd05ca 0x4f463c862316da 0x22c1048b170e9e 0xacc11c827b031e) (w 0x594118427f8032 0x225c15682a30d26 0x209418788cf0f56 0x21243d4885d098a)) (q (w 0x21e40f4802d04fe 0xf74200840b097e 0x2c5c63c862305ca 0x4f4104874f0232) (w 0x6c400f80270116 0xacc11c827b031e 0x34412742318032 0x3562127c0190472)))) (q (q (q (w 0x9fe01383dd131e 0x320413f87eb049d 0x44c656887911d6 0x55c2d0856504ba) (w 0x9ec0a58719191e 0x8c425384010472 0x8c6016801f0032 0x30bc267850f1539)) (q (w 0x9763048018849f 0x194a13fc2cb0031 0x6411c8ad5122e 0xb2c097879c8597) (w 0x8c4065809104fe 0x6411c8c05003e 0x7c06580910fe6 0x8e4602412f8462))) (q (q (w 0x32c04887f30032 0x1e7213fc231003e 0x244097827f0272 0x4be118801f0196) (w 0x24fc45d8025049d 0x6411c81351202 0x251c4fb89388273 0x4e42d48c750c4e)) (q (w 0x6411c8c8f025e 0x24e44e985a0849f 0x8e46da835703fe 0x64647812f0272) (w 0x9fe52e8afe83ff 0x7fc11a824f13be 0x93e00c812f0272 0x31a213fc27f0031)))))) (q (q (q (q (w 0x16a464e827f037a 0x8e40ff8235049e 0x7fe09781390032 0x8d404583b111d5) (w 0x7fc09580190472 0x2be2095c12f0272 0x8e463c812b1b62 0x4bc0ff80190272)) (q (w 0x20ac1e38b6e8257 0x2382097c94f107e 0x31e4550814b0412 0x2445fe41398012) (w 0xde409e8a1d0196 0xacc13d8139191e 0x7c00c8239004e 0x4e609580110462))) (q (q (w 0x9a09ec3790031 0x32c048813d17fa 0x133a09ec231003e 0x245c49c8dab054e) (w 0x246423681bd143a 0x9c1978c8f027a 0x4e409580110032 0x8e42d488e2804f)) (q (w 0x8e42d08db10032 0x253c40e413d8032 0xb40f480b701aa 0x4ac00481310ac2) (w 0x32c00f80910472 0x8c40138139026a 0x23ac1048b170032 0x158409e84bf0566)))) (q (q (w 0x8e409580090262 0x4f609c80270032 0x68a0a5c8e50d5d 0x59c0a58639144a) (w 0x15843b9813d107a 0x2400c8239005a 0x24409881190256 0x4e401381350196)) (w 0xfc231003e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5679322303629496983598779609522183),(1,73148867559734886309281848),(2,101716369547399),(3,14499438098204019736582),(5,98967590600839),(7,98967590600843),(9,79174099320848),(12,2031799),(15,1966263),(16,936858134101762188),(20,16241279009),(22,63),(23,1094496220117393614),(27,7822338328240803946633),(29,6494010602255776055430),(31,13651113095330339184727),(39,8301989702954741014668),(40,386577386038278515699307387713842307014662),(41,14631010439),(44,792728652374745227),(45,9187564020133684224177),(50,918831641232777354),(60,9150431837357253959832),(65,106664910250122),(69,100617394946216),(74,8855446057364291846193),(75,4280162589091381608503),(77,131951865372700),(80,74962293200719305290121384),(82,70375925235759),(84,14362001441),(86,74962293200719305290145960),(87,11677450286),(88,16174669994),(89,1116971881082773551),(94,132506654728361),(96,599225850130424018331696767090),(99,977395478617530508),(100,1085491218274820249),(109,1053939081573400714),(114,136353267327054),(122,1013427026764472460),(124,4169446096402129739836),(127,74962256293718161173332102),(128,106664104640646),(129,1121528813466951794),(130,15234842758),(131,11745443985),(132,14905419600110310195234),(133,106663970422918),(134,106664238858374),(135,106664775729286),(139,107214464712872),(146,2089335797133173826439968242941962),(148,6126015639875800311292665824362536),(151,73451098987670276716363855),(153,511845826791348923105117836143194284433425),(157,819750800968704134),(159,1035927981128999046),(165,229255355424797),(167,133056142303399),(168,8855473062466562695215),(170,123709555024025),(172,11812544649),(180,916150591401302634678472015922),(182,262466865186225998015146319882),(183,132502896615563),(186,95669055742090),(187,128654404575370),(188,128654538793098),(192,123616354679158742884614178),(194,21073076269),(195,128452353101016640017219596),(196,284382826461049323985725200715683561198271146594943005),(205,8633760840166997958711),(206,68010047175517434285293712),(207,122407908650548009959440401),(218,557138306461838821665126088838),(224,9150670557278186627245),(226,96218610188433),(227,72846082621489861283414185),(241,1121523865061097589),(243,11289920813158069854226),(245,12215287987),(246,106390195037559124419862560),(250,1040455772025577647),(253,103365435662481),(254,128657558544490),(261,27717009470),(263,14362787926),(267,11812593820),(268,120409543843974),(269,1085496718383653069),(270,170436718387255),(277,238051448447005),(278,7464226349788575595481029014847522),(279,108202698242195238399959087),(281,13893214406),(283,1116991675178483841),(285,1013429227600052344),(288,9187577554574280925337),(292,1121523315305160857),(294,1080987069696835665),(296,172627352502314),(297,21072674866),(298,15772016813),(299,549957784193497929607120731413282958934050),(302,1499312),(305,4722884447410435317822),(309,129206240805039),(310,1711434386572533789),(313,11142297321521979711530),(318,96768768704680),(328,16712007861),(344,13355924648408021327914),(345,16711647415),(346,12027736546106405347334),(347,297140974714950986839901093940),(348,172631043530781),(349,123708951306375),(350,8590344234),(352,121510599155912),(354,16644964481),(355,963883583378350214),(356,8486475169637500305608),(359,127006881923177),(362,127243279833567804797796360),(364,15101198543),(365,14021182882811719942224),(366,109413823348873),(374,8523364149786171228294),(379,12175256455500821782538),(380,129204361732241),(381,1585320401255989280),(384,4868288383326301830103629057163326),(386,1094498969097773234),(388,9187573055923462873261),(389,981897982156300426),(390,1053962173263995018),(392,11745468573),(393,21073649693),(394,124806650757288),(403,936852637952909448),(405,596757829656280904789178687636),(408,13097638680886774136866),(411,13355929156954645651498),(412,1504246261309063238),(413,72544183072845146815381551),(414,481935193209651229),(420,123314603015258981840576578),(421,12617941163),(432,1117025214175879373),(441,1085484072456175761),(442,8892344074954895663298),(446,1008923428546789520),(452,499769),(457,132506252443793),(458,916177787583101432530488442964),(459,1932103070188789839),(460,1540284404713799705),(462,508965588744929342),(463,16711647385),(464,119861130461395),(465,133055269994707),(466,69521389070625237620080840),(467,133055538446547),(471,13893157003),(477,11745239179),(478,17780452909914999316148471765338963974),(482,131955220815950),(483,508965587939713103),(484,1116992774958448792),(485,75264561576121164908560528),(486,14757935755252007075892),(487,188022394642514),(488,188022394642502),(489,188022327492678),(490,8855446079355061403737),(491,15436816583),(510,8892384607350803603625),(514,1121515618656944322),(515,8892344074954694213789),(518,126458200187019),(519,1630361895557480459),(523,1121528814205796553),(524,50032745463837),(525,436899747295903776),(526,70730425570698807533633583),(528,98967791960232),(529,74962293182682366792278184),(531,3539072),(532,190221686366290),(533,190221686366282),(534,190221619183690),(535,1855545176065015888),(536,136901010251948),(537,8929151952371149840465),(538,927820697337643055),(539,14429536280),(540,1121528813400072288),(542,114856808354500720858873916),(544,4722803382066447106080),(548,522479686363349054),(561,123709555286161),(562,123160135155868),(563,12987016787981636993041),(565,522470889196339260),(567,4169401060405654708286),(568,436897546527571997),(569,4280153590688555688015),(570,12685000875),(576,12987084341976316444752),(577,12987084341976316444704),(578,12987084341976316379168),(579,12987084341976047943712),(587,194620672491619),(588,194621209362531),(589,194621209395299),(590,1094503917638443174),(591,3383424),(592,16242229475),(593,16242262243),(595,16711876777),(606,69521536658088626178605256),(609,36223917336507185890803143574433398824),(610,1080980472493310064),(620,1085494518890553551),(623,9150675058121249792105),(626,1085496168560730313),(627,132506856513705),(628,69823804974949734531809414),(629,131953811882113),(632,2332724718724998253256490438705158),(636,38689611206323248063561770),(638,940939006663134092960362627115),(639,136904768684201),(643,8855139796093801996316),(644,36574175471427284732862526),(646,1058472921260548303),(648,111225898279992691517685777),(657,15101190289),(659,277331515939561726010775109666),(662,118209714241560),(663,8892371098751817441474),(667,819750794995089425),(668,4722803382616404246560),(674,4464621029226359275576),(678,544998784078938174),(680,1080992568462647392),(681,114860719424489438063583261),(682,16711540905),(684,13355951674953587875887),(686,4169401058206027333664),(687,8855419053355559501905),(689,12685066419),(691,132506990731433),(692,75264524642092373029290156),(696,8590426154),(697,136905574064281),(701,2616718075720597477495748226834474),(704,1711438234930470957),(710,38992100830073345548943415),(732,136354072633434),(734,1013424279059447961),(735,114856808354500722469601358),(739,1121522761589727334),(741,11745435801),(742,28992077886),(748,136349106577424),(749,14351864145614343323654),(750,124806315090073),(751,14315123789751604543522),(752,14942159955973048975366),(753,15089733908562725388294),(754,15089887040847405711394),(755,9150639029324163661929),(756,1616826354845016102),(757,2810167),(758,3547451),(759,13355951674954057736271),(761,136905372786883),(763,1085491220019953817),(766,1013430876666085521),(767,130304812982428),(768,3318037),(770,414381199336292422),(771,3449113),(773,3514649),(774,1013428676837523613),(776,3416349),(777,3514653),(778,13356465088610716835919),(781,14497112150),(782,3350817),(783,14499591230488700059682),(784,14647165183078376472610),(786,14499591248083033849922),(787,12081045679),(788,1117012564825276509),(789,3186983),(790,8486511180284925698087),(791,8634040080387332194393),(792,8560329705974331457736),(793,107212048482320),(794,235851083300934),(795,3187043),(798,3481903),(799,3547439),(800,3186995),(801,93696215596104448922214425),(803,1121520016233693378),(806,3547447),(807,247605237042488134778759692312),(808,8486322008206566809616),(810,111829881547431942942285874),(814,1711434386572542012),(815,9262121061),(816,3285347),(818,8486466127797655748697),(819,14942313105852063088706),(820,126453099315302),(821,15052993570294320398402),(823,133050169081970),(824,9150666051479267909830),(825,131950657454192),(826,85771169087516),(827,614090803520849338431288574008),(829,977395481838755980),(830,123159127793742),(831,72846340916443688849703106),(833,3481935),(834,3514703),(835,3187027),(836,13355929156955451023407),(837,74961665921321318558793817),(838,1558308699163549783),(839,3449175),(840,1121529362955043000),(841,3514711),(843,576511335945879614),(844,4243165518152532951095),(845,123155839500384),(846,86321864425496),(847,3514715),(848,23287185437),(849,128652122570858),(851,109416642166234889975349290),(852,616566683415326501548720775362),(854,1089990967061004381),(855,172630506594333),(856,53332421574688),(857,15705358563),(858,136355079839911),(861,8855495627750747005067),(862,24764219454),(863,3449191),(864,15200693644017212915800),(865,9150598488137800417432),(866,3416427),(867,3481963),(868,1013428677642829969),(869,128657491853515),(870,277331515939597768003812868140),(871,436899197540089888),(873,98967925956720),(874,1116992770998689846),(875,3481969),(876,122408203798455938494070850),(877,16242204843),(878,544998782937743389),(880,12618090917005437362255),(881,3449203),(882,810742502202212376),(883,4722875446807511941168),(884,16107962497),(885,9150666051479267508390),(886,222109000089699),(888,128657558388842),(889,522479686363103292),(890,316944992623171196288982704190),(891,28186771518),(892,74962256100039186598527120),(893,576494840922431538),(894,4722911475605067776056),(895,172635674533943),(897,63225945579558),(898,123709823754443),(899,9187564039927443972290),(900,133055604899954),(901,131950724382748),(902,73148535495878545505796253),(903,8634085150470546735193),(904,4722803382616941117472),(905,114361021833361),(906,544998782736515128),(907,28455206974),(909,1515699),(912,1121520016233611421),(913,4722888963653842223154),(929,83572145831960),(935,136904768463029),(945,4722911452513108901913),(946,1116991675178483832),(951,136905507012789),(960,4722911482202137542712),(961,129206576603341),(963,100064820248630),(964,27918336062),(966,136904701403248),(968,113258959781966),(969,11585609220668430663727),(970,113811198656646),(972,119856029548634),(974,123154564431968),(975,1013426478284062914),(977,9187491977934554128578),(979,118211661660367),(981,28723642430),(983,576520132038836253),(984,136348703965304),(987,8523413693231168536710),(988,4722803380417380991008),(989,1121498023853416620),(990,972895731106586825),(991,9150548930945954291766),(993,113643749955257346237980728),(994,1121530463808970936),(995,16309338339),(997,576511335945814063),(1001,126454307012669),(1018,508965587134169136),(1019,74962366951659658565591218),(1021,4722888963654916128830),(1037,7261672156419722481872720093634607),(1040,136349979033720),(1044,4722848421910810181674),(1073,1094495120404390089),(1074,8892285520462017511618),(1075,196819561537571),(1076,121510599205058),(1077,13893189713),(1078,1053962173465305226),(1079,4464634545523806371902),(1080,544988887333396512),(1081,16175136941),(1082,65893098771575326854807584),(1084,1425454),(1085,8302012229201295851673),(1086,75264524655623515695136942),(1087,544998783004950588),(1088,8590426162),(1089,136353871380600),(1091,4169446089253357748241),(1092,3473521),(1093,62129588420650),(1094,576519580202450991),(1095,7600743172038122463310),(1096,8855473062466563088465),(1097,4722803382066648186909),(1098,3481959),(1099,4722645732437975711782),(1100,70376462188599),(1101,21072592925),(1102,9150666051479267770566),(1107,136355885252781),(1109,299616854756740847033538379810),(1110,8855419025868775497821),(1113,13960339527),(1114,7140022264638931450027757563289632),(1115,74962256293708266441556106),(1118,16443179189),(1120,208915330334773),(1121,517290349550164463064450039035319344791586),(1122,1558298803491651613),(1124,1044962122311065775),(1125,1121520012542247048),(1126,123709018415257),(1127,576509136654090302),(1128,132506252411087),(1129,12617973809),(1130,117657006293078),(1131,3514721),(1133,132506252411081),(1134,3449143),(1135,1896049531741986854),(1136,98967791927435),(1138,3416379),(1139,22482518078),(1140,136903225057464),(1141,12349505692),(1142,38690090862199910749888537),(1143,8302030249097497796802),(1144,1040449725382910154),(1145,1941677),(1146,96768432259118),(1147,792726998207676433),(1148,1013426478418354370),(1149,1657386792527921232),(1150,15100256337),(1151,13960339651),(1153,136905372663977),(1154,14497276099),(1155,132501419991180),(1156,136903694917813),(1157,25301090366),(1159,3416445),(1160,132503769120943),(1161,14315123807345938333762),(1162,1121520015293784209),(1165,1080962878159519873),(1166,3416411),(1168,1013429227130282184),(1169,127008023118031),(1170,4722803382066648432672),(1171,1121520017038917777),(1172,16644833409),(1173,1085495068646301872),(1175,133055336652914),(1176,15101190349),(1177,16174776493),(1178,131951596937240),(1179,931005871429744064899861381174),(1181,8486484121853924925523),(1182,8929260079443331440723),(1184,13208413754460270542886),(1185,16174653597),(1186,117661570236615),(1188,132505715417264),(1190,1121523863249158325),(1191,123159933321309),(1192,131957301846188),(1193,436893148481060893),(1194,127005338452137),(1195,8892344074954157342896),(1196,127007553347719),(1197,9187564039927443767453),(1198,101167150760092),(1199,1116994424628682904),(1201,1085496168627437740),(1202,8892384587557446713513),(1203,118211460325511),(1204,8486484158686758821927),(1205,9187564045425672847533),(1206,133051444306034),(1207,4464548965584940433470),(1208,103916265373852),(1209,133051175747698),(1211,69823804979453883109982342),(1212,188029843734615),(1213,1089968428347703312),(1214,3416435),(1215,8154433776310325674119),(1216,123708548259985),(1217,8892344072755134087344),(1218,136905439895721),(1219,1085496718383251629),(1220,13960339591),(1221,1666398390298755122),(1222,1666398390298755127),(1223,4722830402015615115326),(1224,120408737497116),(1225,128654740119690),(1226,75264524646595972656660652),(1227,57128239009920278980599942),(1228,576514084523606048),(1229,132503500562588),(1230,1117021362126258219),(1231,121510599196879),(1233,108202661326189092844003375),(1235,129206509420683),(1236,11745411217),(1239,1053928081825964123),(1240,132506252345551),(1241,576494840855281702),(1243,1666395090623021111),(1244,1035927981598785670),(1245,172631043571767),(1246,13651135613328006242354),(1247,13651113095329869389879),(1248,70376462147626),(1249,9150269686871960772624),(1250,1089970077414260850),(1251,12322906976431257542726),(1252,70730204169238078947467402),(1253,1040455773166624934),(1254,282280555275775397087943393298),(1255,123709555384477),(1256,1013430327178813634),(1258,1558298803491717149),(1259,11678351531),(1260,15101296841),(1261,1396207697866981431),(1262,1711429987989159996),(1263,98967926202503),(1264,1711438234393477149),(1265,1657386792460615728),(1266,127008023109834),(1267,12987016787981838319633),(1268,1085491220020125890),(1269,11812593803),(1270,299615645683329272013247643682),(1271,9150670557827942711496),(1272,1013429227600052418),(1273,1085497267669557424),(1274,1121520016837673154),(1276,96768767647783),(1277,1013431426891710658),(1278,599233705897451436173143957542),(1279,7969961829225159319755),(1280,13960339595),(1281,136903694680169),(1282,170432020283447),(1283,133056007512178),(1284,136903694622889),(1285,1117012562409168989),(1286,129204361674891),(1287,1085489020795371696),(1288,100066095317046),(1289,1099011914909556914),(1290,4169446099150103363632),(1291,1013431425616593053),(1292,5608458770086332391440),(1293,12349464721),(1295,16108069073),(1296,1085491219147604166),(1299,1695939),(1300,1482928),(1302,7674746338161263214726),(1303,8892393620598513369282),(1304,262466865186225991416331452422),(1305,247607957162471252242194317318),(1306,136355885252797),(1307,75263934260707022521090102),(1308,15101239507),(1309,1540284404713701401),(1310,1116996073896181912),(1311,1085491219483205826),(1314,15101264077),(1315,1117016417008984216),(1318,1053941280395296874),(1319,1507501),(1328,98967590625448),(1329,136904298914000),(1334,927840490828922958),(1335,8486430115490425069607),(1337,123709823754385),(1342,436899197137535038),(1343,84629271881429189285584913),(1344,2028466290842674116885172300431366),(1345,130307833176236),(1346,132506990739625),(1347,1630365194696540234),(1348,1121528813870252208),(1349,2028466291749516060052333485178886),(1350,1013429226861772953),(1351,1085496168627806416),(1352,190222021910602),(1353,819754099772031030),(1356,16174669990),(1358,128654605861002),(1364,132506252288153),(1366,75264524660127665011499202),(1367,132506252337354),(1368,1080977169931051089),(1370,136903694680181),(1376,118761685926023),(1377,1657386792259428429),(1378,1044962122311000233),(1379,13577348635934797389872),(1380,1441849),(1387,13208413754460270772294),(1388,70730646931628243549544618),(1395,1558304301117038671),(1396,1040455772629491847),(1398,129206576603275),(1399,11812544665),(1401,8670983141121773379778),(1402,11342651537),(1406,12617949337),(1408,12147990681),(1410,15101239504),(1411,4464639043075850993704),(1413,11611119761),(1414,1040450275608510671),(1416,153824246902122092289668271055942659096593),(1418,1085496168627699916),(1420,114363102314550),(1421,129204428857483),(1424,16712081577),(1425,1711431636585504828),(1426,9187573055923462799573),(1427,16617114724944771795730637837180223498),(1428,15200662114420969373776),(1431,12349513885),(1432,123708816728209),(1434,851280396406726710),(1435,1540294300586934359),(1436,1089984369185931311),(1437,1049465169229701254),(1438,16617195862012035674647215093927985158),(1441,1053942371987087403),(1445,1044962122311327951),(1446,1040455223410811085),(1447,1008905284121591904),(1449,7017998479299053705295269300813830),(1450,614090803336724210853124178064),(1451,1540287703315832911),(1452,1121528813870096557),(1453,5756032745219017154593),(1454,466993),(1455,702645114417979425),(1456,936862534161449014),(1457,12617908281),(1458,1121528813467541680),(1460,101716369547318),(1461,11745443879),(1462,1080965077316993168),(1464,1085496168560664777),(1465,66498447197157976588845200),(1466,517250467720795867750913541548476402827330),(1467,508965587939352605),(1469,279807395206457740615961870370),(1470,30225580708309479234822183),(1472,119861331804371),(1476,21072674858),(1477,282281160255261575416230772770),(1478,936852638154465425),(1479,127008760471591),(1480,1396179110161997862),(1482,810742502202146832),(1483,119861196963930),(1484,123159731847264),(1485,262473514573395310948597170186),(1486,113652604392412726822567977),(1489,8929206035155875692742),(1490,8929264583050610270409),(1491,123160000249952),(1492,1053968768857137286),(1493,128655277023401),(1494,16174776465),(1495,15704907942),(1496,132506990485680),(1497,132505110978665),(1498,1540279456911450119),(1499,1035926881885814886),(1501,828759099734990987),(1502,16174743697),(1505,1013430876129214617),(1506,62266321312731439733334087),(1508,1085491220020101314),(1509,1085495067505197165),(1511,132506722099345),(1512,995414277253963912),(1514,1657386792259280973),(1516,1089990971021205705),(1517,16711549081),(1519,106664373076102),(1520,9187568552323835470040),(1521,1121529364297220297),(1523,30239925518365),(1524,136905439715529),(1525,1558304301452582991),(1527,1612416766616059942),(1528,8523413684433464967302),(1529,1396149973036613651),(1531,136904701575337),(1535,8929305058264664907793),(1537,117659959230603),(1539,1121520015294005401),(1540,1121528813870399654),(1541,172627016982570),(1542,1013428677307285661),(1543,8634112112688173015079),(1544,119856029188120),(1546,9187491979584358441154),(1547,1630365194696540207),(1550,103915661418669),(1551,7158129430352400302214),(1554,810744701695393960),(1555,1049465171377447046),(1556,12617900177),(1557,121510666248348),(1558,16242155731),(1560,12617883793),(1562,101716571013289),(1564,12416573609),(1566,14942313113000029519938),(1567,9150287705671201398812),(1569,8892375602350840627376),(1571,1013422628717961364),(1572,15052993577442286829634),(1573,5756068774016036118561),(1574,136901614207111),(1575,819734302320672815),(1576,119857237205085),(1577,981897978128842799),(1578,1053921484756082735),(1581,1013429777423040668),(1583,123617129618052973334986786),(1584,8486321992267675230262),(1585,7708226811946639649682388093968432),(1586,2028466291749516073564784185065478),(1587,127005338452103),(1589,15101198425),(1590,123709689503900),(1591,16711549097),(1592,127005405601927),(1593,1013426478418247825),(1594,11812593799),(1595,1062978720112394410),(1597,12987016787981905813536),(1598,1053955572166901807),(1599,1121528814205984944),(1603,1117024664621359272),(1604,131957033476281),(1605,1630362445917470767),(1606,123708951314577),(1608,1914089222441812010),(1610,1433773),(1611,1117024664621293736),(1618,1117015863091470423),(1620,10268786742),(1625,1117015867252736089),(1626,7896134288640320413774),(1630,8929233021562488823895),(1631,1121530462734844057),(1633,15637799081),(1635,1121524962492252266),(1637,75264524655624065786445995),(1639,1085467577835462710),(1640,8855364996965891448886),(1641,819754100107386934),(1642,8302025744398761451714),(1643,1013428127618662594),(1644,557137098458473517507625189544),(1645,8302030249098034733250),(1647,7674746338161263214731),(1650,1085497267669303441),(1651,123709555335313),(1652,8302007725600795762833),(1653,1013428676434567313),(1654,1013416579323601041),(1656,1396207697866973234),(1661,16711590045),(1662,1089950282311917615),(1663,1121528813467697346),(1665,136905506881717),(1666,128654605631623),(1668,1013430875457790097),(1670,981902378726031512),(1672,11812593833),(1673,9150418326558640300184),(1674,16711647413),(1679,1396172513092231215),(1681,109420847483397865003073583),(1686,927827288299634705),(1687,927827294809350172),(1689,1693423836756484184),(1690,1121528813870317752),(1693,127006680727726),(1695,13208332681419566997542),(1696,1080992567254687822),(1697,1121515067156136117),(1698,810742502202245148),(1699,1080962878159519856),(1700,13651108582384393183287),(1702,128653397639274),(1703,1085496168627544240),(1704,1053962166686457949),(1707,98967926169768),(1709,11585672299650516713519),(1710,927820693511921697),(1712,1080963428250927248),(1714,981883686357368922),(1715,8855473044873370263623),(1721,96766755168392),(1724,16711491729),(1726,7600761203479598972961),(1727,981868288160800792),(1728,8043465042452072341537),(1729,8929151952371149709393),(1730,8855139800492855271457),(1739,1035941170838364177),(1741,98967590600871),(1744,119311240388806),(1745,1040450825364340943),(1748,8633927499195157258346),(1762,1035941173657387055)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2261234 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaca013cb590ad1 0x73c0e9808b00b6 0x6600f801904ba 0x35fa00fc5f3004d) (w 0x9e243848507ce 0x203441e855109f1 0x202a02dc6e91056 0x2484673408b8886)) (q (w 0x246636836b191a 0x32e4f783ff0915 0xf4a095c0ef0f71 0x2052098c2150bd6) (w 0x21a433f41359ace 0x6410741398772 0x7a60538218827b 0x2cc466b89f119d1))) (q (q (w 0x2c341da879e83ff 0x4e45f04219857e 0x78436e423189c6 0x100446884bc846b) (w 0x2da43df89368473 0x1a62127c21f0032 0x2e8c413425d843e 0xa9e1c6860484ff)) (q (w 0x232159c51911f5 0x34d201bc1d1006e 0x59c2b842cb882a 0x215c32a8850866b) (w 0xd5e412885d1066 0x12421b3c9f11749 0x12da1bccc87192e 0x1f720a1c1490286)))) (q (q (q (w 0x59c13943b198c2 0xbfe17f886487a7 0x27ea236ca17091d 0x317c10944859302) (w 0x225425b849b0d72 0x12be2e6864d0e2e 0x12de4408b7d0ae1 0x2c542958153176d)) (q (w 0x28fc14c84171886 0x15fc2d287f90536 0x10445f184ed0b3e 0x105e448853882a7) (w 0x25ba25fc56f137d 0xd4409544c98886 0x13dc17288d08257 0xfc40f44f389e6))) (q (q (w 0x12ac252882d1096 0x1cbc4de873c807f 0x143e34983ce8957 0x15322b0c0d50ce9) (w 0x82c35284810a6a 0x7dc12f85e48acb 0x1d843ba85350b82 0x7dc0c045698292)) (q (w 0x95a0c0c5c10a7a 0x14844f681f183e2 0x30f42b481810a32 0x163c0a484db1892) (w 0x1da43b0877510de 0x1bbc368844f0ade 0x1bdc371820b0e02 0x317c3b345698baa))))) (q (q (q (q (w 0x60429085eb8032 0xfcc23c8c49173a 0x1b4437787010ad2 0x1da43b087750416) (w 0x17aa0c0c56f0baa 0x15a63b0877504be 0x1d9a2f5c7150efd 0x179400c81f30422)) (q (w 0x125c37987f50306 0x1bdc32686e3072a 0x16443e184dd0b9a 0x1adc343820b0dde) (w 0x11e46248c3d1226 0x6042f583e507e6 0x1dd4221844f08a2 0x15bc2ea87690ec2))) (q (q (w 0x95a0c0c7730efe 0x1f0c26e89ed03e6 0x14842b785d50b22 0x147c33586670ad2) (w 0x1bdc43f854d0dc6 0x17543b487610eea 0x1bbc108c56f0892 0x17541f683f30416)) (q (w 0x95e0c087730efe 0x95c10585650d81 0x15bc2ea87730302 0x16b43b841818efe) (w 0x125c3fd838b04af 0x14844f685e50d72 0x1dd443f854d03ee 0x1de42ea87690ec2)))) (q (q (q (w 0x163c0a4856f0892 0x15bc43785d50b26 0x7de3bf85d51216 0xe2e29f821f11a5) (w 0x175426d82d30b22 0xe2c3e1439584b2 0x177c31b849709a6 0x1dd42488347173a)) (q (w 0x1fec0f985d50ec2 0xe5410883ab0e46 0x1b4437782590a42 0xf74105887f0a9a) (w 0x15bc2ea844903ee 0x95a0f9c1810efe 0x14644f68779088e 0x234a0fbc7690ec2))) (q (q (w 0x7dc2e0853d04b2 0x1c542c7821f0442 0x123424783dd068e 0x1c0437786d1087e) (w 0x1d9c2b785d50416 0x1dfc0f981810032 0x123c43d848c8303 0x7de1c6858c83e7)) (q (w 0x2d421b80ef0025 0x366c18a8c088423 0xe2e491802e84af 0x19a21cac7bd0591) (w 0x2e3413c43ab9402 0x114615886a68893 0x11e626780250f6d 0x123462d83bf0b3d)))))) (q (q (q (q (q (w 0xb42e989248a9b 0x307411f834a8acb 0x15a613d87bb0356 0x9ec514815b0ec9) (w 0x162c5ae853a8b1b 0x175438b86d70a32 0xdd466b458b8de6 0x1af4116437593d2)) (q (w 0x17ae1b489b08b23 0xd2a2fcc4db1621 0xb7404646059a2a 0x7541b6834304f6) (w 0x18264cf849085bb 0x2ce2311c1d3038d 0x10540aa463783aa 0x174c50388408ca7))) (q (q (w 0x61435b8d228cc7 0xaf40ef8a330bc2 0xf4c090811b00ce 0x212c40187ad112e) (w 0x18fc0b380190fc2 0x1c5c36384270bda 0x96419a42bd805a 0xe2437d442784f2)) (q (w 0x87c25b82128bc3 0x9e413d82590cff 0xc6426d8a8a8d03 0x14fc430842b085a) (w 0x27d417481b70a7a 0xd7c1a2848d10ba 0x209c50b834706d2 0x2d415d8989004a)))) (q (q (q (w 0x1ac03380d10cde 0x201442587ad1672 0x1eac34f873b106a 0x198c01687170dae) (w 0x98433f43198f92 0x1f84425880311d6 0x1734326877d0032 0x1f242f58d61005a)) (q (w 0x1a0218cc6630632 0x643f0884b1006 0xc6401685cd0c9a 0x1f2459c87c90cc6) (w 0x173432686808633 0x1d7460388608cff 0x84c10f8223044a 0x220425b815f1466))) (q (q (w 0x173432688050ae2 0x212c01680190fc2 0x1cc03882611006 0x1c2f842238efa) (w 0x136c26e838f0066 0x209c37e83cf0186 0xf74430875d043e 0x2c045978029125e)) (q (w 0x21744e28ceb19f6 0x1cc03881d503a2 0x212c40187ad0cfe 0x1dc00c87e1100a) (w 0x1eac58586930c16 0xce41a8223005a 0xc640198523102d 0x2712019c6630f92))))) (q (q (q (q (w 0x169c15b815703de 0x2c8c2e2856d062e 0x91c13b8259031e 0xf941ef886117b6) (w 0x243c1ee83e3197a 0x200c3c486cf0a72 0x30e4208443005a 0xa40198663106a)) (q (w 0x2bb44b3866e83a3 0xa42218539068e 0x205c42c802d104e 0x2940ef89cc8447) (w 0x1a7c42589d50882 0x1df218bc02d0f56 0xfbc18b8319925e 0x209c00c87e107ea))) (q (q (w 0xc5e41a80290eba 0xc5c38884450631 0x2ac014802d0446 0x1f240e88835104e) (w 0x74601988410cc6 0x11143e583331125 0x209c014892f0efa 0x88c01480c28447)) (q (w 0x198c019884103a2 0x1df2019c7c9106a 0xcc01480d312a6 0x75438940c3805a) (w 0x7545d68a290182 0xd1c1a78d8310ba 0x17da060c32f0186 0xaf2061caa913f6)))) (q (q (q (w 0x6dc2d68859140e 0x30c42e8d090e76 0x260459c41d1900a 0x201419781d113f6) (w 0x6c406983c883a3 0x23b42bc85770b22 0x123c246834707ba 0xb450388030f5a)) (q (w 0x1d7400c87e110c2 0xcc060884103a2 0x84a111c85d0f92 0x27842e188ab0236) (w 0x1174166877d04c2 0x2174111843f13f6 0x173432688030f5a 0xb45038789121e))) (q (q (w 0x1f844308227100a 0x21040e8875d0032 0x88e3e480330182 0x6422e86370791) (w 0xc5c1c98b38862f 0x30442081d10446 0x7463e48033065e 0x2ce2111c70719fd)) (q (w 0x116c4fd89f508c6 0x249c67e4317900a 0xcbc40281d1062e 0x1f2401980c11082) (w 0x7462d680328183 0xc5e0db85d10579 0x123c15e81b1141d 0x20141b48a0711a2))))))) (q (q (q (q (q (q (w 0x1f242138858857b 0xaf442085d30362 0x74442c80c1102e 0x28ec41343198f92) (w 0x214c26789cb0542 0xc644fe83d30232 0x1bdc38b868f0c7a 0xb415e88410ba6)) (q (w 0x216425180190fc2 0x1f24060881703a2 0xaf418b885c857b 0xaf63e481d110b2) (w 0x34c3c4814b0ef9 0x217442c802d0ba2 0xcc3e481d105ba 0x1cec05d80c1102e))) (q (q (w 0x29c38440c1857a 0xce060875d0066 0x123a060c98311a1 0x24682414b92ae) (w 0xccc28141d18066 0x25ec0d542bd82ba 0xcc1a982bd05bb 0x205c28c88890d8e)) (q (w 0x9845dd877c857b 0x1f84109821f0b16 0x6b4464812d0232 0xacc0d884d109be) (w 0x2184019802d13c6 0x216425188890dae 0x173432682bd062f 0x7443378859005a)))) (q (q (q (w 0x140c0ae82dc83a3 0xaf6019834105d2 0x14ec56384dd1715 0x5740b181ab0362) (w 0xd041748503150e 0x1b1c36b884b0f5a 0x1c0428c88c11112 0xb76019802d0416)) (q (w 0x5dc280817b1715 0x137426981ab02ba 0x278c15983170362 0x23040e882dd068e) (w 0x212c3d688590a32 0x1b1c36b88610066 0x193410587011112 0x19ba0e8c02d0b9a))) (q (q (w 0x31d416ec1ab02e6 0x14f418cc1b1062f 0x89c10943338066 0x20c3ae87e107eb) (w 0x6b40b9811912e6 0xcc01688050356 0x210422785388107 0x14fc4f683a911f2)) (q (w 0x200c3d683470666 0xcce0168861100a 0x26241a083070cdd 0x6c431381ef0666) (w 0x1b5c43080290106 0xb42e6864d1112 0x23b2041c03303a2 0xe1434b433387e2))))) (q (q (q (q (w 0x25b441388350d5a 0xccc3ae80ab03d2 0x137426d89ed1156 0xd4c28881ef0a7a) (w 0x200c3d6897b0c4e 0x1f840168033100a 0x222436b83170032 0x205c01983190066)) (q (w 0x175443081d10106 0x5b20e8c8610107 0x10ac0bf804100aa 0x239448e80df1712) (w 0xd3c4a940418c22 0x37e1f583d080ab 0x7420b6c6630ae1 0x70c42e89c5047e))) (q (q (w 0x9e413b81bd0396 0x5b6019816d04b2 0x2ffa0bfc2170065 0x7a6019897b0396) (w 0x1d741f280ab104d 0xb43dc886107ee 0x5b210bc0290ba6 0x138c665431982ba)) (q (w 0xcc18c81aa8667 0x14fc11f8a028633 0x6f40e1885d138a 0x82c36880330396) (w 0x174c01687b907ba 0x85c18c81b10052 0x6ac0c684308053 0xc6601982178a92)))) (q (q (q (w 0x9ac42c85190579 0x21741a788170682 0x1c5c36380330632 0x7a41a3802d0ba6) (w 0x85c42e426b8052 0xd1c019826b06ba 0x271210bc02903d2 0x360c5148bad032e)) (q (w 0x205c1a7885d0a92 0x330c014834703d2 0x205c1a7885d0a96 0xa40f483470066) (w 0x209c1f288ce84d7 0x21744a08853057e 0x46415086b50a96 0x1afc01981ad0686))) (q (q (w 0xd1c01685d30dee 0xa410b886103d2 0x15044a8402984d6 0xd040a785150326) (w 0xc5c019414f868a 0x7a60e580328327 0x311c1b38a1716e5 0x271413282770406)) (q (w 0x20140ff81bd0386 0x209c01488410066 0x8641bf42178b5a 0x8664f88cd7091a) (w 0x183c26e800100a1 0x1bdc1058b290c0e 0x212c40187ad0866 0x643f08227005a)))))) (q (q (q (q (q (w 0x10043ae8861169a 0xc3c52283dd0806 0x20140e4897b0432 0x209c01980291082) (w 0x98463681e910ba 0x16b410b877d0d5a 0x633180291082 0x13440e48b4b0865)) (q (w 0x1fd428c86d10a76 0x42518859093e 0x6c44138033005a 0x633181e910ba) (w 0x7a6014848d1081 0xa4420880513d1 0x64c2d74217904e 0x210440282170a5e))) (q (q (w 0xb720c9c0010052 0x410bc03318e2 0x1c34130877c84d7 0x21643c4890f13ba) (w 0xb4402843f04d6 0x198c41380291082 0x7a60f4819310ba 0x322461a86db1589)) (q (w 0x28a4188827b138a 0xcc0f481930002 0x9ae00c83c88327 0x100c20080010326) (w 0xa4420882703d2 0x64e57988168003 0xa8c545804302d9 0x1eb446783cf055a)))) (q (q (q (w 0x1bdc34788351096 0x64c0008663005a 0xc3c14e880507ba 0x291401488410b5a) (w 0x2712000c0291082 0x1234348823f192a 0x210440289f517ee 0x600080330052)) (q (w 0x600081d110b9 0x401981cb042d 0xcc4f5866e8003 0xcc0d68033026e) (w 0x205c1a382d88087 0x216401688870fea 0xa442081b10002 0x10c0e5885d12f6))) (q (q (w 0x1fd442e40018066 0xcc01681b10396 0x353a021c34710b2 0x4de37e800309a2) (w 0x1e8c413898f102d 0xf7409b88610802 0x4429802d100a 0x210413d821f04f2)) (q (w 0x5fa09bc6630052 0x201409b848d142e 0x10e02180291082 0xa442088051305) (w 0x4de02180330396 0x63409b8a830915 0xcc0e585490356 0x4de02180291082))))) (q (q (q (q (w 0x5b601484911081 0xd04219418d8086 0x277412c8c2905b6 0x198c10586d10e02) (w 0xcc016843f0582 0x4dc42e804310b2 0xa4420848f031a 0x71c05640438086)) (q (w 0xa6c14c81cb16ca 0x89c6358544815b 0x214c0148841005a 0x2b442e88610002) (w 0x16f43ae80330002 0xa442080430532 0x27d40b64137900a 0x21040218299026e))) (q (q (w 0x137a09bc8050052 0x4dc1a3839d17d2 0xcc40280ad10ba 0x216400080291082) (w 0x1a5a021c02d0086 0x1a14036833918ca 0x20d413f87ab0556 0x214c016884b0f5a)) (q (w 0x16b4166829b0002 0x205c16b82df068e 0x198c1bb873b06ca 0xa442089d9087e) (w 0x72c4a440ad8086 0xcc014884111b6 0xf741138544826f 0x21842de84910eba)))) (q (q (q (w 0x2b409b885d0c8e 0x210401688050532 0x2b600088530052 0x285c29f81b102fd) (w 0x2014248848d068e 0x1b4405680291082 0x134c2a2820b07ba 0x4429802d0baa)) (q (w 0x2a142858c348053 0x28a413d89c502b6 0x72c02180010382 0x161c014885d0066) (w 0x72c041885c8053 0x161c019821f04f6 0xa444e240298052 0x72c0e181bd09ea))) (q (q (w 0x218405680010066 0x5c43dd40018052 0x4019827b0356 0x601488610086) (w 0x600080190fc1 0x1d343a5878313e1 0x67c539871c8053 0x15dc0a3817d0212)) (q (w 0xe7429d850303f2 0x134c28c886f0a8a 0xf743aa87490e82 0x1c5c363820b0da2) (w 0x1d7c01687590b9e 0x27c418e82e90802 0x27bc3ad40338e96 0xffc200831f0066)))))))) (q (q (q (q (q (q (q (w 0x1d2c3a688f913e2 0xd02019c75707f2 0xfe43a5874d11f2 0x1d341fc8da30066) (w 0x1d2c3a688f90052 0xb4437402987f2 0x1d7c00080338ade 0x10043ab83dd0b52)) (q (w 0xd8429480ca8087 0x1004021875b147e 0x10e1fc874b13e2 0x173c2c7849f0ddd) (w 0xf742d480010ade 0x86c26884010ebe 0x7c2041c74b13e2 0x111c29089ed0cce))) (q (q (w 0x1d041c485c30b82 0x1c042b787550e92 0x175437b86e30416 0x1d42056c4db0292) (w 0x1bbc2c780ad0b5a 0x42b787150416 0x1d2c4f8830f07ba 0x175402184ad09f6)) (q (w 0x20c3ad84010ebe 0x28ba021c02d0b52 0x1704268875b0a2e 0x20e3a5858f0de6) (w 0x15bc056c5ab0001 0x1d7c1fc83dd0106 0x82c38086ef0802 0x20e0218759005a)))) (q (q (q (w 0x221c0d88a290145 0x311c38e8bc90eb6 0x964130873f03fe 0xa41fc89f10106) (w 0x27ec01680430eb2 0x1d7c2e783ff0e96 0x1a0c4e340838802 0xd4c44e87170542)) (q (w 0x27a2051c5330baa 0x98443f40cb8e96 0xe2c39f8001026f 0x28fc065843f142e) (w 0x1d7c1fc83ff0e96 0x32e041802d0802 0x1c5c05186c70c29 0x1cfc0ff871d0b9e))) (q (q (w 0x32c3ad85190f5e 0x20c3a882ef0b9e 0x10043af83ff0e96 0xb401480430eb2) (w 0x28e2b786f28107 0x1c742d5802f14e5 0x1d2c4f8839d06a6 0x10c0148759065e)) (q (w 0x1d5c200875f09a6 0x32e016875b0106 0x1d7c3ad83dd0065 0x1d5c06580010802) (w 0x77432740338106 0x16040a1855703c2 0x1bdc38086bf0dc6 0x173c38a856f0416))))) (q (q (q (q (w 0x1d543a08001092a 0x32e016875f0eae 0xcbc2d5802f13d1 0xa404180330196) (w 0x10043a580430eb2 0x1e44b1402987ba 0xce00c81cb1a9e 0x12f2021c5a90001)) (q (w 0xa4246407991b6 0x1e601480790107 0x1e2065c7c70609 0x124203cc02911a2) (w 0x239c4e341438052 0x117c09b873e828f 0x28fc3af89e9087e 0xb400081430e96))) (q (q (w 0x5b45f0848c82db 0x1d420b6c02900f2 0x1d343ac85ab028e 0xa8401685a90b9e) (w 0x2c941cd875f07b6 0x50c1a38a3f02da 0xa43a5807909b2 0xbc43189fa80f3)) (q (w 0x1d2c0b8c48d02db 0xc841e5417d8052 0x1744130889882ff 0x20c0bf81ff0e7e) (w 0x1d1c3a5817d0002 0x124403c875b0032 0x1aa424640838052 0xa43a580830286)))) (q (q (q (w 0xdac10c408380f2 0x1e43a5836506be 0x27ec11a87508287 0xa6c4e7873f091a) (w 0x643a380290e96 0x13320bec0830ebe 0x63616b82e119e2 0x31cc0c68a4506fd)) (q (w 0x7842e6864d02fa 0xb4014874b0002 0x1d1c041875f0baa 0x1e43ad81430032) (w 0xa43a5814302e2 0x32c189873e8287 0x5b41b288f9142e 0x1d2c2e685ed091a))) (q (q (w 0x1d7c2ea802d0052 0x1e43ad81430106 0x1d4411a873e82e3 0x1d2c1b288ef142e) (w 0x20c3af80190e8e 0xa424681710002 0xe541c1898a82fb 0x1bdc371800103c2)) (q (w 0x175400c874702e2 0x50c01680830ebe 0x5f401480790eb6 0x942014c0290922) (w 0x19342f68b9113f2 0x2d434e407983c2 0xeec19a87448107 0x50e2d4875904c2)))))) (q (q (q (q (q (w 0x40f085e11131 0x6401687470286 0x2d43a985d30e86 0x174c3a941438e7e) (w 0x5f600c86f882e3 0x1de20c6c5d7090d 0x48c67f895b17ce 0x784251887d109e)) (q (w 0x1f740cc81030a9e 0x174c41e87fd0032 0x173c4ce419390ae 0x59c2e881990326) (w 0x70600c8d0c833f 0xf120e3c5cf100d 0x174426241d180de 0x10441e2848f06be))) (q (q (w 0x1bc07241e98816 0x48c2f489a283e3 0x8fc5498bb7092a 0x7e600c85c9043e) (w 0x186c25e816d0461 0x8662e88738842f 0x9fe00c85d10fbd 0x200214dc5d3169d)) (q (w 0x174442442ad8ba2 0xb5e2e9883a857b 0x1f5a16cc5d31071 0x1f8a16ec0190ba6) (w 0x1c6c13b43138b9e 0x7a603781e8862f 0x642b14319891a 0xc4e00c8312863f)))) (q (q (q (w 0xa6a18bc31f062d 0xc7e49484e716b2 0x2e4219ccb211251 0x18f446e827316ba) (w 0x78412886590cae 0x237c32b42518246 0x87c5c482738b92 0xb7412c812304f6)) (q (w 0x284c6814341833e 0xd040c7829b0412 0xc5c0cf82510002 0x1acc12c82dd1252) (w 0xc7a1a0c339095a 0xd0416b84e30e9e 0x1dbc251431f9252 0xd0600c84e310fa))) (q (q (w 0xd7e18f8d151251 0xc7c19c89330535 0x174c3b9431f86be 0x28a421182368673) (w 0xd7e2568aef17b6 0x64125895f12c9 0xcf44f987d086c3 0x88c0cb87670faa)) (q (w 0x9443e78a93166a 0xd8408182450326 0xc7c299819f0032 0x16ba128c20104b2) (w 0xd7c12843618a9e 0x283c67f435f84f6 0x1fe46cb836791a2 0x153c251887d0e6a))))) (q (q (q (q (w 0xc7c1af80190206 0x30c1e4435f8332 0x99c3bf833d0b72 0x67c00c80e50b1a) (w 0x216c6a7831f038e 0x3021c5c35f0b9e 0x71c18f838b06d2 0x298c10740c186be)) (q (w 0x2a2413d8a6d03f2 0x8dc526810306ce 0xc7c1bd8019022e 0x304514837b171a) (w 0x94442a40c1863e 0x173c13d8b2115de 0x30613c80c109ce 0x20440fcc2e9155d))) (q (q (w 0x9943bb833d0832 0x2edc11f884f04ee 0x67c06081cf03a6 0x40c2a784a310fa) (w 0x9460cc8019063e 0x21f43fc822312d2 0xc7c081854f0946 0x1f421afc1990032)) (q (w 0x1d9c19e841903f2 0x8fc4b4827704ca 0x1f3c3ee8ccf0446 0x67c060835f0246) (w 0x40c2a784a310fa 0x7e60cc8019063e 0xbbc1508a210fa1 0x141425d87d505d2)))) (q (q (q (w 0x1f743ed83b10446 0xd7e08180190f9e 0x125428085b10af5 0x68c31c86c50206) (w 0x94441743678b92 0x64c1b387f90446 0x18ec36286bf06be 0x21f40fc81a30c72)) (q (w 0x1724081854f0946 0x6c429981990032 0x40e0cf80c1063e 0x40c06081d50165) (w 0x3062f580e48167 0x2ce18f81030166 0xa241458a210fcd 0x40e2e8885681cb))) (q (q (w 0x1462d985b500a1 0x14a0c9c5d11065 0x10440fcc0b913f6 0x249c65f85a30802) (w 0x9dc5b68cfb0412 0x6415684eb1236 0x35c22c804e84a3 0x7a218fc059032a)) (q (w 0x2db439084a70912 0x1dc37482ad0332 0x7420f4c0b3058a 0x9e40c880f511f2) (w 0x7a427582670e42 0x2cc37482ad058a 0xb1418c86e883a3 0x23bc1e541e98166))))))) (q (q (q (q (q (q (w 0x14428043198b5e 0x124c36386130242 0xc1432c865b04e6 0xc642d58c5b0d5e) (w 0xc5c0cf8a450922 0xaf4156827f058a 0x26c03b86e90206 0x14605987ff0f52)) (q (w 0x100420889fb0381 0x2cc37482ad058a 0x14408d8272833f 0x40c13f85d10d5e) (w 0x67c49a821f0136 0x744162824703d2 0x7444ae40518166 0x1445b68113149e))) (q (q (w 0x14603b81990166 0x1ba4162819904a1 0x91c18f409b8166 0x26c5278c31039a) (w 0x14410c8915124e 0x2cc37482c5055a 0xb1402882191af2 0xe3409840518166)) (q (w 0xb2204dc5c90556 0x2ce14682930802 0x48c059809b041d 0x1fe40728a2103c2) (w 0x2fc43f782ad0002 0xa2c3e785ad0b52 0x64147800d0512 0x1532059c0510332)))) (q (q (q (w 0x206c1e884d107ba 0x33fc44a869312b6 0x26c10a86490c96 0x16b42e481230556) (w 0x83c02885a90002 0x1a84214409b8032 0x33fc50b843f0eee 0x396417893d02a6)) (q (w 0x33fc34f843f0851 0x854405864b071a 0x78407281230136 0x16a400085ad0b92) (w 0x26e00c820f00a2 0x33fc155843f054d 0x26c3e887d50fb6 0x1442d480010b5a))) (q (q (w 0x26e0598019041e 0x138c5568be119fd 0x27d2072c0510b52 0x26c1b488d10f06) (w 0x26e05980e500a2 0x234446d83a50919 0x2cc072809b0802 0x9e204dc0510b5a)) (q (w 0x25fc072c1cd132e 0x1aa45f484eb02fe 0x291424884a70d22 0x94a081c401091a) (w 0x1a5413b85ed04b2 0x7840fb8b37043e 0x10fc12e413184fe 0x9fc000848d0d22))))) (q (q (q (q (w 0xf7409841538326 0x40c107819302a6 0x16b42d480010136 0x26e05980510032) (w 0x6411b824b149d 0x176403780c08167 0x26c1628a2903aa 0x40e0ea8ce48183)) (q (w 0x754098c37b0295 0x64e1b481f082a7 0x14ac08185490bb2 0x3041628237039e) (w 0x52a060c09b00a2 0x74c09885d90326 0x26c0e382c50182 0x17640f981f08137))) (q (q (w 0x71c162809b0206 0x100c56081b48183 0x10a41c1838d041e 0x44dd865b0d3e) (w 0x2bf412c82070b52 0x159c08183130032 0x71c16280c30b72 0x8f4060843f00a2)) (q (w 0xb142b382370136 0x73c0c985488183 0xb1408185d90182 0x150451482368183) (w 0x4c654685bd02aa 0x4c20c9c1d315dd 0x71c06085290a56 0x306162809b00a2)))) (q (q (q (w 0xf0411b823d0339 0x17dc546829f0206 0x21cc55481930262 0x71c55484f70436) (w 0xb140c980c100a2 0x7401c40c18136 0x12445e8808505c6 0x10545ed8155091a)) (q (w 0x26e04d80c1048e 0x340c4848be3053d 0x40e2e9882a8183 0x1fca098c23f1179) (w 0x27fc164419f8ba6 0xedc13a818b18ee 0x15242a3829f0b32 0x73c2958bb118fe))) (q (q (w 0x101448180c10536 0x74604d819f00a2 0x16b42e980971055 0x73c000827504b2) (w 0x30414f829b0afa 0x144276859909de 0x15b404d819f05ba 0x25e00c81d1041e)) (q (w 0xa6a060c1cf130d 0x16940e8c245047e 0x14404d80970182 0x74c098829a812f) (w 0x166c2cb80c1132a 0x26c0cf8051012e 0x26c0e888bc812f 0x160a098c09b0536)))))) (q (q (q (q (q (w 0x7a614e81150b52 0x7a409884ef1509 0x25e02880970a52 0x26c04b81d10b41) (w 0x19340f082148263 0x17240f4cb370d2a 0x7443e282d70246 0xf7404d82dd012e)) (q (w 0x7de2d4805083e3 0x40f885ad0205 0x7c604d805103ee 0xa9467d894f16a5) (w 0x1a7c08182d9055e 0x17240f082150c96 0x7de04d82dd0246 0xa840fb82ff0cf9))) (q (q (w 0x192444a84b910ce 0x17242d681e1042a 0x1f1416b8123033e 0x13bc14d84d105ba) (w 0x25c04d81d10262 0x10141fd804300a2 0x14400c81f1041e 0x7442d1809b033e)) (q (w 0x204bc0970136 0xb5c09185a90e06 0x9d404d825905ba 0x73c028852b18fe) (w 0x226c19c4131812e 0x40c1c683990872 0x192c34981e10b5a 0x45c8864511ca)))) (q (q (q (w 0x48c12381710b52 0x14ac0e78c7f05ae 0x26c04b805105ba 0x4320b8c131043e) (w 0x1440cf80b5134e 0x16408641d18136 0x107c5d1837d016a 0x40c0e8809b033e)) (q (w 0xa840b8820f0b5a 0x2e4432488950972 0x91c2ce85a90002 0xb5c0918131043e) (w 0x30463f854909a2 0xb7404b81cf0a56 0x14604d80510032 0x24a4028809b0dd1))) (q (q (w 0x72c68840518136 0x172402880af058a 0x72c51480b2812f 0x172402880af058a) (w 0x5bc60f409b812e 0x26c05382370316 0x72c04b82791452 0x14405782c5038e)) (q (w 0x26e5ed80978b92 0x10541cf82070339 0x6f40e486e91236 0x91c04d81cb0386) (w 0x25c2e48051015e 0x8242d180968137 0x8c0d740b384ee 0x13ac05984010172))))) (q (q (q (q (w 0x70c0de86e91236 0x14405780190396 0x26e04d80970b92 0x26c2e4805111e9) (w 0x70c6a18d568137 0x172402880af04f6 0x26c0c584eb012e 0x2cc302809a8167)) (q (w 0x62c3dd40b3812e 0x26c04b827b04f2 0x172402880af0396 0x13aa059c0b30183) (w 0x30413c827b0316 0x99468640c18136 0x2cc37484150032 0x3544c94103812e))) (q (q (w 0x298413b81030b5a 0x6f4275809b0386 0x25c05986e90802 0x14405780c10396) (w 0x334c62740518b92 0x173204bc0190fa2 0x3bc3a1409b80a2 0x3060e48bda8167)) (q (w 0x2dca081c0510dcd 0x80c10080e7064a 0x5c651a82768263 0x1bea0cec5e710ad) (w 0x113407c419f80a2 0x7840d089b281f3 0x71e028826f1382 0x746328806f14dd)))) (q (q (q (w 0x225c08d8a330149 0x1c9c39b81f182ce 0x1bc03880730e66 0x9bc0e6817b0362) (w 0x7de0288115012e 0x203c3f2826f03e1 0x1cac033806b1026 0x5ec0d881f700a2)) (q (w 0x16a408a8097039a 0x19c0e3800080cf 0x11ba033c115012e 0x1f7c3b387d708a6) (w 0x186c36440978fa2 0x7c61e184011212 0x20fbcbef0b49 0x15ac00042198afe))) (q (q (w 0x8de2a784a28437 0x120a128c051090d 0x1442c9425d80a2 0x9ce028859484df) (w 0xe8a13ac0510b1d 0x153c1d3427f8a9e 0xa96028853c8537 0x14ea153c0510b89)) (q (w 0x1442e042ad80a2 0xaf60288480855f 0x2162c0510b85 0x14429f42c98afa) (w 0xb662a784a085af 0x82a16ec0510ec5 0x1443c0420b80a2 0xc1602886f685ff))))))))) (q (q (q (q (q (q (q (q (w 0x1eaa189c0510f11 0x14438b431980a2 0xc960288552863f 0x2fa219cc0510f5d) (w 0x153c5ec435f8a9e 0xdf6028849e86cf 0x1f2a1c5c54f1859 0x144288439580a2)) (q (w 0xe7e02885388737 0x26121d1c54f0db5 0x14444043a58a9e 0xede02884fc874f) (w 0x225a1e2c0511119 0x14469943cb80a2 0x10660288b7487e3 0x2262211c0510ae1))) (q (q (w 0x153c001442780a2 0x62602881888007 0x22d2219c0510ced 0x153c0b4443980a2) (w 0x110602886fc82d3 0xc02227c05113c1 0x1fdc000430180a2 0xbe01780008903)) (q (w 0x98a241c0510d2d 0x340c000426380a2 0x122602889c0890f 0x263a245c49d0001) (w 0x1dbc000449d80a2 0x12860288828893f 0x2662251c05109f1 0x14437a44b980a2)))) (q (q (q (w 0x7b602881ec8977 0x9a262c051119d 0xc24000402780a2 0x4be09780008613) (w 0xd5a26cc0510e45 0x14405243578a9e 0x137e02888ec814b 0x19fa118c54f0461)) (q (w 0x14419a44eb80a2 0x12de02884b6866b 0x164220bc051082d 0x153c01f44ed80a2) (w 0x4ae028812a807f 0x53a257c051095d 0x32c000414f8a9e 0x51e02881468197))) (q (q (w 0x2028c05118c5 0x153c0bf400182da 0x5fe2428d0882db 0x7e0e5801f1221) (w 0x239406c8325025d 0xb4189890f123a 0x4444b2412f9056 0x13be1058700890b)) (q (w 0xb422683970631 0x9841db8b88872f 0x5cc4dc44f7889a 0x109c05644f98012) (w 0x142e1a7810289fb 0x1d9a288c1e1033d 0x35406887d5064a 0xc7c24a8c908a43))))) (q (q (q (q (w 0x20ac1f288368a53 0x30240d283328a57 0xe342878318834b 0x143e05a869a8667) (w 0x1e1a297c1e10149 0x1d9a29cc0d1016a 0xb421f87e3026e 0x1f5c075841a8a77)) (q (w 0x14ec20484010e8e 0x1d9c01683dd087e 0x14ee07584708813 0x9d422a822913d9) (w 0x1b5409b8715055e 0xf743e6878504c2 0x1bbc3f1802d0ece 0x2f243ef837d0e02))) (q (q (w 0x1004201802907f2 0x14ea204c7cf0812 0x10243eb802d07ba 0x114c09b44098ece) (w 0x1026204852c8a7b 0x29c296c0d50f0d 0x1506075853f8e8e 0x1f3c4fa845b0e09)) (q (w 0x13c415187d088b7 0x1e1c0b58015068a 0x1e143ec85211712 0x1d9c13087dd0542) (w 0x27d418785ad08b6 0x1a7c10587010f9e 0x1f541e7809b0bda 0x131418c8693166e)))) (q (q (q (w 0x1024107802d07ba 0x1f5c29d853e88b7 0xf7459b87d508b6 0x83c18c86930ece) (w 0x1f7a22dc02d0812 0x16b406187dd0146 0x1f3c32e844d0faa 0xb429e876689e3)) (q (w 0x13c2290c45b0fc6 0x1d9c130820b0e02 0xb43f185210fae 0x6142f244f188b6) (w 0x19ac27887470452 0x98432e82af08ae 0x1d9c3e687850fb2 0x52404d85ed0e02))) (q (q (w 0x9d426282d10e2a 0x1b5410586ef0fc6 0x1a4c1e7838708b6 0x83c1ee802d0632) (w 0x34c3ea41498812 0x2d4199820e870f 0xb406987d51422 0x9e2204c3dd0292)) (q (w 0x71222dcd79166a 0x11343ea412d825a 0x10c3ee82db015a 0x1f7c10586d10e02) (w 0x123c5e48409068e 0xa7401687cf148a 0xba446241c58ece 0x1846188197065a)))))) (q (q (q (q (q (w 0x65e192804280c3 0x1f7c12c89dd0fba 0x1845b48bbd04ee 0x26c380869f0bda) (w 0x114c016820b0632 0x3b439280eb0e8e 0x29c29687d50fae 0x7143eb80eb0e8e)) (q (w 0x14f402140618ece 0x1d1c0168bdb0fc6 0x9da196c7d701d6 0x2145b480cf040e) (w 0x1f7419681cd19a6 0x1b4438083dd05b6 0xdcc3ef820b012e 0x1c94030834706c6))) (q (q (w 0x3ac07684530e8e 0x1f3c14e81c50fae 0x10a030c767005a 0x7163ee809784c6) (w 0x1f7c05587f5041e 0x114c01681b103aa 0x29c29687d50fae 0xedc3ee4363868e)) (q (w 0x108c19687010d3e 0x9e412c820b0632 0x1f5c229802d06c6 0xcb6053852d0faa) (w 0x9e45b480c5064d 0xc9e3b3832d04f6 0x1a7c2f681970675 0x82c18c809b0e02)))) (q (q (q (w 0xc9c0ea81c90f66 0x1d9c3eb8453005a 0x3424053852d0faa 0x249c1e441978f9e) (w 0x1d1c07587d70f9e 0x13b2193c767032e 0xc9c0d88cd303de 0xea43ef83470fc6)) (q (w 0x17f41c9848f124e 0x65c3a380eb0fae 0xb43e787cd0f0a 0x2f0c3eb41978ece) (w 0x1c9407480ed0e8e 0x1843b387cf032e 0x1f5c2a0846480c3 0x232a0cbc76700c2))) (q (q (w 0x33a193cbdb010a 0x2160e6808516d2 0x10a42bc809303cd 0x964162887f074e) (w 0xc9c3f1808504f2 0x82c18c87010d3e 0x16f4546829f0782 0x1f544c0843f005a)) (q (w 0x185c32087cf02fe 0x11dc03b80bb01e6 0x9ec066808e810b 0x15dc1a484ec811f) (w 0x7bc57e8259058a 0x6c40ea8cd30fbe 0x82c3f18701011e 0xc841948a45082a))))) (q (q (q (q (w 0x24430e87d1010a 0x1f6405d817f01e6 0xb43e787cd0f0a 0x65c23b8061087e) (w 0x10c19d408580ee 0x10fc0ea81c90f66 0x65c0308a450812 0x1f3c14e8329009e)) (q (w 0x35a047c19700c2 0xddc54989fb00b2 0x1843e7864718de 0x28a40478085032e) (w 0x136c45582a680b3 0x82c59482ff0e02 0x1f7c43f80010f7e 0x11a4582834706f6))) (q (q (w 0xb43e787cd0f0a 0x23c0cb8061087e 0x1f8c13c8259043e 0x28a402c824b0282) (w 0xda049c27b010a 0xde4fd845906ee 0x92c01b80910125 0x1f3c13d8a2900b2)) (q (w 0x23c042819700c2 0x2c141a384ec806f 0x1f343c284690752 0x23c0cb8061005a) (w 0x7bc0ea87df0362 0x1663f1803719a6 0x118c1bb80650cf5 0x1f3c02c89fb01aa)))) (q (q (q (w 0xdc047819700c2 0x7c41bb81f880b3 0xdc66980590c8e 0x1843e78085011e) (w 0x29c01c4037832e 0x91c2488bd105c6 0xcea02cc653082a 0x6f43d98065812e)) (q (w 0x18421f802d199e 0x83c0168064810b 0x1f72032c0d50faa 0xe5c0e2408f8086) (w 0x1ecc03288d10fa2 0x8f45b480850356 0x21a40aa803917a2 0x83c21f802d0f9e))) (q (q (w 0x1f5402580a70156 0x1d1c65480d51856 0x65c01b872501d2 0x23a01cc76700c2) (w 0x267c20487d1072e 0x3543ea80390922 0x1c9407487471952 0x1d9c0308197006e)) (q (w 0xe665480d1006f 0x18601b801d1421 0x4b43ee85590f65 0x99c3ea824f0086) (w 0x9e4069827b166a 0x1f7c1b587d10812 0x1b1c10586ef06f6 0x7fc48a802d063e))))))) (q (q (q (q (q (q (w 0x18404680370f9e 0x1c04153406199a6 0x1f7c10582ff1156 0x11841dc82cd0c46) (w 0x1f343c2843f142e 0xf7401b802d0f9e 0x1f72032c7e30282 0x1b4416d89370916)) (q (w 0x1f7a042c7010dde 0xa9c28b8085150a 0x123c1a3840907ba 0x6a429b408d8e02) (w 0x26c2f68b8902ba 0x534016892b0fa2 0x96459a827b02b6 0x24e392803704f2))) (q (q (w 0xacc4f188c10bf1 0x24dc24587dd0a32 0x1c04046844b088e 0x1e143ec86d10dde) (w 0x1f5420483dd0f9a 0x1f8c0a0803701a6 0x1f7c105848f068e 0x56c63780650126)) (q (w 0x96459a821f029a 0x1c94016827904f6 0xb43fa4065806e 0x1024047807f011b) (w 0x19466787df0362 0x1832030c0610e4a 0x10c248806586be 0x23e01b80610f9e)))) (q (q (q (w 0x23c3ee8887146d 0x63c07a81b1005a 0x1c945048a930322 0x1843e7803719d6) (w 0x23c4ad87de811f 0x18401b87cf091a 0x12340718a3c811f 0x18401c8037011e)) (q (w 0x1efc1058084811f 0x21fc10f814d005e 0x9e412c8b3504f6 0x11741a382e106ca) (w 0x1234248843f142e 0xe401b802d0f9e 0x21604780610fc6 0xdc3e784070919))) (q (q (w 0x9e46378b348127 0x24c3ef8085006e 0x278a030c061011e 0xa9c461847d0366) (w 0x122c26d88ab0fba 0xbfc36887010d8e 0x82c18f87150882 0x15143ed812d0f66)) (q (w 0x32cc01687cd0f0a 0x87c12c87e30a72 0x50413d815b029a 0x334c22d8a3d166a) (w 0x1843eb80ef0e4a 0x21601b80390e8e 0x12142458b570fb5 0x83c01683190d26))))) (q (q (q (q (w 0x1f440a685391966 0x56c04287df179e 0x116c51e8b3504f6 0xdc077872519a6) (w 0xe43a380610fae 0x32cc3f1821f0e2a 0x334c29c845b04f6 0x1843eb80ef0e4a)) (q (w 0xe43a38037005a 0x1c52042ca2900c3 0x285c22e83670f7e 0xb43e7848d0922) (w 0x8fc3f1821f0072 0x18401b826504ee 0xfdc38a408f8812 0x8fc3f1808f0fae))) (q (q (w 0xb41328277043e 0x18401c8747006e 0xd1c2648386811f 0x1f8c29c820f005a) (w 0x24e030803719f6 0x1f443ed895916c1 0xb4221846f0a8a 0x33ec3f185391966)) (q (w 0xdc0308b2f043e 0x3bc39281d50fbe 0x24c04280390e8e 0xdc06987d50fae) (w 0x18840b087dc810b 0x137431f81290086 0x1514220809b0c56 0x1f7c3df86170c32)))) (q (q (q (w 0x75429c80f10f66 0x1e143ec80770392 0x7bc01c80d9005a 0x1f8c0d88477011e) (w 0x184597821f19f6 0x3412049c085006e 0x23c06887870086 0x10c5474097806e)) (q (w 0x5f466c88db05ca 0x2dcc50b845f012e 0x2cbc1018c470126 0xdc3e7826519f6) (w 0x18408a81130072 0x1845148085011e 0x1f6c2698b28806f 0xe6016820b0fc6))) (q (q (w 0x17bc15084931139 0x2b43ea4061828e 0xe402187dd00c2 0x102401688890d8e) (w 0xdec1b587d10fbe 0x33b43df834705be 0x1f3c67581ff122a 0x216016849c8073)) (q (w 0x2dc43ef408f8fb6 0x32343e8808f078e 0x83c3df8c03061a 0x11743ea80430fba) (w 0xe4247843f0d86 0x24545988ceb0812 0xe63e78ced03fe 0x17ec32081e7074d)))))) (q (q (q (q (q (w 0xbfc05f8579013a 0x23e1058603006e 0x8b4099853500a1 0x2cbc0d88ccf0fbe) (w 0x23c10f822904f6 0x1b4406c87cd0f0a 0x23e10587010dde 0x87c300809d017d)) (q (w 0x96c12f82770212 0xe141c7808f04b2 0x1f641998a7f079e 0x180c06c80370f0a) (w 0x23e18c86930416 0x1efc10787470fc6 0xe1c01c8725005a 0x25e66a848c8127))) (q (q (w 0x285c230836519ad 0x1f3c0498097812e 0x27620480428127 0x34404e8d051421) (w 0xe4392806f0f66 0x23a049c0930fa2 0x284405a820f0f7e 0x1f8c01c8725005a)) (q (w 0x1d1c246845d0faa 0x2760538a10811f 0x274049408f811e 0x2cf41e8408f811e) (w 0xc643498069079e 0x5401687850fb2 0xc3c51b820f1422 0xf7420089f50816)))) (q (q (q (w 0x1f5404780390e4a 0x1f7201cc7cf01a6 0x1f5421f804308e6 0x1f7c22f8a3701a6) (w 0xb842cf856d12b6 0x1f3c390848d142e 0x19201cc08f0072 0x23c39080390812)) (q (w 0x1e8c60640398f9e 0x117401740658e42 0x23e1e9883a80d3 0x28c2049c15d0911) (w 0x1494153406b80d6 0x19b4312861f04be 0x514168801b056a 0x2761aa82bc8037))) (q (q (w 0x160028035019d 0x22401082e707b5 0x1dc407487508043 0x56404340358e5e) (w 0x2fe05a8ba6810f 0x336406812f0ee5 0x142a02dc02d00b5 0x7543a78d8509a2)) (q (w 0x8fc51482770362 0x3663718304819f 0x38e1ee81e90811 0x1cc2078ccb51019) (w 0x282c42140f39432 0x4a631a83188227 0x168c12c89bb0811 0x1dfa097c24704ee))))) (q (q (q (q (w 0x4be09787e30572 0x4ce4a785730c51 0x20ac1ee80ed04b9 0x3042b985a30e5e) (w 0x359441b8771047a 0x1a7c46b81330d1a 0x4be2e5812f0cb6 0x4ce13b820911d5)) (q (w 0x4cc11e82470ec9 0x3592097c5cb025e 0x8f45b48d45046a 0x6d44a78262828b) (w 0x38e43c85cb01c6 0x46407187030fa9 0x96410380d7141a 0x51450d827711d6))) (q (q (w 0x172c05385ad025e 0x1e5427440e390f2 0x2c042ee80d1022e 0xb405385cb01c6) (w 0x1362071c13d10f2 0xe3421382630b76 0x13bc4ee412f83c2 0xb419a80ae828b)) (q (w 0x78412c83a682ab 0x586016812882b3 0xa340c8ca3911f1 0x123c4fd8b80832f) (w 0xa3405c88cd0922 0x65e0cb89890f4e 0x2e041d9827f0159 0x6440cb80b70922)))) (q (q (q (w 0xe0c0b04191851a 0x65e21d830c82c3 0xe820daca7d172d 0x10a0e2c29d05fa) (w 0x65c0f3c3030536 0x65e00c8c03038a 0xe0c01681b51731 0x13421d82e90322)) (q (w 0x2ac0f34191832e 0x71436541978322 0x10ec0cb81910156 0x83c15081608323) (w 0x6441a2801907b2 0x10c359821a82c3 0x65e0e883ca8323 0x4c610181310655))) (q (q (w 0xa7414c8a171791 0x1e405641b5852a 0xf140f080ac80f3 0x1f5c27b82611056) (w 0x150c26641c58032 0x3440878959004a 0x7440e2877283a3 0x464316806f101a)) (q (w 0xf2c34f87010bda 0x59c18c820b0136 0x73c0578731169e 0x6c40e581d303aa) (w 0x64016883d0fe6 0x746357883c838b 0x2ba0f3c2590669 0xb404d85ed03a2)))))))) (q (q (q (q (q (q (w 0x9ec2428b4e815f 0x2bc3b989431452 0x9ec61c8c24815f 0x7a64a181d19452) (w 0x17b403c84f71055 0x82c04d869f0e02 0x643eb802d0632 0x87c057883d04c2)) (q (w 0x71405781e90ee6 0x5da03cc1c504f6 0x2eba057c1ab192a 0xb418288dd13b6) (w 0x1420e2c0190fae 0x9ec13b81b104b2 0x1b443808051843e 0x210c41f85510416))) (q (q (w 0x7c60168079038a 0xab45a784d11299 0x9dc0d881c3037a 0x82c36881f104f6) (w 0x1e441f8551005a 0x2820e2c1c5043e 0xc440e840a1890a 0x7e60b08b0c83e3)) (q (w 0x72c00f896b0f75 0xa1414389b6803f 0x10040fc40d981b2 0xafc11984048407) (w 0xb406c420783f2 0x8a6016831881b3 0x8b614282830859 0x1a7c11680ad0fd9)))) (q (q (q (w 0x1f3206cc0d90452 0x1fa206cc0d9016e 0xa1414080d90252 0x21a447840d9805a) (w 0x6fc0d3412983f2 0x6fe05a8820834f 0x2982116c3f70835 0xd74079424f8316)) (q (w 0x1a94367802707aa 0x29cc4f8420b8416 0x7460e581d084ff 0x28a413d82231a25) (w 0xca140c1cb0032 0x134c13940339986 0x3f469f87a084e7 0xf940c6428381ee))) (q (q (w 0xa161f284b8831b 0x94204dc02d0135 0x364593428787ce 0xa6e15f86708533) (w 0x67a14ecb0b1a8d 0x104c50b419f805a 0xad6016841a8567 0x972131c02d04c5)) (q (w 0x20fc1ea88ad1b0a 0xae6016864284bb 0xace60682b303e5 0xb2463988f906fd) (w 0x15cc2488a4511d2 0x68a166c415048e 0xb410941a3805a 0x85601682148427))))) (q (q (q (q (w 0xb72168c02d0e29 0xb417f42dd805a 0xb86016846e85bf 0xc4a171c02d0609) (w 0xb418f42e5805a 0xbfe06c86d885cf 0x199a181c0d90bc5 0x3642ed430581b2)) (q (w 0x1e06c8006861f 0x2dea15bc0d9056d 0x3644f6431381b2 0xc7e06c88aa8633) (w 0xe72092c0d90249 0xb41cf4321805a 0xca606c86cc864f 0x21fa195c0d91879))) (q (q (w 0xb4443432d805a 0xd2606c8a328667 0x11aa1b1c02d0795 0x36420c4365805a) (w 0xe016800286d7 0x6221b9c02d0a89 0xb4284418981b2 0xe1e016844086ef)) (q (w 0xc021c6c02d08e1 0xb42ae4301805a 0xe5e0168482871f 0x25ba1cec02d11ed) (w 0xb4250439f805a 0xe9e01684a28743 0x137a1d4c02d0975 0xb45f943b3805a)))) (q (q (q (w 0x36401684ea876f 0xf0606c84b68773 0x13221e4c02d082d 0xb408143cb805a) (w 0x60601681808207 0x12ba095c02d0255 0xb402a43d5805a 0xf660168a1480ab)) (q (w 0x28a0a3c02d028d 0xb40cb40a3805a 0x33e01680ce832f 0x182203c02d0a79) (w 0xb409b4061805a 0x102e0168510826f 0x14a20a2c02d0289 0x36400d4417805a))) (q (q (w 0x366016812e8037 0x8b2097c02d07e9 0xb4105422d805a 0x82e1fd8da2805b) (w 0xfd604d864d0425 0x28f21fdc02f0919 0x256c67f44198032 0x7960f280a48837)) (q (w 0xc9a088c111027d 0x113c3b9442d868e 0x12144cd443b8aa2 0x111e13084228883) (w 0x21e222ccb430ece 0x12c4156445b953a 0x11861be83630da2 0xa9a179c2f3081d)))))) (q (q (q (q (w 0x1d5a207c25f030a 0x4a232c73501de 0x89c3a640b38166 0x2f413e44699032) (w 0x152c0ad824a817b 0x2f2a13ec27b1452 0x96412582a702b6 0x56e13d82791452)) (q (w 0x56a187c30f0bbd 0xd1c1a8871d03aa 0xdf446b8701057a 0x110c170875b0452) (w 0x72c13e415b8ea2 0x11ae011879484fb 0x11be13382651729 0x16143c68519074d))) (q (q (w 0x289c0f587910436 0x5dc3518799022a 0x4140ae8043015a 0x7ae0808297051a) (w 0x40404980190f9d 0x7d40218178874f 0xa2408283a703d6 0x12243c341798202)) (q (w 0x21e4618843483d7 0x1e440ba818b065e 0x1f9a0bac101144e 0x2a72080c101144e) (w 0x5d402181770222 0x2352088c01902f2 0x8a434980b70dc2 0x4040ae811103d6)))) (w 0x4063cc81790cd2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,68010231782592303374811250),(1,8855473049823051710520),(2,7969768143101006848135),(3,1769933346462318598),(5,98967590600839),(7,98967590600843),(9,79174099320848),(12,183),(13,517246645906324536873881980522214627532834),(15,1121528814138876079),(16,64987511373656509765525644),(19,106393515591103980252037152),(20,123709487775768),(22,39881383673105234429523128596029956128),(23,995415378846400626),(25,9150670556724739776664),(26,8043483061251782426657),(27,12214255649),(28,123707273224246),(29,6494010602255776055430),(31,1666451723256750181),(32,69288159443515200121044401588160143377),(33,1925234),(39,8301989702954741014668),(40,14021182887210169237561),(41,14631010439),(42,508960089508675613),(44,1121520017105690768),(45,72544183262030423676157994),(48,60152597441130190565434280254116593743),(50,1121520016166502557),(51,113261577347119),(52,8302030246898272804978),(53,2150128559605563380238179044040714),(60,132506856456288),(65,118208037322776),(66,56630755123279),(67,96768365830284),(69,981897974974750798),(70,62129588273200),(71,747785305227620810178873917487),(72,1013429776818602129),(73,11476557879),(74,8855446057364291846193),(75,1013428127551471773),(77,432),(78,12987016787981905887309),(80,74962293200719305894133932),(81,544998784414605372),(82,7181058095),(84,14362001441),(86,1794162),(87,128654673043594),(88,16174669994),(89,5608458792629340741665),(94,1085494515601891500),(95,123160000913504),(96,136900942962833),(97,1085491219952844953),(99,977395478617530508),(100,1085491218274820249),(101,1035949424625729650),(102,8855446081557708898400),(103,616548849213525716731762958369),(108,63228026216503),(109,1053939081573400714),(111,1540297598853234713),(113,581901641826237687285565775918),(114,779215104713564294),(120,8265105228602035347534),(121,8264825971336050040848),(122,1013427026764472460),(124,4169446095851568463901),(127,74962256293718161173332102),(128,119858244173958),(129,62129386946608),(130,15234842758),(131,11745443985),(132,14905419600110310195234),(133,106663970422918),(134,106664238858374),(135,106664775729286),(137,1117015867520909405),(139,107214464712872),(146,255045873156951779398740230154),(148,8523391175782854901954),(149,436897547668365329),(150,127005338443921),(151,1396182408629633049),(152,40047740031338521247410680668750061712),(153,16443179164),(154,8855473096552094556231),(155,66528171753501),(156,8892375600152152965314),(157,819750800968704134),(158,1753174),(159,1035927981128999046),(161,8265109704713872482328),(162,62129588371516),(163,481935193277063238),(164,977381185167450166),(165,1085491219214647472),(167,71032029764230422686130291),(168,8855473062466562695215),(169,132506252230801),(170,11677818940),(172,12684517431),(173,614084152658017056945844379672),(176,1728719),(180,916150591327488634579128811570),(182,75264487703576477149823091),(183,132502896615563),(184,136355885252792),(187,128654404575370),(190,9150666027836277719184),(191,1013430325701976209),(192,1116978477213294620),(194,21073076269),(195,128452353101016640017219596),(196,4237634335697963120381636660080629051138785309),(198,12987052816778589241376),(200,1099004767009914994),(201,16174620825),(203,69520835506133846121111594),(205,8633760840166997958711),(206,9150666053128802877545),(207,3758546994),(209,1360113478899417126),(210,75264524655623515695079595),(211,788225053955506321),(218,132506252320925),(223,136353871536248),(224,119861130002584),(226,128657894269024),(227,7717969967),(232,16174669996),(241,1121523865061097589),(242,63229099630611),(243,12684451887),(244,132502963740829),(246,12987052816778924843040),(248,11812593821),(249,1013430876330541209),(251,108208048306936699987476518),(252,127008090284239),(253,103365435662481),(254,128657558544490),(255,1013428126678753425),(257,1121523315909517519),(259,1121523315238363330),(261,1121523315372646607),(263,14362787926),(264,968353093983674401),(265,170428060852262),(266,170427993702438),(267,41377109986659805396619826680496193622),(268,136905640812658),(269,1099002567986659442),(270,170436718387255),(273,1121528813467689154),(276,428),(277,238051448447005),(278,544988887400054809),(279,108202698242195238399959087),(280,75264524642107217510154355),(281,13893214406),(282,544998782937784349),(283,15705333875),(284,75264524637605818315497672),(285,1013429227600052344),(288,9187577554574280925337),(292,1121523315305160857),(294,1080987069696835665),(295,103915929821352),(296,1585320401054597152),(297,21072674866),(298,15772016813),(299,9187564043223227007144),(302,871582331471207838678326116464),(305,63228093358167),(309,136351254282392),(310,1711434386572533789),(311,1693419988130136120),(313,13872496541113814548536),(314,1693419988130267224),(318,9150670542431558426776),(319,8302025744398761345169),(320,8892344073853706035352),(321,1612415116274950179),(322,544988887064903712),(323,12986944724889504055321),(328,16712007861),(332,2028456387322359838346022978994186),(333,74962256293718162717466831),(334,8855247895683025477744),(338,1657386792527724592),(339,208914457788476),(342,1657386792527921200),(343,208914994790460),(344,13355924648408021327914),(345,1013423728632242329),(346,53332488683552),(347,36272091640008665385730100),(348,11437526317883374034969),(349,123708951306375),(350,1585320401323098192),(352,121510599155912),(354,208914994659388),(355,963883583378350214),(356,136905641074802),(357,9187564043226247004313),(358,9187559536326004121714),(359,127006881923177),(360,66528171720760),(362,127243279833567804797796360),(363,1657386792259289136),(364,15436898419),(365,14021182882811719942224),(366,66524144877593),(367,66528238829624),(368,508960090381549647),(369,420),(370,416),(371,424),(374,8523364149786171228294),(377,1630361895557521419),(379,12175256455500821782538),(380,129204361732241),(381,1585320401255989280),(383,14942407690241203429452),(384,72543149938081230081458264),(385,1841990940500246534),(386,1824012830304206920),(388,9187564043226246914162),(389,981897982156300426),(390,1053962173263995018),(391,247603725516224686323537100806),(392,11745468573),(393,34156176172663297475412002),(394,124806650757288),(395,179),(396,36574175498453280274939938),(399,36574323090422466678685730),(400,62129588469840),(402,14021083914121373245469),(403,53332488618016),(404,33853944816845430664527916),(405,1824012831176761416),(406,66528171753532),(408,13097638680886774136866),(409,508965587066945553),(410,7181140015),(411,13355929156954645651498),(412,59379735412765),(413,72544183072845146815381551),(414,481935193209651229),(416,9187564044875917074606),(420,30225174861921610354475014),(421,12617941163),(427,7505085835300621971024521898885170),(431,136903225057395),(432,15705260147),(433,26391433527334),(434,63778184716348),(435,981902930294153331),(437,7707602885330583078687521311957064),(441,544997684231733304),(442,8892344073855115559106),(443,4464621029226963468367),(444,1117024664621424808),(446,413),(451,66527433523256),(452,499769),(453,14832787571),(454,53332219789341),(455,508960090113040416),(457,132506252443793),(458,50583642390575),(459,6174761042),(460,1540284404713799705),(461,13577312602188029493265),(462,96768432398353),(463,544988887400505424),(464,58830449360938),(465,15235113075),(466,136904701190259),(468,3948067152569081397327),(469,1035942277397135462),(471,13893157003),(472,8634112154473641828406),(473,544999332492271641),(475,170427993604115),(476,96763734581295),(477,11745239179),(478,17780452909914999316148471765338963974),(480,450392951777255463),(482,58827899027503),(483,508965587939713103),(484,72544035327726084820795424),(485,544988887333396560),(486,14757935755252007075892),(487,188022394642514),(488,188022394642502),(489,11142315362309238030383),(490,20106885893416393068388679796971061282),(491,15436816583),(492,508965588275159088),(504,206716307021912),(506,3758546982),(509,8302016736649750888562),(510,8892384607350803603625),(514,1121515618656944322),(515,66528171794461),(516,119309226369078),(517,7717978167),(518,126458200187019),(519,208928282214445),(523,517973337956999210),(524,136352059785368),(525,1121528813467484317),(526,70730425570698807533633583),(528,98967791960232),(529,491562),(531,7718010935),(532,190221686366290),(533,190221686366282),(534,114905475416096),(535,1855545176065015888),(536,136901010251948),(537,74962256289166179007397944),(539,14429536280),(540,871584749101432061770966245408),(541,114856808354510620758638684),(542,114856808354500720858873916),(544,1085496164869283996),(547,344093),(548,114361021866129),(551,208914457788445),(552,896341132625796223627206287402),(556,1053942378832248879),(557,128654001651758),(560,34156139364758386114945066),(561,123709555286161),(562,8486186900221437157409),(563,12987016787981636993041),(564,9150512885651294593079),(565,113811198894218),(566,1013424278791012509),(567,851272699087028240),(570,12685000875),(572,1040455773099507878),(576,74961739721824905826025586),(579,136903694655602),(587,194620672491619),(588,194621209362531),(589,194621209395299),(591,136904768397426),(595,16711876777),(597,916150590515426508145647042576),(604,53332220182560),(606,69521536658088626178605256),(607,13651135613328006242359),(609,36223917336507185890803143574433398824),(626,1085496168560730313),(627,132506856513705),(633,9150634525732053311656),(635,14021083914120836374557),(636,1058472368484507787),(638,14697332791),(639,136904768684201),(643,8855139796093801996316),(646,1058472921260548303),(647,123159732002912),(657,15101190289),(659,277331515939561726010775109666),(661,9150593986729276547159),(663,63229099696175),(680,1080992568462647392),(682,16711540905),(684,13355951674953587875887),(687,8855419053355559501905),(688,120406993322012),(690,53332421509152),(692,16711549103),(734,1013424279059447961),(735,114856808354500722469601358),(739,1121522761589727334),(741,11745435801),(750,124806315090073),(757,16175079631),(758,3547451),(759,13355951674954057736271),(761,136905372786883),(763,1085491220019953817),(767,130304812982428),(772,123709890887887),(784,14647165183078376472610),(791,8634040080387332194393),(792,8560329705974331457736),(793,107212048482320),(799,3547439),(806,3547447),(808,8486322008206566809616),(810,111829881547431942942285874),(815,9262121061),(816,3285347),(818,8486466127797655748697),(820,126453099315302),(825,131950657454192),(826,85771169087516),(836,13355929156955451023407),(837,74961665921321318558793817),(839,3449175),(841,3514711),(847,3514715),(849,128652122570858),(851,109416642166234889975349290),(855,172630506594333),(856,53332421574688),(861,8855495627750747005067),(863,3449191),(865,9150598488137800417432),(866,3416427),(873,98967925956720),(881,3449203),(882,810742502202212376),(885,9150666051479267508390),(886,222109000089699),(888,128657558388842),(895,172635674533943),(901,131950724382748),(903,8634085150470546735193),(912,1121520016233611421),(946,1116991675178483832),(963,100064820248630),(968,113258959781966),(969,11585609220668430663727),(970,113811198656646),(972,119856029548634),(974,123154564431968),(977,9187491977934554128578),(984,136348703965304),(987,8523413693231168536710),(1001,126454307012669),(1040,136349979033720),(1076,121510599205058),(1077,13893189713),(1078,1053962173465305226),(1080,544988887333396512),(1081,16175136941),(1082,65893098771575326854807584),(1084,1425454),(1086,75264524655623515695136942),(1089,136353871380600),(1093,62129588420650),(1095,7600743172038122463310),(1101,21072592925),(1102,9150666051479267770566),(1107,136355885252781),(1113,13960339527),(1115,74962256293708266441556106),(1120,208915330334773),(1121,517290349550164463064450039035319344791586),(1128,132506252411087),(1131,3514721),(1136,98967791927435),(1138,3416379),(1141,12349505692),(1144,1040449725382910154),(1145,1941677),(1148,1013426478418354370),(1149,1657386792527921232),(1150,15100256337),(1151,13960339651),(1153,136905372663977),(1154,14497276099),(1155,132501419991180),(1159,3416445),(1162,1121520015293784209),(1166,3416411),(1171,1121520017038917777),(1176,15101190349),(1181,8486484121853924925523),(1185,16174653597),(1186,117661570236615),(1191,123159933321309),(1194,127005338452137),(1196,127007553347719),(1199,1116994424628682904),(1201,1085496168627437740),(1204,8486484158686758821927),(1208,103916265373852),(1211,69823804979453883109982342),(1212,188029843734615),(1214,3416435),(1216,123708548259985),(1220,13960339591),(1222,1666398390298755127),(1224,120408737497116),(1233,108202661326189092844003375),(1236,11745411217),(1239,1053928081825964123),(1244,1035927981598785670),(1249,9150269686871960772624),(1252,70730204169238078947467402),(1256,1013430327178813634),(1259,11678351531),(1260,15101296841),(1262,1711429987989159996),(1263,98967926202503),(1265,1657386792460615728),(1266,127008023109834),(1267,12987016787981838319633),(1268,1085491220020125890),(1269,11812593803),(1272,1013429227600052418),(1277,1013431426891710658),(1280,13960339595),(1282,170432020283447),(1285,1117012562409168989),(1286,129204361674891),(1291,1013431425616593053),(1293,12349464721),(1295,16108069073),(1299,1695939),(1300,1482928),(1302,7674746338161263214726),(1304,262466865186225991416331452422),(1309,1540284404713701401),(1311,1085491219483205826),(1314,15101264077),(1315,1117016417008984216),(1318,1053941280395296874),(1319,1507501),(1329,136904298914000),(1334,927840490828922958),(1335,8486430115490425069607),(1344,2028466290842674116885172300431366),(1348,1121528813870252208),(1352,190222021910602),(1353,819754099772031030),(1356,16174669990),(1367,132506252337354),(1368,1080977169931051089),(1370,136903694680181),(1377,1657386792259428429),(1380,1441849),(1387,13208413754460270772294),(1388,70730646931628243549544618),(1395,1558304301117038671),(1396,1040455772629491847),(1399,11812544665),(1402,11342651537),(1408,12147990681),(1411,4464639043075850993704),(1413,11611119761),(1420,114363102314550),(1421,129204428857483),(1424,16712081577),(1428,15200662114420969373776),(1432,123708816728209),(1437,1049465169229701254),(1441,1053942371987087403),(1447,1008905284121591904),(1450,614090803336724210853124178064),(1453,5756032745219017154593),(1455,702645114417979425),(1457,12617908281),(1461,11745443879),(1462,1080965077316993168),(1467,508965587939352605),(1476,21072674858),(1477,282281160255261575416230772770),(1479,127008760471591),(1484,123159731847264),(1485,262473514573395310948597170186),(1492,1053968768857137286),(1493,128655277023401),(1494,16174776465),(1495,15704907942),(1497,132505110978665),(1498,1540279456911450119),(1499,1035926881885814886),(1502,16174743697),(1506,62266321312731439733334087),(1511,132506722099345),(1514,1657386792259280973),(1517,16711549081),(1519,106664373076102),(1525,1558304301452582991),(1528,8523413684433464967302),(1537,117659959230603),(1541,172627016982570),(1542,1013428677307285661),(1543,8634112112688173015079),(1544,119856029188120),(1546,9187491979584358441154),(1547,1630365194696540207),(1550,103915661418669),(1555,1049465171377447046),(1556,12617900177),(1557,121510666248348),(1564,12416573609),(1567,9150287705671201398812),(1573,5756068774016036118561),(1574,136901614207111),(1576,119857237205085),(1577,981897978128842799),(1578,1053921484756082735),(1583,123617129618052973334986786),(1587,127005338452103),(1589,15101198425),(1590,123709689503900),(1592,127005405601927),(1594,11812593799),(1595,1062978720112394410),(1597,12987016787981905813536),(1598,1053955572166901807),(1605,1630362445917470767),(1606,123708951314577),(1610,1433773),(1618,1117015863091470423),(1625,1117015867252736089),(1635,1121524962492252266),(1640,8855364996965891448886),(1643,1013428127618662594),(1645,8302030249098034733250),(1647,7674746338161263214731),(1651,123709555335313),(1653,1013428676434567313),(1654,1013416579323601041),(1661,16711590045),(1663,1121528813467697346),(1672,11812593833),(1679,1396172513092231215),(1686,927827288299634705),(1687,927827294809350172),(1693,127006680727726),(1696,1080992567254687822),(1698,810742502202245148),(1699,1080962878159519856),(1700,13651108582384393183287),(1702,128653397639274),(1704,1053962166686457949),(1709,11585672299650516713519),(1710,927820693511921697),(1712,1080963428250927248),(1714,981883686357368922),(1721,96766755168392),(1724,16711491729),(1726,7600761203479598972961),(1728,8043465042452072341537),(1741,98967590600871),(1744,119311240388806),(1748,8633927499195157258346),(1762,1035941173657387055)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2261234 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x44606984470ce9 0x37a080c15d0202 0xe1a09ac75b026a 0x1f7a0bac4c709a2) (w 0x754237417983c2 0x10c4a1896303a6 0x7d60ea826a83d7 0x4c413b43a796be)) (q (w 0x10c0f58bad0832 0x89c1c341319286 0x4c426881bf07ee 0x6401b80ef074e) (w 0x253c1804131805e 0x19ca0f5c477187e 0x34405a879105c2 0x2d422187988603))) (q (q (w 0xfdc0df43a781a2 0x4c40f583a70602 0x2d42b0413181d6 0x4c6075813101a6) (w 0xfdc0f5c56f0765 0x4c400c8037037e 0x30fc0f5877e8603 0xdc07581310602)) (q (w 0x193468f41318032 0x21e44f2809b0eee 0x89c33a83bb009a 0x3ac5af877f016a) (w 0x7ae0988019006e 0x25dc2b681d90321 0x89c20582df033e 0x1e54082816107ee)))) (q (q (q (w 0x34400c80b5037e 0x7ac00c8037037f 0x78410a41318262 0x7ae50d887883b3) (w 0x146433484611115 0x3c526897702ce 0x6c400c83150da6 0xb7e0e48879039a)) (q (w 0x864243820b0321 0x67a105c04305be 0x8660f084270712 0xec0ca80e112e1) (w 0x864105827b04f2 0x2d40b083171af2 0x2d7c06882108417 0x6401b820b0423))) (q (q (w 0x86402142df8262 0xdc57386a30603 0x1a7c06880b50032 0x34c3cc83a70452) (w 0x33ec58580d114da 0x4c46bc80b505be 0x33c0728d448713 0x35f40988d79016a)) (q (w 0x8441c480eb05be 0x39609181d8819f 0x50c5af41318c9a 0x20e067808308ee) (w 0x143a014c0290ea5 0x10c41e40cf8106 0x984226842716ee 0x7120a1c82b0ee6))))) (q (q (q (q (w 0x20fa108c1c91636 0xea0a1c1d50286 0x84443c8143010e 0x2d400c80370092) (w 0x1dcc0748731017e 0x2e640418029019e 0x4c404d403b8106 0x14bc2d686a2810f)) (q (w 0x8ea05fc037015a 0x12342b683dd0766 0x323410c80690436 0x41418b828d0516) (w 0x2fc06b81ff1662 0x20c0148019006e 0xba05fc0b50076 0xdc44f8848d0432))) (q (q (w 0x32340248c6d19be 0x4402680d101aa 0xec00c8037017e 0x6dc31f81a2817f) (w 0x1dec04d812302ce 0x10c55787770ef2 0x86438f8d2d13ca 0x9c46b088ea819f)) (q (w 0x10040be83b90263 0x1ccc0cc848d13d2 0x32c47c86088287 0x3a40a1802f0252) (w 0x3540268219019e 0xa400c803701a2 0xc5c00880bf0106 0x23c427940cf8076)))) (q (q (q (w 0x100409c82c103a6 0x23444f4814b07fe 0x3a43bd412986d2 0xdcc39a41398e72) (w 0x1004478873d1386 0x123c248831d07ba 0x274406b414399ae 0x50c0a5c8f907f2)) (q (w 0x1ddc11383728287 0xf7420088f10efe 0x335c2478491063a 0x4e40a180e90296) (w 0xa400c80370252 0x33c05f803b0106 0x50c05f8d2e8287 0x5b409b873c8297))) (q (q (w 0x1234248843f0002 0x5f4098826a8347 0x3a40d184010263 0xec0cc85330296) (w 0x50c0418029017e 0x52e66d80d68287 0x52c522837501ad 0xa40a1813913d2)) (q (w 0x33c05f803b0106 0x1ca4074876a8287 0x2fc04180290286 0x12040b8821a8287) (w 0x100411d822705a2 0xa5c14a890507ba 0x6401b828f051a 0xec18b80830052)))))) (q (q (q (q (q (w 0x2db405a810a8297 0x5941a441718332 0x17b4129842302be 0x42c00a815f8136) (w 0xfc40b8824b0282 0x6640be82590032 0x57a0b8c37d0dde 0x21343b280150282)) (q (w 0x99413381710f62 0x27c40da817d04b2 0x560cc83dd0802 0x5f412c832d1105) (w 0x117c0348a3f02da 0x542468491087e 0x33c0a1814b012e 0x66401d8019006e))) (q (q (w 0x3a439e4015817e 0x40408340bf8efe 0xcca067c011001a 0x92c526827b0362) (w 0x43c08580130a2a 0x19cc08281010f22 0x6d4191831b016a 0xffc20089f108da)) (q (w 0xc4406880970032 0x285c22e8366820f 0x41c246849100d2 0x85c0b64069812e) (w 0x602083c3c306be 0x9ac0e58139026e 0x1a40008107017e 0xa400a88790296)))) (q (q (q (w 0x123421f84910106 0x1aec3ca41078076 0x4a40fc80b51752 0x21e401d8019020e) (w 0x602083c14b002a 0x4e40178035046a 0x2fc247827d19b6 0x6401b80690802)) (q (w 0x27c449880830052 0x5443c814b020e 0xc4c15240358076 0x137426d80fb0aee) (w 0xe1c0cf83b30da2 0x35c00781ef06fa 0x6401b80bf044e 0x16b4378400f8272))) (q (q (w 0x70c0de808d001e 0x2d409c826b0362 0xa4034840107ba 0xd1c00a88790106) (w 0x41c4f8803506de 0x1de2007c03b0296 0x25c201ac73701d2 0x30a40e481ff183a)) (q (w 0x52c00780839436 0x3e01d801510f2 0x167c1ed84c10351 0x118c25e83bf076a) (w 0x1004027892719ce 0x9a4135818b032a 0x286c61482010392 0x9fc246401583fe))))) (q (q (q (q (w 0x13e0c0877a8077 0x23e40fc83170195 0x100c248848d0002 0x2fe5648a048003) (w 0x1a8a065c32b0211 0x8a434f8ae70086 0x41e23a834a81d3 0x7e2007c0ab001d)) (q (w 0x3a43cc410f87ba 0x3a605a80d101a6 0x3a43c8820b037d 0x2dc3c38219074e) (w 0x34421b80ab016a 0x3a628780b781a6 0xa9a010c0211459 0xab4084847d0306))) (q (q (w 0x2b0c18f830511f6 0x16dc47d41098aee 0x9d40848359073e 0x1b4437782250442) (w 0xb941be8387121e 0xb0c4e4410987ca 0x2932094c00912b2 0x4e6132826715ea)) (q (w 0x7ec02e8b011499 0x146a641418272 0x21a40634005949e 0x293404f80e7000a) (w 0x4e40fd87fd149e 0x2c2c52640058282 0x4e40fd8005047a 0xd1c6a882bc800b)))) (q (q (q (w 0x344351801d0112 0x1c3c069822911ae 0x760028477001e 0xb841a3833f1025) (w 0x2ef46a88857057a 0xa8446b84770e1e 0x2a411486931476 0x17c069830d001e)) (q (w 0x143ac801d00ae 0x12cc170801a80af 0xe1c42b8d5103b6 0x84c070885b175a) (w 0x15c10f8cc7033e 0x1e940698831070a 0x243c23b870f108e 0x28ec04d864d05ca))) (q (q (w 0x2a411486930732 0x1d6400c87dd001e 0x1600e805d000a 0xd7415e80d31aa1) (w 0x99c526819310ae 0x8a446b827704ca 0x1439b80ef0eb2 0x55c0f182c48037)) (q (w 0x2f6c13b8da904b2 0xf741f2847b10b6 0x3bc3ac80a90036 0x1cdc00782e5121e) (w 0x15e4065401b800a 0xd7426d84dd057a 0xe1c0bd894310ae 0x216c52683e504de))))))) (q (q (q (q (q (q (w 0x87c1238243047a 0x1d6446b86ef0036 0x1cdc077822906fa 0x2a442387a5000a) (w 0xd645cd4005801e 0x235c1d682bd013a 0x8a41cb839506ca 0x215c17083bb10f2)) (q (w 0x7f44188445108e 0x3ac3ac8261007a 0x143bc80ed0e6e 0x3b439b8049120e) (w 0x143bc80eb0eb2 0x3ac3ac80a70d46 0x90200dc0050ef2 0x40c52684d10412))) (q (q (w 0x6c40e6827710ae 0x91c5ed8d79177a 0xf7423f83e510b6 0x3ac39b87590036) (w 0x2a4002877901da 0x11141938005801e 0x1bc46a8401b9062 0x7600282b5014e)) (q (w 0x168c25382091499 0x2f6c13b818f04ee 0x208c1f2885b048e 0x7600e83dd0156) (w 0x1a8a01ec0c110f1 0x1c3c02bc0d5016a 0x6aa02ec01d08ee 0x7c202fc1cb034a)))) (q (q (q (w 0xd743bc87370392 0x215c00284b9071a 0x7c43bc408980ba 0x1404481cb071a) (w 0x14358405d80ba 0x27602e88310113 0x27e42d81cb0ad1 0x14409834f0ac9)) (q (w 0xfdc04f88571062 0x17404e801d0eb2 0x2cec27f813e8183 0x1cda063c0190046) (w 0x31c0d681c913ce 0x3040fc837d0d4a 0xfdc42d809f10ae 0x11dc04e83dd0e1e))) (q (q (w 0x20c400e8759000a 0x1ff4103405d80ba 0x87c15081f6813b 0x27e0b0821307b6) (w 0x193435f86b107ba 0x14418809b05c6 0x21e404e884f0246 0x30600c87dd00ba)) (q (w 0xb8c32686bf013d 0x21ac25c40c78136 0x31c1ee840505fa 0x213c09180050ffa) (w 0x1f7402e8879013a 0x28ea04ec0c10032 0x12e434983471166 0x208c3ac80050452))))) (q (q (q (q (w 0x11dc00e809d0e1e 0xd043698a88813b 0x213c39b8857068e 0x214095838f0972) (w 0x1423b88230e1e 0x274409801d0eb2 0x15e02b80c180ba 0x31ec1ee890310ad)) (q (w 0x1a944098005056a 0xdaa063c09d06fa 0xb4c1ee83ef156a 0x111400d82b518f6) (w 0x211c11f8cfb0ef2 0x20c41be87010d4a 0x204c00e875900ae 0x1122065c005013a))) (q (q (w 0x215c5268737039e 0x31ec063834706a2 0xdf435284450036 0x27440980571062) (w 0x315200dc0cb000a 0x30400d877901d2 0x21e423b809d1026 0xfdc044401b80ba)) (q (w 0x743ac801b10b6 0x15c069883080af 0x8b442d40578ef2 0x1400e87590036) (w 0x1b92002c05708a6 0x1bc43c401b87ce 0x25f40bc8356803b 0x366c3db405785ca)))) (q (q (q (w 0x22600587b680bb 0xea204ec4d30211 0x217c42a885b069e 0x2062060c819106e) (w 0x1ae2063cc7b03da 0x2132065c49b0606 0x43c09e40e187e2 0x3a614d81f881cf)) (q (w 0x31e0f680c710bd 0x3ae42d8c1710bd 0xdaa084c25f1185 0x159435883ed07e6) (w 0x43e1be87010886 0x4ae0b1851d0a01 0x4e63bb80c90ead 0x5060ce82d710ad))) (q (q (w 0x1bb209cc1391075 0x51c536414385fe 0x27ea0a3ca4d1aca 0x1db20a5c48d08c6) (w 0x157a0afc81309ee 0x21e20b1c25105f6 0x15446454171838a 0x5ee20989fa82f3)) (q (w 0x60612382cb0599 0x60e08c82cf070d 0x20620cac19b10b5 0x15bc41b419b911e) (w 0xa2444e419f8aae 0x57a0d1c28f0526 0x57e487891d11ca 0x21f20d2c3e90651)))))) (q (q (q (q (q (w 0x17e00c823700be 0x6a64e889fb1829 0x52c493841113f5 0x123c4ec837e8297) (w 0x17744ef805c8357 0x172c0f883111602 0x16002883c80bb 0x48c0d88b630425)) (q (w 0x172c5db41b587a6 0x32a0dbcb010622 0x27405440cb81fa 0x96c1e2409d801e) (w 0x250c5db40fd83ba 0x6fe12d82b6837b 0x2064234819b04e5 0x9aa0cdc8151022))) (q (q (w 0x57c40541c38396 0x73e100824a82bf 0xe4c13d827907fa 0x32400c837b03aa) (w 0x1c2fa41d38836 0x724057400780ea 0x28a40a6842080eb 0x7240d682f903d6)) (q (w 0x80447040af8332 0x7ac03a8c291872 0x614198407590f2 0xe8428184a50932) (w 0x5c003811b008a 0x9e40da81b106c6 0x3ec0ed81df04b2 0x14bc0b380a5066a)))) (q (q (q (w 0x193431f832f00ea 0xb94362809b0bda 0x1e180800500ee 0x39a00bc081064d) (w 0x8a446b82b503da 0x2062358bae80ef 0x23e03c8095011d 0x20443c852f0009)) (q (w 0x3ee05680d50b5a 0x852087c56f021d 0x6b60f0801912d2 0x39a0dac0d11821) (w 0x91c1ae8467004e 0x39e3978b6d1066 0x31420eec0d90279 0x20dc0f682b9036a))) (q (q (w 0xf840d241b5905e 0x2b640258080834b 0x2ac0f3817c8097 0x2820f1c879000a) (w 0x6c413d80ab12be 0xeaa050c01907a6 0x2844178565068e 0x26c31f80b503c6)) (q (w 0x640258879000a 0x282c00b873c8143 0x26c31f887107a6 0x21541f282fa802f) (w 0x28409e81b5002e 0x26c326822911ae 0x640258879000a 0x21e40478004802f))))) (q (q (q (q (w 0x2c8424381bc811f 0x13dc1e483dd0eee 0x286417844305f6 0xb2425383d71b41) (w 0xc5c10f819116da 0x84a0b0c1610426 0xf4c0d8827b043e 0x23c00b80a10246)) (q (w 0x1a7c00c804b10f2 0x193431f822911ae 0xdf4380809b0bda 0x31442164017800a) (w 0x64604080d11402 0xafc05a83af05d9 0x3444ac8798836b 0x1dc1428c51068e))) (q (q (w 0x20846ad4077906e 0xf440dec13d07ca 0x46426782a10586 0x26c2f682290d26) (w 0x78e09e819110f2 0xd8c0d881e704f1 0x29c0de41ed82ce 0x10941e741bd9966)) (q (w 0xe840de82b503df 0x1dc0f681e30926 0x21e40b381b5027a 0x17b411486930322) (w 0xc0400b80050136 0x1de00380fb0432 0x97c03dc07b030d 0x2540b389e31186)))) (q (q (q (w 0x210c2a88879107e 0x1e6c0e280790e62 0x1c0436882e700ee 0x1417286c506fa) (w 0x8641808017095a 0x119a03bc00701f6 0x39c41984a707ba 0x9245b640e78e5e)) (q (w 0x1ac401683dd048e 0x4f411488d701ce 0x138c4398256805b 0x6d401683411642) (w 0x2e3c156402d8322 0x5e404a81ed0926 0x1e42a88879107e 0x5c03b802d038a))) (q (q (w 0x3ec10c8301000a 0xb94362837d0da2 0x13e43ca4007800e 0xb628680e8802f) (w 0x2e463383a315d1 0x66400c802d01c6 0x5cc0a7402d992a 0x33ec06b8a0d060e)) (q (w 0xb41d284211452 0x325405e402d992a 0xd1c14340778396 0x2d43a3833f027a) (w 0x1f5c3c380a7004a 0x140c17480d50032 0x8a417288d70d8a 0x35404088791686)))))))) (q (q (q (q (q (q (q (w 0x16b400287df0a32 0x11417b40958032 0x1414310851b0cf2 0xec407e84170256) (w 0xb9436287850fb2 0x47405680190fb6 0x2d0c20f832f0fb6 0x354040887903da)) (q (w 0x1e1a022c0190b5a 0x4f40c6834712b2 0x17c20487e303f2 0x25446b8045015a) (w 0x3542d680050452 0x11600c80070fae 0x1f5c2b283471631 0x49202fc0190faa))) (q (q (w 0x2c84549409583ca 0x1d9c3f1894319f6 0x1a7c2f68325021e 0xdf4114809b0e02) (w 0x13ec29987d50fb2 0x11402f40bd8032 0x29c3ad4007800e 0x29c33440458ce6)) (q (w 0x38e072866880bf 0x39e04d864d016a 0x10c2074c0d30eed 0x275a07dc2550396) (w 0x3142083c107022a 0x39c43c410f874e 0x26c32681ac81cf 0x4761f287b0822b)))) (q (q (q (w 0x31c08983e502c5 0x1ae462f8a04818f 0x109c2ab825f092e 0x19340f084ad0ade) (w 0x44e17186e30136 0x4960f08d49033d 0x95a0a7c1cb18e1 0x2c8427188730522)) (q (w 0x15d40b5830e82c7 0x156c1c886a70256 0x125408f81270aae 0x203c3c781e103b2) (w 0x1b8c04d864d1022 0x4f417286c505c6 0x5ae0e88878824f 0x76443c81191531))) (q (q (w 0x93c13c41738a5e 0x61e0e580b11452 0x61a0c6c0a70f39 0x21e40c8c1cb1a22) (w 0x6b610c80ac833f 0x57c2b280b70499 0x10e20f1c2e51016 0x253c0f2c0b70156)) (q (w 0x7c611488d718f6 0x78c0f88beb1065 0x1a7c46b80c7027a 0x6fa063c0050452) (w 0x4f41f183df06aa 0x1ac42b2843d0b7e 0x2054405808b03c6 0xc9a045c37d0e02))))) (q (q (q (q (w 0x2de05b824d021e 0x157c087c4f70ef5 0x1a7c628832718f6 0x26c2f6822911ae) (w 0x1b4a0dfc37d0e02 0x78e5ed81b107b2 0xf7425383d91a8d 0x63c0f1824d0972)) (q (w 0x91c5ed82770362 0x35e414e418f99f6 0x63c013824d069e 0x6fc67d80b7027a) (w 0x1411488d70116 0x6b4013c0c70b0e 0x22e1808219000e 0x34c04d822b0ee5))) (q (q (w 0x71443c816700b6 0xc0400280070116 0x2de09181ec8117 0x29bc0f640c790f2) (w 0x7d421c418f8032 0x8a446b81e50156 0x2c043458874837f 0x5520e2c9430326)) (q (w 0x2eb40ea825903d2 0x8a446b81c50872 0x1dfa0aac079000a 0x1c041f2852b09ee) (w 0xdf415a869f0bda 0x314409e82290136 0x1e400281bf02aa 0x1abc2e3877682ab)))) (q (q (q (w 0x7b409180a1037f 0x235c43c85ed0e02 0x61c04d837d0d3e 0x55459081630452) (w 0x140458079035a 0x22e10c80070602 0x1f443eb80551321 0x1f5202ac0190fbe)) (q (w 0x1f5c66880550aca 0x156003808b0032 0x643eb85ad0179 0x28604580550086) (w 0x643f184071321 0x7b407e8094817b 0xec443c812b05e6 0x2c840b181870fb6))) (q (q (w 0xb9436280190fb2 0x3f65f587d4812b 0x8a434f8095017a 0x1f443eb80550032) (w 0x1c04580a1000a 0x1a7c07e80ad0032 0x143e887d70452 0x6404580070142)) (q (w 0xa940d880be800f 0x26c1be864d0da2 0x10c02ac7e7069e 0xa3c28a8517144e) (w 0x4408087f30516 0x22e0038801001a 0x1fcc513851900a9 0x1c400808b000a)))))) (q (q (q (q (q (w 0x154056802680ab 0x1c3f9808b144e 0x1565138006804f 0x1dac4a18cfb022d) (w 0x1fbc0aa84f71642 0x1a7c2f68701015a 0x14114809b06fa 0x9c02a82190086)) (q (w 0x89c5024027800e 0x1c7c27b872e80ab 0x25605888788117 0x5a050c15d02ce) (w 0x1cc06540bd80a6 0x14bc60781d880e7 0x2daa05fc09b0c9a 0x3f60ec80cb8126))) (q (q (w 0xea208bcae7109d 0x7b463e415586a6 0x216c06f8758835b 0x45e08b882e838b) (w 0x16620a80590919 0x1c720f1c2630229 0x4d4269839b01be 0x9b442a41358556)) (q (w 0xdf4326870101ca 0x13c43c81150136 0x6405a8097002e 0xa7c13280f483cb) (w 0xaec63a89df00c6 0x95427c8931017a 0x18e00c80af002e 0x45404384bf10a9)))) (q (q (q (w 0x1b8c43c81e5027a 0x9c021806305c6 0xd1c63540638b5a 0x134c11382d7070e) (w 0x20da043c37d0da2 0x9b441740af864a 0x9ac0d880af010e 0x2ac0148069009e)) (q (w 0x13e405a86730106 0x8a434f84770032 0xdf4380809b0bda 0x79650f851481eb) (w 0x1341c580490042 0x8605580090076 0x84024c15902f9 0x3d407381070156))) (q (q (w 0x24c0d7402185b2 0x215449d898c809b 0x29c09f804c81cf 0x31da026c0190b96) (w 0x291c04985310616 0x6412a84f9009a 0x3960728878809b 0x8409e80e7009a)) (q (w 0xb8c371809b0c9a 0x9c2d680630086 0x145447985308043 0x4414582950202) (w 0x84026c28f001a 0x20405f88788043 0x3d60bd81f280c7 0x216c42b80870eb1))))) (q (q (q (q (w 0x2b2043c12303da 0x35a031c0d500c6 0x61598001081a 0xf52098c0910261) (w 0x216c42b819d0366 0x48c0f680870f4a 0x230c03d808c827f 0x1cd412c851902ce)) (q (w 0x1e8442a884f02a2 0x323409f817d10a2 0xf7452380e1061a 0x4c4606809701a2) (w 0x12c43c80bf0002 0x1bbc36882e700c6 0xb94362837d0e02 0xd4c19040018032))) (q (q (w 0x1ec403dc4d300c7 0x11400987910d46 0x11605d80d5014e 0x10ca04bc1230359) (w 0xc8406a80a70b12 0x1464157835300a2 0x204442787d30e6a 0x34c022885110aa)) (q (w 0xdf438086d102fe 0x18c35140bb8002 0x2d426980130f22 0x5a406a80831106) (w 0x2b405f81e110f2 0x4e00082e30dc6 0x4d442f83330e79 0x4c60e4887880c7)))) (q (q (q (w 0x9ac0d88063010e 0x66c15581c501a6 0x8a43498013027a 0x41be86ef0da2) (w 0x34c3e940138176 0x215442780ad0146 0x35a009c01310a2 0x33b40e480c51ae6)) (q (w 0x12fc41840879436 0x125409240a390b6 0x2b5a051c13d0146 0xd4c1558b290286) (w 0x67439b881317aa 0x1b44423885b10ae 0xd1c63583728177 0x134c28c832100a2))) (q (q (w 0xdf438086d1018b 0x19cc27b870a826b 0x55439e413f9066 0x4fc09a8819106e) (w 0x1a7c05380870176 0x1c0404d85ed0452 0x4f417186bf06fa 0x8bc40940878156)) (q (w 0x21e409181ed033a 0x1b8c35f80a3010e 0x2ac09e801305c6 0x6dc43c40878002) (w 0x213c27b85590eee 0x21c428882f1022 0x26c2f682290d3e 0xb94362837d0e02))))))) (q (q (q (q (q (q (w 0x1242043c0130002 0xc1ee8a4506fe 0x31b402780af044e 0x11dc014808300d2) (w 0x26c2f682290d3e 0x39a001c37d0e02 0x21e4001813d0146 0x417186e3017e)) (q (w 0x4fa001c0870026 0x6c40a0808393c6 0x1a7c05a806904d6 0x1b4404d85ed0452) (w 0xec043837d0e02 0xc017848f068e 0x21e2034c0010026 0xbc01d8069012e))) (q (q (w 0x1a600080130006 0x23426e81b9160d 0x1cd459483b30bde 0x21544178811109e) (w 0xf741a3806910a2 0xbc246803b091e 0x1b141be84770052 0x21c009800105ca)) (q (w 0x2eac0e740038006 0x1a600c8a1b1852 0x6c418880d101b5 0x1a45aa806318da) (w 0xaac0e280130da2 0xdf437780010336 0x1a4c001813d010e 0xaac0e280c70452)))) (q (q (q (w 0x4f40cd82290d26 0x1bbc00080870006 0xa8c1de406386fa 0xf3c2258503176a) (w 0xf1c177851901be 0x20bc42787570cca 0x18c428884510aa 0xc09e819b0506)) (q (w 0x1a4c0008013010e 0x1afc1be86ef0452 0x617286c505c6 0x201c3fc80c50ff9) (w 0x1b4438080011002 0xe013802106fa 0x280405c87a3013d 0x19409180d700a6))) (q (q (w 0x193429180590032 0x4e17186bf0136 0x1c0400983250eed 0x26c1be869f0bda) (w 0x2f443c81150452 0x6403285ad0086 0x8648a80d68027 0x1004531816d0919)) (q (w 0x26c32680fc80a7 0x91c09985a680c7 0x18c0724069882a 0xfea031c09b0c9a) (w 0x18c02140878802 0x245402981dc80c7 0x8a434f83250eee 0xdf4380809b0bda))))) (q (q (q (q (w 0x18c2d6882f0026 0x6a2009c04d0086 0x204a026c9d10822 0x32c43c4063824e) (w 0x26c32680bf03b2 0x58204fc0ad0026 0x12c04d864d03b2 0x13dc3bb40a38032)) (q (w 0x28c0918969109e 0x194025809110f2 0x17b4114869f0032 0x4c1be87010136) (w 0x546014091813e 0xee200ac0190042 0x127c4238a4d039a 0x21e409180bf03da))) (q (q (w 0x31b427a8069002a 0x27c00989151af2 0xc441a38146802b 0x862aa8cfb0e42) (w 0x622034c89b0ef1 0x12d43b8851909aa 0x1a424a86550256 0x3dc08f82ab0042)) (q (w 0x15c01f806310f2 0x2fc0f081d9027a 0x17b4326801900a6 0x1afc1be87010136) (w 0x24400a82e30dc6 0x4c17286c5013e 0xc445e28020807f 0x21e40e08cfb0aaa)))) (q (q (q (w 0xfc043813d012e 0x27c009801500b2 0x15545db40158122 0x1ddc43c8cfb0622) (w 0x204442784f70ab2 0x24400a8851105e 0x17b4114869f013e 0x1b141be87010136)) (q (w 0xb6a00ac01305ca 0x6ac394843f06a6 0x289c06787e70043 0x1fe43fe80b710f2) (w 0x1c0400a82951002 0xc009837d0da2 0xae43ac4003804e 0x764021401390b6))) (q (q (w 0x21e4091809b0c9a 0x64443c8dc50322 0xc01381530bd6 0x84c0508194807f) (w 0x7d40d881970342 0xa04069887904d6 0x17ac04d864d0186 0xe1419440578032)) (q (w 0x10a4227840f05d6 0x7b43bc8831072a 0x2ac09e822f09ae 0x57c43c8d5b0246) (w 0x64c064843f030e 0x1a7c17285330bee 0x1c0404d85ed0452 0x17ac17186bf06fa)))))) (q (q (q (q (q (w 0x7b4009406380ae 0x4e04d864d0246 0x4c43c8033030d 0x74400e401380c6) (w 0x1ddc0e989430e6a 0x2044427882f09ee 0x17b438080570026 0x8a404d837d0d3e)) (q (w 0xc013803f0bd6 0x2dc02187fc803b 0x26c43c864d01c6 0x443fc81010162) (w 0xc00e8033801a 0x8e40f1813c803b 0x10c43c843f1856 0x64420d8cff0446))) (q (q (w 0xb141c283cc807f 0x98421481db0cc2 0x1de441880690936 0x45c05b80bf1346) (w 0x17b438086bf02be 0xb9434f8879027a 0x8e404d837d05c6 0x10fc6158229030e)) (q (w 0x33fc2f582231642 0xfe2c3803f0836 0x9c001801d0066 0x13c09b80ae8007) (w 0x1240f982b3087e 0xdf434f85ed0e02 0x148c01682290136 0x3fa00ec0430b5a)))) (q (q (q (w 0x1260688033820a 0x2ba031c4db1501 0xa4024804f00aa 0x1a7c23b80ab016a) (w 0x26c2f6864d0452 0x10c2d6837d0e02 0x124c08c84788053 0xa409e812503b2)) (q (w 0x26c171864d0dc6 0x7602185ad003a 0x21e2014c1990275 0x6bc43c40498396) (w 0x1560cc81d6809f 0x2db2048ca0d10f1 0x26e443c40978332 0x28e5ef8878813f))) (q (q (w 0x21e2057c19917e1 0xc4443c40b19756 0x31661488788177 0x21e2063c42110f1) (w 0x5bc43c40cb93d6 0x38e2e5887881b7 0x5f2072cc9510f1 0x4b443c40fd8332)) (q (w 0x41627c887881ff 0x21e208bcc6710f1 0x7c43c411f83d2 0x49e0d38878803f) (w 0x21e2096c95510f1 0x33c43c413384aa 0x4d60e18878819f 0x41a03bc07710f1))))) (q (q (q (q (w 0x66469d41078332 0x23e0cc808e8277 0x21e209ec9a910f1 0x5c43c40818102) (w 0x3ee07d8878802f 0x21e2025c04b10f1 0x17443c402d805a 0x5060a7887880bb)) (q (w 0x21e20a1c18710f1 0x155443c40bd817a 0x340088100828f 0x2a600780a88203) (w 0x9402785130689 0x5e00c80170046 0x960ec812301cd 0x193417186e30086))) (q (q (w 0x2a400b85ad0136 0x29c6524017804e 0x13e05480a3010a 0x17a042c0850335) (w 0x4741bb40a381aa 0x1e743c886730f62 0x39e06a80a9014e 0x32cc1be86ef0109)) (q (w 0x9c054800f01ce 0x114c0744085802e 0x214440883e505c2 0x2a4042883b10aa) (w 0x31a042c017004e 0x7ac06b814d04ca 0x414099813d018a 0x1e3c04e40e98032)))) (q (q (q (w 0x47640788151032 0x1afc03880731345 0x193409183b705c6 0x47440640718136) (w 0x1934012807080e7 0x9617186e30136 0x13c0068101013d 0x640398025020a)) (q (w 0x9c054808509f6 0xd3c1e5404f802e 0x2144417881100e3 0x214027883b10aa) (w 0x13e00b80270152 0x1dfa039c3cb0f31 0x17c232408581da 0x48c10f83f480bf))) (q (q (w 0x13c0ea80e904f6 0x1fc1e5409f8b5a 0x2064395880b020b 0x47605480250152) (w 0x67c08e80251019 0x9c05485ad013e 0x9600b804f09f6 0xf2c1c383471765)) (q (w 0xf940ea827b043e 0x1cd41a883ca813f 0x20442d6882f013e 0x5c012883b10aa) (w 0x5e01380a9009e 0x51c05e8cfb018d 0x962d680190266 0x26c2f682470dfd))))))))) (q (q (q (q (q (q (q (q (w 0xaf467d801a809f 0x1a940278d8116be 0x40a04fc0a906fa 0x352441d807d0962) (w 0x20fc398882b03b2 0xb8c32686e3013e 0x94021824d0136 0x4cc07d814701d2)) (q (w 0x16b400b80270152 0x2a406c8114802f 0x10c00b85ad004e 0x12c06a8080802f) (w 0x50c08f8440804b 0x39c051404b8092 0x7ac51480b10496 0x12c00c80250262))) (q (q (w 0x1140698b5e80fb 0x5c4025807d00be 0x35400c8017004a 0x29c5ad4045804e) (w 0x8c093405f96be 0x34c4b88c4b0316 0x35401e80c503d6 0x8c069805e8047)) (q (w 0x9c0b880d5008a 0x2744194023802e 0x9341e58797105e 0x3041f280e100ea) (w 0x8c1be86ef02e2 0x12c0548019004a 0x3132022c027002e 0x300c05c80d71616)))) (q (q (q (w 0x3c00c803d03d6 0x29c0d88082807b 0x2ec6a3405f97b6 0x36045af82db19f6) (w 0x51c01e824d00be 0x5c4002804b008a 0x17b41be87010da2 0x8c172891d0136)) (q (w 0x9c00b8019004a 0x8c29780ac8047 0x8a01ec017000a 0x11600b8005016e) (w 0x1e8442a81090669 0x1b4405f804510a2 0xb94362837d0e02 0x1f600b80050046))) (q (q (w 0x2f3c1a18989184d 0x9c007807d06da 0x2154038882e80fb 0x2a402288511076) (w 0x2c1a038c03d004e 0xd9408d82b10a3a 0x20bc0f681670d12 0x2eb412c80b710aa)) (q (w 0x1f40c7807100f2 0x8c01e82e50d8a 0x1cd2038c017000a 0x2dc42a882f020a) (w 0x26c31f8071011e 0x8c01380a9007a 0x6fa01ec017000a 0xf404d85ed008a))))) (q (q (q (q (w 0xf600b80050046 0x29c3bb80d10cd1 0x2dc328846501da 0x18fc01e808f03da) (w 0x8c01380190136 0x366a00bc017000a 0x4c409e8a2901ca 0x16b4016402381fe)) (q (w 0x1eda01ec04300ee 0x56c3a64045814e 0x124c0228cb300e3 0x16b4255812501de) (w 0x1b8c0f0800f0032 0x76408c803d05c6 0x10c054809b0c9a 0xf601380170046))) (q (q (w 0x210c16e818d0ea5 0x76408c8091007a 0x10c0f0809b0c9a 0x33ec05d801a807b) (w 0x13c6c08b5f057a 0x10c054837d0d4a 0x6e0a385ad0046 0x33467d80bb169d)) (q (w 0x7c016824d0036 0x8c01e85ad028e 0x6e00b8043004e 0x2b40ec811908b5) (w 0x7e04d864d01aa 0x253c01ec347085d 0x240688a01027e 0xdf4380808100ee)))) (q (q (q (w 0xb9448e809b0bda 0x5c00d8005003e 0x5dc08b8032808b 0x212027c1a30176) (w 0x2d7c04580a700e6 0xdf43808ab1009e 0xb9448e809b0bda 0x5c4011801f0152)) (q (w 0x5c013801b000a 0x20a039c19f008a 0x22c0d8804906a2 0x2406880cb02be) (w 0x1b44002804500e6 0x26c2f6837d0e02 0x8c00f82e5123a 0x2600b801b02e2))) (q (q (w 0x2804601834700bd 0x11600780190102 0x51c67d80bb018d 0x12402f8b5e8093) (w 0x240b180451562 0x1c042f6891d003e 0xdf404d82e50da2 0x6c00281710046)) (q (w 0x2772004c017004e 0x2200dc8c304be 0x8e021801f838e 0xca022c01f0159) (w 0x17e00c813b0252 0x1e4433985590f31 0x3aa039c0d1014e 0x133424984d1070e)))))) (q (q (q (q (q (w 0x9dc20c82050436 0xcd40528259041a 0x46417286c5062e 0x28ec1c182a103da) (w 0x1cc65980710732 0x3c00c80d100be 0xb8c3478017003e 0x2a402282e50d8a)) (q (w 0x240138023000a 0x3440538032803f 0xaf41a388b68067 0x34409d80331b02) (w 0x5c0078019037a 0x26c2f6837d0d4a 0x11401380090046 0xd240524073803e))) (q (q (w 0x1a9c17984a9030a 0x1b1404d85ed1916 0x2bba03ec16705ca 0x20e37584c702ae) (w 0x20c6598d810579 0x1cc126807d0926 0x1a9400b800f003e 0x48408c804506fa)) (q (w 0x8c00281ed0236 0x5d200fc009004e 0xcc02884931966 0x210c2a88179107e) (w 0x5c007801f0fe6 0x1b141be87010da2 0x140f6811905ca 0x7e01380090046)))) (q (q (q (w 0x29c18a8979015d 0xb8c34780191602 0x256405c40338152 0x2ca028c01906da) (w 0x360415e834712b2 0x6f4068803300a2 0x17b41be86a5001e 0x1e402280090136)) (q (w 0x250c011801709ce 0x222019c027003e 0x357415e4051862a 0x32cc0388d811476) (w 0x1445148b0103aa 0x1e427389430066 0x5c0078019003e 0xb8c347837d0d4a))) (q (q (w 0x2a40f68119008a 0x9c0048023000a 0xce500805e803f 0x17e04580ed0a0d) (w 0xcc0af8ae70abd 0x10ec1cf834700be 0x24741be8701002e 0x26c2f68d5b05ca)) (q (w 0x9c0548023000a 0x11400f894f0012 0x9ec2ff85488067 0x1fc0458bad03aa) (w 0xcc03c839f068e 0x11400f8d5b129e 0xb9438085ed123a 0x14054837d0136))))) (q (q (q (q (w 0x7e01380090046 0x2a4420782f50691 0x2c221865f014a 0x33ec6bc8b0b1aca) (w 0x42c04b400b81a2 0xe02019c247014e 0x21b44ac82c30466 0x3440b180330166)) (q (w 0x1c0400580190276 0x247404d85ed06fa 0x48400b804505ca 0x8c00281ed0236) (w 0x2e0048027003e 0x124c26782c30f39 0x7b408c800b02f2 0x5c0b1800501a2))) (q (q (w 0x8c00f82e50d8a 0x2c2c028400b8012 0x79c13b40339af2 0x1bc0794051848e) (w 0x1446c082bd01e2 0x46402d8033049a 0x33ec00581ed02ce 0x5c0b18005001e)) (q (w 0x8c00f837d0d4a 0x11401380a90012 0x2d7c09480b88017 0x64028894f0876) (w 0x5c0b18005001e 0x8c00f837d0e02 0x2c02280270012 0x253c1a782da8067)))) (q (q (q (w 0x14412e815f083a 0x1c04022800b0066 0xdf417286a50da2 0x8c002801f02c6) (w 0x5c013800f0012 0x1f3c01b8006800b 0x216a002c019000a 0x3d4003c19505a2)) (q (w 0x1ff44e8804d07ba 0x16b405680810a5e 0x25a004c00501aa 0x193400e83a5043a) (w 0x10c01685230136 0x2e00480050006 0xa3c14581e511fd 0x10c01681070016))) (q (q (w 0x142f580030012 0x147c0b2806a8017 0x10422784230856 0x1a44d7826103be) (w 0xdf438082e50ef2 0x26c2f682290d3e 0x215c39b87a51062 0x4bc1508182802f)) (q (w 0x6540e2862f003b 0x5c00fc2b30eb2 0x1a4c291832f10b6 0x83c04d864d0452) (w 0x2c00c8009036a 0x16f200bc0050006 0x1c04498813f007a 0x140f9843f014e))))))) (q (q (q (q (q (q (w 0x9e08788328047 0x8a434f837d0045 0x5c004809b0bda 0x20406881c08047) (w 0xce0f380fc805b 0x5c0118037805a 0xc00581b50a46 0x142f580050012)) (q (w 0x5e02c81c08017 0x240da800b00ca 0x289c00280030a46 0x17ac00a80008017) (w 0xaa416a4023800a 0x28c401583e906b6 0x147c18c80471736 0x113c2158b89070a))) (q (q (w 0x9840ef81db0852 0x20c43bc8069135e 0x215c00f87a5108e 0xb8c197873710b6) (w 0x1a7c349837d0e02 0x26c2f6864d0452 0x1fc16d8026803f 0xacc0f9808b087e)) (q (w 0x1a7c1be87010da2 0x7c04d85ed0452 0xc0401185230012 0x14005800f0152) (w 0x3c004801f006e 0xc0401185230152 0x142f580050016 0x7e01a87588013)))) (q (q (q (w 0x24032804d002d 0x2c002800f0a46 0x24540e04009944e 0xfac58383b28017) (w 0xac408d81390a3a 0x59c0f684f70d12 0x21544278811105e 0x402b80130096)) (q (w 0xdf4380800908ee 0x26c2f682290d3e 0x1418082e50d8a 0x2002000c0030152) (w 0x33c04a863300f6 0x1ff440387f9016e 0x400681010fce 0x1baa000c3010012))) (q (q (w 0xc0411b8001025a 0x7640498119038e 0x31f2001c09b0c9a 0x2b2007c3010012) (w 0x6c41ce40138006 0x108c18c815d05ae 0x10a42278261070a 0x1a44d7877903b6)) (q (w 0x1b44055820f00ba 0x8a434f837d0e02 0x1e9400c809b0bda 0xd4c009883110b6) (w 0x215c00080750e6e 0x5e00483011026 0x18a011c0d1009d 0x1b41cd842b0132))))) (q (q (q (q (w 0x77c0d8826101ba 0x26bc1358779003e 0x1cdc00b875900d2 0x1e9442d88571062) (w 0x183c0048813108e 0x8a434f837d0da2 0x1d4009809b0bda 0x5e18080010046)) (q (w 0x115441b88c10985 0x4ac0dd877108ae 0x146403082db0642 0x18c41a98493011a) (w 0x38c0538379027e 0x31b436286d10156 0x17b41be87010116 0x1d4114869f0136))) (q (q (w 0x7e00282e502be 0x6c405a8333027d 0x57c00f826b16aa 0x8c63680170116) (w 0x1c04172800900ea 0x17b4114869f06fa 0x400283010136 0xa426640178026)) (q (w 0x2bd44c082c706f2 0x64055800f014e 0x5c00080050012 0x18bc00e80de801f) (w 0x19341148693041e 0xf0200ec7590136 0x7fc0d680fd04b2 0x65400e8847002e)))) (q (q (q (w 0x2400c885b001e 0x7e00283010002 0x1de44d7831f089d 0xecc00f84db09ba) (w 0xbc24683dd070e 0x3c3ac8195003a 0x1e9442d88571062 0x641be87010012)) (q (w 0xc1808001000a 0x124c228400f8026 0x59c676808318a6 0xac4419401f800a) (w 0xde42658493182e 0x59c0538af5058e 0x7c0af8c6d0156 0x5c00781ed0232))) (q (q (w 0x1417286c50002 0x8e18080130012 0x57c011806f0115 0xdf43808009003e) (w 0x26c2f682290d3e 0x46400982e50d8a 0xc04000800f03da 0x7bc281401f802e)) (q (w 0x206440a8d410036 0xdf438086d11016 0xb9436282290d26 0xcdc06f401b82ce) (w 0x20cc41b87510a32 0x14745c5402382ce 0x302c01186890562 0x83c1ee80e10036)))))) (q (q (q (q (q (w 0xdf437781ff19d6 0x26c2f682290d26 0xcc0b382e50d8a 0x7b408d80f70032) (w 0x22c017803a8037 0x6c0af806f0382 0x4c00b800f003e 0x1c0417280090006)) (q (w 0x17b4114869f06fa 0x12b400283010136 0xbc4f440038002 0xd3401882d4801f) (w 0xa6419481a509c2 0xe1417882eb0a4e 0x10a4227840f0856 0x1de439b81df03b6))) (q (q (w 0x1e9442d883100d2 0x19340b94013908e 0x36c08640178136 0x22c037814102d6) (w 0x10fc055820f0026 0x3242fb815f02a6 0xb9417180090186 0x8a434f837d0e02)) (q (w 0x14cc00c809b0bda 0x418080050006 0x5c1ee80068027 0x13944fd80ad091a) (w 0x418080050006 0x3c00e40078026 0x1e9442d81950226 0x4c0038009108e)))) (q (q (q (w 0xc0400c80030002 0x250c09a401b800a 0x2514266401d82d6 0xcd412c82790a86) (w 0x1b0c00e81ed0232 0x1c00d8017001e 0x2400184e50026 0xe00080050602)) (q (w 0x2bc10d88a702d5 0x1ff418b81a3002e 0x341468289052e 0xc040008003051e) (w 0x45c3db40018032 0x1de413084fc8007 0xa003c0d30602 0x76429780930232))) (q (q (w 0x8dc029809b0c9a 0x1400083010012 0x3e03380548007 0x52c00380030159) (w 0x1e0028001002a 0x4e003830106c1 0x21c00a81810015 0x1c00480010026)) (q (w 0x1bc024400b800a 0x21c00587370382 0x2440980130302 0x1400080150602) (w 0x1240e04013800e 0x3a00bc00500b2 0x96413c8277048a 0x21c00b81670846))))) (q (q (q (q (w 0x1c009800b0006 0x40028009002a 0xc2424f82568007 0x8c467f400789c6) (w 0xfc27384e5000e 0x400283010006 0x1f9c14a80208007 0x4443f740079002)) (q (w 0x1c06781670ab2 0x1f9c008800d1002 0x1c0436887fd0012 0xc17286c506fa) (w 0x252003c0050602 0x1c2f987f9016e 0x400181010ffa 0x10fc09b40018602))) (q (q (w 0xe43b38149091a 0x1402180038032 0x1e00c80010fc6 0x98419088fd13b9) (w 0xe43b387df09a6 0x1f743f187db000a 0x64003837d0e02 0x1e4c02540098002)) (q (w 0x1c04d85ed0012 0x6400080050072 0xc942d687d48013 0x26c380869f0bda) (w 0xe43b3837d0452 0x10c00c8001000a 0x123421f81448017 0x3600c80390292)))) (q (q (q (w 0x1f4405680f90fa9 0xe43b38261001a 0x400587dd0fbe 0xcea006c0050032) (w 0x94007c7d5089a 0x1d9c3e7800d009a 0x1400c80010072 0x1f52006c00b0012)) (q (w 0x88c3e880a1067a 0x2c3ee800d0bd6 0xe43b387cf0012 0x2600280190002) (w 0x2b43ea844d0289 0x1c00187df0fba 0xe43b382610fc6 0xe0008019000a))) (q (q (w 0xc003845900ed 0x400280390012 0x9840a240038032 0x1d9c0a4848d087e) (w 0x1f740b187df0072 0x3c01640078032 0xe43b3804d0406 0x58c00387cf0302)) (q (w 0x1400580030012 0xce2006c0190002 0x1f4405687d505de 0x1f740038519001a) (w 0xc0b187df0016 0x401c87670012 0x19000a 0x0)))))))) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1755 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h7 h29 h55 h59 h61 h62 h79 h80 h95 h96 h111 h114 h119 h123 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u15 := (R u79 Z724 79)
  have u77 := (R (R (R (R u79 (R Z774 u71 71) 79) u80 80) u95 95) u111 111)
  have u75 := (R (R (R (R u79 (R Z775 u71 71) 79) u80 80) u95 95) u111 111)
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u73 := (R u77 (R u75 (R u65 Z443 65) 75) 77)
  have u11 := (R u75 Z512 75)
  have u13 := (R u77 Z618 77)
  have good : Claims4 f s2261234 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4096,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1325 82),Z2255,Z3418⟩,⟨(R u7 Z363 7),(R u34 (R u1 Z1663 1) 34),Z2456,Z3683⟩,⟨(R u82 (R u65 Z862 65) 82),Z1882,(R (R Z2722 u55 55) u61 61),Z3873⟩,⟨(R u18 Z1083 18),Z2063,Z3007,Z3981⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4118,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1398,Z2277,Z3489⟩,⟨Z504,Z1746,(R Z2538 u114 114),Z3741⟩,⟨Z934,(R u98 Z1942 98),(R u62 Z2768 62),Z3899⟩,⟨(R u7 Z1141 7),(R Z2112 u73 73),(R (R Z3119 u123 123) u128 128),Z4005⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4138,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1436,Z2331,Z3553⟩,⟨(R Z589 u11 11),Z1790,Z2630,Z3789⟩,⟨Z970,(R (R (R Z2008 u71 71) u111 111) u119 119),Z2901,Z3920⟩,⟨Z1212,(R u98 Z2161 98),(R u62 (R Z3199 u61 61) 62),Z4026⟩⟩,⟨⟨⟨Z289,Z4165,Z289,Z289⟩,(R u62 (R u29 Z1510 29) 62),Z2370,Z3620⟩,⟨(R u77 Z705 77),(R u98 Z1837 98),Z2667,Z3835⟩,⟨Z1027,Z2040,(R u125 Z2945 125),Z3941⟩,⟨(R u29 Z1248 29),Z2226,Z3325,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4103,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1332 82),Z2259,Z3436⟩,⟨(R (R Z401 u71 71) u80 80),(R u98 (R u65 Z1689 65) 98),Z2472,Z3706⟩,⟨(R u18 (R Z900 u2 2) 18),Z1898,(R u125 Z2734 125),Z3877⟩,⟨(R u82 Z1103 82),Z2068,Z3085,Z3990⟩⟩,⟨⟨⟨Z146,Z4122,Z146,Z146⟩,Z1410,(R (R Z2299 u13 13) u61 61),Z3496⟩,⟨(R u79 (R u75 Z544 75) 79),Z1755,(R u34 (R u18 Z2560 18) 34),Z3760⟩,⟨Z941,(R u98 Z1949 98),Z2782,Z3905⟩,⟨(R (R Z1177 u95 95) u119 119),Z2117,(R u127 (R u125 Z3161 125) 127),Z4009⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z4145,(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,Z1440,Z2336,Z3577⟩,⟨(R u75 Z601 75),Z1795,(R Z2643 u119 119),Z3808⟩,⟨(R u18 Z985 18),Z2014,(R (R Z2909 u119 119) u128 128),Z3926⟩,⟨(R u96 Z1216 96),Z2175,(R u63 Z3236 63),Z4031⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z1551 u93 93) u126 126),(R Z2380 u126 126),Z3639⟩,⟨Z788,Z1852,Z2681,Z3847⟩,⟨Z1039,Z2045,(R u125 Z2956 125),Z3947⟩,⟨Z1265,Z2231,Z3335,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4108,(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R Z1364 u11 11) u59 59),Z2266,Z3452⟩,⟨(R u1 Z415 1),(R u34 (R Z1729 u2 2) 34),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3721⟩,⟨(R u82 Z906 82),(R u34 Z1906 34),Z2745,Z3881⟩,⟨(R u82 Z1114 82),Z2080,(R Z3093 u59 59),Z3994⟩⟩,⟨⟨⟨Z160,Z4128,Z160,Z160⟩,(R u96 Z1421 96),(R u125 Z2308 125),Z3517⟩,⟨(R u75 Z548 75),Z1766,Z2598,Z3764⟩,⟨Z952,Z1959,(R (R Z2805 u114 114) u126 126),Z3909⟩,⟨Z1182,(R u34 Z2134 34),(R u62 Z3188 62),Z4014⟩⟩,⟨⟨⟨Z249,Z4154,Z249,Z249⟩,(R (R u29 Z1469 29) u61 61),(R u62 Z2343 62),Z3586⟩,⟨(R u79 (R u77 Z646 77) 79),(R u34 Z1802 34),Z2647,Z3826⟩,⟨(R u82 Z1000 82),Z2020,Z2920,Z3930⟩,⟨(R u96 Z1225 96),(R (R Z2195 u11 11) u59 59),(R u63 (R u62 Z3266 62) 63),Z4038⟩⟩,⟨⟨(R u7 Z316 7),(R u96 Z1643 96),(R u63 Z2394 63),Z3651⟩,⟨(R (R Z801 u15 15) u32 32),Z1867,Z2692,Z3859⟩,⟨Z1053,Z2052,Z2968,Z3951⟩,⟨(R u18 Z1290 18),Z2239,Z3352,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4112,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u75 Z1375 75),Z2271,Z3471⟩,⟨Z472,(R u98 Z1735 98),Z2512,Z3735⟩,⟨Z917,(R u34 Z1922 34),(R u62 Z2755 62),Z3885⟩,⟨Z1129,Z2091,Z3112,Z3998⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4133,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u96 Z1427 96),(R u125 (R u77 Z2312 77) 125),Z3538⟩,⟨(R u75 (R Z562 u73 73) 75),Z1778,(R (R Z2619 u55 55) u59 59),Z3774⟩,⟨Z963,(R Z1979 u55 55),(R Z2880 u55 55),Z3914⟩,⟨Z1198,(R u98 Z2154 98),(R u62 Z3195 62),Z4022⟩⟩,⟨⟨⟨Z276,Z4159,Z276,Z276⟩,Z1500,Z2356,Z3594⟩,⟨Z671,(R u98 Z1827 98),Z2656,Z3830⟩,⟨(R u82 Z1010 82),Z2028,(R (R Z2935 u59 59) u61 61),Z3935⟩,⟨Z1235,(R u75 Z2211 75),(R u63 Z3272 63),Z4042⟩⟩,⟨⟨(R u7 Z354 7),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z2446,Z3665⟩,⟨(R u18 (R u1 Z836 1) 18),Z1875,(R Z2699 u114 114),Z3863⟩,⟨(R Z1075 u93 93),Z2056,(R u62 Z2978 62),Z3956⟩,⟨(R u18 Z1303 18),Z2250,Z3399,Z4092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4097,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u82 Z1328 82),Z2256,Z3432⟩,⟨Z379,(R u34 (R u1 Z1666 1) 34),Z2458,Z3684⟩,⟨(R u82 (R u65 Z864 65) 82),Z1892,(R (R Z2724 u55 55) u61 61),Z3874⟩,⟨(R u18 Z1087 18),Z2064,(R (R Z3016 u114 114) u126 126),Z3982⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4119,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,Z1402,Z2278,Z3491⟩,⟨(R (R Z509 u66 66) u73 73),Z1751,(R Z2539 u114 114),Z3756⟩,⟨Z935,(R u98 Z1943 98),Z2769,Z3900⟩,⟨(R Z1151 u55 55),(R Z2114 u73 73),(R (R Z3120 u123 123) u128 128),Z4006⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4139,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u96 Z1437 96),(R u62 Z2332 62),Z3572⟩,⟨(R Z590 u11 11),Z1791,Z2636,Z3801⟩,⟨(R u18 Z972 18),(R (R (R Z2009 u71 71) u111 111) u119 119),Z2904,Z3921⟩,⟨(R u96 Z1213 96),Z2170,(R u62 (R Z3200 u61 61) 62),Z4028⟩⟩,⟨⟨(R Z296 u66 66),(R u62 Z1520 62),(R Z2376 u126 126),Z3632⟩,⟨(R u77 Z707 77),(R u98 Z1838 98),Z2678,Z3837⟩,⟨(R u29 Z1032 29),Z2041,Z2946,Z3942⟩,⟨Z1251,Z2228,Z3327,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4104,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1341,Z2261,Z3437⟩,⟨(R (R Z403 u71 71) u80 80),(R u98 (R u65 Z1692 65) 98),(R (R Z2482 u111 111) u128 128),Z3716⟩,⟨(R u82 Z901 82),Z1900,(R u125 Z2735 125),Z3878⟩,⟨(R u82 Z1107 82),Z2070,Z3086,Z3991⟩⟩,⟨⟨⟨Z148,Z4124,Z148,Z148⟩,Z1414,(R (R Z2300 u13 13) u61 61),Z3498⟩,⟨(R u79 (R u75 Z545 75) 79),Z1763,(R u34 (R u18 Z2561 18) 34),Z3761⟩,⟨Z948,(R u98 Z1950 98),Z2783,Z3906⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R u34 Z2119 34),(R u127 (R u125 Z3162 125) 127),Z4010⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z4147,(R u77 (R u65 Z237 65) 77),(R u77 (R u65 Z237 65) 77)⟩,Z1444,(R u62 Z2337 62),Z3578⟩,⟨Z607,Z1796,(R Z2644 u123 123),Z3813⟩,⟨(R u82 Z997 82),Z2017,(R (R Z2910 u119 119) u128 128),Z3927⟩,⟨(R u96 Z1217 96),Z2181,(R u63 Z3246 63),Z4032⟩⟩,⟨⟨(R u7 Z306 7),(R u63 (R u29 Z1566 29) 63),(R u63 Z2385 63),Z3641⟩,⟨Z790,Z1854,Z2682,Z3848⟩,⟨(R u29 Z1043 29),Z2046,(R Z2962 u123 123),Z3948⟩,⟨(R (R Z1282 u73 73) u93 93),Z2233,Z3337,Z4082⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z4109,(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,(R (R Z1366 u11 11) u59 59),Z2267,Z3456⟩,⟨(R u1 Z426 1),(R u98 Z1730 98),Z2488,Z3722⟩,⟨(R u82 Z907 82),(R u34 Z1910 34),(R u125 Z2746 125),Z3882⟩,⟨(R u82 Z1115 82),Z2083,(R Z3094 u59 59),Z3995⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4129,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1424,(R u77 Z2309 77),Z3521⟩,⟨(R u79 (R u75 Z555 75) 79),Z1768,Z2604,Z3765⟩,⟨Z960,(R u7 Z1962 7),Z2859,Z3910⟩,⟨Z1186,(R u98 Z2145 98),(R u62 Z3191 62),Z4017⟩⟩,⟨⟨⟨Z261,Z4155,Z261,Z261⟩,(R (R u29 (R Z1470 u13 13) 29) u61 61),(R u62 Z2345 62),Z3589⟩,⟨(R u79 (R u77 Z648 77) 79),(R u34 Z1810 34),Z2652,Z3827⟩,⟨(R u82 Z1007 82),Z2021,Z2922,Z3931⟩,⟨(R u96 Z1226 96),(R (R Z2196 u11 11) u59 59),(R u63 (R u62 Z3267 62) 63),Z4039⟩⟩,⟨⟨(R u7 Z319 7),(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u63 Z2396 63),Z3654⟩,⟨(R (R Z802 u15 15) u32 32),Z1868,(R Z2695 u114 114),Z3860⟩,⟨Z1065,Z2053,Z2969,Z3952⟩,⟨(R u18 Z1293 18),Z2240,Z3353,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4114,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u75 Z1381 75),Z2273,Z3473⟩,⟨(R Z483 u2 2),(R u98 Z1736 98),Z2513,Z3737⟩,⟨Z922,(R u98 Z1932 98),(R u62 Z2761 62),Z3886⟩,⟨(R u7 Z1132 7),Z2093,Z3113,Z3999⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4135,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1430,(R u77 Z2320 77),Z3539⟩,⟨Z565,Z1779,(R (R Z2620 u55 55) u59 59),Z3784⟩,⟨Z964,Z1985,(R Z2881 u55 55),Z3915⟩,⟨Z1201,(R u98 Z2157 98),(R u62 Z3196 62),Z4023⟩⟩,⟨⟨⟨Z277,Z4160,Z277,Z277⟩,(R u62 (R u29 Z1507 29) 62),Z2357,Z3595⟩,⟨(R Z692 u13 13),(R u98 Z1828 98),Z2664,Z3831⟩,⟨(R u82 Z1011 82),Z2030,(R (R Z2938 u59 59) u61 61),Z3936⟩,⟨(R u29 Z1236 29),(R (R Z2217 u111 111) u123 123),Z3317,Z4044⟩⟩,⟨⟨(R u7 Z357 7),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2448,Z3670⟩,⟨(R u18 (R u1 Z838 1) 18),Z1877,Z2700,Z3864⟩,⟨Z1076,Z2057,Z2989,Z3957⟩,⟨(R u82 Z1316 82),Z2252,Z3412,Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4098,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z1329 82),Z2257,Z3433⟩,⟨Z398,(R u34 (R u1 Z1668 1) 34),Z2459,Z3686⟩,⟨(R u82 (R u65 Z866 65) 82),Z1893,(R (R Z2726 u55 55) u61 61),Z3875⟩,⟨(R u18 Z1094 18),Z2065,(R (R Z3017 u114 114) u126 126),Z3983⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4120,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,Z1403,Z2281,Z3493⟩,⟨(R (R Z510 u66 66) u73 73),Z1752,(R u34 (R u18 Z2551 18) 34),Z3758⟩,⟨Z936,(R u98 Z1944 98),(R u62 Z2773 62),Z3901⟩,⟨Z1156,(R Z2115 u73 73),(R (R Z3122 u123 123) u128 128),Z4007⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4141,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u96 Z1438 96),Z2333,Z3574⟩,⟨(R u75 Z599 75),Z1792,(R (R Z2641 u119 119) u123 123),Z3803⟩,⟨(R u18 Z974 18),(R (R (R Z2010 u71 71) u111 111) u119 119),(R (R Z2906 u119 119) u128 128),Z3922⟩,⟨Z1214,Z2171,(R u62 (R Z3201 u61 61) 62),Z4029⟩⟩,⟨⟨(R Z298 u66 66),(R u96 Z1538 96),(R Z2378 u126 126),Z3633⟩,⟨Z716,(R u98 Z1839 98),Z2679,Z3840⟩,⟨(R u29 Z1037 29),Z2042,Z2947,Z3943⟩,⟨(R u29 Z1254 29),Z2229,Z3328,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4105,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1343,Z2262,Z3439⟩,⟨(R (R Z404 u71 71) u80 80),(R u98 (R u65 Z1694 65) 98),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3718⟩,⟨(R u82 Z902 82),Z1903,(R u125 Z2743 125),Z3879⟩,⟨(R u82 Z1109 82),Z2076,Z3087,Z3992⟩⟩,⟨⟨⟨Z158,Z4125,Z158,Z158⟩,(R Z1415 u32 32),(R (R Z2302 u13 13) u61 61),Z3500⟩,⟨(R u75 Z546 75),Z1764,Z2594,Z3762⟩,⟨Z950,Z1955,Z2795,Z3907⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R u34 Z2125 34),(R u127 (R u125 Z3164 125) 127),Z4011⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z4149,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,(R u29 Z1448 29),(R u62 Z2339 62),Z3579⟩,⟨Z611,Z1799,(R (R Z2645 u119 119) u123 123),Z3816⟩,⟨(R u82 Z998 82),Z2018,(R Z2911 u128 128),Z3928⟩,⟨(R u96 Z1222 96),(R Z2191 u59 59),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4036⟩⟩,⟨⟨(R u7 Z307 7),(R u63 (R u29 Z1568 29) 63),(R u63 Z2388 63),Z3644⟩,⟨Z792,Z1860,Z2690,Z3854⟩,⟨Z1046,Z2047,Z2965,Z3949⟩,⟨(R (R Z1286 u73 73) u93 93),Z2235,Z3339,Z4083⟩⟩⟩,⟨⟨⟨⟨Z88,Z4110,Z88,Z88⟩,(R (R Z1367 u11 11) u59 59),Z2268,Z3458⟩,⟨Z460,(R u98 Z1731 98),Z2499,Z3724⟩,⟨(R u82 Z910 82),(R u34 Z1911 34),(R Z2749 u119 119),Z3883⟩,⟨(R u82 Z1119 82),Z2086,(R Z3096 u59 59),Z3996⟩⟩,⟨⟨⟨Z172,Z4130,Z172,Z172⟩,(R u96 Z1425 96),(R u125 Z2310 125),Z3525⟩,⟨(R u79 (R u75 Z556 75) 79),Z1769,(R (R Z2615 u55 55) u59 59),Z3771⟩,⟨Z961,(R u7 Z1965 7),Z2871,Z3912⟩,⟨Z1189,(R u98 Z2148 98),(R u62 Z3192 62),Z4020⟩⟩,⟨⟨⟨Z262,Z4156,Z262,Z262⟩,(R (R u29 (R Z1471 u13 13) 29) u61 61),(R u62 Z2348 62),Z3591⟩,⟨(R u79 (R u77 Z659 77) 79),Z1824,Z2653,Z3828⟩,⟨(R u82 Z1008 82),Z2025,(R (R Z2933 u59 59) u61 61),Z3932⟩,⟨(R u96 Z1228 96),(R u75 Z2200 75),(R u63 Z3269 63),Z4040⟩⟩,⟨⟨(R (R u7 Z322 7) u15 15),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R u63 Z2399 63),Z3658⟩,⟨Z830,Z1872,(R Z2696 u114 114),Z3861⟩,⟨(R Z1070 u93 93),Z2054,(R u62 Z2972 62),Z3953⟩,⟨(R u18 Z1297 18),Z2241,Z3384,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4115,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R (R Z1389 u95 95) u123 123),Z2275,Z3475⟩,⟨(R Z484 u2 2),(R u98 Z1739 98),Z2525,Z3738⟩,⟨Z924,(R u98 Z1936 98),(R u62 Z2762 62),Z3895⟩,⟨(R u7 Z1135 7),Z2096,Z3117,Z4000⟩⟩,⟨⟨⟨Z194,Z4136,Z194,Z194⟩,(R u96 Z1432 96),(R u125 (R u77 Z2322 77) 125),Z3540⟩,⟨(R Z587 u11 11),Z1780,Z2623,Z3786⟩,⟨Z966,(R (R Z2005 u111 111) u119 119),(R Z2883 u55 55),Z3916⟩,⟨(R u96 Z1210 96),(R u98 Z2158 98),(R u62 Z3197 62),Z4024⟩⟩,⟨⟨⟨Z287,Z4162,Z287,Z287⟩,(R u29 Z1508 29),Z2359,Z3596⟩,⟨(R Z694 u13 13),(R u98 Z1829 98),Z2665,Z3832⟩,⟨Z1023,Z2031,(R u125 Z2943 125),Z3937⟩,⟨(R u29 Z1242 29),Z2223,Z3318,Z4045⟩⟩,⟨⟨(R u7 Z361 7),(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2450,Z3680⟩,⟨(R u18 (R u1 Z840 1) 18),Z1880,Z2710,Z3866⟩,⟨(R u18 Z1077 18),Z2059,Z2994,Z3958⟩,⟨(R u82 Z1319 82),Z2253,Z3415,Z4094⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4100,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1331 82),Z2258,Z3434⟩,⟨(R (R Z400 u71 71) u80 80),(R u34 (R u1 Z1669 1) 34),Z2460,Z3697⟩,⟨(R u18 Z894 18),Z1894,(R u125 Z2731 125),Z3876⟩,⟨Z1100,Z2067,Z3071,Z3984⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4121,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1404,(R Z2297 u61 61),Z3495⟩,⟨(R u79 (R u75 Z543 75) 79),Z1754,(R u34 (R u18 Z2557 18) 34),Z3759⟩,⟨Z937,(R u98 Z1948 98),Z2776,Z3904⟩,⟨(R (R Z1176 u71 71) u95 95),(R Z2116 u73 73),(R Z3123 u128 128),Z4008⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4143,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u96 Z1439 96),(R u62 Z2335 62),Z3575⟩,⟨(R u75 Z600 75),Z1794,(R (R Z2642 u119 119) u123 123),Z3806⟩,⟨(R u18 Z981 18),Z2011,(R (R Z2907 u119 119) u128 128),Z3923⟩,⟨Z1215,Z2172,(R u63 Z3235 63),Z4030⟩⟩,⟨⟨(R u7 Z303 7),(R u96 Z1540 96),(R Z2379 u126 126),Z3637⟩,⟨(R Z723 u80 80),(R u98 Z1840 98),Z2680,Z3842⟩,⟨(R u29 Z1038 29),Z2043,(R u125 Z2955 125),Z3944⟩,⟨Z1259,Z2230,Z3333,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4106,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1363 u59 59),Z2265,Z3451⟩,⟨(R Z405 u80 80),(R u98 (R u65 Z1695 65) 98),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3719⟩,⟨(R u82 Z903 82),Z1905,(R u125 Z2744 125),Z3880⟩,⟨(R u82 Z1113 82),Z2077,(R Z3092 u59 59),Z3993⟩⟩,⟨⟨⟨Z159,Z4127,Z159,Z159⟩,(R Z1416 u32 32),Z2307,Z3506⟩,⟨(R u75 Z547 75),Z1765,Z2597,Z3763⟩,⟨Z951,Z1958,(R (R Z2804 u114 114) u126 126),Z3908⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R u34 Z2131 34),(R (R u125 (R Z3175 u93 93) 125) u126 126),Z4012⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4153,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u29 Z1449 29),(R u62 Z2341 62),Z3582⟩,⟨(R Z617 u80 80),(R u34 Z1801 34),(R (R Z2646 u119 119) u123 123),Z3823⟩,⟨(R u82 Z999 82),Z2019,Z2912,Z3929⟩,⟨(R u96 Z1223 96),(R (R Z2193 u11 11) u59 59),(R u63 (R u62 Z3265 62) 63),Z4037⟩⟩,⟨⟨(R u7 Z310 7),(R u63 Z1571 63),(R u63 Z2390 63),Z3649⟩,⟨Z795,Z1866,Z2691,Z3858⟩,⟨Z1052,Z2051,(R u62 Z2966 62),Z3950⟩,⟨Z1288,Z2236,Z3341,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4111,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u75 Z1370 75),Z2269,Z3469⟩,⟨Z471,(R u98 Z1732 98),Z2511,Z3733⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u34 Z1917 34),Z2753,Z3884⟩,⟨(R u82 Z1120 82),Z2088,Z3111,Z3997⟩⟩,⟨⟨⟨Z186,Z4131,Z186,Z186⟩,(R u96 Z1426 96),(R u77 Z2311 77),Z3531⟩,⟨(R u79 (R u75 Z557 75) 79),Z1777,(R (R Z2616 u55 55) u59 59),Z3773⟩,⟨Z962,(R u7 Z1971 7),Z2872,Z3913⟩,⟨Z1192,(R u98 Z2151 98),(R u62 Z3194 62),Z4021⟩⟩,⟨⟨⟨Z275,Z4158,Z275,Z275⟩,(R (R u29 (R Z1473 u13 13) 29) u61 61),(R u62 Z2349 62),Z3593⟩,⟨(R (R u77 (R Z669 u73 73) 77) u93 93),(R u98 Z1826 98),Z2655,Z3829⟩,⟨(R u82 Z1009 82),Z2027,(R (R Z2934 u59 59) u61 61),Z3934⟩,⟨Z1231,(R u75 Z2205 75),(R u63 Z3270 63),Z4041⟩⟩,⟨⟨Z353,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z2435,Z3661⟩,⟨(R u18 (R u1 Z833 1) 18),Z1874,(R Z2697 u114 114),Z3862⟩,⟨(R Z1074 u93 93),Z2055,(R u62 Z2977 62),Z3955⟩,⟨(R u18 Z1299 18),Z2242,Z3395,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4116,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1394,Z2276,Z3488⟩,⟨Z497,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R Z2537 u114 114),Z3739⟩,⟨Z926,(R u98 Z1937 98),(R u62 Z2767 62),Z3896⟩,⟨Z1140,Z2102,(R (R Z3118 u123 123) u128 128),Z4003⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4137,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u96 Z1433 96),Z2329,Z3543⟩,⟨(R Z588 u11 11),Z1789,Z2624,Z3787⟩,⟨Z967,(R (R Z2006 u71 71) u111 111),(R Z2884 u55 55),Z3918⟩,⟨Z1211,(R u98 Z2160 98),(R u62 (R Z3198 u61 61) 62),Z4025⟩⟩,⟨⟨⟨Z288,Z4163,Z288,Z288⟩,(R u62 (R u29 Z1509 29) 62),Z2368,Z3613⟩,⟨(R Z695 u13 13),(R u98 Z1836 98),Z2666,Z3833⟩,⟨(R u29 Z1025 29),Z2039,(R u125 Z2944 125),Z3938⟩,⟨(R u29 Z1247 29),Z2224,Z3319,Z4046⟩⟩,⟨⟨(R u7 Z362 7),Z1659,Z2453,Z3682⟩,⟨(R u82 (R u65 Z859 65) 82),Z1881,(R (R Z2721 u55 55) u61 61),Z3868⟩,⟨(R u18 Z1082 18),Z2060,Z2995,Z3959⟩,⟨(R u82 Z1323 82),Z2254,Z3417,Z4095⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
