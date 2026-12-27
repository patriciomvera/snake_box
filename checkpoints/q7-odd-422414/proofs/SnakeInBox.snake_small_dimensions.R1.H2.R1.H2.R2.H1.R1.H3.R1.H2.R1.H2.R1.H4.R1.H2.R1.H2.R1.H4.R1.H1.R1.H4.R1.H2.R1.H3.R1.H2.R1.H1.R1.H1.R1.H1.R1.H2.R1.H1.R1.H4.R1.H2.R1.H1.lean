import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s2538128 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 14362001436) (lf 90119) (lf 90119)) (lf 11879702695) (lf 62127843418129) (lf 2039929)) (node (node (lf 43433863536651) (lf 138550679928886) (lf 43433863536651) (lf 43433863536651)) (lf 31339772698647) (lf 66526426882073) (lf 3391773)) (node (node (lf 50029725442067) (lf 15435956326) (lf 50029725442067) (lf 50029725442067)) (lf 4094074909) (lf 860261) (lf 3440975)) (node (lf 1384489) (lf 15638012103) (lf 68727060930605) (lf 3408249))) (node (node (node (lf 2617434119) (lf 548899) (lf 2617434119) (lf 2617434119)) (lf 7583703081) (lf 133605361361107) (lf 68727329366109)) (node (node (lf 10035389090457605734408) (lf 827459) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 1515577) (lf 12765570287955625000986) (lf 3309867)) (node (lf 10478164998020038606868) (lf 175930450837552) (lf 128108608643271) (lf 3473755)) (node (lf 12416524425) (lf 113813212455051) (lf 1695919) (lf 3441023))) (node (node (node (lf 9740205152083657170950) (lf 16241279011) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 92487031319405306755432466) (lf 14832804051) (lf 8658067577)) (node (node (lf 46732801122323) (lf 136353267253326) (lf 46732801122323) (lf 46732801122323)) (lf 101717040857256) (lf 51133398229021) (lf 3424567)) (node (lf 10773348927599370633250) (lf 1630279) (lf 108807751488355205353373736) (lf 3211625)) (node (lf 102815948431499) (lf 7315529805) (lf 1666395090623021106) (lf 1875984))) (node (node (node (lf 13624270987) (lf 11677859886) (lf 13624270987) (lf 13624270987)) (lf 3557187605) (lf 12617969311018801217558) (lf 3449251)) (node (node (lf 12282159239) (lf 133055537627226) (lf 12282159239) (lf 12282159239)) (lf 102816351084699) (lf 14832836817) (lf 3522881)) (node (lf 56628540203047) (lf 127008023109831) (lf 15906726115) (lf 3408241)) (node (lf 7315234829) (lf 12322785372643846045710) (lf 68727597867061) (lf 14630469656)))) (node (node (node (node (lf 9518817198302440800262) (lf 15435874332) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11745419407) (lf 114912791199944) (lf 13872528070710125199448)) (node (node (lf 11745222795) (lf 119859250413626) (lf 11745222795) (lf 11745222795)) (lf 1396146674501730326) (lf 136903762043093) (lf 3227941)) (node (node (lf 50031738707987) (lf 15704391786) (lf 50031738707987) (lf 50031738707987)) (lf 8389107741) (lf 1908965) (lf 3162451)) (node (lf 7046766631) (lf 15638143177) (lf 110016824881924623227781164) (lf 3539321))) (node (node (node (lf 11208302727) (lf 14362001443) (lf 11208302727) (lf 11208302727)) (lf 11879678120) (lf 133605092909203) (lf 14020102025498824769596)) (node (node (lf 5570224147) (lf 917571) (lf 5570224147) (lf 5570224147)) (lf 3825655849) (lf 121510733439179) (lf 3440943)) (node (lf 1269903) (lf 680003) (lf 15503777959) (lf 3318163)) (node (lf 1400875) (lf 120410416439435) (lf 62129454063665) (lf 196624))) (node (node (node (lf 1138699) (lf 16912449571) (lf 1138699) (lf 1138699)) (lf 102816485367955) (lf 14564368533) (lf 1056889)) (node (node (lf 14228553877) (lf 15369683030) (lf 14228553877) (lf 14228553877)) (lf 1531963) (lf 14832853205) (lf 3359035)) (node (lf 1417385) (lf 56630687948871) (lf 1117020816129425608) (lf 3359083)) (node (lf 129205167022219) (lf 14832738507) (lf 133605898215603) (lf 16241278992))) (node (node (node (lf 7453250302387237781643) (lf 102266795671606) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7852236853) (lf 119311441748119) (lf 3383707)) (node (node (lf 963870385950048390) (lf 15436914790) (lf 963870385950048390) (lf 963870385950048390)) (lf 103366643761306) (lf 14765719760) (lf 3227973)) (node (lf 88859811084653856798556166) (lf 963883583378350214) (lf 15772442827) (lf 3539313)) (node (lf 15906218155) (lf 114912858300615) (lf 112434676543674628493180980) (lf 15704342552)))) (node (node (node (node (lf 1204363) (lf 16643981340) (lf 1204363) (lf 1204363)) (lf 3288719401) (lf 63228026216531) (lf 136905641238713)) (node (node (lf 13892968591) (lf 128655343566906) (lf 13892968591) (lf 13892968591)) (lf 101717107859607) (lf 16711885013) (lf 3162407)) (node (node (lf 12550627467) (lf 16241279088) (lf 12550627467) (lf 12550627467)) (lf 138551150198964) (lf 57731273482279) (lf 3408215)) (node (lf 7046766601) (lf 58829979623499) (lf 1135037413930598604) (lf 3391869))) (node (node (node (lf 13355835527) (lf 1876003) (lf 13355835527) (lf 13355835527)) (lf 32439150206995) (lf 1089988771796639890) (lf 139104127525053)) (node (node (lf 10403111059) (lf 117661569302606) (lf 10403111059) (lf 10403111059)) (lf 66524279136281) (lf 120960977617098) (lf 3162419)) (node (lf 352291) (lf 11953940565911115726914) (lf 62129454243913) (lf 3342691)) (node (lf 32438747488267) (lf 1053955576194228362) (lf 13577380161131920359472) (lf 11677319184))) (node (node (node (lf 2885902347) (lf 11677491246) (lf 2885902347) (lf 2885902347)) (lf 133603213631667) (lf 52232775721043) (lf 3195139)) (node (node (lf 30238247673863) (lf 133055269191766) (lf 30238247673863) (lf 30238247673863)) (lf 32439015923739) (lf 139103053766861) (lf 3506491)) (node (lf 1876141) (lf 98530627489893313900199942) (lf 1925227) (lf 3506539)) (node (lf 8633913991695749628042) (lf 15906611405) (lf 133605831098546) (lf 286744))) (node (node (node (lf 11543879818) (lf 119858981978166) (lf 11543879818) (lf 11543879818)) (lf 12685058227) (lf 118761685926038) (lf 3375377)) (node (node (lf 48932092846103) (lf 1876080) (lf 48932092846103) (lf 48932092846103)) (lf 4094124085) (lf 106994141352965631956762658) (lf 3211591)) (node (lf 100616656707719) (lf 1646665) (lf 1062978719843958954) (lf 3473779)) (node (lf 8707709976289488486540) (lf 13893197967) (lf 136905641320629) (lf 16912449560)))) (node (node (node (node (lf 1105927) (lf 12214255651) (lf 1105927) (lf 1105927)) (lf 62125695688721) (lf 102157552558725185994768402) (lf 136905574121656)) (node (node (lf 44531361882121) (lf 138550948364346) (lf 44531361882121) (lf 44531361882121)) (lf 101167352135830) (lf 52233044189259) (lf 3457321)) (node (node (lf 120409073868939) (lf 138554706460786) (lf 120409073868939) (lf 120409073868939)) (lf 175925887434800) (lf 1612345848116297766) (lf 3539287)) (node (lf 15637749927) (lf 58829979607051) (lf 1925327) (lf 3539325))) (node (node (node (lf 7305658333200028598407) (lf 15704342563) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 63225610002451) (lf 7852466261) (lf 139104060407996)) (node (node (lf 14161240211) (lf 126457662455886) (lf 14161240211) (lf 14161240211)) (lf 8120639529) (lf 120410617757850) (lf 3391797)) (node (lf 1400995) (lf 1745101) (lf 66528037642313) (lf 3457383)) (node (lf 90067113590792198824411146) (lf 5436448843) (lf 63228563054643) (lf 13825064976))) (node (node (node (lf 10403029131) (lf 11677769774) (lf 10403029131) (lf 10403029131)) (lf 8929043885775664726162) (lf 52232641470487) (lf 3293443)) (node (node (lf 47832446984199) (lf 15369715802) (lf 47832446984199) (lf 47832446984199)) (lf 1414162721943142426) (lf 6376087639) (lf 3408193)) (node (lf 30239724216359) (lf 113812943986823) (lf 1630362445917470794) (lf 3309933)) (node (lf 7315234859) (lf 43435743043599) (lf 66528306159669) (lf 12482723864))) (node (node (node (lf 43431850270731) (lf 128655075131446) (lf 43431850270731) (lf 43431850270731)) (lf 12685058197) (lf 66526426882133) (lf 3424537)) (node (node (lf 10330573028832560988168) (lf 16644874360) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 33539064504349) (lf 1089997568963535010) (lf 3293515)) (node (lf 127005875298439) (lf 7047094345) (lf 62129722712109) (lf 3309941)) (node (lf 1360113478899417126) (lf 62127843434573) (lf 139104933028021) (lf 12214255644))))) (node (node (node (node (node (lf 548871) (lf 14630469660) (lf 548871) (lf 548871)) (lf 96218744414351) (lf 62127843385361) (lf 66528306077785)) (node (node (lf 43433863536647) (lf 12482797626) (lf 43433863536647) (lf 43433863536647)) (lf 30239992635415) (lf 66526426865689) (lf 3522845)) (node (node (lf 32437539397643) (lf 133056342933606) (lf 32437539397643) (lf 32437539397643)) (lf 8389107765) (lf 893029) (lf 3457359)) (node (lf 3288670247) (lf 14564335817) (lf 62129722466349) (lf 3424633))) (node (node (node (lf 4764917767) (lf 1335363) (lf 4764917767) (lf 4764917767)) (lf 7583703057) (lf 120410819158163) (lf 68727329366077)) (node (node (lf 1204243) (lf 1876035) (lf 1204243) (lf 1204243)) (lf 3825655861) (lf 12765570287955624935450) (lf 3391789)) (node (lf 10478164998020038606860) (lf 1441222253529727024) (lf 15638257863) (lf 3490139)) (node (lf 15637881001) (lf 129207314784459) (lf 128658297176238) (lf 3473791))) (node (node (node (lf 11275411590) (lf 16241680498) (lf 11275411590) (lf 11275411590)) (lf 102816619602099) (lf 16443416787) (lf 8658067569)) (node (node (lf 29139004497941) (lf 138552290541646) (lf 29139004497941) (lf 29139004497941)) (lf 136351858475188) (lf 68725718605853) (lf 3473719)) (node (lf 1384611) (lf 47834058006599) (lf 136904835915977) (lf 3228009)) (node (lf 129205167038635) (lf 7315628109) (lf 134706483716307) (lf 15435874320))) (node (node (node (lf 11476885643) (lf 133052584837166) (lf 11476885643) (lf 11476885643)) (lf 7852171315) (lf 12617996333166656798742) (lf 3482023)) (node (node (lf 14429642887) (lf 136354072559706) (lf 14429642887) (lf 14429642887)) (lf 846779546229620890) (lf 1810649) (lf 3547567)) (node (lf 56628003266567) (lf 118211393151111) (lf 15906726091) (lf 3441009)) (node (lf 90673421238059478307651596) (lf 12322848423588720623630) (lf 66528305913909) (lf 827416)))) (node (node (node (node (lf 1138823) (lf 15704342556) (lf 1138823) (lf 1138823)) (lf 792729753094504590) (lf 1728595) (lf 13872528070710125199416)) (node (node (lf 13892706443) (lf 12483076154) (lf 13892706443) (lf 13892706443)) (lf 1396146124410372118) (lf 14564384969) (lf 3260709)) (node (node (lf 50031738707979) (lf 133056611369066) (lf 50031738707979) (lf 50031738707979)) (lf 139100906021045) (lf 1941733) (lf 3342675)) (node (lf 3825606697) (lf 8560262142083443769480) (lf 139104127639757) (lf 3187075))) (node (node (node (lf 13355786375) (lf 14362632278) (lf 13355786375) (lf 13355786375)) (lf 1466419) (lf 133605361344659) (lf 14020102025498287898684)) (node (node (lf 3422773267) (lf 16241279043) (lf 3422773267) (lf 3422773267)) (lf 3825655833) (lf 121510733439131) (lf 3457327)) (node (lf 1237135) (lf 811075) (lf 1044962122311188646) (lf 3514795)) (node (lf 32438747504683) (lf 129207314768011) (lf 13577380161132188991568) (lf 229392))) (node (node (node (lf 1812062219) (lf 16912769148) (lf 1812062219) (lf 1812062219)) (lf 133603213615283) (lf 16443482325) (lf 1056881)) (node (node (lf 1237015) (lf 126458199326806) (lf 1237015) (lf 1237015)) (lf 33539064487979) (lf 14832853197) (lf 3391803)) (node (lf 1482921) (lf 47834057990151) (lf 1117020816129425576) (lf 3391851)) (node (lf 6862972516324592599178) (lf 15906480331) (lf 134156727894226) (lf 16643981328))) (node (node (node (lf 15944059559947) (lf 12214362166) (lf 15944059559947) (lf 15944059559947)) (lf 7852171285) (lf 119311441649815) (lf 3227913)) (node (node (lf 31337759301653) (lf 15704342629) (lf 31337759301653) (lf 31337759301653)) (lf 846779546229620890) (lf 1859683) (lf 3293509)) (node (lf 88859811120682653817520134) (lf 1035941177416278150) (lf 15772442795) (lf 3359091)) (node (lf 12685025453) (lf 14027448523) (lf 112434676557187076642734132) (lf 917528)))) (node (node (node (node (lf 1335435) (lf 16912449564) (lf 1335435) (lf 1335435)) (lf 62125695688745) (lf 50033618214931) (lf 136905641107641)) (node (node (lf 927837190347636870) (lf 12483166266) (lf 927837190347636870) (lf 927837190347636870)) (lf 100617327796375) (lf 16711885001) (lf 3211559)) (node (node (lf 14698111115) (lf 16643981424) (lf 14698111115) (lf 14698111115)) (lf 138551150198956) (lf 57731273252903) (lf 3424599)) (node (lf 89464347826477860678582280) (lf 58829979639883) (lf 1135037413930598572) (lf 3416479))) (node (node (node (lf 11208417415) (lf 1876131) (lf 11208417415) (lf 11208417415)) (lf 63225878454323) (lf 1089990970819895442) (lf 139104597410012)) (node (node (lf 12013723795) (lf 119860592590926) (lf 12013723795) (lf 12013723795)) (lf 3825639449) (lf 990912328639266970) (lf 3195187)) (node (lf 417827) (lf 1679561) (lf 62129454243881) (lf 3359079)) (node (lf 58827831894059) (lf 1053962173263995018) (lf 1990771) (lf 12214255632))) (node (node (node (lf 5033385995) (lf 113261375242286) (lf 5033385995) (lf 5033385995)) (lf 133602945163411) (lf 52232775721031) (lf 3227907)) (node (node (lf 47830433718279) (lf 136353804124246) (lf 47830433718279) (lf 47830433718279)) (lf 1414163272303001642) (lf 16980353237) (lf 3522875)) (node (lf 1876149) (lf 98531217821732469624815622) (lf 59930565173291) (lf 3539307)) (node (lf 1417261) (lf 14832738445) (lf 2007157) (lf 1335320))) (node (node (node (lf 13691363466) (lf 12214640694) (lf 13691363466) (lf 13691363466)) (lf 16443154611) (lf 118761685827734) (lf 3457297)) (node (node (lf 48932092846089) (lf 16241279077) (lf 48932092846089) (lf 48932092846089)) (lf 4094124077) (lf 106994141370980030466244642) (lf 3342663)) (node (lf 127005875314855) (lf 5973286983) (lf 1941613) (lf 3506547)) (node (lf 1433647) (lf 13893165199) (lf 139104664576213) (lf 286748)))) (node (node (node (node (lf 1543626759) (lf 12215148598) (lf 1543626759) (lf 1543626759)) (lf 3288702993) (lf 120410953392339) (lf 136905573990584)) (node (node (lf 10035244958226898321416) (lf 13825065027) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 828762948696850582) (lf 51133398278219) (lf 3162411)) (node (node (lf 981886983751221386) (lf 138555109113976) (lf 981886983751221386) (lf 981886983751221386)) (lf 1441222253529727024) (lf 1612345848116068390) (lf 3359067)) (node (lf 12416589993) (lf 99739700883462732043010058) (lf 1925295) (lf 3359103))) (node (node (node (lf 13745036271623) (lf 15704809578) (lf 13745036271623) (lf 13745036271623)) (lf 63225878437907) (lf 7852499029) (lf 1139544861982818492)) (node (node (lf 14161436819) (lf 128656685744206) (lf 14161436819) (lf 14161436819)) (lf 8120639513) (lf 1810525) (lf 3424565)) (node (lf 1466531) (lf 1876173) (lf 66528037642281) (lf 3506535)) (node (lf 90068884478223274941366282) (lf 6241755211) (lf 1666395641519816786) (lf 14362001424))) (node (node (node (lf 13624254603) (lf 15369355310) (lf 13624254603) (lf 13624254603)) (lf 8929061900174174208146) (lf 52232641372183) (lf 3326211)) (node (node (lf 12282159251) (lf 126458467762266) (lf 12282159251) (lf 12282159251)) (lf 103916399648939) (lf 6376087631) (lf 3440961)) (node (lf 56628003282983) (lf 127008023060679) (lf 1630362445917470762) (lf 3342701)) (node (lf 4094042157) (lf 52232104534031) (lf 68727329415253) (lf 548888))) (node (node (node (lf 25839664226311) (lf 12214730806) (lf 25839664226311) (lf 25839664226311)) (lf 16443220149) (lf 48934106603545) (lf 3490073)) (node (node (lf 10330573028832560971784) (lf 16912449637) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 68723570860085) (lf 1089999767986790562) (lf 3342667)) (node (lf 6715398561535624495238) (lf 7047159881) (lf 68726792478765) (lf 3342709)) (node (lf 1360113478899417102) (lf 62127843434569) (lf 9150688575524852891828) (lf 12482723868))))) (node (node (node (node (node (lf 548875) (lf 827420) (lf 548875) (lf 548875)) (lf 11745452199) (lf 14027448525) (lf 66528306077753)) (node (node (lf 9961448974183116652550) (lf 113262180548666) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 1396146674501828646) (lf 66526426767385) (lf 3178789)) (node (node (lf 50029725442059) (lf 136354877866086) (lf 50029725442059) (lf 50029725442059)) (lf 4094009373) (lf 958565) (lf 3490127)) (node (lf 3825541159) (lf 15638077641) (lf 110016382146554406048989228) (lf 3449251))) (node (node (node (lf 9597689991) (lf 13825064995) (lf 9597689991) (lf 9597689991)) (lf 11879694508) (lf 133605361377491) (lf 14020102025498824900700)) (node (node (lf 1812127763) (lf 15435874371) (lf 1812127763) (lf 1812127763)) (lf 31339772813337) (lf 12765561280206010400794) (lf 3359023)) (node (lf 10478164998020038557708) (lf 581699) (lf 15504007367) (lf 3539291)) (node (lf 15637749897) (lf 120410282221707) (lf 62129722695761) (lf 3506559))) (node (node (node (lf 13422895238) (lf 16643981347) (lf 13422895238) (lf 13422895238)) (lf 100617462112403) (lf 14832836821) (lf 1056893)) (node (node (lf 46731190542357) (lf 119861129461846) (lf 46731190542357) (lf 46731190542357)) (lf 136351858475176) (lf 68725718556701) (lf 3506487)) (node (lf 1417379) (lf 56630151028807) (lf 136904835915945) (lf 3309929)) (node (lf 102816082649227) (lf 7315496973) (lf 134706483716275) (lf 15704342544))) (node (node (node (lf 13624369291) (lf 136351119769646) (lf 13624369291) (lf 13624369291)) (lf 4094107701) (lf 12617996332616565440534) (lf 3514795)) (node (node (lf 14429905047) (lf 138553095848026) (lf 14429905047) (lf 14429905047)) (lf 103366643826858) (lf 1810641) (lf 3178821)) (node (lf 56628540137479) (lf 127008023044231) (lf 15906726059) (lf 3457393)) (node (lf 11879686315) (lf 12322848423588720590862) (lf 68727329169461) (lf 1875992)))) (node (node (node (node (lf 1204359) (lf 917532) (lf 1204359) (lf 1204359)) (lf 1450033) (lf 50033618231379) (lf 13872528070710125068344)) (node (node (lf 11745222791) (lf 15369453626) (lf 11745222791) (lf 11745222791)) (lf 101717107957927) (lf 16711885015) (lf 3309861)) (node (node (lf 12550627475) (lf 136355146301546) (lf 12550627475) (lf 12550627475)) (lf 139100906021037) (lf 2007269) (lf 3391829)) (node (lf 7046832169) (lf 1663051) (lf 139104127639725) (lf 3219847))) (node (node (node (lf 10134610055) (lf 14630469667) (lf 10134610055) (lf 10134610055)) (lf 32439284441139) (lf 1089990970954121427) (lf 139104664527069)) (node (node (lf 5570256915) (lf 16643981379) (lf 5570256915) (lf 5570256915)) (lf 8120639543) (lf 121510733373595) (lf 3506479)) (node (lf 10335993998) (lf 598083) (lf 1908841) (lf 3162467)) (node (lf 58827026571307) (lf 1053962173398221003) (lf 13577380161132188991536) (lf 286736))) (node (node (node (lf 2885804043) (lf 100067235512366) (lf 2885804043) (lf 2885804043)) (lf 133602810945683) (lf 14832803989) (lf 3162371)) (node (node (lf 30238247673875) (lf 128657222615126) (lf 30238247673875) (lf 30238247673875)) (lf 33539064487963) (lf 16980353243) (lf 3440955)) (node (lf 1876137) (lf 56630151012359) (lf 1049465172316979368) (lf 3441003)) (node (lf 8633859947400709554314) (lf 14832771277) (lf 134156727894194) (lf 16912449552))) (node (node (node (lf 24740957921293) (lf 113261912113206) (lf 24740957921293) (lf 24740957921293)) (lf 93091568025198314593337364) (lf 118211661586583) (lf 3162383)) (node (node (lf 31337759301641) (lf 15705350250) (lf 31337759301641) (lf 31337759301641)) (lf 102816283967642) (lf 63229100089443) (lf 3342661)) (node (lf 100617059377319) (lf 1035945575462789254) (lf 15772246187) (lf 3391859)) (node (lf 15906250925) (lf 14027448519) (lf 139104933028083) (lf 16241279000)))) (node (node (node (node (lf 1335443) (lf 11677319203) (lf 1335443) (lf 1335443)) (lf 3288719377) (lf 63227757748243) (lf 136904835801273)) (node (node (lf 9346855575561) (lf 133053390143546) (lf 9346855575561) (lf 9346855575561)) (lf 828762948696850582) (lf 1117012018962530504) (lf 3309863)) (node (node (lf 14698373275) (lf 16912449648) (lf 14698373275) (lf 14698373275)) (lf 138551150149804) (lf 56631493189671) (lf 3473751)) (node (lf 12416524455) (lf 50033081278475) (lf 1067481769849749676) (lf 3441021))) (node (node (node (lf 13355901063) (lf 15435874339) (lf 13355901063) (lf 13355901063)) (lf 32439284424723) (lf 1089990970954113170) (lf 139104597409980)) (node (node (lf 14161207443) (lf 13825253454) (lf 14161207443) (lf 14161207443)) (lf 8120639541) (lf 120960977617050) (lf 3277107)) (node (lf 811043) (lf 1745097) (lf 66527500754985) (lf 3408231)) (node (lf 58827026554891) (lf 1053962173398212746) (lf 64329148555347) (lf 12482723856))) (node (node (node (lf 5033517067) (lf 117659421818926) (lf 5033517067) (lf 5033517067)) (lf 133603213598867) (lf 52232775720983) (lf 3260675)) (node (node (lf 47832447000599) (lf 138552827412566) (lf 47832447000599) (lf 47832447000599)) (lf 1414163272303001626) (lf 16980353229) (lf 3350935)) (node (lf 1026919682631073954) (lf 118211393167559) (lf 59930564976683) (lf 3178861)) (node (lf 3288703019) (lf 8707854109071898132620) (lf 68727597867123) (lf 11677319192))) (node (node (node (lf 1171471) (lf 15369420854) (lf 1171471) (lf 1171471)) (lf 12685090997) (lf 118211594469526) (lf 3490065)) (node (node (lf 10330428896601853558792) (lf 16242221170) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 4094124061) (lf 133606435250403) (lf 3162443)) (node (lf 100617059360903) (lf 7047028807) (lf 68727060930667) (lf 3539315)) (node (lf 26941189349415) (lf 936862535504150670) (lf 139104664576181) (lf 1335324)))) (node (node (node (node (lf 2617368583) (lf 12482723875) (lf 2617368583) (lf 2617368583)) (lf 7583703085) (lf 133605092925651) (lf 136904768684216)) (node (node (lf 10035389090457605750796) (lf 14362001475) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 101167352037526) (lf 52232909840411) (lf 3195179)) (node (lf 51129237069845) (lf 175930450870328) (lf 1612345298024710182) (lf 3391835)) (node (lf 11879653513) (lf 99740291233316286277107722) (lf 1892559) (lf 3383707))) (node (node (node (lf 22541666230281) (lf 917539) (lf 22541666230281) (lf 22541666230281)) (lf 92484965266054652776169490) (lf 102762974726248130400632852) (lf 1056863)) (node (node (lf 7748434236364146507923) (lf 13825343566) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 136901614297269) (lf 68725718605909) (lf 3359031)) (node (lf 1859747) (lf 1876181) (lf 108807456308923179341512744) (lf 3539303)) (node (lf 90068884532266470469812234) (lf 7315497035) (lf 1666395641519816754) (lf 14630469648))) (node (node (node (lf 10403045515) (lf 126455514972206) (lf 10403045515) (lf 10403045515)) (lf 3825639475) (lf 12617996333166656897094) (lf 3350935)) (node (node (lf 14429642899) (lf 128657491050586) (lf 14429642899) (lf 14429642899)) (lf 103916399648923) (lf 6376054863) (lf 3473729)) (node (lf 56628540153895) (lf 118210990497927) (lf 1630362445917274154) (lf 3285391)) (node (lf 7315267629) (lf 52232104501263) (lf 68727329415221) (lf 13825064984))) (node (node (node (lf 43431850270727) (lf 133053121708086) (lf 43431850270727) (lf 43431850270727)) (lf 1499191) (lf 66526426882121) (lf 3522841)) (node (node (lf 1269787) (lf 16913309820) (lf 1269787) (lf 1269787)) (lf 33539064438813) (lf 1876069) (lf 3359055)) (node (lf 8486285992611741450374) (lf 14027399367) (lf 59930564993069) (lf 3252619)) (node (lf 1360113478899384334) (lf 44535523123217) (lf 9298262528114529304756) (lf 548892))))) (node (node (node (node (node (lf 548883) (lf 1875996) (lf 548883) (lf 548883)) (lf 11745452175) (lf 14027448521) (lf 66527500640313)) (node (node (lf 9961593089371192508422) (lf 117660227125306) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 1396146674501828630) (lf 14564384981) (lf 3195173)) (node (node (lf 50031738724379) (lf 138553901154406) (lf 50031738724379) (lf 50031738724379)) (lf 8389107757) (lf 1876195) (lf 3539279)) (node (lf 2751782921) (lf 14027399305) (lf 110016824868412175078228012) (lf 3473785))) (node (node (node (lf 10134560903) (lf 13825761358) (lf 10134560903) (lf 10134560903)) (lf 11879694504) (lf 120410953375891) (lf 14020102025498824900668)) (node (node (lf 3422740499) (lf 15704342595) (lf 3422740499) (lf 3422740499)) (lf 66524279136309) (lf 12765570287405265141786) (lf 3408175)) (node (lf 1269911) (lf 614467) (lf 15504007335) (lf 3244383)) (node (lf 8560118009301034123400) (lf 129207314800843) (lf 62129722695729) (lf 3539327))) (node (node (node (lf 13423149193) (lf 16644333688) (lf 13423149193) (lf 13423149193)) (lf 133602945179827) (lf 16443449557) (lf 8658034801)) (node (node (lf 46732801155093) (lf 14362124374) (lf 46732801155093) (lf 46732801155093)) (lf 136351858458792) (lf 68725718491165) (lf 3522871)) (node (lf 1482915) (lf 56630687899719) (lf 136904835670185) (lf 3342697)) (node (lf 129205167055019) (lf 14027432139) (lf 134706483585203) (lf 917520))) (node (node (node (lf 13624500363) (lf 138550143057966) (lf 13624500363) (lf 13624500363)) (lf 7852204085) (lf 119311441748167) (lf 3547567)) (node (node (lf 118209782145159) (lf 15435874405) (lf 118209782145159) (lf 118209782145159)) (lf 103366643826842) (lf 1777873) (lf 3195205)) (node (lf 88858040197222780681601030) (lf 1035945575865450695) (lf 130307900334251) (lf 3482023)) (node (lf 12684992683) (lf 12322848423038629232654) (lf 112434528969722038816768052) (lf 15435874328)))) (node (node (node (node (lf 1335431) (lf 16241279004) (lf 1335431) (lf 1335431)) (lf 3288719405) (lf 63228026200147) (lf 13872528070709319761976)) (node (node (lf 13892706439) (lf 126456320278586) (lf 13892706439) (lf 13892706439)) (lf 101717107957911) (lf 136903762043081) (lf 3326245)) (node (node (lf 14698111123) (lf 138554169589866) (lf 14698111123) (lf 14698111123)) (lf 103916332548268) (lf 1892455) (lf 3359063)) (node (lf 7046897705) (lf 50033081294923) (lf 139104127393965) (lf 3375485))) (node (node (node (lf 11208351879) (lf 14631067738) (lf 11208351879) (lf 11208351879)) (lf 63225610018867) (lf 981902380739747986) (lf 139104664395965)) (node (node (lf 5570453523) (lf 16912449603) (lf 5570453523) (lf 5570453523)) (lf 66524279136297) (lf 120410684874907) (lf 3522863)) (node (lf 319523) (lf 630857) (lf 66528037642343) (lf 3309923)) (node (lf 58827831877675) (lf 981897982156300426) (lf 13577380161132188794928) (lf 1335312))) (node (node (node (lf 5033287691) (lf 102266258800686) (lf 5033287691) (lf 5033287691)) (lf 102816619585683) (lf 1761367) (lf 3187075)) (node (node (lf 47830433718291) (lf 14362214486) (lf 47830433718291) (lf 47830433718291)) (lf 33539064422427) (lf 139103053766869) (lf 3473723)) (node (lf 1482925) (lf 56630687883271) (lf 1117020815994978472) (lf 3457387)) (node (lf 8633913990596238000266) (lf 15906513101) (lf 134156727763122) (lf 229400))) (node (node (node (lf 42333143965709) (lf 117659958689846) (lf 42333143965709) (lf 42333143965709)) (lf 12416622771) (lf 118761685926086) (lf 3293455)) (node (node (lf 48929945346057) (lf 917605) (lf 48929945346057) (lf 48929945346057)) (lf 1548349) (lf 106993846205060452603936802) (lf 3162439)) (node (lf 96218610196615) (lf 1035945575865442438) (lf 129207851638955) (lf 3424627)) (node (lf 15906349229) (lf 113813078204559) (lf 136905641320661) (lf 16643981336)))) (node (node (node (node (lf 89070240874630) (lf 11678277678) (lf 89070240874630) (lf 89070240874630)) (lf 7583703087) (lf 63228026183699) (lf 136905574121688)) (node (node (lf 44531361898509) (lf 136351925076026) (lf 44531361898509) (lf 44531361898509)) (lf 101167352135846) (lf 1794139) (lf 3424553)) (node (node (lf 120409073868947) (lf 136355683172466) (lf 120409073868947) (lf 120409073868947)) (lf 4094107697) (lf 1612345848116297798) (lf 3490135)) (node (lf 11342766217) (lf 58829174300683) (lf 1925351) (lf 3473789))) (node (node (node (lf 13356032135) (lf 15436374118) (lf 13356032135) (lf 13356032135)) (lf 63225878470707) (lf 7852433491) (lf 139104597278908)) (node (node (lf 12013756563) (lf 15369617486) (lf 12013756563) (lf 12013756563)) (lf 3825541145) (lf 120960977551514) (lf 3309875)) (node (lf 1368227) (lf 1876169) (lf 57731273269289) (lf 3424615)) (node (lf 58827831861259) (lf 1679437) (lf 64329148555315) (lf 548880))) (node (node (node (lf 9597722763) (lf 119858445107246) (lf 9597722763) (lf 9597722763)) (lf 6863008549520194945170) (lf 52232641470535) (lf 3285391)) (node (node (lf 47832446984211) (lf 14630559834) (lf 47832446984211) (lf 47832446984211)) (lf 1414163272302936090) (lf 1135028616763703500) (lf 3375425)) (node (lf 1368103) (lf 127007486189767) (lf 58830516477995) (lf 3244397)) (node (lf 4094009387) (lf 1695823) (lf 66528306159701) (lf 12214255640))) (node (node (node (lf 25839664226315) (lf 126456051843126) (lf 25839664226315) (lf 25839664226315)) (lf 16443187381) (lf 1777753) (lf 3522833)) (node (node (lf 10330573028832560988180) (lf 16643981413) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 8389107771) (lf 1053968771944571042) (lf 3244363)) (node (lf 127005875364007) (lf 5973352521) (lf 62129722712141) (lf 3277173)) (node (lf 25841409253391) (lf 1712209) (lf 139104933028053) (lf 11677319196)))) (node (node (node (node (lf 4764852231) (lf 12483584058) (lf 4764852231) (lf 4764852231)) (lf 3288670225) (lf 118211795902611) (lf 2072701)) (node (node (lf 10035389090457605750792) (lf 14630469699) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 100617260679318) (lf 12765570287955625001034) (lf 3244331)) (node (lf 10478020865789331144716) (lf 175930450870320) (lf 15638257891) (lf 3440987)) (node (lf 15637815465) (lf 120410416455883) (lf 1892527) (lf 3408255))) (node (node (node (lf 40133852274697) (lf 1335408) (lf 40133852274697) (lf 40133852274697)) (lf 92487031301390908245950482) (lf 14564368595) (lf 25636634718)) (node (node (lf 15944596496403) (lf 133054732320846) (lf 15944596496403) (lf 15944596496403)) (lf 136901614297257) (lf 51133398294557) (lf 3408183)) (node (lf 434217) (lf 125358554317000) (lf 108807751456828358694338600) (lf 3178857)) (node (lf 102816082665643) (lf 6241787981) (lf 1666395641519685682) (lf 827408))) (node (node (node (lf 11476787339) (lf 128654538260526) (lf 11476787339) (lf 11476787339)) (lf 4094074931) (lf 12617996333166656897046) (lf 3416479)) (node (node (lf 118209782145171) (lf 14630649946) (lf 118209782145171) (lf 118209782145171)) (lf 103916399583387) (lf 1576312102422495310) (lf 3506497)) (node (lf 30239724199943) (lf 127007083520135) (lf 1630361895557480490) (lf 3375473)) (node (lf 7315365933) (lf 12322848423588720623686) (lf 68727597867093) (lf 14362001432))) (node (node (node (lf 43433863553039) (lf 136351656640566) (lf 43433863553039) (lf 43433863553039)) (lf 31339772796967) (lf 48934106505241) (lf 3375389)) (node (node (lf 32437539397651) (lf 128658296356966) (lf 32437539397651) (lf 32437539397651)) (lf 68723570860061) (lf 827491) (lf 3408207)) (node (lf 8486322021408760414342) (lf 14564270279) (lf 68727060930637) (lf 3375481)) (node (lf 1360112928808026126) (lf 62127843434513) (lf 9298276040562678857908) (lf 13825064988))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ec248ec42508dd 0x145a48fc223042e 0x1462490c3250656 0x1f2a491c12f026a) (w 0x247c2d849258446 0x24a63ce8732924f 0x1e7436b492b8dae 0x1b8633386e0925b)) (q (w 0x1b6c497c7850f05 0x1e0c3c287629263 0x24d611183209267 0x182249bc79d0d49) (w 0x1e6c31f49398a5e 0x1e743bf493b8cd2 0x24fe3ce879a927b 0x1b224a0c9290efd))) (q (q (w 0x198c39c49438f3a 0xa624a3c51d128b 0x24fc3bf4949832a 0x24e44a5c63f127f) (w 0x1a9649686a4929b 0x12c249ec93d0d79 0xa8414c494f874e 0x254e3ce875e92a3)) (q (w 0x18fc2d889558f36 0x1a243be875692af 0x19d22c3c1410b0e 0x5840fc46758e56) (w 0x3f40d482e892b3 0x257615d87e692b7 0xb924afc9370ebd 0x85c190496184a2)))) (q (q (q (w 0x25963d2863e92c7 0xa7a4b3c2f51019 0x14bc493496982ae 0x25b60d981fa92d7) (w 0x5a4b7c6070b61 0x236a4b8c13b04aa 0x1ac24b9c8c506c2 0x50411f86850f16)) (q (w 0x25d6072812c8d63 0xc6a4bbc2ad0509 0x9dc2ff497985ee 0x84c29d85ac92f7) (w 0xdf41c184728427 0x1cce4a9873292fb 0x25fe30789330b59 0x260632085750a5e))) (q (q (w 0x95a294c52908e5 0x7a431a498384de 0x250c36b498583ce 0x26262f685ce930f) (w 0x1c0a4c5c82b002d 0x1cac382498d8ece 0x1b024c7c6ad0e0b 0x1e4c36c49918cc2)) (q (w 0x265618f89938f22 0x1b424cbc79d0e35 0x1e4c36546658cca 0x199633287229333) (w 0x2352417c82f002d 0x5a4cdc8e509b2 0x207c00b499d9096 0xcc432e86ec903f))))) (q (q (q (q (w 0x101c19f499f8d1e 0x1e8431f49a18996 0x1354269833e9347 0x13441cf84b6934b) (w 0x136c26e88c4934f 0x20bc04588b29353 0x26b633186aa9357 0x18d24d7c6dd03fa)) (q (w 0x54c285850d061e 0x24dc3c749b182a2 0x26d6202833e9367 0x26de43784d910e1) (w 0x26e646484d911b1 0x5a419c833002d 0x1af24ddc10f0226 0x24c430649bd8f3a))) (q (q (w 0x27064de86d6937f 0x8ac16a49c38512 0x142c2868632938b 0x27263c28712938f) (w 0x1c624e5c79d0e1d 0x206c00b49cd8cce 0x273e3b387a29037 0x7f4355c63f0d56)) (q (w 0x1abe33386ae93a3 0x234a4e9c9c90e01 0x275e43789d5855a 0x1e424ecc4d1067d) (w 0x6640aa49db8f26 0x1c3e496870e93bb 0x1ad24efc0910259 0x195e34582410cae)))) (q (q (q (w 0x20ae464882b02a9 0x18d24f0c6e50661 0x5524f1c50b0a1a 0x1a3a425c8fd1096) (w 0x12d232ec1410cba 0x17b430d468f816a 0x14342f889dc93cb 0x277609b861b0c3a)) (q (w 0xbb24f3c50d0b99 0x45409649e980be 0x27b6213847093d7 0x27be09b813b053d) (w 0x454088810d105d 0x27ce044812c93e3 0x43400b49f58222 0x266435f49f78222))) (q (q (w 0x27ee2f685cc93f3 0x1bf24fec9af063d 0x1e4c38e49ff8f3a 0x185a501c7111403) (w 0x27342314a058bda 0xea425849cd8d8e 0x240c20888da940f 0xbdc17a88129413)) (q (w 0xc7c496879a9417 0x283e1848a0d8c7e 0x284644782f51011 0x284e40782f51129) (w 0x28563fb830910cd 0x285e4058309121d 0x16c250cc52f0a35 0x205c00b47338e66)))))) (q (q (q (q (q (w 0x27be4f780169437 0x172a413c827002d 0x11c250ec5070a1a 0x4dc0be4a1f883e) (w 0x288e39587a49443 0x2896284850d0c31 0x1d22513c6630ec9 0x28a63bf87498f3a)) (q (w 0x28ae33486c905ad 0x28b617f81b305ad 0xb0e162814b0585 0xc82162c2150641) (w 0x28be31e8215135e 0x1b34518c7850edd 0x28ce3ce876a8d9b 0x12d425c83c90761))) (q (q (w 0x28de12782e6946b 0x18a451cc9930639 0x28f60b08a2e9477 0x156451fc7490f1d) (w 0x290e519875e9483 0x29160d4822b05c9 0x1e52523c77f0c1d 0x1e563c186290cc2)) (q (w 0x2926137827505cd 0x1894525c9db0f01 0x261c16a4a4d8c16 0x732528c31d149f) (w 0x294e17382ed03ce 0x2956045808f13ee 0x1a1452bc78b0c99 0x6d452cc1410012)))) (q (q (q (w 0x175c3064a5b835a 0x29763c9876c8baf 0xa1a52fca330efd 0x1dfc35f860d08aa) (w 0x1dac3b686690cbe 0x24f430646bf8c7a 0x16fc22c8451050e 0x7fa35fc63d0d7e)) (q (w 0x93c52a493d8366 0x1db43c9873494ab 0x2986156890c8edb 0xc7a531c2ab0fbd) (w 0xbdc532c1fb0d4a 0x22533c63d042a 0x1d82326c64f0c9a 0x1a3c096464f93b6))) (q (q (w 0x17542df468f821e 0x29ae3c986a694d3 0xaec3ef4a6d8d96 0xaac15687ee94df) (w 0x29ce4c382d694e3 0x29d631e82f7063a 0x29de44b81b310c9 0x12d253cc2ad1099)) (q (w 0x5841444a7b822a 0x199e33386d294fb 0x4b253fc5d50c51 0x58428e4a818196) (w 0x4f428384f89507 0x2a1633186c289f3 0x1afa543c5730c4d 0xc82544c2370baa))))) (q (q (q (q (w 0x14bc5234a8b855a 0x2a36297860e948f 0x1b7237ec9530df9 0x174c31949538cc6) (w 0x18f417a8a50951f 0x1d964a9876494a3 0xbbc31b49538642 0xa12549c5d31523)) (q (w 0x8dc5284a9593f2 0x276626789d8952f 0x111c2fd4a998962 0x2a764e082869537) (w 0x15cc5474a9f863a 0xba2550c5bb151f 0x45c25a4aa38956 0x2a9e3b3874e954b))) (q (q (w 0x2aa631c827b0c65 0x17ea542ca850e71 0x2aae31c863304f6 0x18ca556c23705a9) (w 0x1e4c3a54aaf8ae6 0x2ace2e986349563 0x18e255ac4430861 0x1d3255bc2ef0ae6)) (q (w 0x16ec2ac876f0f0a 0x2ae633382d28edf 0x1d2a4afc95f03f5 0x454176474b94d6) (w 0x1c263c5870894d7 0x14b428b4abb8dca 0x1bd63c586f4957b 0x268255fc5d51185)))) (q (q (q (w 0x24450d49a18992 0xe9c25c4ac1811e 0x2b1627284b69587 0xbb4529c13914a5) (w 0x24d631e8934958f 0x2b2643082150f8d 0x2b22565c4810c1d 0x2b22566c1f3042e)) (q (w 0x18f45464ac9923e 0x2b462ba862a959f 0xb9a569c9cb0ebd 0xcc0964ad5862a) (w 0x121c19f4ad7811e 0x2b6623a847106aa 0x11c456dc37f06d5 0xd542394add88ea))) (q (q (w 0x109425c4adf8916 0x2b8e2ba85ae95c3 0x2882572c7850e6d 0x132c19f49499292) (w 0x2ba626584b095cf 0x2bae019803708e9 0xfd2576c445067d 0x11ca577c02f006e)) (q (w 0xf2425a4af1806e 0x2bd6087812c95e7 0x16b2114c14f0451 0x154e0fc85190aa6) (w 0xcfa57bc3eb09d1 0x11d257cc4870916 0xdf419f4afb86c6 0x2bf62748473078e))))))) (q (q (q (q (q (q (w 0xb1a57fc493067d 0x297c2df4b018292 0x16ea52fc5d50c1a 0x13e23b5c6690ed6) (w 0x11ca581c5710b2e 0x110419f4b0595f2 0x187413b85fc960f 0x14442ad4b098c2e)) (q (w 0x1a9c3a785ad03f2 0x19a432f86630ebe 0xb5c36486cb0d9e 0x6cc31e82ff0aea) (w 0x1b26138830e8cbf 0x1832367c4c915cd 0x2c362ea8b0b8902 0x89611381490449))) (q (q (w 0x1562113c3e908dd 0x2a1414443e99542 0x174c30b4a858a36 0x14b430e4aa18a5a) (w 0x154a588c2a1161f 0x198c3af86a90e72 0x1b0436186690cc2 0xac429782890d7a)) (q (w 0xb022a9c1610c7a 0x68c2a6466184de 0x18aa331c6170c36 0x1572360c63d1482) (w 0x49c25b4a41954e 0x2c5628885ac9627 0x18aa4dac4071369 0x6cc2ba81fb1366)))) (q (q (q (w 0x13644c549b38c7a 0x252414f4b17905e 0x1f4e3e980169633 0x236258dc3ed08dd) (w 0x18aa58ec8b709b6 0x1b9258fc6690f1e 0x1b96198800914ae 0x31405f803f0076)) (q (w 0x13da52bc0f701f2 0x2962590c59f0b36 0x1462591c22d046a 0x1cce29781610e66) (w 0x2c96317827b0bfd 0x2c9e46084db11c5 0x5a399c63d0e65 0x136c41341438286))) (q (q (w 0x14345844b29905e 0x136c4364b2b8c2e 0x136c3f04b2d90e2 0x13ac2e64b2f8fba) (w 0x2cce128829e9663 0x26a445984d91161 0x111c2ca8632966b 0xa8414b4b37867e)) (q (w 0x2cee1b683f49673 0x2cf646484dd116d 0x2cfe41384dd1315 0x5025a0c25105d9) (w 0x165c465499f933e 0x18e25a2c8cd1687 0x111c3194b4785de 0x22ec26e88cc9693))))) (q (q (q (q (w 0x1eec26e87b89697 0x214c26e8854969b 0x233c26e88bc969f 0x2d4e2f6863296a3) (w 0x2d5644384d91111 0x2d5e46281071001 0x8dc481816110c5 0x19a435e82870512)) (q (w 0x19a631e83210dae 0x1af646584d911b5 0x2d6642a84d910ad 0x2d6e3ef84d90fc1) (w 0x25c24c849d0245 0x2d7631e85af0aba 0x2d7e42682ab0fa9 0x2d7c15581610fcd))) (q (q (w 0x18aa5afc2870516 0x2d8631e85750986 0x237a5b1c5470c2d 0xc525b2c8cf09b2) (w 0x13da5b3c62f04f6 0x2d407444f78a0e 0x2dae25c8ae116d3 0x11c21b4c37f06d1)) (q (w 0xe8c25b4b6d884a 0x172a5b8c4d116df 0x108425a8b738896 0x293e527831e96eb) (w 0x27dc42787f705ea 0x18da4fbc0fd102e 0x123c30b4b77899a 0x68c30d4b798a8e)))) (q (q (q (w 0xdfc2384b7b8c2e 0x27041904b7d88ea 0x195c0a049c1850e 0x2bce57984b88caf) (w 0x18325bfc2510ba1 0x175449fc63f127e 0x2e0e500879e9703 0x1b925c2c63f093e)) (q (w 0x11c21c7c38f072a 0x1941d84b87891a 0xc725c4c4b50962 0x17ea5c5c6450612) (w 0xc725c6c2730b8e 0xb9a4dfc649137e 0x192c31f4b8f822a 0x157c16885c09723))) (q (q (w 0x127c58f871a85a3 0x15be2b782ec963f 0x1b925c9c5750ab1 0x2bfa5cac413081a) (w 0x1d9c3904aff8922 0x1d3e2af849f0e9e 0x2e5e139827b05c9 0x2e6619f841b075d)) (q (w 0x1dca5cdc36108e9 0x2e7639185bb0e56 0x1f545cfc2bb0c1d 0x2e8e12885cc9743) (w 0x1f525d2c2e7109d 0x191c4304ba781aa 0x2eae0e48b409753 0x2eb631f8a230e2d)))))) (q (q (q (q (q (w 0x1e7a5d7c79f0c7d 0x1e4631f87910f26 0x1bb41984bb18c4a 0x2ece24087d48ddb) (w 0x145c31f89cf0e71 0x2ed6430852f139f 0x183a5dbc3f709d1 0x218429785171282)) (q (w 0x22c0964bb990ba 0x2ef64c9862a9777 0x1c5a5dfc5610b95 0x10242744bc18e56) (w 0x2f1626187f69787 0xce4223844b1785 0x2f262cc8bbf178f 0x1e9a5e5c3f707bd))) (q (q (w 0x2f3631f82d90cce 0x14bc49c89330b55 0x1b1a5e7c85d10c2 0xa1c3d386c78dc6) (w 0xbfc3fb4bd18c7e 0x26ee40b89ba97a7 0x2f56237803508e1 0x214a5e3c599178d)) (q (w 0xbfc16a4bd78692 0x2f6e3d1863e97b3 0xdac2374bdd8ece 0xafc30e4bdf97aa) (w 0x2f8e246866297c3 0x18925f2c48d09d1 0x1e6c3ce878f178a 0x219c32185d30c7e)))) (q (q (q (w 0x214c4308bbf09b6 0x216c19f858b0b32 0x28825dfc5731792 0x2f9e14b82990066) (w 0xf2c5df84b110ad 0x216c5e4833f07a2 0x2f2624a84e8977f 0x13a25f4c4430cc5)) (q (w 0xcfc5f5c3d1079e 0x18fa5f6c41d091a 0x1c5c39587a50c86 0x102c42a871788ba) (w 0x13a423b87168f4b 0x162c1e883cf10ce 0x16645a788550816 0xcfc57f8be88e2f))) (q (q (w 0x16645eb871697d3 0x2fb44308be910aa 0x1c5e42e885b177e 0x1e0c3c287a11721) (w 0x1e0e42682b10c1e 0x16ac5c8c3ff0f61 0x18fc3cd879d0ebe 0x14bc212885709b6)) (q (w 0x13a4429849510ca 0x2ea45df85730b32 0xf3c1e8833910ca 0x25564aa863e97af) (w 0x2e825f7c2bb0fa9 0x2f5c4304ba18efe 0x2f0a38bc85d0e2e 0x10fc2208bd78b32))))) (q (q (q (q (w 0x2efc42d8717067e 0x2efe5d9845c8e2f 0xa625f8c52f0a2d 0x91c2e64bf3816a) (w 0x165c38b4bf58be2 0x1ba637483308e2f 0x1b2e3658793175d 0x16645ef4bf785ae)) (q (w 0x26945a94bf9891a 0x2fee42d864310ce 0x215c574c3a315d1 0x219c26a8b5297fb) (w 0x30060cc854c97ff 0x6c1c78531124d 0x11742318413081a 0x1c4c3cd879d0ebe))) (q (q (w 0xf941ef87a10f0a 0xd243d187670e06 0x1c4e2e986288827 0x104c23b8a150cc6) (w 0x216440a88511722 0x1e743c7861f10b6 0x2fec42e863f0f36 0x104e5e2871710c2)) (q (w 0x1e8e2f882470b9d 0x16644298b4f0825 0xcfc5fe8bf910aa 0x216c19f8bff10b6) (w 0x13ac28b44138e2e 0x1bae37583309723 0x145c2e984eb0b95 0x1e143bf87371272)))) (q (q (q (w 0x191c3cd87a10f3a 0x9cc2ff47378a5e 0x2ee23d0c5cb0ba2 0x218443286470576) (w 0x216c30f87a109d6 0x11d407287829773 0x191c26d8bb90682 0x217443088650a5e)) (q (w 0x2f7c23b87d517fa 0x216c19f859910a6 0xd244e747838826 0x191c26c859910a6) (w 0x217443088650a5e 0x104c30f87a109d6 0x2ff43c1885510b6 0x18223c1c85b067e))) (q (q (w 0x2f7c26d84771296 0x18cc2e9859910a6 0x191c42d8717134a 0x218420988650a5e) (w 0x273e3c1886710ba 0x18fa54cc3a31531 0x219432387378e6e 0xd2442a88651766)) (q (w 0x21545ac859910a6 0x219c54c8857139e 0x216c19f885d0f06 0xc72209c8610826) (w 0x6242a0478394f2 0x2f7a4e7c5170a3a 0x2aec1984a99891a 0x2ee639587229577)))))))) (q (q (q (q (q (q (q (w 0xce442d8aff0cc5 0x12e25fcc4130bde 0x24b438d4bfd8232 0x21744a688608e37) (w 0x10225ffcbb3125b 0x30162748c038672 0x104a5e3cbc70825 0xd2439b4c07890e)) (q (w 0x21742cc885310c2 0x2194603885508ee 0xd245da473797f2 0x21945dac85d10aa) (w 0x30262698632980f 0x214c2e584eb180d 0x2fe42cc8bdf0b32 0x2f7a39bc737178e))) (q (q (w 0x16645a78bc7890e 0xb5239bc4130e6e 0x2fc443046cb8d96 0x13244a74c0790ba) (w 0x17cc6044c0b96b2 0x219a606c64110ce 0x9443c14c0f8c66 0x219460687368f07)) (q (w 0x104e38b841317f2 0x1282381cbdd0e05 0x41c39bc63f1706 0x2e9e5d3884c9707) (w 0xf7a5eec9a50c65 0xf1c5e44bf98692 0x30461b0846e981b 0x2f0a209c5970825)))) (q (q (q (w 0xce421f8c138882 0x2ed260ac4130b32 0x1664429885709b6 0x1c8c511863e976b) (w 0x136c07e87368e47 0x213a511c85310ae 0x1fdc51182ed1706 0x102c429885709b6)) (q (w 0xcfc26585990976 0x2f744338643182a 0x218442d87170b86 0x288e20985c90ad6) (w 0x25aa60bc0e308e5 0x18fc3cd879d0ebe 0x190c60cc4e907ee 0xa644264c1b89b6))) (q (q (w 0x1dfc30782a10562 0x1f5431f879b0f3a 0x2ed460d847708d2 0x1664429885709b6) (w 0x219c32185c909d6 0x1c5c20985c317ba 0x216c42e88610a5e 0x1c545df4a239446)) (q (w 0xd2460387390ece 0x288c2128855169e 0x1664429885d0816 0x218239cc41309d6) (w 0xd242cc8b4f0f4a 0x198c5f1847710aa 0x2f74433873910ca 0x104c38b885b0b86))))) (q (q (q (q (w 0x1ce62cc885310ba 0xa6414f819502f9 0x1e96049812c82fb 0x4405a8a238172) (w 0x104c60a842f001a 0xaec4df4bb58b32 0x213c50a8782977f 0x1b5c38e84a1020e)) (q (w 0x1e6c3cf879d0f26 0x13543fb84bb0c7e 0x171c5f188650e3b 0x216c20e833f0816) (w 0x2854314478390ae 0x1e6c3ce879f8f1e 0xdc0be4c1590ce 0x18fa0bec473053e))) (q (q (w 0xcfc26a84bb182a 0x17342e9885b083a 0x215c26d8bb50f06 0x1ce4209859910a6) (w 0x305626d8c188f07 0x1e6c3ce877f173d 0x305423b87d50c7e 0x171c5f188650a5e)) (q (w 0x215c26d886110ba 0xdc14f4b9f90b6 0x306e1a083e49833 0x1f5460ec2ab0641) (w 0x5f460fc84d123e 0x1e6c3ce86d7102e 0x5f40728c1e82fb 0x18fc3cd879d0dae)))) (q (q (q (w 0x214c42b84db10c2 0x24b4432417d8b32 0x5f423b848d0f37 0x1e0c5cf85cd0ba6) (w 0x104c42b84db176a 0x5f639c859910a6 0x8ac1708bcd109d 0xa5a3c1c0fd0352)) (q (w 0x213a3cec2990066 0x1b4c08a8a1505ae 0x1e9c43286e30bda 0x174c07e863f17fe) (w 0x2eb422e46d38352 0x1e0c36985cc902f 0xe8c2658571096e 0x108442a8b4f067e))) (q (q (w 0x1c5c42d817d084a 0x5f639c85990826 0x5f45fd864710c9 0x25aa0bec71710c2) (w 0x4f427b46d387ee 0x96e09d825a89ef 0x17ea0bdc13702f5 0x14342fe45fb8a1a)) (q (w 0x13ee09e84fa8bfb 0x72a12cc13b04b1 0x4e40e741cb8272 0x73609c81cc839f) (w 0x95a0bfc13702fd 0x14344bd42578276 0x17fe28685fe8e2f 0x16520e8c13903a1)))))) (q (q (q (q (q (w 0x14242a545958a16 0x152628485488a97 0x153a2a6c5090a99 0x142c2c8454f8a12) (w 0x164e28585928b23 0x2b0239cc13b1305 0x143454d47838116 0x25ae09e8b20925b)) (q (w 0x2c924bdc50d1719 0x4c40dd49838896 0x24e632389388377 0x17a229ec5010a79) (w 0xc941a945e98a0a 0xe76193839c86a7 0x6f21cdc3270735 0x140429f41bd8262))) (q (q (w 0x150628085408a7f 0x179a2f5c5050bd5 0x4cc12045e78a0a 0x8fe099823e8483) (w 0x59a11ec1330479 0x140c2c44167825e 0x161628185848b13 0x6e220cc3290831)) (q (w 0x4bc0b541b98262 0x5a6097816882d7 0x13c21a8c32506a1 0x4d427744f1826a) (w 0x13ce09a84f289df 0x1ac2109c6470425 0x4c452d46b18266 0xe3e193838e94b7)))) (q (q (q (w 0x283a54dc3291729 0x5452a4a0f8c8a 0x196632c800894ab 0x2232dc65b0011) (w 0x194c00446518ca2 0x2632a80088ca7 0x50232ac6850281 0x1a240a046858d0e)) (q (w 0x1a2634581408d0f 0x64a0a0c68d0281 0x1a5c0c9468b8d32 0x78e35181e28327) (w 0x9b2346c6b904d9 0x1b9c198426d8d76 0x10f6386843c8663 0x18fa26fc72709bd))) (q (q (w 0x1e4c340463f8f4e 0x78e3c981e28d03 0x10f2346c7930d19 0x1e1433c443d8f26) (w 0x64e3c281928cf3 0x19ca136c78504d9 0x1d9c34546738ece 0x19ee395867a8d17)) (q (w 0x19f233bc6e30ced 0x1b8c341467d8dc6 0x1a5e3c5872c8d07 0x19b234cc78b0ddd) (w 0x1e2c348466d8f16 0x1a6e3c5869a8d23 0x1a72351c78d0d65 0x1e34328469d8f1a))))) (q (q (q (q (w 0x1a163c686848ca3 0x19aa198c78d0661 0x1df43a1466b8efa 0x194e3be86528d67) (w 0x1ba2343c77d0d0d 0x1d7400446b98efa 0x1a263ae86888013 0x1be2337c7290cdd)) (q (w 0x1ca432c46bb8e52 0x1b8e39486ea8cb3 0x5a32dc6d50cb5 0x51c00b4137826e) (w 0x4f609e8016828f 0x5a09cc139002d 0x51400b413b8276 0x1b564118016828b))) (q (q (w 0x5a373c837002d 0x20fc00b46e99086 0x1bbe3fa80168dd7 0x5a37cc847002d) (w 0x1ebc00b470d9076 0x3e0078154802f 0x552009c01302a9 0xcac2784015802a)) (q (w 0x13be19584ee82ab 0x552278c32b09e5 0x13fc277415589fe 0x13c627f84f089df) (w 0x25aa279c50709f5 0x110c4bd44fb8a0e 0x1ca628689828e4f 0x2952395c64512f1)))) (q (q (q (w 0x11e4371472d8122 0xf24274474388fa 0xa6e14d884c8ebb 0x2f3a0bec59702f9) (w 0x217c43085751766 0x2fe23b3c64107ee 0x1d9c42a477d8726 0x11bc1f68bde8ecf)) (q (w 0x13a443388650ece 0x111c2f985ef0896 0x5f427b85cb0ba6 0x15d45ee88668ecf) (w 0x216c29785ab0ae6 0x21943c2c17d10be 0x2f6c513886117d2 0x217442d833f0886))) (q (q (w 0x2ea45f488648f17 0x2d6427483f70f16 0x1d9c220841d087e 0x1bfa3b3c85b067e) (w 0x41c5ec478b9402 0x5f427b85ca8f1b 0x189c18b860a8f27 0x289c4ed877f0b5a)) (q (w 0x1e9e5ed8baf1276 0x12c45c4844715ed 0x1d9c21084c90b96 0x5f427b885b067e) (w 0x1ebe05d85cc8ecf 0x1fd6009800f0275 0x1ebe2e587af085d 0x1e161fb878510c1))))))) (q (q (q (q (q (q (w 0x289c3c2871d09d1 0x27dc096471d97b6 0xd8c42987831592 0x13a41e483f508da) (w 0x136c42984050f06 0x2ec115840b0e3a 0xc7454888668e3b 0x1b8453c87f71716)) (q (w 0xbd418e47858c7e 0x213c3fb82bb1047 0x18fc370878504a2 0x21844c088668f0b) (w 0xf2c5648bdd0576 0x136c429878307ea 0x139c27187d50f0a 0x10bc38e847708ce))) (q (q (w 0x13dc42d85cd0176 0x1d9c19c817d10be 0x1c763c9885d10ae 0x21923c2c2bb1715) (w 0x1e343fb471d8e3a 0x2e1241bcbaf1332 0x216c331483b8726 0x35458c884c907f)) (q (w 0x2ec4b28bc108be 0x10bc3ea800d016a 0x11dc246885516b2 0x1c743c9840b107e) (w 0x219a38ec7670672 0x2fb45ee87938c8a 0xce442d80bb085e 0x172c2e68ba910ca)))) (q (q (q (w 0x1d9c38e817d09ee 0x218460a88528e3b 0x1e8426a84e9080a 0x20fe432833910b6) (w 0x20fa1bbc377133d 0x5f43b3885d09ee 0x210e20285a2907f 0x1f5448f82bb0641)) (q (w 0x218449c87890dc2 0x21942e9847710ba 0x215c38e883f108f 0x25ae5258938907f) (w 0x2d6423880cb16bd 0x213c128884d1276 0x1e3c36386670f1a 0x17b443388570f32))) (q (q (w 0x20fc27b85d10456 0x18a24bcc17d0e3a 0x12ec3fb89790612 0x20fc2f688670ba6) (w 0x1c0c3be49798e3a 0x214c5ef84db10aa 0x25e427483f7080a 0x1d9c42f885710ba)) (q (w 0x15ec2ac470382fa 0x1b8c54d81410732 0xa940b28515068e 0xa2c231840d030a) (w 0x213406a845f17a2 0x2ac45e086c704a2 0x2ebc4b2863f109e 0x21545ac87d5106e))))) (q (q (q (q (w 0x8ac3818477091a 0x205442888590ba2 0x1d9c1db885d09ee 0x219c0be885f10ae) (w 0xa9638e883f0bda 0xd1e25d8bd30c51 0x53c206c0630399 0x1ca42ff82e705ca)) (q (w 0x2d458c4515934a 0x79c18a4703801a 0x4405c8ac6906f 0x25e649d86d6907f) (w 0xfd228ac85b0a29 0x10a43c18c070682 0x136c5ac855710a6 0x24a449d82d7094a))) (q (q (w 0x1e643c78667132e 0x213c1a3810705fe 0xf343fb88670a2a 0x216c25d83c9134a) (w 0x5f442f88570672 0x21942e3840b0ba6 0x145642184e8868f 0x1c74152817d068e)) (q (w 0x1b8418f43478ece 0x285431487991592 0x16ba421c4bb10ce 0x1d942d7497b92aa) (w 0x17b442185149307 0x174c0be8767068e 0x211c38e43478e3a 0x1c0c4264843868e)))) (q (q (q (w 0x25945e0845f01aa 0x21545ac842f0faa 0xd1c23b8843091a 0xce4152840b0b8e) (w 0x2192152c71d0ece 0x17b43c943478c92 0xa9638e82a5068e 0x18e41778bbf0fa9)) (q (w 0x174c42d88650f42 0xbdc16a43478b96 0x2ebc4cc8115109e 0x17b45f28867169e) (w 0xf1c2748477068e 0x3f4115839f0796 0x2bcc2e585d10962 0xd1e265833909ee))) (q (q (w 0x45438ec3a5096d 0x145626585148f27 0x10144298349102d 0x210e3c183f4902f) (w 0xd041a48853073e 0x205e40b8bad08ba 0x8ac06a829f1099 0x250c4e582d508c2)) (q (w 0xbd4577831f0dae 0xd041b687f7109e 0x3f408a81271592 0xe7c3c184b707ea) (w 0x1f5440b8b4f080a 0x10ac42a851508ee 0x21741a3840b084a 0x1d9c15284cb02fa)))))) (q (q (q (q (q (w 0xd1e3258860854b 0x1b1c14342a5854a 0x1d9e4e983e68a2b 0x174240bc44116e5) (w 0x129a423c5cd0886 0x167442949f79406 0x29565c988609497 0xe4c53ccbdb154e)) (q (w 0x215c27588671496 0x30444294a9190be 0x2a44560c4db16b2 0x134c220881710ae) (w 0x6e2548c4450992 0x29544334b218212 0x2a9c2ac85731812 0x29561c984eb17b6))) (q (q (w 0x295422383d71809 0x217c1eb8b8910ae 0xa9442d833f1522 0x29e442f4a5582fa) (w 0x2c9611185ae94f3 0x29545254b5f8ebe 0x111c6024a55854a 0xa9452a85cb1522)) (q (w 0x16740be885b067e 0x2c843264a55854a 0xf0c37189e10d42 0x1341a5834303b2) (w 0x15642af849f094e 0x2a9c5dc83e307be 0x21645ed8965131a 0x2c861c9881510a2)))) (q (q (q (w 0x2a4452a843f1785 0x5f4152885b067e 0x18dc0f7859494ab 0x29525c2cc0916e7) (w 0x1fda52ac2a50b3a 0xd2c02586590202 0xf8c1ef84a70e5e 0x2c844c68bb902aa)) (q (w 0x20544288bdb12ca 0x2e2442b4b218726 0x214c5a784db083a 0x5f45488a550b3a) (w 0x295642d833f054a 0xfdc548c91f0b5d 0xc1e183865c971b 0x2e5607080db0279))) (q (q (w 0x16ba5cfc9550b55 0x1e5c1ff8ba9944e 0x285431587b1123e 0x21842ba8bc50c3e) (w 0x5f442f859d10a6 0x25e41904bb5854a 0x2f4e05a842e979f 0x2f6607081790539)) (q (w 0x2fb60aa865b0e61 0x189a4c1c983063d 0x24c43074bf98c9e 0x3c50d4bfb8642) (w 0x173a5ffc013002a 0x12fc3fb4c058816 0xd0c54d8b21093e 0xf8c1ef801f00f2))))) (q (q (q (q (w 0x25941c98a010e0a 0x10143d88853175e 0x205442c84e907ee 0x125426a885f076e) (w 0xce4152850f0b66 0x219c42a8a5502fa 0xffc429417d976a 0x1b7451385af0b3a)) (q (w 0x21843d8891f063e 0x2d4c31b857305de 0x1354152817d0bda 0x5f652a8bb510ce) (w 0x46a590c0e508e5 0x247c5e74c07801a 0x219415d8861182b 0xf3c5f24c1f8faa))) (q (q (w 0x13540be8c1f16a6 0x5f652a8bb510ce 0x2cc25dac1af133d 0x1c8c2514b318456) (w 0x94c06d82989843 0x254611589509847 0x28324bdc57512f5 0x1541cd4c259592)) (q (w 0x2e2c3fb40558ab6 0x28546124c278576 0x30ae20584b49853 0x294e1288a531681) (w 0x3092616c3c70961 0x30c631b8c2f85de 0x132c60f8c290bda 0x5f652a817d10ae)))) (q (q (q (w 0x292e42b84db1495 0x11d2619c59d169d 0x286c0718c3586ca 0x2bcc25883a5021e) (w 0x292c2658c33084a 0x192c1528a5502fa 0xd341f2417d90c2 0x105c1c7434d80fa)) (q (w 0x1b845f7831c9497 0x175450a86290f32 0x134c433817d10c6 0x216c19f88650976) (w 0x2fbe3c8862894ab 0x962560cac110ad 0x30ce17482e5021a 0xcfc22584450cc5))) (q (q (w 0x2c7a61bca5510b6 0x214c58fc5750726 0x28542cb859d10be 0x2154291846e9873) (w 0x219c2088c389877 0x12ec61b86171876 0x112c22084d3088a 0x216c19f84c910ae)) (q (w 0x218452a817d10c6 0x2d645608be2986f 0x11042648445186e 0x295442d833f0896) (w 0x2b065dc873a94ab 0xe4c1a48517093e 0x30e64bc831c986f 0x30ee3cc86e10645))))))))) (q (q (q (q (q (q (q (q (w 0x1f5261ec4430c6d 0x18a43cc86e10f0a 0x1e162ea84c30612 0x30942b98b4710cd) (w 0x29543fb8b8d0f0a 0x218c49d875f10c2 0x219452a84e902fa 0xc7c55b8b8c8f0b)) (q (w 0x247c49d86d70ebe 0xc243ca860c956f 0x21723cac5d50986 0x1b6c2cb892f151a) (w 0xbbc0f783230b2a 0x1e5443386370c66 0x21843fb82bb123e 0x30961778c38968f))) (q (q (w 0x11dc2238b470fa9 0x295442d833f0f0a 0x1e160be886310ca 0x1d1a5a3c5d30b75) (w 0x29742dd4c3f8cb6 0x161437187589883 0x1a143a0853c8b0b 0x156455387148e83)) (q (w 0xe4c1a484ed08ba 0x165c42e47598822 0x24e45148b929887 0x2172514c5d509da) (w 0x45425b4c458b3a 0x309e4bc8c26988f 0x13a44308ab71851 0x19450d4ab794aa)))) (q (q (q (w 0x2f5425884b50162 0x312e20d8c4988e2 0x309c4338c2516ed 0x2adc22387d50576) (w 0x216c19f878510ae 0xaec4a9478590ca 0x13a43ea86d3123e 0x136c4298c4510c2)) (q (w 0x312c5a746d390ae 0x13a436984b107d6 0x17542b98c0e956f 0x24bc513860d171a) (w 0x120449a86db0dba 0x1f543d888610576 0x2adc221841b10aa 0x1b4e43186d309d2))) (q (q (w 0x1d244338aaf0ab1 0x26fc2db86d70baa 0xaec17a8a51063a 0xe340be886310ca) (w 0x45442f884f0fee 0x12d460587d501fa 0x111c5ac8b4f0962 0x1b4c23b8487087e)) (q (w 0x216c19f817d0f0a 0xe3a369c86514aa 0x17544334785819e 0x16042bf899e955f) (w 0xaec17b89be956f 0x2efe1848bbe9817 0xcfc2488a5517ad 0x2f0a5ebc6d310b6))))) (q (q (q (q (w 0x216c19f8bc38922 0x2d7c208876a981f 0x11bc27685d310aa 0x15d442e8be90cc6) (w 0x21841fb859d07da 0x5f44318c0f09d2 0x216c19f849114aa 0x217c42b87b10da6)) (q (w 0x2dcc319476b97ae 0x219c5b9c5f716bf 0xcfc52a8bd70ed6 0x12c23b5c6d310b6) (w 0x2f0c2ce83eb17d2 0x124452a876b09d2 0x1b4e42d833f0da6 0x1dae1c680fd096d))) (q (q (w 0x2956205838d0961 0x18a415085d30c35 0x2f5e17b8a0c9787 0xc845f4c7650b61) (w 0xc244ca8b60981f 0x2fa65f4831e984b 0x17ea381c0bb0e05 0x8ac1734c2784f6)) (q (w 0x28c438f4c4581fa 0x2e765ce849e9897 0x18e2626c03108e9 0xf3c613c633184e) (w 0x2ffe42d8bfe989f 0x1d6a628c6e10e0d 0x11145a44c538cba 0x3f40838ba49693)))) (q (q (q (w 0x2d265a48c2698ab 0x10ca62bc5750c49 0x3166239846f016a 0xd2c231801b07cd) (w 0x17d62fa85cc98b7 0x16f42dd80af0831 0xf7c027839c98bb 0x39c61a4c5f87ca)) (q (w 0x31861a08472986b 0x318e1e183bb0ab1 0x1d5a624c4251891 0x1e432d46b38d66) (w 0x1d5e32e874680f3 0x3172632c35b08dd 0xeac25b4abb9576 0xc340e64c678232))) (q (q (w 0x171c1734c6985da 0x9ec2ff4c6b8c6e 0x31be1b2847298db 0xba4638c27104b1) (w 0xcfa63ac2ed18e7 0x8ac1434c7786ba 0x31ee36b832098f3 0x31f625b80b90861)) (q (w 0xce426583a315d2 0x320605b829898ff 0x12d42e780fd1389 0x88415c872a938b) (w 0x32161a4845c9907 0x10c441fc0bb107d 0x322634b8154990f 0xc6a645c21d0281)))))) (q (q (q (q (q (w 0x177c55b82b90442 0x323631586290bc2 0x323e1fc857f0b55 0x324619a837d18b1) (w 0x324e19a835b18b1 0x322a64ac40b0b7d 0x24fc19086e30bb2 0xaec29d85390bae)) (q (w 0x205442888591742 0x1b844d1892f1276 0x2e8623b87d50c7e 0x2a465ed8a271521) (w 0x2e4645c3b1096d 0x325e5c484310022 0xc742e982ef16ed 0x18fc37082bb127e))) (q (q (w 0x326e12882969933 0x2a4e49f8a930639 0x3276343869f0375 0x305a64fc0e318dd) (w 0xeac5cc8a1b06ba 0x32861c08b089733 0x1bd662f86f513c1 0x2e62651c35d08e5)) (q (w 0x12d425b8b71084e 0xe341f44b9990b6 0xfa625a84b70816 0xa7c14e826f04b5) (w 0x329e0708179194b 0x4b423980751835 0x32a615086189837 0x12262478489067d)))) (q (q (q (w 0x31ba0e5c0630395 0x112c5844cab81ce 0x31f663e84b0995b 0xc7a657c2f70639) (w 0xa440bd4cb185ee 0x11cc2958033032a 0x17e415e861882f7 0x163418686389967)) (q (w 0x17e41858636996b 0x18e416f8570996f 0x32e61d18b710b16 0x32ee3fb891f141d) (w 0x32f619a83851611 0xf7c19a838d18f9 0x215463f83490da6 0x218465d8866997f))) (q (q (w 0x195434d81b89977 0x79c27c85709983 0x26ec093830f18de 0x17e41d18c7f022a) (w 0x162c5b886330c72 0x215c65d84cd183e 0x1c1465f8c429987 0x133427483f712ca)) (q (w 0x2e6265fc8571976 0x1b4c65f897d024e 0x133427483d71986 0x168a5ccc8571976) (w 0x31f409389bb18de 0xf5c19c83c7096e 0x215c65d84cd09d2 0x28c42dd49bb9732))))) (q (q (q (q (w 0x21742768c6f9346 0x185c30e85d302f6 0xe141be840b192e 0x26ec3698b89066a) (w 0x13a45cc885f09e6 0x218c1eb8cbb099a 0x18e24ddc857183e 0x30a463e83cb185e)) (q (w 0x2bfc248848d0996 0x307c42d88571376 0x2e66127829e9377 0x17f265dc2bd0c35) (w 0x15145f04cbf84f6 0xcd419c86d29987 0x1bb423d87d4998b 0x331e428885907f6))) (q (q (w 0x331c1f280750259 0x8432d80cb01fa 0x1174232851b014a 0x14c2cb885d0692) (w 0x323c5e284a1093e 0x1c145e08bb915ca 0x24ec4b289a30ebe 0x216c58488610a5a)) (q (w 0x331460f881510a2 0x26ec431841110ce 0xf1c1e48be480a7 0x15340a585fc814b) (w 0xe042cb8be3191f 0x14c42a8b0918b2 0x307c4dd849710b6 0xaf45d34053998a)))) (q (q (q (w 0x2ffa663c5f90c36 0x162c2c686d30a8e 0x8ac141829a9993 0x32c2e986110b7e) (w 0xe342b8428382ae 0x2ffc24f89850537 0xa0c3198b7b0976 0x146c2088cc71992)) (q (w 0xafc5d342838a5a 0x41c1c684a6974f 0x79c3fb884f0ae2 0x33262c68639196a) (w 0x18bc2508c550fed 0x2e9c5ff8cc90976 0x18742e985bf0456 0xa0c2088cc70c2e))) (q (q (w 0x2ee45728a3108ca 0xd244b289a31782 0x10442cb885d09f2 0x14c60f88631376) (w 0x1d7c11185b08507 0x2f941fb87b11276 0x14b41c089a510c2 0x125c62c805310b6)) (q (w 0xa0c42a8cc51376 0xa8460a4053983e 0x14c4308c1f0c3a 0x20ec2da862480a7) (w 0x24ec53c878f178a 0x15d44dd839310c6 0x219c029885f10c2 0xd2462c88548507))))))) (q (q (q (q (q (q (w 0x2edc49345b58682 0x1d7c42d8283134a 0x14b42a188611276 0xb345d24927983e) (w 0x3f4115831d05de 0x174c20884a70b7e 0x1b5c30e82a10c2e 0x268c5188bb91276)) (q (w 0xe4c493886312ca 0x307c029885f1376 0xd045e58be4859b 0x2154649817b134a) (w 0x216c4b28705059a 0x217c1c984f3092e 0x187414189bb00a6 0x16220bdcc1f124e))) (q (q (w 0x16940ec89cf0d66 0x15642af83790782 0x2b9455883df0a2e 0x25944d18baf0e0a) (w 0x5ec42e84ed0b6a 0xe4c66282830c3e 0x180442c805310be 0x218c4dd8497183e)) (q (w 0x5ee2078a4a80a7 0x3212141c03506d1 0x103e5d682cd8822 0x11dc24688551886) (w 0x307c43189bb00a6 0x41425f86e48b6b 0x33c1a187f7097f 0x316c22f845d094e)))) (q (q (q (w 0x25943828bc11772 0x16d442f83931076 0xedc42a87d50822 0x14c23b8aff091a) (w 0x216442d88631376 0x14e60f881510a2 0x104e209838108dd 0xb922dac5f11975)) (q (w 0x1742359c2510386 0x27645a949278856 0x292e0f786369377 0x29e61e883cb0961) (w 0x12225d2c4d116a5 0xcfa5d3c42514f2 0x9441734bad879a 0x17c412585ce9797))) (q (q (w 0x12245d38ba497ff 0xa3c5e8884c974b 0x310a5d3c22b0196 0x1b5c5c54c158692) (w 0xa8443387f71276 0x14c0be84930c36 0x24ec3cf4c43983e 0x1e7e4338c430ba6)) (q (w 0x215a621c25117cd 0x2f163cf8867178a 0xf0c37a84c50fed 0x21644b28a910e0a) (w 0x125c433837110a2 0x13a460a855107ee 0x21845e28c4910aa 0x5f4249879f0976))))) (q (q (q (q (w 0x2a4237acc1f00a6 0xfdc37a885f0aea 0x1e7c25d886109d2 0x14c0be849310ce) (w 0xe0459046f5983e 0x1bd42f6879f8c2e 0x307c029817d0926 0x213c2b582ec9523)) (q (w 0x12842e680fd020e 0x25945e88bb90456 0x102c0658a91109a 0xa841c0841308e6) (w 0x133442b87f70c36 0x17b430b838509d2 0x307c029817d0926 0x1a5c32a44138dea))) (q (q (w 0xc14180818309e2 0xc74190851b0a2e 0x24ec4d186d715ca 0x216420988550692) (w 0xa8429685b3102a 0x1fdc2a1885d0c36 0x5f424985ed0c2e 0x154437a8c1f00a6)) (q (w 0x185c2a183d70b46 0x5f424986f50bda 0x13a425d8c1f00a6 0x1bd42f68617070a) (w 0x307c029817d0926 0x253c21f8c7c80a7 0x1bd62e986188827 0x18ca4a7c43f129d)))) (q (q (q (w 0xe7c63e4a918796 0xcd42fb86629643 0x30562c68634978b 0x185a5b9cb73067d) (w 0x162c6134c1f870a 0xd5462c4c49867e 0x11144a74c55866a 0x321619886f0929f)) (q (w 0x32ee10e82210cb9 0x14d629a815d0a31 0x179a12ec25d0d61 0x2bb2663c6e30ef2) (w 0x1545c94cc98792 0x10a406f847080ab 0x33362f785ca9997 0x2c1a667c42908e1))) (q (q (w 0x252c3074b078792 0x334e11585cc99a3 0x335623a83ef0965 0x2a7a211c4230969) (w 0x6dc2af4cd7846e 0x336e21f843299b3 0xd8423980b51821 0x2e40588b9a99bb)) (q (w 0x337e5e087729737 0x1e0a670c5d30b7d 0x17b43cd4783821e 0xce42ca479b8ba6) (w 0x3396208845e99c7 0x26fa673c41108b9 0x10a42374ce98baa 0x24ec5234ceb86aa)))))) (q (q (q (q (q (w 0x199633282d6948f 0x31f2590c4cb1641 0x33b657f848d0996 0x33be212835508dd) (w 0x13b42dd85d31861 0x268c42f885d1462 0x215420885990b3a 0x214c249848d134a)) (q (w 0x30c6614885b00a6 0x2192624c9a51891 0x218c36983b71742 0x213411582969743) (w 0x1f5420882b10b82 0xa845d0848b10aa 0x14bc28c860f02ae 0x2b94518892f09da))) (q (q (w 0x16744d1885f10ba 0x218461888650b32 0x215c431805310a6 0x30bc1734ba188ee) (w 0x3f4083822b109e 0x13b420884a10b82 0x217442a8bb91462 0x31544b289a310be)) (q (w 0x12ec42b85990b3a 0x13a43fb8863134a 0x216c66289b51742 0x2e86614805310a6) (w 0x167427b879b0f5d 0x214c23b848b0b32 0x5f46148cc500a6 0x2e9c56f4c2f9742)))) (q (q (q (w 0x186c3d785cd0542 0x5f46148cc50bda 0x167427b8c2f1742 0x2e9e02988530b32) (w 0x102c24f838d1085 0x210e1aa8ceb08de 0x21543d78bb30f35 0x21944b28bb91086)) (q (w 0x16642ce84f7174e 0x26d461784e90976 0x216c0298853198a 0x2e840be8c2910ae) (w 0x7bc2fd8b768f37 0x2bfc6138595029e 0x1e0c1fa4843899a 0x269c63e84b108ce))) (q (q (w 0x16642748843073e 0x26d4614879b099a 0x14c429885b198a 0x219423b8c988f07) (w 0x1e0c0be87d50926 0x26d43cd84cd09d2 0x14c429885b198a 0x17e430d40539852)) (q (w 0x1e6e38287508f07 0x14a421cc410e21 0x10fc5c44053868e 0x269e2028afe868f) (w 0x96a5d0c4470bf9 0x2e9e14b829d01b6 0x4da5d9c1070941 0x11ca614c033016a))))) (q (q (q (q (w 0x1a6c0de4c2f86c6 0x714174469b8caa 0x31060d481fa9863 0x326643f84810fad) (w 0x109c23a83ef0971 0x33ae15d887e87df 0x21ea678c1c705d9 0x18c09c4cf38446)) (q (w 0x33de4bc872a99eb 0x18aa67cc3091101 0x14ec55b4cfb85fe 0x15fc3154cfd8a72) (w 0x7241764cff898e 0x1d963b28ae29a03 0x340e10782110ca9 0xc72682c3c10b11))) (q (q (w 0xbb2683c2f10566 0x206a684c2e904e2 0x342e43a80150026 0x33e626a8cf90ff1) (w 0x172a685c00f1a15 0x10ba686c447087e 0x9c431b4d0f887e 0x344e05786b09a23)) (q (w 0x2b9a1d3c3a70825 0x2e42584413888a 0x10fc5e94ae7896e 0xd243b382cc97a7) (w 0x10444fb82cc8ecf 0x129c501845c93ef 0x444086881a9407 0x24ae49585189a2b)))) (q (q (q (w 0xb9a685c8751a15 0x14bc5fd4d1784aa 0x250428d4bfb842e 0x7b431c49418c1e) (w 0x17c42e64d1983d6 0x2dc1724d1b8496 0x440744d1d85d2 0x145606585149a3f)) (q (w 0x185a4ecc9d90969 0x323c3314cad995a 0x15cc2ad4c8f9612 0x348e3b685ba9a43) (w 0x11ca692c27304b1 0x12d2614c46f1852 0x1db42de4445888a 0x14640fa855a8edb))) (q (q (w 0x289c4a28aa70b5a 0x1abc0fd41f58c7a 0x2b8c0d9895e9a4f 0x1e5e0fa879692bf) (w 0x11165798445067d 0x34a623a847106fe 0x2a7e31e82ab153d 0x7ac695c2710629)) (q (w 0x34be17a8a9e9a5b 0x2702698c29305d9 0x270c19049c18556 0x34d666d84729a67) (w 0x2eb269bc0b30275 0x2eb625c84b70882 0x17442e5827304ad 0x270e4e1831c9a73)))))))) (q (q (q (q (q (q (q (w 0x34ee31e82f50556 0x174269ec42715b9 0x9cc2e84d3f884a 0x29626a0c4250b96) (w 0x95c2e84d4383ae 0x31d26a2c4251a82 0x18f44e04d47838a 0x88c3b28cb09383)) (q (w 0x18f453889c28ecb 0x35261558d329387 0x23726a5c2ab0fc1 0x29b416b4d4d8b32) (w 0x354617a831e9a9f 0xd8c57d843f08e5 0x355611b8a9e9aa7 0xb4a54aca9505a9))) (q (q (w 0x1572536c1fb14da 0xfc425c474b8e96 0x1f7c06e87d29aaf 0x356e1a0851c9ab3) (w 0x17026aec35b067d 0x96c14c4d5f8816 0x3294510814b032a 0xc244ca8ad09ac3)) (q (w 0x359627685ba9ac7 0x16fa366c6cd0b7d 0x1ec52d4d67846e 0x17426b4c1f903fa) (w 0x2fe42d64d6b89ee 0x187430d852d0ba6 0x35b651288f897f3 0x32161928c8506a1)))) (q (q (q (w 0x1cca6b7ca5d0b7d 0x1abc0fc47338432 0x35ce11b82849ae3 0x23a2345c03d0d15) (w 0xaac3344d758b3a 0x307610b8c1c9aef 0x29626bcc6a503f1 0x11ca6bdc32b09fe)) (q (w 0xa126bec3890702 0x7f26bfc6d7137a 0x149427b4d8180fe 0x2dec13a82c09b07) (w 0x18bc65f4d858c36 0x11c40188ada9b0f 0xf442b84adb88ea 0x31826c4c3a3096e))) (q (q (w 0xd6c2224c6188ee 0x15226c5c47508e2 0x11dc2394d8d9afa 0x299e0d98a669b1f) (w 0x24526c8c2151961 0x1f1c430890914ce 0x2d40964d939126 0x17b42e54d95821e)) (q (w 0x38406d898a9b2f 0x347e0058d1e9b33 0xbb2634cc6905cd 0x1b5c11589371882) (w 0x85c31e8c1d1382 0x366e2ce84f69883 0x36762188441096d 0x36640964d9f97fa))))) (q (q (q (q (w 0x368e25d84b69b43 0xa7414b80e11a6d 0x369e18488009b4b 0xcd42678c3d13b1) (w 0x8b417d82d2987b 0x18f406a8d4885f7 0x1ef45ad82151b53 0x167459a4dab89b2)) (q (w 0x5846d7c6bd1b5b 0x8544fe4dab9b56 0x1d43de880305ea 0x93c05b8b55025a) (w 0x36c631e80db0532 0x17f46d9c58f0c71 0x1864271849115fe 0x14b429788e30c3a))) (q (q (w 0xacc20a8d689b6b 0x297449a85c1056e 0x1cf439a86e10d5e 0x2d942768db50a32) (w 0x2384007859911ba 0x85462182dd0486 0x8ac08d87bd16b6 0x2b5c0b886bd0532)) (q (w 0x36c441781790066 0x36ac4388da502ae 0x227c46b8b351372 0x2c5a20ac1f309b2) (w 0x239256bc0e101b6 0x2cd258bc8e10baa 0x8dc6974c438b32 0x2b8c62188dc9ad3)))) (q (q (q (w 0x14b430b85f711ca 0x1b745138b650b62 0xfdc20a82a10642 0x26d431e87bd042a) (w 0x310e4dc8b3509b2 0x27c457783c90765 0x166446e81b316aa 0x7f40fc8075025a)) (q (w 0x36c62748b3502ae 0x174c22b8abd0c2d 0x238427685bd0b82 0x46c2ce8b330d7a) (w 0x8ac26c8b35016e 0x2d5222bcad7053e 0x26ac0fd824f0366 0x115c0968075011e))) (q (q (w 0x28cc4948b351352 0x24dc6218db1053e 0xa8431e83210dae 0x2b5c3de8215082a) (w 0x353426c8dab10e2 0x2d5222bc4d9166a 0x6cc56b829f049e 0x16640b088dd10e2)) (q (w 0x7ec0ab8dad0d7a 0x1b5c49b8b3503fa 0x18f43de82150642 0x26ae26c84150542) (w 0x2dc14f859d1441 0x35443882bf025a 0x1d403b8a570196 0x235c59a800d1356)))))) (q (q (q (q (q (w 0x200c0f9889f105a 0xc8436d867916b6 0xa8431e87bd042a 0x2bfc1db8477082a) (w 0x26ae26c89b908ae 0x17042dd82630479 0xb245bf88e109da 0x196435b812d0236)) (q (w 0x116406a80cf10e2 0x20b446b8a570196 0x20bc00c8803113e 0x6d40fd4abd89b2) (w 0x13dc46e8abd00ee 0x23c2ce86bd0b32 0xedc4d5882f1a1e 0x26e422b847715fe))) (q (q (w 0x28cc49b8b5b166a 0xc8436d86790dae 0x18f426c87bd042a 0x36ba0dac4150542) (w 0x238c2408b6517f6 0x10541508b5b036a 0x19520dac4d90c7a 0x2fc2d7864d0b06)) (q (w 0x3dc200803b0186 0x105631e8a5701f2 0x6b4036857903c5 0x115e10a81e3860a) (w 0x124c2c1c3a11675 0x22c00589b915fe 0x8407a49ab966a 0x25c04c865b03fa)))) (q (q (q (w 0x1a3409281210156 0x24dc32e80c30602 0x19e436c86810dae 0x85431e83210db6) (w 0x10f422c8414812f 0x25c37680c508f6 0x185c27485d30976 0x16bc5c684011356)) (q (w 0x7cc44f882d11ae 0x1b6c33c8b5b0092 0x237422b86dd144e 0x1b6459a81b50b32) (w 0x1ef410a863d0642 0x295a04bc4d91006 0x1eba062c45908a2 0x26aa07ac5ed1812))) (q (q (w 0x35942e9861709ce 0x266c06280f511c2 0x25c2b985770aea 0x238c2cc88dd09ee) (w 0x1af429785330a62 0x227c41688d71b5a 0x2d6c40181b50092 0x1b6c33c86d71466)) (q (w 0x85431e82a10642 0x2cd45b284d90f7a 0x116c2298a56812f 0x166427688dc818b) (w 0x238a20acb350a2e 0x15d44cd80f51596 0x105446e84f711c2 0x3146d686bd0b32))))) (q (q (q (q (w 0x16b42d885730802 0x20b446b8b65012e 0x2cd40da8049113e 0x1b5c4948b5b1006) (w 0x289c36d8679125e 0x18f415083210dba 0x25e26c87bd042a 0x266c20a80f511c1)) (q (w 0x15cc2bb8575018a 0x235c2d6854b018b 0x200c024889f105a 0x19e436b892916b6) (w 0xc8436e8a270db6 0x1ef410a863d0542 0x237404b81a30a5a 0x6d42cc84f709b2))) (q (q (w 0x25e5b2850f166a 0x36ba07ac63d1595 0x3142d64097812e 0x227c41688d70c7a) (w 0x13dc5b2804909b2 0x36b435e859911ba 0x19e451380f511c6 0x1b6c36e8929125e)) (q (w 0x6d431e83210dae 0x8545ad8803166a 0x31629684d90f7a 0x4a20ac38106d9) (w 0x18b431785f903e2 0x16c19f84d70a8e 0x112c1fa83a100ce 0x26e44d584e90c36)))) (q (q (q (w 0x2c20a8b350116 0x10f62ba86268743 0x23942e989db0612 0x16c45e286630ec2) (w 0xfdc4da840709ce 0x23745b282250742 0x2cd44dc863d0b32 0x238c2ce852d1006)) (q (w 0x6d40f980c50576 0x1ef410a8b5b166a 0x26aa062c09709b2 0x6d430e84e70b3a) (w 0x25e0628097166a 0x167435e852f16c9 0x1b6c49780f5166a 0x1ef410a863d0642))) (q (q (w 0x136404b88e30576 0xdfc1b6409796b6 0xc844988ace818b 0x6d631e82bb0902) (w 0x2cd404b85a116b1 0x1ac0368a58812f 0x40405f812080db 0x115e27685bc8743)) (q (w 0x95a22cc5ed1745 0xf24138857105b6 0x26ae2c586330c6a 0x18d425482db0ae1) (w 0x18c45514abd8c66 0x18dc16e84b68c63 0x2af42b185650c62 0xe243d786190e72))))))) (q (q (q (q (q (q (w 0x2ec4d5833f0912 0x34342f685cd0b96 0x5341608d6c8acb 0x1596300856502a6) (w 0x1fd42c6830d0c69 0x185c39c826f0a12 0x2ec2b2861b16f6 0x15962f685cd0b96)) (q (w 0x16c2318c34907c9 0x1aac0ff49ab87fe 0x2a8e26584b68d57 0x2a8c55ec48d0f5d) (w 0x34341c48509067e 0x52c12b82e10ada 0x172c05d83890a9a 0x5844e84acb8b9a))) (q (q (w 0xcfc6c48abc93a3 0x2cee2848d0d0712 0x4a401c81110285 0x34343d7846908ce) (w 0x172c05d814b04ae 0x52c12b81150b9a 0x30042e685cb0176 0x2b2c2a68b3b034a)) (q (w 0x2bfa0d2c5090712 0x2cf408a841316de 0x1664249848d0f5e 0xe8c5514acb9a1a) (w 0x3544e6828a9677 0x1f9446481610692 0x273643a88e9116e 0x273457f81151675)))) (q (q (q (w 0x124c2cc859b054a 0x1ce456584770456 0x173405d81a50c32 0x343455e85cb084a) (w 0x192c48a41a58b2e 0x2dec330861a854b 0x6960d287398b9a 0x22f4480834907cd)) (q (w 0x2af608a82e8939b 0xbdc55ccab90c7d 0x6e432c86a09597 0x4c00786e88373) (w 0x167c0bf46a191ea 0x1e2c1f1417f8416 0x2dbe08882e896ab 0x2e3625584410865))) (q (q (w 0xc242618c3b15a1 0x18d422585fa9813 0x211c38b4c3b8c72 0x2ec25c4c438b9a) (w 0x362613a82e49a9b 0x10ba6d5c30d1865 0xf442ca4daf8882 0x26146d8c6370c6a)) (q (w 0x18e40f485949b6b 0x36d66da83390896 0x3622525ca4b0c65 0x6541054d8984de) (w 0x12341634db78336 0x36ee0bb80929b73 0x13a26dec4fb0b99 0x281426b4dbf8976))))) (q (q (q (q (w 0x168456e4dc197ca 0x27fc1f14dc38b3e 0x371e0688a569b8b 0x372632e873102a9) (w 0x5fa6e5c39307bd 0x22400b4dcd9b6e 0xdc69a4dcf811a 0x80c1764dd195d6)) (q (w 0x38c046812c9ba7 0x375e07289ee9bab 0xbb26ecc175053d 0x107c19f4ddb8176) (w 0x37762468472883f 0x4b26efc3cb15f1 0x9641734de18062 0x379669b812c9bc7))) (q (q (w 0x37823d2cd370f49 0x14ac2d14de181c6 0x378e5248de29bcf 0x242a55fcabf117d) (w 0x17543e44de98baa 0x14945ef4deb8f9a 0x17b431a4ded88de 0x37c627688769bdf)) (q (w 0xbb26f9c30b05c9 0x81c1764df58276 0x30162e98c049bef 0x37e6199833509ad) (w 0x30026bfcd7f0635 0x37ee30c861b0712 0x111c19a8c010c39 0xdda600cdfb0bfa)))) (q (q (q (w 0x76c0c58265077e 0x16b431386250b56 0x14bc2d643778c86 0x18e26ffc2171bfb) (w 0x17e43194e01934a 0x381635787189c07 0x2fba703c3930945 0x348c28b4bef8ba6)) (q (w 0x3164006836a9a47 0x2e7a705c4331c13 0x2dca5cfc6430aea 0xe242a74e0d934a) (w 0x8fa707c6150346 0x1a5435b816b027e 0xb5c00e80ab0cb2 0x250c0fc81fb05a6))) (q (q (w 0x6cc18d86d7126e 0x7ec02582d6827f 0x1b5c11fc9371286 0x4fe0d9831b027e) (w 0x156a11fc1b3047d 0x263c0fe46b78366 0x384e2a1833e9c23 0xfe01f803d133d)) (q (w 0xc46188814f0625 0x2f6a189c59d0a99 0x30824a3c4ed128e 0x12043ec4c21820e) (w 0x120437c4e15912e 0x5d401c4e178fa6 0x369270cc08d01c2 0x2ec12d4e1b826e)))))) (q (q (q (q (q (w 0x300a70ec2730b8e 0x2c242748c03866a 0x44c09b4e1f995a 0x9cc14b4e21821e) (w 0x132c1d284b29c47 0x11bc1c08bde9c4b 0x339466f85c09c4f 0x4344f74e298822)) (q (w 0x38ae07289750222 0x38b623783810c39 0x36c1278dd30259 0xba40e28d369ba7) (w 0x122c2094e2f85ce 0x1374596886f1c63 0x25a719c87507ae 0x11a45e94097889e))) (q (q (w 0x361e2258d8697a7 0x36625c6c0b91719 0x19146584d9981ca 0x2b8e3218ae29963) (w 0x29fa3fac0150fe9 0x190c5684a7f8c82 0x339626c8ce495a3 0x1df26ecc0e71bb1)) (q (w 0xe0c648477d89b6 0xb3626d82cc9923 0x35ea6d0c9751b41 0x191c6ff4d7b826a) (w 0x38b62478e2c9bff 0x1e523d0ca1d0f41 0xcf45e247958c82 0x329e0068ca6978b)))) (q (q (q (w 0x103a663c505198d 0x192c3b2440f89b6 0x6e609881b88ecb 0x37ea61ec33d1879) (w 0x191c4a64dfb944a 0x2e063208b80929b 0x309262dc4dd18b5 0x191451d4c258c86)) (q (w 0x2ade2818ab69477 0x280a4fbc4db13ed 0x140467e4a0389b2 0x33fe3218cfe99fb) (w 0x33b2604c64b1811 0x137461b4ced8922 0x1e9e32087a6986f 0x339a5fcc64317f1))) (q (q (w 0x123c62a4ce789b2 0x13462688cb8891f 0x351a65cc6451b21 0x192c60e4d478022) (w 0x20ee26d883a983b 0x2f5a3b3c4dd0ecd 0x19145654bd78c8a 0x30261118c089597)) (q (w 0x2fea3acc4dd0eb1 0x190c4af4bfb8c96 0x36462468dc092bf 0xeca6e0c2f51419) (w 0x173271ac065095a 0x313271bc8470bfe 0x5d46524c4d805a 0x38ee1848a3a9c73))))) (q (q (q (q (w 0x1d45404e3d9132 0x38fe2cd884c9503 0x301a720c4ed0a31 0x390e0968c078016) (w 0x39162bc8577133d 0x13c2723c3490a35 0xf1c1d74e498e62 0x393605b825a9c97)) (q (w 0x393e12d800d1441 0x39464618349120d 0x11ca729c2710531 0xb414e4e5586d6) (w 0x39664ed8ad09caf 0xa7a72dc1771bf5 0x393272ec0db04a6 0x3936096829904e6))) (q (q (w 0x4e272fce5b0539 0x2343754e6181b6 0x241c297891a9cc7 0xcd419c8c129ccb) (w 0x1f603e809e9827 0x18d229fc7570a7d 0x149c2e647578bf6 0x39a6510829c9ccf)) (q (w 0x39ae6d28175026d 0x39b630c82730531 0x39be481852f122d 0x39c647f852f1219) (w 0x1be2739c30f0c6d 0x23e40078013002a 0x320606d8c809ceb 0x230273bc0db0259)))) (q (q (q (w 0x175446a4e798b42 0xe4c2af4e7b91a2 0x39fe22184709cfb 0xb9a740c28d05c9) (w 0x10341734e838162 0x3a161288c42881b 0x3212743c4110b75 0x175447e4c858906)) (q (w 0x1a82744c8f911ea 0x5437c899d0baa 0x3a2e744800f0026 0x1644746c07303e1) (w 0x3a06740820a8b23 0x3c00980150279 0x90c3fa4e8f8a0e 0x3a4e00a81369d23))) (q (q (w 0x22fa74ac4430bf9 0x244274bc7c907fe 0x13a274cc9150baa 0x21fa74dc39f15fe) (w 0x13da74ec87d0baa 0x32644374e9f8b3e 0x3a862768bf09933 0x182a751c44b191d)) (q (w 0x35341734ea58a5e 0x30c0364d4d822e 0x2fe0918121017e 0x2f52091c4250b95) (w 0xeac5fe4ea7884a 0x2b443278ae297fb 0x3aa65138ae28c9f 0xa62755c0b105d9)))))))))) (q (q (q (w 0x3ab61288c9b0066 0xcc0b88e910531 0x11d41bf8aec9d5f 0x14b44d54aed88e2) (w 0x3ace2408ce49d63 0x36c461d8ce30bf5 0x290e52185bc99c7 0x187272bc02f1cad)) (q (w 0xfd275ac3850706 0x337c2df435986b2 0x94412185fc99bf 0x1db63b685189d6f) (w 0x3ae667181ed1875 0x3a4275dc0df0531 0x3af614c829d02e6 0x3afe320879114fd))) (q (q (w 0x30162508c050c51 0x259449d8bb90f1e 0x3b0e2f081409d83 0x3b1630c8ba10c39) (w 0x175429787970c4d 0x2ada3cbc5750c86 0x8dc1434ec78bba 0xaf415f8e8e9d93)) (q (w 0x17f42218bd49d97 0xc2c17345fd9742 0x18c0338ae09743 0x1fa448f8d629d9b) (w 0x12ec2d085990fd6 0x1fc4767c7cf0c7a 0xed1899a 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14794586003383372562438),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,80273610948624),(31,16617053857904990317674203731435069449),(41,11677712430),(42,60154260313955814260865013033078472780),(54,16616688715103144019930474951534026758),(60,1012658830855501803807421095942),(62,82209907568657337390530567),(75,14630510679),(82,136903627743435),(95,3166841946425577600608726120151796729356886022),(98,1035947225669755014),(122,113643491624267574021652505),(145,1099011914909573335),(155,91819019944070),(156,94018043199622),(157,98416089710726),(158,124804368777350),(159,1427402879245769241826668788674593764768342050),(160,14905419600110310195234),(161,92918531571846),(162,95117554827398),(163,99515601338502),(170,194621209362531),(179,10846928735012546469894),(180,10847144907794660253702),(181,10847144912192706764806),(189,2332724719933924086383570313297926),(190,133604085973038),(191,55012618834602977764950150),(201,127243279689435022388150280),(210,9187577560622870315190),(218,36574175471426185153871897),(220,163425616307353245215308726278),(221,10994736874783114616842),(222,10994736881380184383498),(229,837765199746654363),(230,1053937981860438154),(231,1053944578930204810),(232,1053944579064422538),(241,1032476148866230692937556271121),(250,8620303888645783627377463232553007),(265,13577348635934796931113),(274,1450158),(275,7969961829225159319755),(276,12148154536),(286,11289668611578937106450),(287,124825538748690652589318155),(288,11289920815357093109778),(299,837769598330101906),(300,1089971177462849682),(301,1089973376486105234),(302,282280554205729115229634494482),(310,127243722429311588778786836),(321,977398780709626007),(333,1062978719843696715),(338,16912490620),(353,16644513974),(354,1441222253261217809),(358,103367400792108542938767439),(360,7505387856700126030729720984199195),(381,11585118260682304167978),(387,123617277192007761833295906),(392,16912982202),(393,128106997809320),(408,14499591248083033849922),(419,70730278001255868624650444),(422,100949106390483070995275783),(424,12027664488512367419398),(425,12027736550504451858438),(428,7674777890850203615367),(436,977398780709625990),(443,34714767393885933500583382057903757640672481845282),(455,2028466290842674116885172300431366),(461,12175256455500821782538),(462,12175328519691929477130),(464,85837127803408787347546131),(467,73148683047312037668110543),(500,7505387898412236316570225952514146),(503,66196621656182437750923407),(518,70729097265498520043225259),(519,38689869442725882091987023),(521,1026942225773961416),(522,1049465171377447046),(524,12470404365078758055954),(527,8412683687543608770707),(529,990912328840200339),(542,114852675792886373922201660),(546,8412701705241055789210),(555,13651113095330943262770),(556,9335174031210079281335),(580,1121521666105204940),(583,9187568539678377894089),(607,136128400889713847613745612530154444308486),(616,9335110971468977643707),(623,1783477685281538126),(631,194620672491619),(632,194621209395299),(633,16242262243),(635,15705358563),(636,16242229475),(637,1859759),(650,1950141655537868850),(660,1040450275608158358),(666,13208413748962376736809),(670,13282160193960348811304),(671,2434149150677748454006948261855266),(672,13282196226605859799080),(676,136355080093896),(677,136355080093864),(678,128108541313192),(679,136355079848104),(681,20106865613482366968483541731550371862),(690,9335174031210683580598),(695,8670992143371883397274),(705,4665484110048478835620641764368518),(706,2271899778577775247328590166507564),(707,2515288693821595256373964144181282),(708,13429788193594314162220),(712,623992509487397469927956103306),(713,138554371817644),(714,130307833036972),(730,1121529912375042229),(747,113643749955256794804297784),(755,13724918087124272185396),(756,13724936101522781667380),(757,13724936103172250435636),(762,1139544311555596466),(765,1117027414004367540),(766,9298262528113656627335),(767,1135043461982617780),(792,100949106390486919353589774),(799,28992077918),(806,14351864145614343323654),(807,37783101309053563100954672),(808,14499438098204019736582),(809,14647012050793696149510),(810,14315123789751604543522),(811,2312442300355490579888528234397714),(812,14942159955973048975366),(813,15089733908562725388294),(814,15089887040847405711394),(815,20771479611374824904953459660200058906),(816,101717040849064),(817,9187577553475574890696),(818,1562782060006162458),(819,3547451),(820,4908912629093553817875230354702358),(821,3252489),(822,3186959),(823,3318031),(825,3481873),(826,3514641),(827,3547409),(828,3449113),(829,3514649),(830,3547417),(832,3416349),(833,3547421),(834,14499591230488700059682),(835,14647165183078376472610),(836,14794739135668052885538),(837,1052280467530134745602920226833),(838,126034796609696959604080660),(839,120960977100942),(840,3186983),(843,3187043),(844,3187015),(845,2150183023526277184971203076702218),(846,3219755),(848,8929034874177625145458),(849,3219763),(850,2629935),(853,4722789847075960176654),(855,3547439),(856,282280554095039643588122443794),(857,8966176069101918019757),(859,13355929156955920621615),(860,14647165200672710262850),(861,3318091),(862,1035947775424774239),(863,299616552599009877521965965362),(864,309517654766519300482801418300),(867,3547447),(868,103916332540076),(869,4722789854223926706202),(870,1418697662014308402),(871,125359158419656),(873,918844286824349742),(874,80273610948675),(880,3547457),(881,14942313105852063088706),(882,2028448957264014187361744988487686),(883,1035908187906162790),(884,1089951383434608754),(885,80273610948720),(886,15052993570294320398402),(887,80273610948636),(890,136904768422005),(892,1116972981198831736),(894,3023183),(897,1035943925054292115),(898,3514703),(900,3187027),(902,1053922586415644778),(903,2810177),(905,14020628948305098539068),(907,1135043461982617785),(909,2842945),(910,990912328303329419),(913,23287824478),(915,136355885244595),(916,136355885326525),(917,1441220604195176496),(918,8634008574435555172495),(921,2454451367624186462040841685164049),(923,4722789871818260496410),(924,9187577560622266253494),(928,2271889873848535090615370251567138),(929,122408203798455938494070850),(932,3383659),(933,1364650067902414890),(935,264948790558054204299589271594),(939,76473708765686721662124212),(940,284758853980834210783664201807),(942,118761216123083),(946,4612194984014522048529),(947,284757342233196325944452268046),(949,120960976511003),(950,35063091988392191935791142),(951,35063092006408789468790858),(958,100949254004974105169363023),(961,1139547609419415733),(962,136128068501605072126751667825461067702278),(965,2842959),(966,11585118278274758623261),(968,25569525854),(969,990912328303599755),(970,37783396492986990253768733),(971,20771641890461717504352015853178814511),(973,2974031),(974,101167352135815),(975,9187577545778120958135),(976,9298276039463033012434),(977,1121529911972389045),(978,7600864798369482096774),(979,37783396497502685851615326),(983,9003105606939157643476),(1001,80273610948632),(1018,1026919683100868776),(1035,133605831188693),(1037,819735405792378934),(1039,837749804301860922),(1041,1441222253462618141),(1043,927821796849270862),(1045,963869287847886934),(1047,981864992377716826),(1049,125903880405126),(1051,138551150149803),(1053,4722848418613416312911),(1055,1053958323832209555),(1057,1544798451580813394),(1059,133605831123122),(1061,1135006073687965820),(1166,1094495120471548102),(1167,11677868081),(1168,196819561537603),(1169,196819561537571),(1170,136347495833649),(1171,1094498968963268755),(1172,3383655),(1173,1445712661903589414),(1174,1117027414004408500),(1175,3449209),(1176,3088705),(1177,3088753),(1178,1441214009541328913),(1179,3383599),(1180,13872496542763753201752),(1181,27717009502),(1182,11142315338119445266446),(1183,4722911482202540408888),(1184,316949223900487379383126261798),(1185,3383611),(1186,3481959),(1187,38689869460746878073749542),(1188,69519986937908557633470598),(1189,25301090398),(1190,4464634545523806421080),(1191,1058466323519676623),(1192,100615380738099),(1193,202868485718064),(1194,24764219486),(1195,4722875446808451612720),(1196,11142297321521979711530),(1197,103366642720795),(1198,126451958202425),(1199,309519165923712734181814820878),(1200,1094478076094898346),(1201,1441222257086496815),(1202,28723642462),(1203,7516692539),(1204,100617260548135),(1205,14056963983500848717912),(1206,11142315338119512449038),(1207,911162559004888571988586995760),(1208,1094477525801844870),(1209,8043712770668483002454),(1210,118209782169742),(1211,1396182408629731366),(1212,21542994014),(1213,38690238422652149052342320),(1214,118211527385238),(1215,316949224232551299505336025136),(1216,309521583996834513706558095408),(1217,4722875449006535180336),(1218,139104596893867),(1219,2629947),(1220,1139547611231568050),(1221,963850593868234838),(1222,3481935),(1223,2744623),(1224,3449143),(1225,3121473),(1226,209465555517488),(1227,3383643),(1228,3416379),(1229,1135026967227105375),(1230,1134987379708313724),(1231,2028448957264014187371642338213922),(1232,1026942225773895887),(1233,28186771550),(1234,139103523545288),(1235,1121521666105155791),(1236,119861129502799),(1237,111225898279992691517685777),(1238,3481903),(1239,1445681871819423758),(1240,16980418746),(1241,20771479611372406942638275606601916430),(1242,125358554357967),(1243,981902378725531702),(1244,125908712865887),(1245,76473745663678469782593736),(1246,3383607),(1247,544999332492312632),(1248,3505129099475332309014),(1249,9150012935513577930774),(1250,777500098112323837167787278395),(1251,16980418780),(1252,3449175),(1253,3383639),(1254,827013467077824878019646930958),(1255,7302553858654636807934968194465862),(1256,38689426680315922522431502),(1257,2810191),(1258,1117010361103884343),(1259,1117010367546572857),(1260,9335079442422691332250),(1261,3416445),(1262,9187573042176412975271),(1263,113811198787734),(1264,14315123807345938333762),(1265,16980418748),(1266,1139547611231617208),(1267,133606032556210),(1268,842270997189091467),(1269,120409073827982),(1270,986407080079573139),(1271,824241204979908742),(1272,102814740168794),(1273,96217603424395),(1274,102816082477195),(1275,284757342233196325944452268058),(1276,2580791),(1277,1139547611231699122),(1278,4722636725238720937998),(1279,3383631),(1280,3416411),(1281,27506309415048039130251290),(1282,1139547611231748312),(1283,990912328639307915),(1284,8929260079443331440723),(1285,16911933499),(1286,70375052902448),(1287,68725785362461),(1288,126456320278589),(1289,133053390143549),(1290,138550142541870),(1291,138554169442365),(1292,13208413754460270542886),(1293,783706608773414958),(1294,16309330130),(1295,972895731307430035),(1296,1035923583082487942),(1297,63778437826938865701699718),(1298,16711983288),(1299,3481969),(1300,309521584070648513799190675530),(1301,1860019635412615194),(1302,94905289007684416478355482),(1303,3505133601425021083662),(1304,3449203),(1305,3383667),(1306,8634062630277010899082),(1307,846779546565034131),(1308,209465555517496),(1309,563013731270230072),(1310,31133344988682524920258574),(1311,3121515),(1312,1914089222441615402),(1313,1661892041892446258),(1314,103366642786347),(1315,38690090848697360352739384),(1316,102816753819802),(1317,139104597278893),(1318,316950433453554850310979813432),(1319,4722636731286236299290),(1320,3505147117172510924826),(1321,73450877460088965743984778),(1322,120960976576587),(1323,3122240455364105195389349438561857214248787978),(1324,2028404384168011861222355525255174),(1325,2170465435547780508135207559380998),(1326,3416435),(1327,316950433453550335714759475250),(1328,1117021357562339383),(1329,117653516001335),(1330,4722636725238720970766),(1331,37782879894063338901086222),(1332,13651153631026661179442),(1333,120409074057386),(1334,18136064235226508149735438),(1335,117655865049145),(1336,16643465271),(1337,1445688469694529562),(1338,4612113892831339560986),(1339,9150422825756194070571),(1340,130306826453197),(1341,120960977617083),(1342,11437445227251558113302),(1343,14020088512500852293692),(1344,10334953487),(1345,13208332681418425950255),(1346,31435871654542306642804758),(1347,14020592919508079771708),(1348,309521584070567438007828676663),(1349,1441222257623359536),(1350,113643749955255696299327544),(1351,139102985822317),(1352,1139544860908953803),(1353,792358097817877920942008238136),(1354,18136064262251954405949466),(1355,34760122461037761619271706),(1356,9187514494833246453960),(1357,2028466291749516060052333485178886),(1358,1445686270402904086),(1359,3505151620222382448662),(1360,136903694131305),(1361,120410282213530),(1362,990912328639144083),(1363,3481963),(1364,139104060407989),(1365,76473708765686722736128212),(1366,11585073225236054728730),(1367,9297942706013082640430),(1368,3416427),(1369,139104060145781),(1370,1103514963975757970),(1371,2535581007851665260734022372622370),(1372,4722789854223926706218),(1373,503637179181652529255754080857739783372866),(1374,120409141239978),(1375,9298248997517256466510),(1376,2941275),(1377,1058466323049865370),(1378,120410550648986),(1379,8633918497494601515146),(1380,1425457),(1381,563001634427650090),(1382,401455),(1383,113643491664804369251631160),(1384,14020088508102268911676),(1385,3023191),(1386,9298001285247925584026),(1387,8043744287073070301279),(1388,8412683686994054316182),(1389,8486470663288824971407),(1390,8486470663288824971398),(1391,118211393167510),(1392,1094495120404332698),(1393,13577366650333239574576),(1394,3449191),(1395,120960977551507),(1396,129207314825421),(1397,118211594215559),(1398,8412710711340798935190),(1399,936862535503896711),(1400,972895728220422279),(1401,120410617782426),(1402,120406590775438),(1403,120960776265931),(1404,125358889951436),(1405,968389382498336903),(1406,68916889258322026401718422),(1407,136904500256972),(1408,136351858458797),(1409,1090000867967975594),(1410,1026938926232289430),(1411,1026942225236975816),(1412,76171514204269013838266580),(1413,113643749955257344492765209),(1414,930969599781064652067789275161),(1415,136903694680169),(1416,136903694032953),(1417,120960977551511),(1418,911162558709718156508953706535),(1419,9298249004114326233178),(1420,8486326530506415587462),(1421,972895731106586831),(1422,125908712800351),(1423,21270183513565901537836806884918157372),(1424,8929210537655790067917),(1425,16616688732438838669006218255830958086),(1426,13577380161132188794897),(1427,1117012568180719711),(1428,8043708237934213775455),(1429,9298280542513307254996),(1430,981897980679020598),(1431,119860592631832),(1432,134156726853683),(1433,1094477526070509718),(1434,119861130412127),(1435,626468390451556083745957675180),(1436,100617260679225),(1437,129207314784410),(1438,125908444364895),(1439,7896134285344537362527),(1440,1094477526070542490),(1441,129206978396246),(1442,117654858547286),(1443,1666466560019808338),(1444,9335169527061367455961),(1445,1053959974374162527),(1446,117661569376272),(1447,963883581632667694),(1448,117661569515615),(1449,1139547611231781084),(1450,12802463769505168965646),(1451,981902372282785819),(1452,981902378188660782),(1453,119861129502744),(1454,275403362140743659682734986254036580754165827752828943),(1455,1139544861848600780),(1456,940872212958198064136441004061),(1457,1121530462131003561),(1458,119861129642079),(1459,134705007009964),(1460,963886330949066886),(1461,73450324125320197769977990),(1462,1094495120471548054),(1463,103366643761291),(1464,1139539913039519898),(1465,76473745623141674552754376),(1466,1094498968963555482),(1467,139104597270716),(1468,1121530462063894697),(1469,136905573990569),(1470,118211594494102),(1471,1094498968359362743),(1472,4612231017210527285304),(1473,38689094629935189986861085),(1474,9335151508263737663692),(1475,136903627784342),(1476,8634067138824709456076),(1477,175930249510941),(1478,133055739748507),(1479,120409141239986),(1480,1612413468148555846),(1481,13356005721448725102666),(1482,124806851911818),(1483,134702725243050),(1484,842273746773524627),(1485,1040449725315375251),(1486,287236849347507371761057022026),(1487,4612194984016132948048),(1488,1139513522210095258),(1489,1099011914909311159),(1490,76473745663674071132086487),(1491,8929061902373466046630),(1492,15680308985535077679152),(1493,8966176068551893532811),(1494,8412701700842472407194),(1495,27918336094),(1496,4722929496601989464156),(1497,104575551798932480008347677),(1498,145657470096019569166547312004427082432546),(1499,14765719633),(1500,3514715),(1501,113809789468811),(1502,11843386224800560807996),(1503,4612231017759879962649),(1504,3514711),(1505,940909693458729988909940834361),(1506,1139547610359202005),(1507,8486470664938361307336),(1508,9150575970139932065992),(1509,1094478076094898330),(1510,4722789853673566847002),(1511,70375052869680),(1512,4722789852024635015190),(1513,119861331779735),(1514,118761685926023),(1515,68725785452592),(1516,127005942538375),(1517,28455207006),(1518,1139544861982884040),(1519,8486475169637500305608),(1520,1121523865061089449),(1521,9187577553475574882504),(1522,136903963369680),(1523,8486331036855090659496),(1524,4722875446807511924784),(1525,15906570445),(1526,282281160218219458583758716934),(1527,9039481125595769438268),(1528,13208413754460270772294),(1529,950360688727310483),(1530,1121529913046130869),(1531,4722789854223926640666),(1532,616559428347343398083389521968),(1533,4464621029226359226415),(1534,1058466323049701515),(1535,1121529911972421813),(1536,623997044361362754161677336743),(1537,14295900366),(1538,517286691759710441107412338424200550645786),(1539,119859250946183),(1540,37783101309053011734274065),(1541,4612231017759880208409),(1542,74961518347386323283304648),(1543,4722875446807511892016),(1544,1040450275608510671),(1545,118761551716558),(1546,1139544861915447469),(1547,118761685827719),(1548,896316943107276935),(1549,827009236169686802115452338255),(1550,1441214006856900633),(1551,1121530462131069129),(1552,38689094629935189449990173),(1553,133603012305043),(1554,37783101309055213106495517),(1555,9335169527061367455956),(1556,972895730300936330),(1557,120960977158227),(1558,990912328639324365),(1559,972895730904776839),(1560,846779546028163211),(1561,8929070911221921120426),(1562,1040449725516931207),(1563,2170475350252355925755882562535503),(1564,70375052902456),(1565,9335169527061367193780),(1566,1139531116543705242),(1567,13318846477486608433158),(1568,3793191915570621799613903627534350),(1569,9298276039463032791218),(1570,103366642786331),(1571,120960977551547),(1572,76473708765686172980248776),(1573,3039579),(1574,118211594018951),(1575,76473708765677925569274061),(1576,2744641),(1577,13466573562360965169186),(1578,8929206035155875651785),(1579,114852675792886373922201692),(1580,8929206035155875692742),(1581,103375480398456633684475911),(1582,916177787583101432530488442964),(1583,6775141880085588885621298107613254),(1584,118207567044679),(1585,1630361895557636173),(1586,1040450275608510665),(1587,1058466873409495179),(1588,76473192009122789901680778),(1589,76473524199153047258488986),(1590,1135043461982617789),(1591,4722888963654916227154),(1592,1089975025887764626),(1593,73146911988722182323912850),(1594,8929066404872709161106),(1595,8412683688093364576391),(1596,1396214294534086678),(1597,226507985715248),(1598,8929215044004330766538),(1599,1090000317138518221),(1600,101167351947411),(1601,11806479223655571611689),(1602,20106601897586539520666268628722851846),(1603,73148646126798443791212718),(1604,213862662848611),(1605,70730278001249820706291850),(1606,4237577170420660731499775367793933014593404962),(1607,623997044361362754163825082568),(1608,1089990971021205705),(1609,8929264583050610270409),(1610,1666447868389384242),(1611,599233709292125307270466224332),(1612,1117010367546597430),(1613,1094477526137757862),(1614,2150183021712667094620374800023562),(1615,127008090284167),(1616,623997044361353740367232049351),(1617,972895730502123655),(1618,8929061901822569136274),(1619,1089998115900416135),(1620,136905574121529),(1621,1040450275608289415),(1622,76171514204269013838307544),(1623,1441222257891827768),(1624,175930249535536),(1625,1139547610493149365),(1626,1139539913106481325),(1627,1139547609687875765),(1628,1441220604195102737),(1629,15089945614031377539106),(1630,76171514204266814009647305),(1631,1135041812513849533),(1632,2028384577127457100133599765872650),(1633,1121523315305275561),(1634,117109666349102),(1635,297140974714950986839901093940),(1636,1026942225639629000),(1637,1094493471136735379),(1638,1121529913046376658),(1639,1094493471136465043),(1640,4722911475605470642232),(1641,134156727894067),(1642,544759813907237043329574289551),(1643,38689869249053503781265430),(1644,13355924648406880313355),(1645,1089990971155439762),(1646,1040450275608486035),(1647,1544798451580682290),(1648,1666466560019677234),(1649,76473708765685620539818156),(1650,12618090910408166268950),(1651,12618090910408166268998),(1652,4612231017210124402744),(1653,1116992766971658265),(1654,9187568545176204550346),(1655,8966104026902922125513),(1656,1058448728716075162),(1657,100059182407697),(1658,94018647244934),(1659,4722929484504072912944),(1660,995408229805039670),(1661,114852675792881974466011165),(1662,2535600816102142132265419658395682),(1663,14020088508100255383581),(1664,1058448728715903115),(1665,14315123789751940145186),(1666,13429788193594314203180),(1667,1441222253462593561),(1668,102816485294234),(1669,819754099772031030),(1670,133605831155925),(1671,981904030141407378),(1672,1139544860908757171),(1673,282280555164959807612756787240),(1674,842273196279382070),(1675,1094478076094660755),(1676,139102986313901),(1677,1121529913046163637),(1678,103366643761299),(1679,117659959222411),(1680,1630433364417462314),(1681,35063091988392191936053318),(1682,1103514961828012178),(1683,1950085030084952078),(1684,8412701704141543784598),(1685,138551150141612),(1686,138551150141617),(1687,28714165179373609868795926),(1688,6899906535768877908119),(1689,4722618714688569262102),(1690,73148055835491134084399250),(1691,98416425255046),(1692,8966135548799832473746),(1693,28714165179367012799029270),(1694,69521315270132641979064454),(1695,1094498968963571890),(1696,1094498968963571893),(1697,16616688737389691836617105506075492358),(1698,73450582456316567458594962),(1699,8929066404873044705419),(1700,4722614207239979999254),(1701,119852807692343),(1702,986399381686542483),(1703,1364623676401860634),(1704,1441222253462552605),(1705,968391031765778567),(1706,34760122465543010514051094),(1707,986403781007851663),(1708,680119419028553752),(1709,1612398074918617126),(1710,8523422700980582056135),(1711,1666447868322136114),(1712,599232499111764944048062873734),(1713,38690238422652148917862429),(1714,13651113095330943262802),(1715,13651113095329265180727),(1716,34760122461037210118594582),(1717,1094503367748239538),(1718,15369437304),(1719,1878064824006098994),(1720,1950085030084952102),(1721,11437499272096421175334),(1722,15369625702),(1723,4908912629093553817874680128938006),(1724,1445681871819456550),(1725,29922832695026112912244742),(1726,128107534688406),(1727,38687840089188797795139622),(1728,11142189231282564939793),(1729,15705333959),(1730,1121530462130905270),(1731,134706416558269),(1732,102816753819818),(1733,69823878784448976383066262),(1734,1117020816129319062),(1735,118210788769881),(1736,616567590367932118753854750924),(1737,76170960549713329796145166),(1738,120410684416142),(1739,1139547611231699154),(1740,100615448510550),(1741,15705333967),(1742,73148092724475682144600210),(1743,599229175598864247485581377675),(1744,824243403734728790),(1745,120410080493661),(1746,101167352037514),(1747,117656133484605),(1748,3505273217412187340825),(1749,76473487157030168680571050),(1750,127008224493663),(1751,995415378779332754),(1752,1139544861848338604),(1753,1139531665762648237),(1754,1139539362880913579),(1755,833262149740863630),(1756,977399329055998120),(1757,69823066965553753801965702),(1758,134156727500975),(1759,14497218653),(1760,576512433309745181),(1761,968389380350853254),(1762,15237433987234829778958),(1763,25577393810342749760629556947743772732714110763015),(1764,282281160255261575416230772770),(1765,100949253964441708053258310),(1766,55919534564749182701256838),(1767,96217066496016),(1768,73148055835466941607329927),(1769,6899906538517656977555),(1770,118209245298823),(1771,968374534997622918),(1772,968374537145409671),(1773,950362337122140307),(1774,136903627686038),(1775,1067478470576758987),(1776,118210855911559),(1777,73146948904731627220058258),(1778,806229005225246854),(1779,70730720754632786724634790),(1780,8929278042715825545322),(1781,1135040155125456912),(1782,8375794705195242995912),(1783,1139547611231781052),(1784,8486321992267675230262),(1785,1139513522210095274),(1786,6899847980176219652230),(1787,842270998598467727),(1788,138553297944777),(1789,1121530463070388391),(1790,111225898316026438285582384),(1791,13577348635934797389871),(1792,1139540463399272636),(1793,1139547610761887925),(1794,2810159),(1795,104576031423286146071388186),(1796,4908912642396202648349302899409043),(1797,4908912642396202648349303235002568),(1798,9335174026262411313352),(1799,15638143161),(1800,1508732266602610702),(1801,9187528014429429596364),(1802,1116994968142667834),(1803,9150242661980829327447),(1804,891813343278465159),(1805,828762946549137542),(1806,134704335896755),(1807,76171514204269013838266574),(1808,120407731691654),(1809,1103483076057931942),(1810,986403780873633931),(1811,8597218685024632193230),(1812,284755831186615783449415794710),(1813,968376736503939206),(1814,1121514518809747640),(1815,6936818041062713122950),(1816,1026942225773961431),(1817,8154438261760695328822),(1818,1053963822531436699),(1819,9298276039463032750258),(1820,73146875099735434166681735),(1821,563013731270197277),(1822,76169189346985196162318365),(1823,129204830519342),(1824,13208386729564038815782),(1825,981886983415644295),(1826,18777556488058129388781529378379333666),(1827,13208337187767973437478),(1828,224308023345251),(1829,981899631557959818),(1830,74055635513298410416554126),(1831,599232499111751435999570624679),(1832,9298194954321929101383),(1833,851281496925184150),(1834,69521204589668203077222534),(1835,101167351849095),(1836,15385147569556775731260),(1837,9187577528183787217063),(1838,133602945056915),(1839,9187577528183787217046),(1840,824252750187544710),(1841,788210208736362608),(1842,9298276032309361516649),(1843,1099011915244781735),(1844,69520023853914703256535174),(1845,828762948495360138),(1846,9187523484988258820246),(1847,9150675058121249792105),(1848,9150639029324163661929),(1849,9335151500564874297516),(1850,1116991675178483832),(1851,100615649910926),(1852,136351186878542),(1853,9298249001915302977622),(1854,13355924648408021327914),(1855,1103500670391722134),(1856,465521978879489530049099808910),(1857,846779546229465235),(1858,76171477315281164759933111),(1859,13651113095330339184727),(1860,1135043461781430389),(1861,76171477310752275358351477),(1862,71334150475618693384847498),(1863,124806650757288),(1864,8412557571359201657000),(1865,68915413320611904489603206),(1866,1135041812513841332),(1867,1089984367172657233),(1868,1135040155125457008),(1869,75264044977220606186086603),(1870,9150675031733708955702),(1871,15705333935),(1872,108203325485551235583762502),(1873,5111783788315420777692592915284168),(1874,113643749955257346237980728),(1875,1094495120471548039),(1876,15680295474736128458800),(1877,842270998262898835),(1878,1094477526137757831),(1879,68915671629080378624761991),(1880,111229772163807112736407569),(1881,103367622207080622914215958),(1882,136903225057464),(1883,9298262511619103187123),(1884,76473708765685620539818161),(1885,968375087236792467),(1886,69823878640316744065187990),(1887,4612231017210527318076),(1888,4929066279031579845472555744329754),(1889,1000293335139089261252850286626),(1890,9298280542513306992820),(1891,20771560760823302971371713670494355490),(1892,11437499272096421175318),(1893,1121521114201645228),(1894,1094495120404078731),(1895,995409325491740696),(1896,995415928064434200)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2538128,get4 s2538128 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2538128 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12a4769c12b07e9 0xd5456f846f1dab 0x3b661118c249daf 0x29c2699c63d1a65) (w 0x58469982a113ca 0x1f5406580e50fae 0x16845648c5515be 0x1fc44d28b5b0916)) (q (w 0x1f9c3f28ed11d9e 0x88c5f44ecf8b3a 0x28ea5f4c63d0612 0x29fa768c30914e2) (w 0x8543f7831f1326 0x1ea43ea8cad0612 0x11b43e9812d0112 0x18f425d835d0702))) (q (q (w 0x2be4264833f0f9e 0x13343f887e50996 0x10943f684270956 0x1f7426e87df165e) (w 0x17547684edb9d9e 0xffc5f44edd8fde 0x2c2429687eb1dbf 0x3943eb87a91dba)) (q (w 0x10943f68edb08e6 0x13343f884c90f9e 0x1f9459784cb15f2 0x3b3c3ee84dd0fbe) (w 0xa8471d4edb8976 0x1874770c5d31dbb 0x13ec3ea4ee38c2e 0x270c3f681610246)))) (q (q (q (w 0x3b442e985d50612 0x1f9c3eb8ee30fde 0xd6c1c080cb01ca 0x1fc476d846f08e2) (w 0x1f7c3e7833f15f2 0x137426484cb099a 0x1f9476787dd165e 0x38c6ac4ecf8976)) (q (w 0x26bc18d4d59889e 0x4c00a87d29da3 0x3b6e3f2800f0fca 0xb62771c83f0b9d) (w 0x12c407e840b0d9a 0x1a9418d42d9896e 0x3c09c46a583f6 0x3c41346cd802a))) (q (q (w 0x3b9645b80150026 0x3b9e45c816110d9 0x1d2e0d9874b12d9 0x3a32774c5ed0c31) (w 0x8dc4484e8d83a2 0x3bb603f88be9dd7 0x5a542c1611509 0x3c3734eef8026)) (q (w 0x3bc64748013002a 0xf8a350c0150d41 0x18fa4c7c1fb131e 0x5844824d719ae2) (w 0x10946944ef390fe 0xe041c4891c9a53 0xdf41c1891c9deb 0x4ec1d48e269def))))) (q (q (q (q (w 0x24742e785210166 0x332422588171d4e 0x34a45708ef5067e 0x332621284b515e6) (w 0x350a77ac64317b5 0x350e0fe81f9009a 0x254e10b89531bfd 0x2cc277ccd790635)) (q (w 0x182c4bb85190ba6 0x2cc6497899115ca 0xc7a77dc24b0be9 0x8d41454efd842e) (w 0x3c0606d8e6a9dff 0x185a6b3c4111acd 0x23fa781c50d0a12 0xf941f183490726))) (q (q (w 0x1cac3228bbc9e0b 0x33de3228cf6977b 0x3c1e32586491225 0x2f3a784c5750d6d) (w 0x166c0e54bcf855a 0x173a0e5c57109a2 0x2a7460e44d184a2 0x15ac0e64a9d8556)) (q (w 0x53c5804f0b89f6 0x190c1ff897a9603 0x199633284a29e1b 0x1dea181c303060d) (w 0x99c2f383079976 0x3c462d98ba69e1f 0x37262ea85e11b91 0xc82789c5390dd9)))) (q (q (q (w 0x740b54f1594de 0x5a278bc1f903f6 0xa9c32e41698042 0x1a4478b42a7855e) (w 0x2a9c2ad42af8caa 0x2aee5198aba9e2f 0x1d2416b876b0abd 0x3c5c77a476b9286)) (q (w 0x3f44ef4f178aea 0x3b2416a80cb1e33 0x3c6e11b89bd1286 0x32c78ec0fd0259) (w 0x3c8611189aa9e3f 0x276c46785d30879 0x191418e86d91b7a 0x166c466888705ee))) (q (q (w 0x10ba21ec86f14c6 0x357a791c5d1108e 0x357e4668a3509da 0x3f409680890b36) (w 0x3b2416a8b350196 0x250c519893b1e36 0x191418e86d7137a 0x21bc468823705ee)) (q (w 0x221c4378a631196 0x128a21ec43d0b3e 0x3012792c62b0aaa 0x2c82602c9db1402) (w 0x7640dd4b218672 0x28d425d85510c56 0x2244c580bb096a 0x4b44ef869f011a)))))) (q (q (q (q (q (w 0xa1c01080cb0ca6 0x20045ab80ff050a 0x8ac0f98829113a 0xb54169805101fa) (w 0x1b644de894313b6 0x1f7c155831d0dae 0x191421e822b10de 0x16b20ddc88705ee)) (q (w 0x10f6297860b151e 0x17aa34fc9b509d1 0x1a4432a4437886e 0x13b42cf88ca8bd7) (w 0x1b260f786c8951f 0x12d464ac5d31929 0x17b46de4f2796ee 0x3ca43648b529e53))) (q (q (w 0x1eec111843d11a6 0x23542cf88cb119e 0x289c36d892f0376 0x1f7c155831d0dba) (w 0x221c40082f510de 0x166c6af88ca887b 0x2d5c09680890b3e 0x3b2455680cb01fa)) (q (w 0x10f446882371e36 0x1b5c4de89431466 0x21bc3ef82ab063a 0x10f6443880105ea) (w 0x182c364c52f119d 0x275c18e86db125e 0x232c2e985ed11a6 0x6ec46a859f0c6e)))) (q (q (q (w 0x10f4443880105ea 0x2cd407e8f269abf 0x28cc49d8f1b155a 0x8dc18e86d71286) (w 0x10f46af88d114c6 0xbd40dd88d510de 0x18da21ec8871002 0x192c4674d5f8bda)) (q (w 0x1b2a21ec43d1e37 0x88c6e04f27846e 0x16844678b351b83 0x221c40084cd0f76) (w 0x6ee21e81bb11aa 0x10f636b89431559 0x19520ddcf1b0375 0x191c75242fd85fa))) (q (q (w 0x3cae10b8bd69e53 0x146428e83750a81 0x3cb610b88ce8a83 0x1ada797cd790e55) (w 0x1954397857b02aa 0x8dc11a864d0cb2 0x1d2411f82d305f6 0x1b5c0af81591286)) (q (w 0x6cc17b872b1e5e 0xf761ee83508af7 0x13c428c851d0a6e 0x196c32a872f0de6) (w 0xa2400d864d0cb2 0x8b411a89bd1252 0x1b5c0d881ab046e 0x1cac7978d7f1da2))))) (q (q (q (q (w 0x58417b864519ee 0x20a4463889d14c6 0x2d0c796855111aa 0x298c79744f190de) (w 0x584531857a9687 0x23340d98f2d1686 0x20a4463889d09e2 0x23540dd885510de)) (q (w 0x56459144f1910e 0x15ee0d581b102be 0x14d255cc1b31571 0x8d4591865b1c92) (w 0x33de0b08d809687 0x23340d98f2d03f1 0x10dc2e04d8189ea 0x1dec27784378b7a))) (q (q (w 0x392632a865d0d2e 0x146a797c4f50ac9 0x16f2364c0230d92 0x1cbc0a084ef0bb2) (w 0x3cce05d82569e63 0x24a45a186c90511 0x1b5c0d881ab137a 0x2274796831b1df2)) (q (w 0x5843248829118e 0x6cc7968ef88d93 0x58432486c91687 0x3cd67968d7e8d93) (w 0x192479a82370d91 0xbd440046c982c2 0x2332364c6c91e6b 0x232c32485971686)))) (q (q (q (w 0x215446989d70d92 0x2d0e443886f0376 0x15f424e83db0735 0x1bec0aa86b70abe) (w 0x2c8c32c865b0e5e 0x1d2411f893b05ae 0xc6c35286d71286 0x3cb411fc235046e)) (q (w 0x5642bd8597119a 0x231c44e8b4302be 0x1b2446586491052 0x6ec42a88d313ae) (w 0x2d121edc88710de 0x3cb418d457d8d92 0x6cc16989430dae 0x275c32483db0afa))) (q (q (w 0x21bc0dd885511a6 0xf6e4438f35110e 0x23322beca6310dd 0x232c11f86a59e5e) (w 0x3be40b0815f02b2 0x21bc41488c7113a 0x14dc37983dc847f 0x2c8c32d85190a3a)) (q (w 0xa246c080d11196 0x6c40d5857b1da2 0x8d44fd84eb047e 0x20a4463889d0456) (w 0x24a44de893710de 0x8d618d86d71276 0x5840d986a51195 0x21bc11a8d7f05a6))))))) (q (q (q (q (q (q (w 0x3c6c18d86d71286 0x221c79a857d0fbe 0x21541ed8f2d09e2 0x6cc5a242358376) (w 0x250c6b982d302c2 0x3cb418c86d7137a 0x3cd4437823710aa 0x221c11a88d114c6)) (q (w 0x14aa0ddc1bb10de 0xa6211ac59709e6 0xafc415423f9886 0x6cc16943db857a) (w 0xb4c055825c87bb 0x9cc600425d85ae 0x9d431a44f19bf6 0x13b42e0453784ee))) (q (q (w 0x15341c4861a8af7 0x36c22beccb30bf2 0x1a960a785f904e2 0x254a35bc2470be9) (w 0x10e42f446c994de 0x1622379c60b0c1e 0xef42c449d798a6 0x162679a8a0c877b)) (q (w 0x255a537c5f91b61 0x2ac42af49578a5e 0xa5a591c4ed175e 0x189a5a1c27104ea) (w 0x38e44c54aa19542 0x6ec08781131b32 0x314e3248f14968b 0x2e226bfc16d174d)))) (q (q (q (w 0x2d5c5154d818886 0x6cc31e831f0dae 0x17dc57f869e9457 0x2d4c3198b579642) (w 0x28aa768c4cd1192 0x215446788cd042e 0x1fc3dd4ef98b32 0xbdc3228a651e2b)) (q (w 0x3cde11187ba9e5f 0x3cdc46a8bd7110d 0x168477c4f39919e 0x1eea77cc2f7166a) (w 0x22c44668ae307fe 0x9b279dc5a10b36 0xacc2f280c70462 0x1a1c35c86530082))) (q (q (w 0xf841ce86f70cd6 0x14cc0b18513078a 0x27c04e85af0a62 0x1fc1ff8f2103fa) (w 0x24dc36d82f70c8a 0x19cc51386d713fe 0x6ac3dd8cb10dba 0x22c44658f2f0362)) (q (w 0x227446685990b2e 0x215424b8829118e 0x32c436e8a271e76 0x1ae426f40419df2) (w 0x10ec1bc83bf1e5e 0x2b8c0d986270b5a 0x2154020857515a2 0x1b744ed8a271e76))))) (q (q (q (q (w 0x231c44e8cb10db2 0x3be424b82f70c8a 0x235479c88cf1e6e 0x192c2c44041910e) (w 0x2992063c887119e 0x9b64588f151e6a 0x31c1cecf37119d 0x233479a8a2a818f)) (q (w 0x2cd42d0859910aa 0x137e79087ba878b 0x232c36e852f144e 0x165c2c4cc531162) (w 0x1796467863d0b32 0x18f42cf85a10b11 0x182c0ad825c8b13 0x1dac49781f909da))) (q (q (w 0x1b5c36d89371286 0x18cc17785d3063e 0x1b242b985790c72 0x231c2ce88cb0a5e) (w 0x6cc31e81bb04fa 0xf14266858910aa 0x31c2f288cd119e 0x6cc13688870082)) (q (w 0x1794466858910aa 0x221c06388cf0c7a 0x289c58a81f884db 0x1b5c36e89370ed6) (w 0x2dda2c4c1b3063e 0x3cd42c445e596ae 0x215446588cd0ae6 0x16842ce85991da2)))) (q (q (q (w 0x2a3c1f44589899a 0xf6a1f4c8d1168a 0xf6e2f68ee91496 0xfa62cd83e91199) (w 0x31f41fb838d07c1 0x2bfc2898bc509d2 0x23342cb8c7f1196 0x215478a896d03fa)) (q (w 0x137c29683db07d2 0x27fc3a48a33144e 0xc7c36b86dd126e 0x234c2c488b11e6a) (w 0x233c1e284cd04da 0x1040dd88871192 0x1061ce80c70c7a 0x31e0d98d4f12d9))) (q (q (w 0x204a136cea90db9 0x7ea1cec80f0baa 0x7ac18a43c580fe 0xb9c41b82ec87b7) (w 0xc94194846487c3 0x137e10f832087d3 0xc243ff45898552 0x19ae1a48a828ca7)) (q (w 0x1a1e2e385c90349 0x186a364c5470c39 0x33ac3eb48379b0e 0x85c5064a2b94e2) (w 0x1b3600986cc951f 0x50258ac5ed0f5d 0xc7c15c82b5060a 0x339a5a2c21712c6)))))) (q (q (q (q (q (w 0x10341724b578682 0x1a8647a86a0881b 0x314e10a807f14c9 0x33ae3e582ad0f65) (w 0x353e40683091229 0x229a754c2170c9d 0x3b46194889f1076 0x38460b08e110c61)) (q (w 0x1ffa77cc22b0d95 0x182278ac8b3020e 0xa72797c5050a02 0x7f419081570542) (w 0x3cde09e8f229e6b 0x3ce618e89631a9d 0x2e860098e911741 0x3bbe00780151ddd))) (q (q (w 0x3cee40883091235 0x243279ec5f70c35 0xbd43d54a7794ee 0x3d061bc8cc69e7f) (w 0x3d0e3248217179d 0x186a547c64b151d 0x1c6c24f4eb79d6e 0x13dc0bc813c8e37)) (q (w 0x391e0b08e469e8b 0x22f27a3c3490a39 0x23027a4c8bb0aea 0x3d364368f4b855a) (w 0x39d668582ad1ce9 0x4c00780150ddd 0x3c00a86ea9e9f 0x227c4cf4f518026)))) (q (q (q (w 0x267a7a9c8d7105a 0x3d5641e88ef1152 0x2e4a2e2c5c50c31 0x584720479b8f36) (w 0x2424752890c9eaf 0x3a9444b4f5991fe 0x22ea7adc88f1126 0x24227aec88512da)) (q (w 0x50a7afc8930366 0x23c47a84f618756 0x3d8e1a489009ea3 0xd62777c7c11ddd) (w 0x1fc3de4f658766 0x8640fe4f679166 0x3da646f87bd1ece 0x18aa7b5cf491185))) (q (q (w 0x18a27b6c8c31e92 0x3dbe46a88d31cf6 0x2b727b8c7f513f5 0x3dce14e8475006e) (w 0x1e822e2c51f0b89 0x2e044884f759a1a 0x6cc4874f77922a 0x5e44f74f799132)) (q (w 0xdc6b04f7b994a 0x244a7bec703194a 0xd842394f779eee 0x1fd40078b189eff) (w 0x4c0078e929f03 0x27945e985ca9d27 0x17b46fd4f838bda 0x17ec2c78d809f0b))))) (q (q (q (q (w 0x17ea6c0c6370c72 0x26aa73fc92d1cfe 0x28824aac21912aa 0x2e9a7c3c29d006e) (w 0x115a727cbe71c9e 0x3e2648889091d32 0x2ec26f4c5751bd1 0x201c7a74f8b8aea)) (q (w 0x3e36005811a9e9f 0x237a7c7c3a91c35 0x7cc2d14f9195a2 0x386c0bc8da49f27) (w 0x44c50e8d289f2b 0x17242954f97884a 0x24c5cd89ee9f33 0x184049405d80ba))) (q (q (w 0x3dec66e8a229737 0x288e0728471194e 0x329e3e5807f1181 0x38d2776ceed0f91) (w 0x14246644e358792 0x18c626e86309993 0x3c826e5c4db1b95 0xaf47364f218c96)) (q (w 0x3a0e0598e829cdb 0x37f24b1c64b12c5 0x134c5c24dfd8c8e 0x32f619b8cbc970b) (w 0x14fa729c2751ca5 0x10fc609453f8a02 0x33060988cc09827 0x16126e9c10d1ba5)))) (q (q (q (w 0x4d46e445858a06 0x3b8e12a8ee29b93 0x254a4ebc50313ad 0x136478249538c96) (w 0x30065128c009e0b 0x13c23cbc4ed0f2d 0x192c5a244f1944a 0x32363258c8c968b)) (q (w 0x2e12703c4db1c0d 0xe0c65e4b858be6 0x37262828dc8997b 0x38a25dec2f71779) (w 0x19245e744d989b2 0x25ee321897a979f 0x367a0e5c58b0395 0x3847304e2980c2))) (q (q (w 0x22e455f89389cc3 0x3e244804f7b917a 0xce46454f899226 0x322e51a84310882) (w 0xc944558ce71139 0x233c74c8b0a9f37 0x5127cec7eb1226 0x37447154f9f821a)) (q (w 0x37460728129022a 0x313662680311a69 0x1ea269ac1570529 0x13342744fa18902) (w 0x1ed41ff88849f47 0x3e9e27684d89f4b 0xebe5818599075d 0x39927d4c1071025)))))))) (q (q (q (q (q (q (q (w 0x236a7d5ccd11702 0x3eb62318ce50692 0x18c27d7c5751bf9 0x329c4608fb187fe) (w 0x257a7d9c7cb120a 0x399c5a1495f87fe 0xfa61f4889c9f6b 0x3ede404810711b5)) (q (w 0x24ce6fe89331271 0x24ca7dcc24f0275 0x1faa7ddc5750baa 0x3eac7374fbd8902) (w 0x12043f34fab99a2 0x12047dd4fbf9196 0x226444a8893111e 0x221e44887d9110e))) (q (q (w 0x1b8a7bbcfab1eed 0x3cc3044fab8806 0x19dc497809f0c16 0xffc4d587690ec6) (w 0x3f0607282989f77 0x318c21d85dd133d 0x3f0e17f8cfb0c4e 0x12d27d5c4011f55)) (q (w 0x2be45ef4fc5884a 0x35fa7e3c42515d2 0x2adc1bb4d7f8296 0x257e10c895e86ef) (w 0xa7a7e4c4250961 0xcfa7ccce0f1f32 0x16744604c6598ca 0x3f3626188b29f97)))) (q (q (q (w 0x1a327e7c3ed09d1 0x37c4f64fd18186 0x3f4e15d8bfa93db 0x3f561d48113096d) (w 0x93c06d8dd30529 0x326c1028b96852b 0x13ec6de8e851c6e 0x2524599420584a2)) (q (w 0xea42d14dd384a2 0x37c58c4fd78756 0x27d43754fd9849e 0x229c55b4fdb852a) (w 0x3a1470d4fdd9072 0x2ec6524fdf827a 0x25245cc4fe1853e 0x18bc25b4949849e))) (q (q (w 0x13dc0338ba31e46 0x3f8e5d582e705da 0x3f96174830d1741 0x2e827f1c2511fc5) (w 0x3f8a5d0cfe50382 0xbbc5324fe38022 0x3f9617682e70352 0xba4173824f0271)) (q (w 0x3fa61288f229fcf 0xc7a7f5c10d0ddd 0x4343754d799af2 0xaec3f64fed8222) (w 0x43c6cc89ee9fdf 0x9a418386f29fe3 0xa84305831d0642 0x13fc652829d0b66))))) (q (q (q (q (w 0x248c50c8bf102ae 0x24a449782698a5e 0x1da43af87630dc2 0x71c12782ec860f) (w 0x4ec09c82ec8ec7 0x50c0a382c69fe7 0x2244ba4ff59c36 0x3fe606d89de9fef)) (q (w 0x1be2493c253124d 0x22fa7fdc10d0222 0x25e41624ffd8692 0xcd421f8e5492f3) (w 0x10442bd4e558866 0x1d8c0e38df48af7 0x118c7fe89028ec7 0x395456e4df599ca))) (q (q (w 0x137e15c84de9cab 0x2a4e49d86d71525 0x3f9c03380111b3d 0x30c47f34ffd957a) (w 0x441d58d9e9863 0x3ffe09d8c689fcf 0x34425f9c0bb17e5 0x394238427384e6)) (q (w 0x4006030812c9a23 0x356a7f8c1131fe1 0x113c7f84d5b9252 0x2dc05c85d09fe3) (w 0x40162768e7ca007 0x25d269ac2a11a69 0x401e7fe8abd00be 0x1b4418e895105a9)))) (q (q (q (w 0x123465546df8dbe 0x22126d6cdad2013 0x402e26e87ff14a2 0xa8414f80410456) (w 0x16747ca80e1201b 0x5e48048dad022a 0x36b607e800d0016 0x1642804ce4d0c35)) (q (w 0x101c27445918622 0x3c2c884cd16e6 0x74457f9009057a 0x32940b8800b0b32) (w 0x3840478225001a 0x197c44641d18b42 0x23b4187863511fa 0x216c47888e9100e))) (q (q (w 0x54c28681510a16 0x3f45648b2103a2 0x7462cc85a11b5a 0x211c25789b515dd) (w 0x166427b85d1053e 0x18f452745919b5a 0x282c2668d5e8cbf 0x47a527c65f05de)) (q (w 0x11dc13580fb0132 0x186430b8cc70542 0x10ec2e9852d0a62 0x189c2d68ae3077e) (w 0x276c33c8a2715a2 0x1b6436d86dd0d02 0x18f41848575063e 0x292c73940998c02)))))) (q (q (q (q (q (w 0x39ce2f684cd04d7 0x13dc2e6850d0b21 0x22622c8cdad0b32 0x1fec3ec87b50132) (w 0x224c441888f1122 0x39cc2c8822b149e 0x7442d98bf51592 0x3f4070859909ee)) (q (w 0x2d4204cc5a11b5a 0x50401e81930a66 0x6ac14c86590542 0x8ac119823b0362) (w 0xc7c32f8d790db6 0x22fc3dc82f5042a 0x22e43ff8885104a 0x13743ee88b51136))) (q (q (w 0x18f4652804102ae 0x36b407e8019001a 0x74604c8b4f01c2 0x12bc2e98a870ae1) (w 0x8ce31e85d10b9a 0x116c03983b714ad 0x158428e81f108a6 0x2d2c112823309d6)) (q (w 0x6cc0d883111186 0x3b943ee8e730352 0x5c415082bd05ae 0x250c49489db02ae) (w 0x1b6433d829f0532 0x354436f822b0dae 0xbd43dc8ac9149e 0x22e43ff8885104a)))) (q (q (q (w 0x10426e88b51136 0x2c31e8b4f03a2 0x2640708dad01fa 0x137452788848363) (w 0x8ac5a880410446 0x2d340ba8ca5053e 0x3404c80e10362 0x2a840fa409981fa)) (q (w 0xc7c36c86dd13b6 0x85c31e83090aea 0x2620e8c4ed0363 0x2fac7004099822a) (w 0x32920fac33f191e 0xb7414f4233801a 0xd7478181f50466 0x3a9c239841b006e))) (q (q (w 0x264073848d08e2 0x38d41ac40999b5a 0x2f144da84e9134a 0x184c5488aee8467) (w 0x369211dc299053e 0x18e4309858f1d5e 0x2bfc11d82dd0c6e 0x235411984e709c6)) (q (w 0x16845648b65184a 0x200446289b91b5a 0x23c0208599119a 0x25c59a800b15ae) (w 0x110c5f142338132 0xd746038b330866 0x11c42398f03006e 0x26411980e7091a))))) (q (q (q (q (w 0x33ea04cc00d1b5a 0x7c42b985631b46 0x3d7459d8073044a 0x29b449b89db0352) (w 0x230c36b86d905ea 0xb143ff88850622 0x39cc007822b042a 0x2d3c59e8b4d09ba)) (q (w 0xaf415f8ca5053e 0x23404780410542 0x4b403a8e57005e 0x34005863d01c2) (w 0x8ac1ee42338132 0x55c36b829f1286 0x6cc31e8d79063e 0x158e1cf8afe88b7))) (q (q (w 0x12da2c8ce9b096d 0x176c7634a4f95ee 0x13a40ad84bb0c52 0x226c45f88c31172) (w 0x16b47908371197a 0x2bfc70f852d0a9a 0x2cf431e8b3b16a2 0x322a543c12f169a)) (q (w 0x2a1a548c00d0016 0xbbc1868a910b2e 0x289c0fd81a9157a 0x1b6436e893713b6) (w 0x3c1908a2f0dae 0x2d3c5648b3d169a 0xa8415e82bf1666 0x395c017808d011e)))) (q (q (q (w 0x18f4070812d00ea 0x2a8a119c2330132 0x106c1ae833f014a 0x123423884731e06) (w 0x8ce04c823301ce 0x2c59a808f1b41 0x2a1e11980970132 0x123423980311b41)) (q (w 0x8cc04b8a8701ce 0x1f7204cc00b0132 0x2d441118233836a 0x137446084dd1172) (w 0x2a1e5a680990082 0x3e52548d00b0081 0x3f45438179201a 0x2a1e070800d0016))) (q (q (w 0x2ddc32c8ec31185 0x14407f81ab0302 0x29b4163830f0ba6 0x91c10a89bf1522) (w 0x2d3c24082f50456 0x1ffc150829f194a 0xbc04687dd1602 0x2a1c09680751cae)) (q (w 0x22d444d8885104a 0x3402084dd1182 0x2d3407080990032 0x29b617a845a8357) (w 0x12d4543cc130861 0x2af418a84cd1543 0x1b5c49b81fb0352 0x2ccc5a782c5042a))))))) (q (q (q (q (q (q (w 0x2341508a491602 0x4b403a8e57005e 0x3431e81ab022a 0x6ae5a680e10132) (w 0x2422539ca731aa1 0x243447f87e9036a 0x20340da87ce9547 0x116c50882f51022)) (q (w 0x223c0da87d895af 0x2a8c56b88971126 0x4540208ac915af 0x6d44304af7825a) (w 0x219442e87d51592 0x10404c859915ee 0x6ac047812d022a 0x6ac2d0859d01c2))) (q (q (w 0x246c0da87f08357 0x13b43b586d695ef 0x204448b82f51aa2 0x6cc539476b8c7a) (w 0x11442298d2294e7 0x368e7428eac88a3 0x18e46d28b01061d 0x2be420985ff14f2)) (q (w 0x287457584870916 0x3a9c6a0812316fe 0x6ac04c800b084a 0x11cc20d8c769a83) (w 0xfd26d6caf917aa 0x11cc4ba84e7095e 0x39c1b18afb011e 0x4544ba44af8356)))) (q (q (q (w 0x340ba808d194a 0x12bc2d18e8581ce 0x350627b8d410356 0x203a74dc30919d1) (w 0x204a761c89514a2 0x297c763c89914a2 0x1daa52fc63d1d86 0x243453b8865042a)) (q (w 0x1dae3e58897120a 0x24647768a670f91 0x1fea761c8951216 0x28546744ee58612) (w 0xa72804c86310ce 0x1094279852b1c1e 0x5e461a8cab06ca 0x35060d580e71a82))) (q (q (w 0x10945748a1d1b59 0xa84177831a9c1f 0x6a4652829d157a 0x1abc0fe81fb02ae) (w 0x1fc79087690dc2 0x23c43e088b70a5e 0x18f447c885b11d2 0x2b242578099001a)) (q (w 0x39c6a08e0f1d0a 0x282c32f500b8356 0x1f6415d8a5e8cbf 0x37aa52fc65f112e) (w 0x3dec30681fd00fe 0x24bc36b89372012 0x2b2431e83210db6 0x219403f8a2e9ef7))))) (q (q (q (q (w 0xa847bd87cb1182 0x11dc52f822b0532 0x3df4652847302ae 0x312407e81150816) (w 0xccc19c8b3b15d2 0x3a14564900b1b5a 0x383c04c800d095e 0x165c0d580e71a82)) (q (w 0x321430741ab9a82 0x1b6c494892f0a2e 0x24d420084030dae 0x18f42978223181e) (w 0x13b45b284af8576 0x13dc35e8fe911a2 0x234c4d48019001a 0x2d6c3dd88c70132))) (q (q (w 0x36846038599119a 0x25c0058b35011e 0x6ac59a859d0356 0x11cc20e8c769353) (w 0x3e0252fcaf917aa 0x2ccc58085f502e2 0x301c75682511b46 0x26404785a112ea)) (q (w 0x31de4d480e70356 0x6ac603cc0712e9 0x136c45c4c859352 0x2ccc6034d4191b6) (w 0x31dc2d18175011a 0x13dc4d480e70356 0x354c2198afa980f 0x39c2d18c77801a)))) (q (q (q (w 0x31326a9c1ab1352 0x36dc0074c4d801a 0x3764580824305c2 0x25d46428d531cd6) (w 0x340058c07189a 0x26a407381ab0132 0x31dc5d18c84980f 0x301c2868b1d011e)) (q (w 0x26a407381ab09ee 0xccc2c58bdc980f 0x237c26d88bc9aa7 0x2fec01b8d8e9b5b) (w 0x32145978b330576 0x26459389a901ce 0x11dc5fd4d8f8356 0x395c01882a108e6))) (q (q (w 0x2c9c199817d1b1e 0x297c2cc8dad0132 0x363e0d589a901ce 0x5d40468b331909) (w 0x6ac2cc8d411b1e 0x363e60389a901ce 0x6ac6c785991639 0xce42194d8f980e)) (q (w 0x11dc2b98bd5075e 0x24bc5138acf1bfa 0xb8419086db0dba 0x369414f8ac90542) (w 0x25d46428dd10b36 0x31345938d411b5a 0x18f46038d8f18ee 0x6ac04c800d0016)))))) (q (q (q (q (q (w 0x1ef204cc9a901ce 0x136c58b4c0789b6 0x3e647ca4b17957e 0xd940bc80e70016) (w 0x6ac65584870866 0x26a404c8c35001a 0xea404583f48133 0xb1c24a814306fe)) (q (w 0x1c320d5c2770c26 0x18f4375899d18ae 0xf7650583dc86ff 0x4924d4ce3d0ff5) (w 0x196c13086ed00de 0x1ec0ad80ff0d62 0x25b41ee81f905ae 0x21244878a0b1ef2))) (q (q (w 0x219c40988fb115e 0x282c51d89070f9a 0x104230847b1352 0x1b5c4e58943126e) (w 0x18f419086d90d02 0x4940e08b40824b 0xdfc024801303a6 0xafc1b886d913b6)) (q (w 0x1c5c19f83410642 0x12a476783f51592 0x4ac25d84cd0996 0x9dc0d584e9024e) (w 0x26413e863d0542 0x26d406d80cb0b66 0x102c2e685d3108e 0x17fa092c4f70ba2)))) (q (q (q (w 0x12dc26684e313ba 0x2f9c710814b0292 0x26409282971f1e 0x13dc2e6884701b6) (w 0x32e44c383dc824b 0x56e3e5891b112e 0x1204190870f08c1 0x21920d5c63d0576)) (q (w 0xd0455181ab02b6 0x3b3c27183f50c36 0x26d420585c7099a 0x2dd425c84b71592) (w 0x10408983a90116 0x8ac128813b051e 0x32c27b8099024a 0x2b141fa412581b6))) (q (q (w 0xdb408983a90116 0x4920adc3371066 0x26406d815b0b42 0x56e0898bba824b) (w 0x56c04c813b1631 0x13dc49381250b42 0x366426e8826824b 0x3d2431341ab8132)) (q (w 0x2fd473989db1186 0xbd46a888c10db2 0x1f743ff8885036a 0x18f402084dd1172) (w 0x2d4427b8b4d0446 0x7141764261824a 0x17342e9826106db 0x249c0d581130b46))))) (q (q (q (q (w 0x2bfa1bfc12509ee 0x230430d84e30e3a 0x174c45c87dd036a 0xa3c020826109ba) (w 0x2d34111837f04a2 0x13dc49381ab0226 0x9860928b51167a 0x27ca1bfc1250b45)) (q (w 0x9841bf8b3f0226 0x26427b8927024a 0x2e42130c599024b 0xa3c52b85cd08a6) (w 0x185c30d852d0542 0x18a431585d30afe 0x2bfc49489db0cf2 0x230436b86d90db6))) (q (q (w 0x1ffc0da8a0b1962 0x209445c88851186 0x88c26e88b51136 0x12ec2668ecf0082) (w 0x2cec25b8bab169a 0x6ac02483ab0226 0x2cf431e80cb01b6 0xdfe2cd8b188357)) (q (w 0x33ea1eec09904a6 0x1ffc2b98cb11326 0x13742b888851186 0x12ec26680410b92) (w 0x2eac02f891f1632 0x4b44f984b9096e 0xf7459f83ab0226 0x4941308b510356)))) (q (q (q (w 0xcfa092c0990c7a 0x132c26487a11c5a 0xa3c7c784b1099a 0x17444938a1d0132) (w 0x132c50341ab884a 0x2640d58ad90276 0x10942e88927143a 0x6ac0728adc8357)) (q (w 0x34420d5c4250132 0x6ac27b8ae915f2 0x4960928425143a 0x13dc06d8fe90081) (w 0x6ae04b8b350b32 0x2642d08dd30081 0x6ae04b8b350356 0x303a130c54717c1))) (q (q (w 0x6aa1eec52f0576 0xf72229c12501ca 0x269427443dd8c7a 0x1ac624387168bff) (w 0x1c3e12984290ba1 0x26940a8830f1b61 0x224461288988e2f 0x197c44988890ff6)) (q (w 0x91c2e384e90e2e 0x2c6456484670456 0x2b7c2d0859907ea 0x25d403280fd1c56) (w 0x6ac38789ef0116 0x197e2298099024a 0x13942738fcf08e5 0x243453688108e2f))))))))) (q (q (q (q (q (q (q (q (w 0xaec09f4847912e 0x1f9c47f888f1422 0x20324c3c835114a 0x24cc449890914da) (w 0xf542b98847130e 0x174c23b848d09c6 0x28742e5847115b2 0x166432f817d1592)) (q (w 0x19402c87170b42 0x27bc04589751c56 0x26413e863d0e1e 0x6ac2298adf0b66) (w 0x1ac42e7465f824a 0x94c2148ccb1846 0x1c5e2cc84f68d63 0x3cfc3da465f8cbe))) (q (q (w 0x27d4423c31d126a 0x1b84499c63d0b46 0x2cbc15d8acf0f12 0x350423b848d164e) (w 0x2b7421489ef1b5a 0x197c04c84530356 0x36dc1634789824a 0x24a450c8157053a)) (q (w 0x2c9c15d89330dae 0x37e46c880630d6e 0x168c767808913e6 0x10746d68d4109d2) (w 0xd0456e842913de 0x11cc1b58d7d0666 0x6ac04c865f0f12 0x5f23c4c453024a)))) (q (q (q (w 0x12342458b271fa6 0x2c0414e493388ee 0x18d450c830f02ae 0x37f436b85731252) (w 0x2c9c15d83070642 0xccc6be861f1b22 0x13a41a0836b1bf2 0x2cbc564893308e6)) (q (w 0x374c58c82470b8e 0x36b46a0863d0b36 0x6ac56e8429083a 0x49432f809908a6) (w 0x139c23942478f12 0x6ac123897d06d6 0x49432f809908a6 0x13dc2e4837e848f))) (q (q (w 0x114c0d58add048e 0x496092865f0132 0x2d7a0d5c24f18d1 0x4646cf4247956a) (w 0x16846b0437f8022 0x17266ce84b888a7 0x197e1ee8477176d 0x107e56f841f15b1)) (q (w 0x12c420d84690d3d 0x89e11384b08f13 0x114a499c5a10e05 0xea43c484b70232) (w 0x13344e380110132 0x53c0f78d808f13 0x2e2420d8c270b2a 0x10c1c54987899a))))) (q (q (q (q (w 0x3c0a2a5c54b13bb 0xe942584a07891a 0x2b162058d6494db 0x37aa56cc48b18a9) (w 0xaec1ee860b0446 0x17fa5c8c52f0c7a 0x2dda5d5cbc5136a 0x2d240a781ef125a)) (q (w 0xe9c2ca4bf5899a 0x2c842668b4917ea 0x33140938ad6874f 0x18f42d08a4f1592) (w 0xe9c02084e9136a 0x2b5e26689c7024a 0x293e2668115149d 0x2b5a211c10f0845))) (q (q (w 0x166409283a7149e 0x36841f789ee949f 0x113c0728ff10f12 0x293c1f7c1250132) (w 0x13a41f58c7c8f13 0x2c843c48aff178a 0x13344e3812507de 0xce41e58c7c87df)) (q (w 0x17240898b3e8f13 0x8cc45c4a4f95ce 0x1d8c111804109ba 0x43c3478093169a) (w 0x1e242ca83ab167e 0x293c5a88b4917ea 0x26409284cd07de 0x10426e87dc95af)))) (q (q (q (w 0x24c49a87630576 0x1da4087868f0dc2 0x15cc1d585af167e 0x300c1118c27192e) (w 0x13a41fb83c7169a 0x293c5a8863d15ae 0x26409284cd07de 0x2b5e26e88c08ec7)) (q (w 0xfbc3b18bf591a6 0x109c03089ee8ec7 0x3fc456e812d096e 0x2fcc51a4c3581ca) (w 0x18cc59f8613021e 0x2bfc63f83cb074a 0x2642668a4f138e 0x24c06d8af4989b))) (q (q (w 0xeac2cd8af5967e 0x13a45e283c7192e 0x30d45278763189a 0x49404c84cd07de) (w 0x1d8e04c8ff487df 0x1d8c08789330969 0x6cc53247639faa 0x13b4228896a986b)) (q (w 0x17542ba86250a5e 0x1be438686e70dd2 0x18f44ce86eb1316 0x25ae3818d5688a3) (w 0x221c8048a0b1869 0x221e31e84810576 0x204444b83091365 0x2a8c443891b10ca)))))) (q (q (q (q (q (w 0x2b2439680411b26 0x3fe409680751d9e 0xfbc2cc80db021e 0x221e3b184bb024a) (w 0x26ce08983a90b91 0x166404c888708a2 0x1d8c25d812507de 0x27b42718cd488a3)) (q (w 0x277c09689ef0e06 0x11440728ff102b6 0x49455044518132 0x2642288b3f0226) (w 0x221e1998c0c8ec7 0x137445c82331181 0x14bc73d8fba8467 0x232c46988b10fbe))) (q (q (w 0x1d45a682230466 0x18f406d810f025a 0x11445a883ef024a 0x10418a8ffc981b) (w 0x152c119814b0292 0x49427184e50446 0x2d345a8836f07de 0x1324265833f0226)) (q (w 0x2646068b3f0ec6 0x39a23b1c451167a 0x401c69581491602 0x3fd47fb8d611632) (w 0x3947f88add084e 0x49404c84510ec6 0x6c47a7445187de 0x5140a381431436)))) (q (q (q (w 0x20cc59085a115fe 0x166438686e909da 0x2644ce86eb0dce 0x3f5422883ef024a) (w 0x3c2408a881e8363 0x1e3c1c687490b92 0x286c1848ad10d82 0x166438685750b42)) (q (w 0x1b9c37486ef09da 0x16644ce86eb0e1a 0x6c44d986ef8976 0x6c61f781250132) (w 0x43c7fc896b0259 0x27ba0d8c1b101b6 0x394246815b13da 0x6c622880990362))) (q (q (w 0x13b47a483090d81 0x22e445f88c30ffe 0x20045f488d48d83 0x2d2c36084dd07fe) (w 0x172425d838d0756 0x17260898b51096a 0x1722360ccbd0811 0x389457f8e1f0a5a)) (q (w 0x2cfc0898b4d150e 0x2e647f045c9967a 0x24c2cd8209146a 0x4406d810f025a) (w 0xfbc09280990b92 0xdaa2e4c1b108a2 0x3c0c239841b1942 0x1724072848d15ba))))) (q (q (q (q (w 0x2641f784510362 0x197c7e941b1824a 0xfbe2d08b59042e 0x11460b1807b13f9) (w 0x17ec6d884af05de 0x85c0a581490f76 0x2d6426981111742 0x18f42d083ef0082)) (q (w 0x231c5b289b907ae 0x23442cc88cd09da 0x2d6c46986bd024a 0x1e5a1f7c1b1012e) (w 0x1af42d08b591b4e 0x233409288d116ca 0x266c04b88d30b32 0x160a1f7c1b107de))) (q (q (w 0x160e57f849309ce 0x2e842c182611755 0x3cb44008c2511aa 0x16840208b590222) (w 0x2d9446289b90132 0x25c0458599119a 0x2522130c3ef0362 0x262c020810d1ff2)) (q (w 0x25c1308d990132 0x2dc4ba42618362 0x168423a8b1907e6 0xfbe07280991266) (w 0x241c4818a1119d1 0x2641f789ee87e7 0x323a1f7c26101ca 0x38ac22945838886)))) (q (q (q (w 0x3941f780110116 0x986092809904c2 0x2b3a1f7c63d108d 0x24a4297851b18c2) (w 0x114e36d892f0dae 0x2e414f820912e9 0x2b7472a80bb0e06 0x6c41308b3501ca)) (q (w 0x1c72092c099024a 0x98657a81b18226 0x2efa2e4c309137d 0x23043ee87ff0baa) (w 0x10426e88bf1186 0x1042408ad68cbf 0x37c69e465f8cbe 0x221426d88888e3b))) (q (q (w 0x239426d88c28ec7 0x22142618cfa8f2f 0x492419c8b30ffe 0x85c4d748478b3a) (w 0x16cc550493392c6 0x116c09f80db024e 0x230444282bb05ea 0x226c41287dd0ffe)) (q (w 0x9f431e804109ba 0x2d341118b350a1e 0x2d2c2cf8b4f16a2 0x2a1a22dc1250b2e) (w 0x221c1d880671682 0x12d425b8c13107e 0x167c2cb845b022a 0x98222dcb35024a))))))) (q (q (q (q (q (q (w 0x2cd409280990b3e 0x13a422d8aff04c3 0x2ef2443c847167a 0x221446182bb1e92) (w 0x25ae02084dd1182 0x70418a8b671f69 0x9445298b4105ce 0x26ce08a85970b3e)) (q (w 0x18f47b784dd1ed9 0x265459a84cd0976 0x4544d98ffd05de 0x165c5a7821712d6) (w 0x49404c863d0b3e 0x2cd426684bb16a2 0x25ae44388471d9e 0x20943ff82f5027d))) (q (q (w 0x2d3c26e89a91136 0x174c1508ac91696 0x165c2cf89b30082 0x2c2430b861d0b66) (w 0xcfc4b584930a86 0x12ec26684cb0992 0x143c13e863d110e 0x211c59e8b35024a)) (q (w 0x1bdc0aa8054827f 0x131c7d586b90e5e 0x276c5138f6d15c6 0x1b7429c85df0e92) (w 0x25fc4df86d70db2 0xc24111893519d2 0x1ffc5a682bb0902 0x2cd424b863d0fba)))) (q (q (q (w 0x2d2c44d88b516a2 0x15626e88c31e92 0x2e220aac4271549 0x3b9418f46b994da) (w 0x2e6c25b46f79962 0x3fc44ba872f8b3e 0x2640928847027e 0x54c0a682c6910f)) (q (w 0xd6c294833f053a 0x132c26484e308e6 0x4fc09280e5110e 0x150c48e8cac910f) (w 0x132c264833f06b6 0x12347818be5099a 0x221e09f8125110e 0x94403a805d1fc9))) (q (q (w 0x49404c863d1c56 0x394c187405d81ca 0x25ae31986370b1e 0x136c2c981d31ea5) (w 0x18402b8f5d07aa 0x3d4a4bfc3b700ea 0x164c41981d309b6 0x19402c83d50ae6)) (q (w 0x1784594897f12ea 0x25ac3cb86b10bbe 0x39404c817d00ba 0x2c7457c83b70916) (w 0x276c36b89370b2e 0x14ec30685d30db2 0x1b6c497860f0a72 0x4942cf8ac90642))))) (q (q (q (q (w 0x2cbc15d84770c7a 0x2f945938dad09d2 0x1764238887027e 0x1ac637181ad0281) (w 0x1ef24bfc89b1176 0x7ea4cac4db07fe 0x2654412885312fe 0x1d474b85d70bb2)) (q (w 0x25ac2b98e2b0b5e 0x14e402e8b171692 0x183c79785d30a76 0x24dc4978a270c1a) (w 0xc8436b86db0dba 0x18f42cf85971592 0x11dc0728dad0132 0x2c740928af9076e))) (q (q (w 0x2c9c2748b2f0576 0x211c443813f17ca 0x175c2ec897e80bb 0x3da4776813109b6) (w 0x3cbc30681fd03f2 0x18f430785390a76 0x136c42b496b9b5a 0x301c3dc485390a6)) (q (w 0x20ce7a488329367 0xffc46e87651111 0x288a419c83309b6 0x3942388011107e) (w 0x286e6dd829e93fb 0x38ac128811113d1 0x36b431e883293d3 0x286a511c9931067)))) (q (q (q (w 0x10cc4ba80110176 0x138c2388b8d0882 0x221c07281250132 0x286e02e813f108e) (w 0xa843cc86e107dd 0x14a44f4829d1066 0x2ca44d985971b5a 0x1e5c04c8a1b1996)) (q (w 0x138c239835b134a 0x2c74092813f01ca 0x176423888700ba 0x4fe3ff84db1005) (w 0x2d22419cb8b0f55 0x211e2468af9079e 0x26d457c841d1821 0x12da443c50f1aea))) (q (q (w 0x13944f689ef00c2 0x2647f8897509ce 0x17250dc0e500ba 0x300c2194a5389ce) (w 0x1742cf859713fa 0x39450d8a5308e2 0xd8458249fd824a 0x3944fe84051aea)) (q (w 0x27f602e81250a1e 0xf1c6018597192d 0x1740928099149e 0x17427289fd166a) (w 0x3f124fec1250b3a 0xa440964a1b9fe2 0x44c2e1872f0a56 0xdf475a8b3f0c2e)))))) (q (q (q (q (q (w 0x2e24204842b070a 0x139c2cb845b04c2 0x17409280991436 0x167402e84e513fa) (w 0x288c3cb4261824a 0x38741508bdd0642 0x14a4111829f053a 0xcfc5f589b30b2e)) (q (w 0x11c44f7841d13d2 0x36b40728ccb12fa 0x18f458e8b3514a6 0x9844fe805d0132) (w 0x176092859d024a 0x14aa04cc63d19ad 0x28e4313412582ae 0x30b45c442618c7a))) (q (q (w 0x309c5f5898688b7 0xb640d48b02930f 0x25f216cc3c717d6 0x29a419f87750a2a) (w 0xb662ea823705b2 0x34ca28ac39f15f1 0x21da4fec2ad02c2 0x17443d87d707ba)) (q (w 0x288e1d4837e9437 0x2c6a51cc223181d 0x11ba527c6630886 0xfb61f68b5f0886) (w 0x12345f2822708b5 0x23e419f4a53884a 0x2132536c48d0916 0x1fe443b887903a2)))) (q (q (q (w 0x21ec440887d10fe 0x33bc19f41d180ba 0x2a862128a1d15f2 0x2692552c4a907e9) (w 0x18f45264ad786aa 0x2bd67518662949b 0x2412533ca6710d1 0x299c42643f387e6)) (q (w 0x17444088790f66 0x21b43d9884d00fe 0x3a745df4a6780ba 0x220443f87f90fae) (w 0x3a6c4834b0580ba 0x1b9a590c9031012 0x1c34374899d1452 0xe341d286eb0df2))) (q (q (w 0x21a41ff87648df3 0x220443688790f66 0x353c4df4a2990f6 0x1fc4af4b3f9d32) (w 0x175411b889892bf 0x18f4804860d1d86 0x257c4894b6794ce 0x24343e58865112e)) (q (w 0x3b1a4afc8c11236 0x18345b38ec30baa 0x1b6c497895f2012 0x4545338a710642) (w 0x299e564863d01fa 0xb9c497860f12bd 0xc8418a82590db6 0x153c538814b0292))))) (q (q (q (q (w 0xbc2958b050a5a 0x4b421384670e5e 0x168c5648a6715e6 0x13cc23b805d0c7a) (w 0x2b3c49883ee805f 0x2a5c44b454f967e 0x24c648b88110e5f 0x28a453883f30a9e)) (q (w 0x257e02e80fd022a 0x12dc213808d0df1 0x167c4af8af3025a 0x1112017c477005e) (w 0x31a37cc469024e 0x2134434807f05ea 0x21b43fc88790f66 0x35cc7d285ae92bf))) (q (q (w 0x7f40fc8eed1ebe 0x35cc4274a678c7a 0x244a427ca6710c6 0x14ac296860f0b5a) (w 0x24bc513884f02ae 0x1b6c36e8937137a 0x257c53883210dae 0x17431e85a31592)) (q (w 0xffc1ee484f89e6 0x1ecc3eb895f8446 0x21ec436887f10ee 0x2a5c4494a6780ba) (w 0x223a582c911101a 0x2d9e4818809152e 0x24bc5b38acf1261 0x29c458283ef0db6)))) (q (q (q (w 0x454427859f14ce 0x29e425b846701fa 0xbc55585730796 0x121c23b8af90df2) (w 0x18344e38e88805f 0x39d449a86db125e 0x54447888f90f82 0x18f40178153029a)) (q (w 0x34e2017c47700ba 0x45408784751b06 0x109450e84450df2 0x1722017c05d005e) (w 0x2212222c797162e 0x2d740fd46f9952e 0x176445988bb12fe 0x3a5c4ca812f0bae))) (q (q (w 0x214c17785af12d6 0x2aac2cf86370ae6 0x350429d85390ba6 0x2b3c307860d1e5e) (w 0x1d24340892f144e 0x1b6436d86dd126e 0x36b411189350dae 0x121c23b863d088a)) (q (w 0x29c44d9813f164e 0x2be41db805d165a 0x25da427c02f163a 0x26547e6496b82c2) (w 0x25fe31e85af0c56 0x17844bf85751fb9 0x26cc11183090bbe 0x278464485589557)))))))) (q (q (q (q (q (q (w 0x371a24cc43b0932 0x2fb42ac40018002 0x405f849d020a 0x22cc45d84990742) (w 0x16bc4ca889b104a 0x2f7431b857305de 0x14e42e98aab0f2e 0x183c3068f2f0a76)) (q (w 0x24bc33c8a27159e 0x1b743a4868113b6 0x24d436b86d90db6 0x213c2d98dad0446) (w 0x26cc5388af9076e 0x2c74593813f165e 0x17431e802f165a 0x88c5d4402f88ee))) (q (q (w 0x2afc6f586dd07fe 0x126631e89bf063a 0x3f1c08a854f1641 0x23a2427c33b1676) (w 0x2be436988f117f6 0x18f42cb859b109e 0x109457446d388ee 0x121c4e38c4915f2)) (q (w 0x4543978916909f 0x2ba459d842501fa 0x1b4c536887f1022 0xbc5158487109e) (w 0x165c6a046d380ba 0x1b6c4978acf0e5f 0x26cc6d689351557 0x2cbc158802f08ee)))) (q (q (q (w 0x1b4c593805d165a 0x11dc5558b8a805f 0x1745968b2f0562 0x21b2369c797164e) (w 0x201a555c05d1c66 0x172647e8e890b92 0x2ba626684770826 0x2ba42128a1d0825)) (q (w 0x132c5368ecf0562 0x136c46e4ae9890e 0x36b47a48575160b 0x18f4768889a96bb) (w 0x33f456888389713 0x17842ef8b891b5a 0x1b644ed862b137e 0x24bc30783090976))) (q (q (w 0x1e5c09f8b8b0db6 0x18f423b8b1d134a 0x3b3c5748b270562 0x36b25c6c02f1556) (w 0x4fc4d28b8d0da6 0xbc5558ae9163a 0x1b4e58288ba805f 0x1262555c05d1455)) (q (w 0x2c1618489bf1bd2 0x175c2d785d91c89 0x289c29d85390c1a 0x1b6c36e8c0f125e) (w 0x230c111893507fe 0x212445788fb0f9a 0x2cfc5828919121e 0x31744854b8d8c7a))))) (q (q (q (q (w 0x1a5c384857509de 0x180c29789e104c2 0x3a5c2d54b9b8a02 0x18f43058de90baa) (w 0x2e6e4538b9a9753 0x88c49a83ff04d9 0x204c3ff87ab1016 0x49c25a4bab901a)) (q (w 0x2efe01784e8977b 0x2fb61848e891475 0x143447e88070246 0x132c264833f0a0e) (w 0x301e5558bbf0976 0x301c26689c70bfd 0x3c846f54c07805e 0x12641308603157e))) (q (q (w 0x2ef65de84708933 0x238455b822f1fa1 0x130c29d889f105a 0x18a43058483090a) (w 0xc2431e8b17088a 0x1b6c49786d913b6 0x17459682ad1716 0x13d466944458f2e)) (q (w 0x276c5ae862a981b 0x4fc1848b8b0db2 0x17459682ad0c7a 0xbc2ff8797164e) (w 0x2efc25d8c07163a 0x3b9c3458ab6984f 0x2654491892110a6 0xf74297859b090a)))) (q (q (q (w 0x35046d68223159e 0x276c497862b0b2e 0x1b742ef85e11252 0x26cc36b86d90db6) (w 0x18f45c58a3b1d9e 0x2c9c02e8b2d055a 0x2efc09f83090976 0x2c7401785ff0f2e)) (q (w 0x2f22017cc27180e 0xbc59e8b350d9e 0x6d611181b48d17 0x2d4402a87dd169a) (w 0x8ac2e74bbf89ba 0x28ac07e81151522 0x1a2c2108447096a 0x2cf4367805d09d2))) (q (q (w 0x3032548c02f166a 0x26fc54f82330ba6 0xc2406a84810446 0x13743ff87dd169a) (w 0x13744614bc9855a 0x1a2c19c8346980f 0x2cf459a86cf09d2 0x1be43ff4347805e)) (q (w 0x6ec26e88bf10da 0x12d407e81151456 0x2cd402e84e9087e 0x1be624087dc8d17) (w 0xd1c63f868b067d 0x2cf459a86cf1522 0x30243e1402f805e 0x24044b9880911fe)))))) (q (q (q (q (w 0x25dc065816108e6 0x353a1a3c44f050e 0x18a47ac86250aea 0x1a2e02e8a2b0c7a) (w 0x1fe43d98c0910f5 0x8ac1a3887110f2 0x24bc34585d30b9a 0x1b6436d89bd13b6)) (q (w 0x5f456483210dae 0x18f42ce85a109ee 0x28ac27184bb005e 0x51c71b434780ba) (w 0x32c22941478276 0x241c433816113fa 0xab449a859d0b42 0x1f34111805d1102))) (q (q (w 0xd1e0178347122a 0x16844de896b02f9 0x173449a822b0dae 0x21d46ba87c111e2) (w 0x17451589a50a1a 0x28ac5c5445389ee 0x25ca548c05d12e7 0xc2456887990dc2)) (q (w 0x246c48689131022 0xd1e25d805d068e 0x26942ce845311f1 0x24021a3c02f068e) (w 0x2d82229c87b12d6 0x236c47f88090612 0x1734115845317f6 0x276c497860d0ba6)))) (q (w 0x1b5c36c86db137a 0x16840be8ac90642 0xbc31e859d09ee 0xd1c2748a2b08ee) (w 0x96b80ba 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3122240455364105195389350213347628507411390471),(4,14794586003383372562438),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,80273610948624),(23,1117007070623236191),(31,16617053857904990317674203731435069449),(32,14362820694),(41,11677712430),(42,623992509856413385954104696919),(46,1499231),(54,16616688715103144019930474951534026758),(60,1012658830855501803807421095942),(62,82209907568657337390530567),(75,14630510679),(76,34760122465543010581405718),(82,136903627743435),(95,3166841946425577600608726120151796729356886022),(98,1035947225669755014),(99,32340979549718945017839630),(122,113643491624267574021652505),(145,1099011914909573335),(146,1044962122311188519),(155,91819019944070),(156,94018043199622),(157,98416089710726),(158,124804368777350),(159,119860592631836),(160,14905419600110310195234),(161,92918531571846),(162,95117554827398),(163,76171477315281162008084614),(170,990912328974688403),(173,120410416005259),(179,10846928735012546469894),(180,10847144907794660253719),(181,10847144912192706764806),(189,2332724719933924086383570313297926),(190,133604085973038),(191,55012618834602977764950150),(201,127243279689435022388150280),(210,9187577560622870315190),(213,626468388938756412872705859722),(216,120960977576075),(218,36574175471426185153683473),(220,163425616307353245215308726278),(221,117660227911766),(222,10994736881380184383498),(229,626468692609219500911581560987),(230,1053937981860438154),(231,1053944578930204810),(232,5111766453829881993490656691740726),(241,1032476148866230692937556271121),(250,616567288062735275347752321212),(258,9298276039460415529135),(265,13577348635934796931113),(274,1450158),(275,66499000725604620499034319),(276,12148154536),(281,74961887246184567246872624),(282,1089998668676251814),(285,344407132008025972183677077369175869145223),(286,11289668611578937106450),(287,76171477315281164491440278),(288,11289920815357093109778),(291,626470808524556240240024060050),(299,837769598330101906),(300,1089971177462849682),(301,1089973376486105234),(302,52174511276858908223245567086349860904),(304,4612208495364166615096),(308,34349280746259093481084544600124608639971890094150),(309,1139544860908798132),(310,11843372707404541722672),(313,139102986346675),(321,977398780709626007),(330,842274297670394003),(333,1062978719843696715),(338,16912490620),(339,123617129618052973334986786),(343,411078048925814595148352666896638757109794),(353,16644513974),(354,1441222253261217809),(358,103367400792108542938767439),(360,7505387856700126030729720984199195),(364,12153909676146981119512167075511916653526187946777577097986103),(381,11585118260682304167978),(382,960671695881713977011655163933),(385,15089999657227509891106),(387,502287681838259554976542576677974474285126),(392,16912982202),(393,128106997809320),(408,14499591248083033849922),(419,5030639291295021850191835862466655),(422,100949106390483070995275783),(424,12027664488512367419398),(425,12027736550504451858438),(428,7674777890850203615367),(436,977398780709625990),(438,842270998598467723),(443,2329668603827925542803029412029136331589442111276283396130),(447,8929210537655118815371),(455,2028466290842674116885172300431366),(461,12175256455500821782538),(462,1135040155125456924),(464,85837127803408787347546131),(467,76473708765677376149045455),(471,73148720008353628869181578),(478,13429788193594314154028),(482,11142189231282564972561),(493,138551150149809),(494,36574175471426184684109849),(496,1135009922515615898),(500,1540348726613663766),(502,5132029052161148215862786401099980),(503,1441254142924021816),(505,623996742129907827409135796280),(518,8633923006042299809964),(519,38689869442725882091987023),(521,1026942225773961416),(522,1049465171377447046),(524,12470404365078758055954),(527,8412683685344585105555),(529,120960977641619),(539,921139219441970303187357696050),(542,11843327642267988451354),(546,41875590750153054973469503417521250329),(552,38689426527189686833782791),(553,93700237342129327584985135),(555,13651113095330943262770),(556,9335174031210079281335),(557,8634067138824709480654),(580,1121521666105204940),(583,9187568539678377894089),(588,500937519698341836231370195319592206172216),(599,164715443024510485059145055278119161831430),(607,136128400889713847613745612530154444308486),(616,1099011913835569335),(620,34760233285634986286137366),(623,1441222257623244817),(631,194620672491619),(632,76171514204267911373545639),(633,16242262243),(635,15705358563),(636,16242229475),(637,1859759),(650,8412701705241391390923),(660,1040450275608158358),(666,13208413748962376736809),(667,139104060121269),(670,13282160193960348811304),(671,297137347494716228791800496162),(672,891425031574052344718489354278),(676,136355080093896),(677,614087780690106756606738104454),(678,128108541313192),(679,623994926674652131220318257208),(681,20106865613482366968483541731550371862),(689,9187505489833484738763),(690,9335174031210683580598),(695,8670992143371883397274),(701,111829881547431942942285874),(702,76473745605103084304244904),(705,5111783788315420777692592579698888),(706,277331515939597768003812868140),(707,2515288693821595256373964144181282),(708,1441222253194059793),(712,75264044977220606186086554),(713,138554371817644),(714,130307833036972),(730,1121529912375042229),(738,9187573050425635963059),(740,76171477310779209970024504),(747,113643749955256794804297784),(754,5132066197011861529530559872229564),(755,13724918087124272185396),(756,13724936101522781667380),(757,10884029392041627942946),(762,1139544311555596466),(765,1117027414004367540),(766,9298262528113656627335),(767,1139536064547520712),(792,12322888959833724805134),(799,28992077918),(806,14351864145614343323654),(807,37783101309053563100954672),(808,14499438098204019736582),(809,113258086907965),(810,14315123789751604543522),(811,2312442300355490579888528234397714),(812,14942159955973048975366),(813,15089733908562725388294),(814,15089887040847405711394),(815,623996742129835780815851347993),(816,101717040849064),(817,9187577553475574890696),(818,232760536037143348928926007322),(819,3547451),(820,4908912629093553817875230354702358),(821,108202661326189092844003375),(822,3186959),(823,3318031),(825,3481873),(826,3514641),(827,3547409),(828,3449113),(829,3514649),(830,3547417),(832,3416349),(833,3547421),(834,14499591230488700059682),(835,9187573052623585460403),(836,14794739135668052885538),(837,63145956609791218825770128225417814108),(838,126034796609696959604080660),(839,120960977100942),(840,3186983),(843,3187043),(844,3187015),(845,2150183023526277184971203076702218),(846,3219755),(847,1026941675816779983),(848,1089970077414260850),(849,3219763),(850,1139547610627350707),(853,4722789847075960176654),(855,3547439),(856,145657470096019569166547280476480911769634),(857,8966176069101918019757),(859,1139544311555612853),(860,8634067138824709456011),(861,3318091),(862,1035947775424774239),(863,299616552599009877521965965362),(864,9298280542511763669196),(867,3547447),(868,1121515067961442473),(869,4722789854223926706202),(870,1026919682631098536),(871,125359158419656),(873,1053962173397418079),(874,80273610948675),(879,129361814882706616266219546),(880,3547457),(881,14942313105852063088706),(882,2028448957264014187361744988487686),(883,1035908187906162790),(884,1089951383434608754),(885,80273610948720),(886,15052993570294320398402),(887,343044839668679909410070042734060526157919),(889,7627107077052457967525339045756980),(890,136904768422005),(891,1441254143930900528),(892,927808049665204302),(894,3023183),(897,1035943925054292115),(898,3514703),(900,3187027),(902,1053922586415644778),(903,1094498968694874259),(905,14020628948305098539068),(907,15436898511),(909,11843233084270147420234),(910,69521315270132644193656966),(913,23287824478),(915,136355885244595),(916,136355885326525),(917,1441220604195176496),(918,8634008574435555172495),(919,1058465773024755807),(921,2454451367624186462040841685164049),(923,4722789871818260496410),(924,9187577560622266253494),(928,2271889873848535090615370251567138),(929,122408203798455938494070850),(932,3383659),(933,32644945066125572801159182),(935,264948790558054204299589271594),(939,76473708765686721662124212),(940,284758853980834210783664201807),(942,118761216123083),(945,981897980947456058),(946,4612194984014522048529),(947,284757342233196325944452268046),(949,41210976791881935502000206950693797983),(950,35063091988392191935791142),(951,35063092006408789468790858),(958,100949254004974105169363023),(961,1139547609419415733),(962,136128068501605072126751667825461067702278),(964,8929291605748087439565),(965,2842959),(966,11585118278274758623261),(968,25569525854),(969,990912328303599755),(970,37783396492986990253768733),(971,1135026966690234463),(973,12359881541468409315402),(974,101167352135815),(975,9187577545778120958135),(976,9298276039463033012434),(977,1121529911972389045),(978,7600864798369482096774),(979,37783396497502685851615326),(983,9003105606939157643476),(1001,80273610948632),(1018,1026919683100868776),(1035,133605831188693),(1037,819735405792378934),(1039,837749804301860922),(1041,1441222253462618141),(1043,927821796849270862),(1045,963869287847886934),(1047,981864992377716826),(1049,175930249510928),(1051,9187568541327712297144),(1053,4722848418613416312911),(1055,1053958323832209555),(1057,1544798451580813394),(1059,76473487341698646607061201),(1061,1135006073687965820),(1063,626472621950179153080387035336),(1065,981897980142149678),(1091,8966158069548292104396),(1166,1094495120471548102),(1167,11677868081),(1168,196819561537603),(1169,196819561537571),(1170,136347495833649),(1171,1094498968963309715),(1172,3383655),(1173,1445712661903589414),(1174,1117027414004408500),(1175,3449209),(1176,614091406360364581020833865754),(1177,508937547372871694),(1178,1441214009541328913),(1179,3383599),(1180,13872496542763753201752),(1181,27717009502),(1182,11142315338119445266446),(1183,4722911482202540408888),(1184,316949223900487379383126261798),(1185,3383611),(1186,3481959),(1187,38689869460746878073749542),(1188,69520134534379144305860742),(1189,25301090398),(1190,4464634545523806421080),(1191,1058466323519676623),(1192,100615380738099),(1193,4464621031976144928815),(1194,38689795660254835544285201),(1195,38690090848697360352673840),(1196,11142297321521979711530),(1197,103366642720795),(1198,126451958202425),(1199,36574175471426184616812561),(1200,1094478076094898346),(1201,175929444204591),(1202,28723642462),(1203,7516692539),(1204,100617260548135),(1205,41210997074287912191694814370717442143),(1206,11142315338119512449038),(1207,911162559004888571988586995760),(1208,1094477525801844870),(1210,118209782169742),(1211,1396182408629731366),(1212,576512433108410385),(1213,4612194984015461744688),(1214,118211527385238),(1215,517290346629707933269834021073630450286621),(1216,309521583996834513706558095408),(1217,4722875449006535180336),(1218,139104596893867),(1219,42041866003513379386973345569864057038),(1220,1139547611231568050),(1221,963850593868234838),(1222,3481935),(1223,232756908816962640674497576974),(1224,3449143),(1225,3121473),(1226,981846847549743183),(1227,3383643),(1228,3416379),(1229,1135026967227105375),(1230,1134987379708313724),(1231,2028448957264014187371642338213922),(1232,1026942225773895887),(1233,28186771550),(1234,139103523545288),(1235,1121521666105155791),(1236,9297996746458153828408),(1237,111225898279992691517685777),(1238,3481903),(1239,1445681871819423758),(1240,16980418746),(1241,119860592631824),(1242,125358554357967),(1243,981902378725531702),(1244,125908712865887),(1245,76473745663678469782593736),(1246,3383607),(1247,544999332492312632),(1248,3505129099475332309014),(1249,9150012935513577930774),(1250,777500098112323837167787278395),(1251,16980418780),(1252,3449175),(1253,3383639),(1254,827013467077824878019646930958),(1255,7302553858654636807934968194465862),(1256,38689426680315922522431502),(1257,2810191),(1258,1117010361103884343),(1259,307042983687456028022492430370),(1260,9335079442422691332250),(1261,3416445),(1262,70125667467947571359842438),(1263,113811198787734),(1264,14315123807345938333762),(1265,16980418748),(1266,1139547611231617208),(1267,133606032556210),(1268,8966085996559346000006),(1269,120409073827982),(1270,986407080079843475),(1271,824241204979908742),(1272,102814740168794),(1273,96217603424395),(1274,102816082477195),(1275,284757342233196325944452268058),(1276,2580791),(1277,1139547611231699122),(1278,36573806500493921094066198),(1279,3383631),(1280,3416411),(1281,27506309415048039130251290),(1282,1139547611231748312),(1283,16711983319),(1284,8929260079443331440723),(1285,16911933499),(1286,70375052902448),(1287,68725785362461),(1288,126456320278589),(1289,133053390143549),(1290,138550142541870),(1291,138554169442365),(1292,13208413754460270542886),(1293,8486047261693477044272),(1294,16309330130),(1295,972895731307430035),(1296,1035923583082487942),(1297,8929210537655454359691),(1298,16711983288),(1299,3481969),(1300,9298212968724600111158),(1301,16644489273),(1302,94905289007684416478355482),(1303,3505133601425021083662),(1304,3449203),(1305,3383667),(1306,8634062630277010899082),(1307,846779546565034131),(1308,4722875446807511891985),(1309,563013731270230072),(1310,31133344988682524920258574),(1311,3121515),(1312,1914089222441615402),(1313,1661892041892446258),(1314,103366642786347),(1315,38690090848697360352739384),(1316,102816753819802),(1317,139104597278893),(1318,309521584107519482298668646456),(1319,5050889512644078890354056552374472),(1320,3505147117172510924826),(1321,9187573052074433929431),(1322,120960976576587),(1323,3122240455364105195389349438561857214248787978),(1324,2028404384168011861222355525255174),(1325,2170465435547780508135207559380998),(1326,3416435),(1327,8966144558749073981575),(1328,1117021357562339383),(1329,117653516001335),(1330,4722636725238720970766),(1331,1117019165250281526),(1332,13651153631026661179442),(1333,120409074057386),(1334,977399330868134008),(1335,9335174026259726770348),(1336,16643465271),(1337,316944991036607069319193665562),(1338,4612113892831339560986),(1339,9150639005139001606187),(1340,130306826453197),(1341,120960977617083),(1342,11437445227251558113302),(1343,14020088512500852293692),(1344,10334953487),(1345,13208332681418425950255),(1346,31435871654542306642878486),(1347,1089988771729490066),(1348,309521584070567438007828676663),(1349,1441222257623359536),(1350,113643749955255696299327544),(1351,62128715694127),(1352,1441288228589789213),(1353,76472675234545006568734776),(1354,18136064262251954405949466),(1355,34760122461037761619271706),(1356,9187514494833246453960),(1357,2028466291749516060052333485178886),(1358,4169211886128809058326),(1359,3505151620222382448662),(1360,8966104026352964985036),(1361,74962034928219699689480240),(1362,66801232157986431163744398),(1363,3481963),(1364,139104060407989),(1365,16643776569),(1366,11585073225236054728730),(1367,9297942706013082640430),(1368,3416427),(1369,139104060145781),(1370,1103514963975757970),(1371,2535581007851665260734022372622370),(1372,38689574254271261716135983),(1373,562165746292053944971454513336003915743298),(1374,120409141239978),(1375,9298248997517256466510),(1376,2941275),(1377,1058466323049865370),(1378,13651540937845836177511),(1379,8633918497494601515146),(1380,1425457),(1381,563001634427650090),(1382,401455),(1383,113643491664804369251631160),(1384,14020088508102268911676),(1385,3023191),(1386,9298001285247925584026),(1387,9335079443522538561735),(1388,1089990971021189321),(1389,8486470663288824971407),(1390,8486470663288824971398),(1391,118211393167510),(1392,1094495120404332698),(1393,13577366650333239574576),(1394,3449191),(1395,120960977551507),(1396,614085060717733628226713673783),(1397,118211594215559),(1398,8412710711340798935190),(1399,936862535503896711),(1400,972895728220422279),(1401,120410617782426),(1402,623997044361362754164160659656),(1403,623996737775949259227076943920),(1404,125358889951436),(1405,968389382498336903),(1406,68916889258322026401718422),(1407,136904500256972),(1408,16644513965),(1409,1090000867967975594),(1410,343044839749772381210309884313701099962397),(1411,1026942225236975816),(1412,76171514204269013838266580),(1413,113643749955257344492765209),(1414,930969599781064652067789275161),(1415,136903694680169),(1416,136903694032953),(1417,120960977551511),(1418,76473745663672971553325268),(1419,76171255841751290015031391),(1420,8486326530506415587462),(1421,972895731106586831),(1422,125908712800351),(1423,21270183513565901537836806884918157372),(1424,76171255895747755023990840),(1425,38689869460746878073782314),(1426,13577380161132188794897),(1427,1117012568180719711),(1428,8043708237934213775455),(1429,9298280542513307254996),(1430,981897980679020598),(1431,119860592631832),(1432,8539496120686536751460354921783334),(1433,1094477526070509718),(1434,119861130412127),(1435,626468390451556083745957675180),(1436,100617260679225),(1437,129207314784410),(1438,125908444364895),(1439,9298248950787408068664),(1440,1094477526070542490),(1441,103916131229862),(1442,1000352270272777460026809008157),(1443,1666466560019808338),(1444,9335169527061367455961),(1445,1053959974374162527),(1446,117661569376272),(1447,963883581632667694),(1448,117661569515615),(1449,1139547611231781084),(1450,12802463769505168965646),(1451,12618469225971206258775),(1452,981902378188660782),(1453,119861129502744),(1454,8634058124472924086367),(1455,1139544861848600780),(1457,1121530462131003561),(1458,119861129642079),(1459,599232499111400109041227587610),(1460,963886330949066886),(1461,73450324125320197769977990),(1462,1094495120471548054),(1463,103366643761291),(1464,1139539913039519898),(1465,76473745623141674552754376),(1466,1094498968963555482),(1467,139104597270716),(1468,1121530462063894697),(1469,136905573990569),(1470,118211594494102),(1471,1094498968359362743),(1472,4612231017210527285304),(1473,38689094629935189986861085),(1474,1139544312092729548),(1475,136903627784342),(1476,8634058124470910681155),(1477,175930249510941),(1478,5111766453828996121889721175965725),(1479,120409141239986),(1480,7626810005897304618777007541059609),(1481,13356005721448725102666),(1482,124806851911818),(1483,134702725243050),(1484,842273746773524627),(1485,152221325455680640922420853400898023092285180266398879889012260920),(1486,287236849347507371761057022026),(1487,4612194984016132948048),(1488,76472970648196653763477643),(1489,1099011914909311159),(1490,76473745663674071132086487),(1491,8929061902373466046630),(1492,511845829245820097465450726435554071404600),(1493,9298212968718492172316),(1494,8412701700842472407194),(1495,27918336094),(1496,4722929496601989464156),(1497,104575551798932480008347677),(1498,145657470096019569166547312004427082432546),(1499,14765719633),(1500,3514715),(1501,113809789468811),(1502,990912329042026706),(1503,76170960675831712152543319),(1504,3514711),(1505,940909693458729988909940834361),(1506,1139547610359202005),(1507,8486470664938361307336),(1508,337600488052839080034555697266544538738743),(1509,1094478076094898330),(1510,4722789853673566847002),(1511,66526762164272),(1512,4722789852024635015190),(1513,119861331779735),(1514,118761685926023),(1515,68725785452592),(1516,127005942538375),(1517,28455207006),(1518,1139544861982884040),(1519,8486475169637500305608),(1520,1121523865061089449),(1521,9187577553475574882504),(1522,136903963369680),(1523,8486331036855090659496),(1524,37783101295544413486030865),(1525,15906570445),(1526,623996742129903290273732427805),(1527,9039481125595769438268),(1528,13208413754460270772294),(1529,116010826260627),(1530,1117010369157464159),(1531,4722789854223926640666),(1532,616559428347343398083389521968),(1533,4464621029226359226415),(1534,1058466323049701515),(1535,1121529911972421813),(1536,76171514204267911373553831),(1537,14295900366),(1538,69290938346567771454956415572857290778),(1539,1135020364117303383),(1540,37783101309053011734274065),(1541,4612231017759880208409),(1543,4722875446807511892016),(1544,1040450275608510671),(1545,14295916750),(1546,1139544861915447469),(1547,118761685827719),(1548,896316943107276935),(1549,827009236169686802115452338255),(1550,1441214006856900633),(1551,1121530462131069129),(1552,38689094629935189449990173),(1553,133603012305043),(1554,37783101309055213106495517),(1556,972895730300936330),(1557,120960977158227),(1559,972895730904776839),(1560,6936818045462168944774),(1561,8929070911221921120426),(1563,2170475350252355925755882562535503),(1564,70375052902456),(1565,9335169527061367193780),(1566,1139531116543705242),(1567,13318846477486608433158),(1568,3793191915570621799613903627534350),(1569,9298276039463032791218),(1570,103366642786331),(1571,120960977551547),(1572,76473708765686172980248776),(1573,3039579),(1575,76473708765677925569274061),(1576,2744641),(1577,4722722300228710776849),(1579,114852675792886373922201692),(1580,8929206035155875692742),(1581,103375480398456633684475911),(1582,916177787583101432530488442964),(1583,6775141880085588885621298107613254),(1584,118207567044679),(1585,1630361895557636173),(1586,69823878770938177635631308),(1587,1058466873409495179),(1588,76473192009122789901680778),(1589,76473524199153047258488986),(1590,1135043461982617789),(1591,4722888963654916227154),(1592,1089975025887764626),(1593,73146911988722182323912850),(1594,8929066404872709161106),(1595,8929206034605582499975),(1596,1396214294534086678),(1597,226507985715248),(1598,8929215044004330766538),(1599,1090000317138518221),(1600,101167351947411),(1601,11806479223655571611689),(1603,73148646126798443791212718),(1605,599233709255209296722970951818),(1606,517282369375258677201055587897399556145186),(1607,623997044361362754163825082568),(1608,1089990971021205705),(1609,8929264583050610270409),(1610,1666466566462398514),(1611,599233709292125307270466224332),(1612,1117010367546597430),(1613,1094477526137757862),(1614,2150183021712667094620374800023562),(1615,127008090284167),(1617,972895730502123655),(1618,8929061901822569136274),(1619,1117005965338992655),(1620,136905574121529),(1621,1040450275608289415),(1622,76171514204269013838307544),(1623,1441222257891827768),(1624,175930249535536),(1625,1139547610493149365),(1626,1139539913106481325),(1627,1139547609687875765),(1629,15089945614031377539106),(1630,1135044011537080521),(1631,1135041812513849533),(1632,247605539200129040543652315146),(1633,1121523315305275561),(1635,297140974714950986839901093940),(1636,1094502817254269082),(1637,1094493471136735379),(1638,1121529913046376658),(1639,1094493471136465043),(1640,4722911475605470642232),(1641,134156727894067),(1644,13355924648406880313355),(1645,1089990971155439762),(1646,1040450275608486035),(1647,1544798451580682290),(1648,1666466560019677234),(1649,76473708765685620539818156),(1650,12618090910408166268950),(1651,12618090910408166268998),(1652,4612231017210124402744),(1653,136351656124432),(1654,9187568545176204550346),(1656,1058448728716075162),(1657,100059182407697),(1658,94018647244934),(1659,91277699765998297211592721),(1660,995408229805039670),(1662,2535600816102142132265419658395682),(1663,14020088508100255383581),(1664,1058448728715903115),(1665,14315123789751940145186),(1666,13429788193594314203180),(1667,1441222253462593561),(1668,102816485294234),(1669,819754099772031030),(1670,133605831155925),(1671,981904030141407378),(1673,282280555164959807612756787240),(1674,842273196279382070),(1675,1094478076094660755),(1676,139102986313901),(1677,1121529913046163637),(1678,103366643761299),(1679,117659959222411),(1680,1630433364417462314),(1681,35063091988392191936053318),(1682,1103514961828012178),(1683,1950085030084952078),(1684,8966144560948835467414),(1685,138551150141612),(1686,138551150141617),(1687,28714165179373609868795926),(1688,6899906535768877908119),(1689,3505133605823738855446),(1690,824256598410469415),(1691,98416425255046),(1692,8966135548799832473746),(1693,28714165179367012799029270),(1695,1094498968963571890),(1696,1035947774887903327),(1697,3367548648892260790728930442054176270729756678),(1698,73450582456316567458594962),(1699,8929066404873044705419),(1700,4722614207239979999254),(1701,119852807692343),(1702,986399381686542483),(1703,16912351293),(1704,1441222253462552605),(1705,1139544861915775181),(1706,34760122465543010514051094),(1708,118207634554904),(1709,1860096054423994406),(1710,8523422700980582056135),(1711,1139547611231649980),(1712,599232499111764944048062873734),(1713,38690238422652148917862429),(1714,13651113095330943262802),(1715,111829918476942290041921591),(1716,34760122461037210118594582),(1717,1094503367748239538),(1718,15369437304),(1719,1878064824006098994),(1720,4722789847626051567654),(1721,11437499272096421175334),(1722,15369625702),(1723,4908912629093553817874680128938006),(1724,4722636725238720970790),(1725,29922832695026112912244742),(1726,128107534688406),(1727,8929061902373466005673),(1730,1121530462130905270),(1731,134706416558269),(1732,102816753819818),(1733,69823878784448976383066262),(1734,1117020816129319062),(1737,76170960549713329796145166),(1738,120410684416142),(1739,1139547611231699154),(1740,100615448510550),(1741,15705333967),(1745,76171477315281164759916679),(1746,101167352037514),(1748,3505273217412187340825),(1749,76473487157030168680571050),(1750,119860592771167),(1751,995415378779332754),(1752,1139544861848338604),(1753,1139531665762648237),(1754,1139539362880913579),(1755,833262149740863630),(1756,977399329055998120),(1758,134156727500975),(1759,14497218653),(1760,4722875441308544245777),(1761,968389380350853254),(1762,15237433987234829778958),(1764,37783396502000237560561704),(1765,12322906976431257542726),(1766,55919534564749182701256838),(1767,96217066496016),(1768,73147945028910507017592978),(1769,73450729886136376067539078),(1770,118209245298823),(1771,968374534997622918),(1772,968374537145409671),(1773,950362337122140307),(1774,136903627686038),(1775,1067478470576758987),(1776,118210855911559),(1777,73146948904731627220058258),(1778,806229005225246854),(1779,70730720754632786724634790),(1781,1135040155125456912),(1782,8375794705195242995912),(1783,1139547611231781052),(1784,8486321992267675230262),(1785,1139513522210095274),(1786,6937183316948720518830955654995990),(1787,842270998598467727),(1788,138553297944777),(1789,1121530463070388391),(1790,13577348635934797389872),(1791,13577348635934797389871),(1792,1139540463399272636),(1793,1139547610761887925),(1794,2810159),(1795,12765628834750780792858),(1796,4908912642396202648349302899409043),(1797,4908912642396202648349303235002568),(1798,9335174026262411313352),(1800,2089320948200596116642836349575182),(1801,9187528014429429596364),(1802,1116994968142667834),(1803,9150242661980829327447),(1804,891813343278465159),(1805,828762946549137542),(1809,1103483076057931942),(1811,8597218685024632193230),(1812,599229175598796675348692066443),(1813,968376736503939206),(1814,1121514518809747640),(1815,6936818041062713122950),(1816,1026942225773961431),(1818,128657693171867),(1820,73146875099735434166681735),(1821,563013731270197277),(1823,129204830519342),(1824,13208386729564038815782),(1825,981886983415644295),(1827,108202698242195238399959087),(1828,4125806661722910743014263376384913609589063714),(1829,981899631557959818),(1830,74055635513298410416554126),(1831,599232499111769452597506064552),(1832,9298194954321929101383),(1834,599232500292500697545736077446),(1835,101167351849095),(1836,15385147569556775731260),(1837,9187577528183787217063),(1838,133602945056915),(1839,9187577528183787217046),(1840,100616790794378),(1841,788210208736362608),(1842,9298276032309361516649),(1843,1099011915244781735),(1845,828762948495360138),(1846,1121523862846480534),(1847,9150675058121249792105),(1848,9150639029324163661929),(1849,9335174031209609511092),(1850,9150404814659709632569),(1851,100615649910926),(1852,136351186878542),(1853,9298249001915302977622),(1854,13355924648408021327914),(1855,9150688575523980214422),(1856,465521978879489530049099808910),(1857,103366643605651),(1859,13651113095330339184727),(1860,1135043461781430389),(1861,76171477310752275358351477),(1862,4787228084062333391904306187575434),(1863,124806650757288),(1864,8412557571359201657000),(1865,1026919682631073959),(1866,1135041812513841332),(1867,1089984367172657233),(1868,1135040155125457008),(1871,15705333935),(1872,108203325485551235583762502),(1874,113643749955257346237980728),(1875,1094495120471548039),(1876,37783101309053563100954671),(1877,842270998262898835),(1878,1094477526137757831),(1879,68915671629080378624761991),(1880,111229772163807112736407569),(1881,103367622207080622914215958),(1882,136903225057464),(1883,623997043402050974995499638963),(1884,76473708765685620539818161),(1885,968375087236792467),(1886,69823878640316744065187990),(1887,4612231017210527318076),(1888,4929066279031579845472555744329754),(1890,9298280542513306992820),(1892,11437499272096421175318),(1893,1121521114201645228),(1894,1094495120404078731),(1895,14831837208),(1897,936862535504150679),(1898,66801232157986431163744407),(1899,66801232180508277658476745),(1900,37783101309055213106339857),(1901,98967590600728),(1902,833234658325659677),(1903,37783101295544413418922001),(1904,1103483621920702493),(1905,9003105611335123452051),(1907,8486430115490425069607),(1908,1139547611231748280),(1909,8633913959255793655859),(1910,1089984367172116495),(1911,98967590600720),(1912,1035926881885814886),(1913,9150620988537844391975),(1914,233104854622302),(1915,1094495120404390089),(1916,6604510890821396422682),(1917,1139544311555645621),(1918,1441222257086529583),(1919,11437247068317056942099),(1920,828762948495401098),(1921,16711983320),(1922,827014676888993628745944915982),(1923,2031745),(1925,124806113878154),(1926,37783101309054662545375249),(1927,2434178864865948503441732438204450),(1928,6863017558368784269427),(1929,1010195646232350740450671951938),(1930,981897973699403803),(1931,4612194984015730294826),(1932,113811198754843),(1933,14362353750),(1934,10067492891),(1935,9529679895),(1936,1657386792259280913),(1937,8966135553199758000274),(1938,517286689427102108695301729244003095109658),(1939,38689869402176441069002778),(1940,13872496542763753201720),(1941,563012082136997935),(1943,1693423836756484184),(1944,549957784193497929607120731413282958934050),(1945,950361788171845811),(1946,792372905794208221731897073678),(1947,73450287285873046319087750),(1948,1441290427814051887),(1949,138555109081149),(1950,1139547609419653304),(1952,2434178864865653283477311055216692),(1953,544997683627483183),(1954,8634098644228005576842),(1955,13208332681419566997542),(1956,1053955570891857998),(1957,1117005962520502327),(1958,1117005969499996217),(1960,98967590600816),(1961,539769061058762446553242501160),(1962,33853022344527157685223464),(1963,108203104088588605979025455),(1964,931005871577534198519868244024),(1965,931005871429762087546587136056),(1967,1053944574902657067),(1968,8670956114573656211590),(1969,1035889492785487943),(1970,4746623651983399795855580090941575),(1971,981897974504611855),(1973,1135035762783133774),(1974,940910600817528768955568209980),(1976,626472924476817994559859818664),(1977,69521167673662056447795350),(1978,9298276039463033053394),(1979,5111781311528204660937307819016248),(1980,9298212957725321977899),(1983,1040450275608486038),(1985,76473745663672971553079447),(1986,9335174031210347692199),(1987,69520577260745462375579798),(1988,916151800548492185391416082482),(1989,38690238436166247341867100),(1990,981886983751221383),(1992,114855996206814692429742140),(1993,128658297176111),(1994,1040432681274458250),(1995,1094495120403906699),(1997,12618662935181008764995),(1998,931007081019916737688244191288),(1999,842268248477089926),(2000,66526426882064),(2001,139102919524560),(2003,284758551601751309691830812694),(2004,1134975281925677083),(2005,122407908650548009959440401),(2006,6937153602757642903437406078885910),(2007,111225787635561995961163824),(2008,100949475365900790123339790),(2009,827018908129880212049360511023),(2011,1035947767908229147),(2012,842273747645841542),(2014,66527970402391),(2015,1035945570160394329),(2016,118209849516210),(2017,19084608424911073897227272737965378333444705984738815713230877),(2019,601709891971126388097375912136),(2020,1094495670428688586),(2021,136354944974926),(2024,1032477053826637493076628840473),(2025,4464621029226359152665),(2027,1035948324442980491),(2028,69521167570066619963170950),(2029,56524071293057988176167024),(2031,623996742166607659126263726214),(2032,8929174493463661822102),(2033,626471110608410154864590667915),(2034,56523849801498869098733582),(2035,73148683042805687247913099),(2037,842258351731556380),(2038,102814740168816),(2039,133049028067385),(2040,986406528176316550),(2041,842257802512646278),(2042,1116993322700849286),(2043,968374536943911051),(2044,932345739924947091),(2045,1116995522328051832),(2046,599229175598801197092744413318),(2047,626468388938715869480406302854),(2048,111610766213259),(2049,133605830647955),(2050,109412029908202684592807978),(2052,76171255643546174951456814)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2538128 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24bc307859d1cc9 0x1f3448a89350db6 0x11dc017863d12d6 0x1741a384e91456) (w 0x25ce604891292d7 0x246c48688110f96 0x174515896b11c6 0x23c0458ffe92d7)) (q (w 0x119c12b83f505ba 0x17341e582710852 0x1745ee86370b96 0x271c2ce84f715f2) (w 0x47a12bc5a109d2 0x3f406180fb012a 0x1ad409682ef0482 0x29dc0d9800905ca))) (q (q (w 0x32c053822b0352 0xa140fc807500ee 0x3bcc0008a3d1a66 0x20443f787cb120a) (w 0x21fc42288ad11ee 0x95c2e9860d1eb2 0x26f4340892f0cf2 0x1b5c36c86db126e)) (q (w 0x16840be8ac90642 0x271c2ce8af9076e 0x13a423b8a2b12d6 0x17431e85b3068e) (w 0x30244704009805e 0x17546f58e991216 0x14bc5264095873a 0x353c40588090aea)))) (q (q (q (w 0x25604a8a3b0612 0x12bc49481650a31 0x24d473284ed0dae 0x243c3e68915120e) (w 0x25448c88fb1102 0xf5c25d8ecf0b3a 0x3ee02e8a2b089e 0x2cfc5fd85a12011)) (q (w 0x13a423b859d1642 0xbc02e8a2b01f6 0x29c44b940fb8012 0x21fc47188110f96) (w 0x3ec486891b00ba 0x1b5c6ad83f481f7 0x58451e82c500ea 0x21ec31e85a110c2))) (q (q (w 0xf2c5a4424180ba 0x1f1c48084ed0482 0x502120c9111212 0x175c2ec86e303c6) (w 0x240c42e85390a76 0x202445288350f86 0x18345678f2f0c1e 0xc8436c86db125e)) (q (w 0x217a0f1c63d1592 0x78c3f488ff1fa6 0x8bc2998a5a83c7 0xa1428c80cd04af) (w 0x42768d4903f2 0x20443e589051de6 0x23dc48689170fde 0x19e443f8845115a))))) (q (q (q (q (w 0x219449b89bd1252 0xc8436b86db03c6 0x28ac12085a11592 0x11dc57c859d076e) (w 0x17431e89a50bfe 0x607d8009005e 0x12bc0b280d11a91 0x18f43f287c10446)) (q (w 0x13b402e887509fa 0x167447480fb91e2 0x447c88ed11ea 0xbc22783d70012) (w 0x2606e8cce8003 0x245446f84c30129 0x4f40a341e3901a 0x1fc44c087e6828f))) (q (q (w 0x38ec3d542418fd2 0x21a3cdeb0f9a 0x51a000c02f0b32 0x37420f41478012) (w 0x23f45388bec873b 0x1b3c550880710ea 0x13a425d84cb0992 0x4017805d1f46)) (q (w 0x119c09483f4883f 0x145420984b1096e 0x104e20f8001005e 0x113c1eb80fb11d9) (w 0x1724427859d11d2 0x48c1588ae911ea 0x143447c88750fca 0x107c23b84130a0e)))) (q (q (q (w 0x6000802f00ba 0x2adc01e815d0325 0x2b3c2978223090a 0x18ac2ce86bd16ca) (w 0x276c49785e10bbe 0xc2436c86db1476 0x1eec2ff88d51522 0x20a444e880111a6)) (q (w 0x18f404b89b71372 0x28ac25d8001005e 0xf62748ecf00ba 0xc2454f8cd30b91) (w 0x23f440380d50902 0x143446488f910ea 0xf47d186cf0a0e 0x1742748a2b1d9e))) (q (q (w 0x2b3c5b2403d8002 0x2a4407dc6db125e 0xf423b89d51002 0x25c469805d136e) (w 0x16744cd80010d7a 0xc720c9c02f0002 0x17cc31b82ef01f6 0x64c4d2849513aa)) (q (w 0xbc31e859d0d7a 0x26e44db803d08ee 0x174000809711a6 0x27543ca880081f7) (w 0x26dc01e847711a6 0x3ec468805d118a 0x2cda07dc001012e 0x111c31b830d0b32)))))) (q (q (q (q (q (w 0x266c4d284950672 0x25c4dc81bb01f6 0xf4000802f00ba 0x4686849481f7) (w 0x16642ce84f7007a 0x153c3b54193805e 0x10fc25a811507e6 0x17427184951456)) (q (w 0x16642d0819308ee 0xf4000802f0b3a 0x111c5af419381f6 0x133424a8339129e) (w 0xf4000802f0326 0x45469c400181f6 0xbe02e842116ea 0xf645f84db11c1))) (q (q (w 0xcdc19980e314bd 0x64e245814701f7 0x6cc6298f1505ad 0x12742af43f385ea) (w 0x22d42e680bf09d6 0x7dc03f82ef0c5e 0x1d8c62082e71ece 0x1a040ac815f07e6)) (q (w 0x4cc11589430e92 0x2a7436b86d91a66 0x2b2449a80cb024e 0x11cc3698b8910a6) (w 0xd6c2cb859f1b5a 0x174596863d1926 0x37e425d8b350916 0xa120fbc9b3027e)))) (q (q (q (w 0xe84131864d02ca 0x18d43bc82ef0bd2 0x174c2b98fab13c2 0x2b3c3058dfd0906) (w 0x22d444d88251166 0x26f4340892f144e 0x1b6c36e89950802 0x14bc1ee86d70db2)) (q (w 0x1246d68223126a 0x16cc00480fb1652 0x17459683710c7a 0x26cc09f8b350916) (w 0x166c45d43a18c3e 0x2fc477384ed10a6 0x1b5c4ca89291432 0x36b4111893507ba))) (q (q (w 0xe8462c803d0682 0x37e44d981f71a82 0x2aac2748b2f0976 0x17459a8b270916) (w 0x223a0fbc001066a 0x12941158fb705da 0x236c480885d153a 0x267a1d0c05d10ee)) (q (w 0x1004241857904c6 0x2b3c6fe89c10c16 0x205442c852f07ba 0x218442f884d10a2) (w 0x289c36d892f00ba 0x104e31e83210dba 0x504326830108a1 0x120c2bc86e313c2))))) (q (q (q (q (w 0x2b3c4a984010202 0x1fe443d8a1b094a 0x2064439887110f2 0x17420989fd10d6) (w 0x1b6c49786d7132e 0x34ca200c63d0642 0x17443f88651de6 0x1ecc4fe87b08827)) (q (w 0x265c1d084130802 0xc8402480670dae 0x2b240c08143071a 0x3b3c205854b07ea) (w 0x32c093812b0976 0x2b7c274846f01f6 0x122c1aa839d15b2 0xdc419b83330c7a))) (q (q (w 0x7dc2d085990b3a 0xe7602e80011456 0x28f44f080770c99 0x254c3dd84830aee) (w 0x231c44e882917f6 0x85c2a980cd01a2 0x2d9435e88cd16b2 0xe744db88d316b6)) (q (w 0x16742cc85a11456 0xdc402e809703ee 0x88c32741f78002 0x353c74c8628873b) (w 0x3c8446143a1922a 0x24446b488928803 0xffc184864e883f 0x11461a387ca888f)))) (q (q (q (w 0x3daa24acaaf10c5 0xe846fe852f1e42 0x289c36c89db068e 0x127631e83210dba) (w 0xf72252c07f1479 0x257c74c44af8446 0x111c46a44db957e 0x2efc5d582231162)) (q (w 0x111e5a58b4d16a2 0x1ffa28acc0711a9 0x24a2a5c80109ba 0x1b622a7c0bb19e2) (w 0x22fa2a9cb511cb2 0x2daa2e4c8d109ba 0xd6c08984f70ad2 0x24740c98aed0f42))) (q (q (w 0xccc02e84251d4e 0x64e2458337066a 0x175e3ff8abf1c75 0x175424a84a51205) (w 0x28542528808892b 0xd1c24a8a3b0612 0x3a645138f20892b 0x2e3451d86dd0c06)) (q (w 0x175c5d583091522 0x176602e8a2b068e 0xe2c01981970085 0x14b41ad852b08e6) (w 0xffc24e8c0f120e 0x176446189150446 0x28ac1a3863d09e6 0x13a40c984bb00ba))))))) (q (q (q (q (q (q (w 0x40fb848b1f46 0x65e24a85d68067 0x65c4618e651e41 0x1b744ed8a270742) (w 0x299c56483210db2 0xd1c01985970b36 0x12ec02e8a2b0c7a 0x122c7d184e90326)) (q (w 0x2412019c00103ee 0x2adc48685330b2e 0x18ac4898ad11e42 0x176c2ee89db144e) (w 0x2a4451d86d90dba 0x245c3e588110612 0x230442288ad1236 0x13a425d81930066))) (q (q (w 0xdc431e848b1f46 0x1740008a2b03ee 0x22c425288ca8067 0x166c1198a67169e) (w 0x2d4422382230b2e 0x2d345fa805d1456 0x22c45e480548327 0x2b3c2d783ff10da)) (q (w 0x26fc3108b510446 0x64c25d84e908ee 0x2fd402e8a2b0c7a 0x1b6c4978309169a) (w 0x145454886dd144e 0x36fa02ac0330a96 0x17246748a7f08ee 0x2a4436c89db00aa)))) (q (q (q (w 0x17451585150612 0x156019854b17ea 0x165c0c9c2331195 0x183456785d316be) (w 0x88c49a86db125e 0x174515863d16a2 0x13347d1847717ea 0xccc0198b4d00aa)) (q (w 0x13a2019c00103ee 0x7dc56f846f1daa 0x401983550916 0x65e05989de80ab) (w 0x353c40081b51011 0x6d618487ab0612 0x241c48a822315ed 0x22621aac7cd0467))) (q (q (w 0x219c06a8d691882 0x220446a88131232 0xc24568444780ba 0x24bc73780f4892b) (w 0x1b6c2ea8e7b1d32 0x18f40da831d1476 0x235207ac05d1456 0x28ac1a380f50466)) (q (w 0xc2413040f580ba 0xd1e22988608467 0xd1a229caa31199 0x174c56885cd0456) (w 0x13dc02e868b036a 0x6d41aa88d4836b 0x6d625d84cd1d9e 0x21dc1aac0d51381))))) (q (q (q (q (w 0xd1c56782411196 0x174c2e68b5f0456 0x6d427484770c1a 0x13dc0fb80010666) (w 0x1b644ed86d7137a 0x28ac19086db125e 0x2b24229863d00ba 0xcc2ce85990b42)) (q (w 0x354209400180aa 0x28ac469887f0fde 0x3d476741b580ba 0x2b3c59040f58976) (w 0x3e7407a84e908ee 0x28ac19086db125e 0x6d4000863d00ba 0xcc2ce85a11592))) (q (q (w 0xe9c7d140f580aa 0x2b240da800101ea 0xcc0fb859d0b42 0x165c5ae400180aa) (w 0x276c2e9862b0cc6 0x12ec6fc86d91476 0xaac2468be5063a 0x1e5c5968b350612)) (q (w 0x18f458e813f165e 0x2472019c00100ba 0x358c5a540559aba 0x1542a5851516a2) (w 0x18f42cb859f1592 0x3b3455e8d3881eb 0x3d840a1831509ee 0x2dac2f882c10292)))) (q (q (q (w 0x389c71681270c2e 0x3a9c0048a9915da 0x3c0c07a805d084a 0x12ec27184cb0992) (w 0xa842e98a3a8287 0x2d3a0dac61d0c2e 0x3db46d4859b1dce 0x1e641ff886d1162)) (q (w 0x88c18f86e117d2 0xc240da852d16a2 0x50c2a58b4d0a2a 0x13247678f0301ea) (w 0x18f425d84e30996 0x30c07b40f580ba 0x331c06a82ab0287 0x226c43687dd1162))) (q (q (w 0x16b4262837907fe 0x289c315862715c6 0x1b6c36e89db0cf2 0x2d2c18f85750db2) (w 0x165c2cf8ac916a2 0xc245a6805d0c7a 0x1fc7f241f78a96 0x18f445881bb0483)) (q (w 0xfa1a3cb4d00ba 0xfe07b80f90186 0x17443784dd10d9 0x1f7426e87de874f) (w 0x331c06a81428827 0xde41ff889b1162 0x2b8c31385ad098a 0x2d44111857515a2)))))) (q (q (q (q (q (w 0x11dc5a685b30c7a 0x19e436c89db0612 0x2e2c36e8a270db6 0x152c1d384130556) (w 0x13747738da88287 0x4545a78ac90376 0x50c5a58b3b0b36 0xedc0fb83a70826)) (q (w 0x2cf428a847715fe 0xcc07a8be509d2 0x42d9860100ba 0x276c62b880a8067) (w 0x28ec36c83091a9e 0x21ea07ac63d0642 0x21c443c87f9184a 0x12ec02e80f50556))) (q (q (w 0xd8c60b41439d9e 0x4b40888f7883ef 0x24dc065899d03f2 0x1b5c69981f700ea) (w 0xaac1628161147a 0x50c44087cd120e 0x2b24331817d0ba6 0x242ce85990b42)) (q (w 0x37e4019805d0c7a 0x42718f031d9e 0x23346048b648287 0x20043dd82ab0b32) (w 0x26dc46281f79336 0xcc02e8ecf0286 0x7dc5ad4143812e 0x50c5f289b7118a)))) (q (q (q (w 0xcc000805d012e 0x13242658aa08287 0xc242ba8bf883ef 0xaac43c87f910f6) (w 0x3d602e80f50542 0x219c229c1611b51 0x3d444088d5120e 0x2b2427b87390ba6)) (q (w 0x138c76781f70b3a 0x16842cc805d0976 0x3d601980010286 0x54c0a682c11449) (w 0x1fe4516886883ef 0x28b43ec449d90f2 0x127406a87e90f9e 0x1744a189cb08c2))) (q (q (w 0x118436b86f688c3 0x114c48344618c7a 0xd0423088810fe2 0xfd42ce840b1592) (w 0x45409484b10376 0x5f42c8856301fa 0x2f9427484770926 0x50c2cc85a101ea)) (q (w 0x17400081f70066 0x53c2b085948067 0x361439c82c10c6a 0x138c26a89e516f6) (w 0x3ba207ac5ed00ba 0x289c13a85ad0a5a 0x88c08a86dd1ce6 0xaac5a884b7063a))))) (q (q (q (q (w 0x2bfc2b983cb05de 0x2cd45a683a70826 0x2f942748b531abe 0x40fb863d01ea) (w 0x1c5a07ac03300ba 0x138c39c81438b3a 0xcc00085ed00ba 0x50c3d7445381ea)) (q (w 0x39cc13889fa8287 0x16642c881151b36 0x13a46af84910286 0x17b407a845317ca) (w 0x402e81f70066 0x3d65ae87968067 0x18ac07a85970cc5 0x28ec36c85d313b6))) (q (q (w 0x1e5c6fc83091716 0x2c7427184bb0c7a 0x17459682ab027e 0x49c71740f59d9e) (w 0x102c11b8aed0ec6 0x1b4c2d18d6508ae 0x28cc6a08b35163a 0x26cc6d689350dae)) (q (w 0x3b3c02e8b2d0556 0x6a417287628287 0xa140fc8d730456 0x50c2cd885302c2) (w 0x24d436b8937137a 0x174c3178dad0446 0xd741c08d410c2e 0x134c4d28c591926)))) (q (q (q (w 0xf415580f509aa 0x2c744d98b2d166a 0x3d676784e300ba 0x3db40a1cf210f89) (w 0x9c631e830915a2 0x289c13884010f99 0xfbc36c86dd13b6 0x2eac02e8a29083e)) (q (w 0x100665f8d8484e3 0x38bc51482ab04e1 0x32c07181270b46 0x12ec36785431afa) (w 0x7dc656852d1d9e 0x3d426684c90802 0xc72138c05d09c6 0x2d2c18482ab0aa6))) (q (q (w 0x9c42a58515074e 0x133476784bb0c7a 0x3c84449427181ea 0x21ea229c7b5110a) (w 0x118643687b31e42 0x19a411582e708a5 0x1b7451384611382 0x2b2402e863d0642)) (q (w 0x1ecc76f887a893b 0xaac440886d0ff2 0x32c093859b093a 0x3b3c36785431afa) (w 0x10040fb8cad0a5a 0x17427184cd0992 0x36a2138c0f504e2 0x22e44588ab702ba)))))))) (q (q (q (q (q (q (q (w 0xffc315889b104a 0x1b641118be913b6 0xc745a885db0bba 0xaac1b885431476) (w 0xe9c2e486cf0612 0x9c42a58b4d0a2a 0x18f40fb8cad0a5a 0x3b3c27184bb00ba)) (q (w 0xcc00080f5099a 0x3546b4888481eb 0xe9c02e81bb09ba 0x36546fb883e82bb) (w 0x45425a84310176 0x124457f8c7f02ba 0x2cd42a584130b92 0x3d45f284e9167a))) (q (q (w 0xb1207ac0330002 0x1fdc27681611256 0x1eac405880f1012 0x167457a42718c7a) (w 0x3d4019848f0bfe 0x17400081f709c6 0x1ec0538256893b 0x7e41428d330a32)) (q (w 0x24a42768161147a 0x215435e8937137a 0x24d42d0859d0dae 0x16644668b650446) (w 0x227446387bb0556 0x17424e89b711a2 0x25c76780f50066 0x3d476b86ce84af)))) (q (q (q (w 0x40fb825709c6 0x15d4448449d80ba 0x3542d684470cd2 0x1bbc6a681bb1b26) (w 0x1d4047808b0252 0x1274296840107ea 0x289c6568c8f0702 0x74415583210dba)) (q (w 0x1740fb85990b3a 0x138c12b84cd0992 0x3b3c01980010c02 0x18f407a85a11592) (w 0x22642768b92888f 0x107c448888f112a 0x2704334822b05ce 0xfc4256812d0196))) (q (q (w 0x1b5c3a48447071a 0x74415582710642 0x14b42ce85a11592 0x7dc2cc8cad0802) (w 0x4300805d0c7a 0x3b3c27180f50066 0x74612b84c9099a 0x224444984951131)) (q (w 0x14cc0a042578ff6 0x146432c81ad045e 0x24a406681f9050a 0x1dc6998937137a) (w 0x58427686d700f6 0x1af45b28321147a 0x16842ce8ac916b2 0x231c44e88290c7a))))) (q (q (q (q (w 0x25c4db82ab0f76 0x2d6c46888cd00ba 0x2f9407a8033012e 0x31f203bc00103a2) (w 0x3d402e81f70ac6 0x744274849117ca 0x166403b80330002 0x3aa4429400181ea)) (q (w 0xc245ef859f1b5a 0xcfc3cb813f0882 0x2c7459a83f7134a 0x41e684e10976) (w 0x2ac24186e48067 0x4fc17780bf14ae 0x170c429863502be 0x167c3cb85730aee))) (q (q (w 0x14ec57185af0a56 0x55c0978d410a02 0x303c3408679144e 0x1b7469983dd1382) (w 0x12449a86d90db6 0x32c1118b29165e 0x36b400489b308de 0xe141be80fb12fa)) (q (w 0xab401983711922 0x1b4c59a83f70c7a 0x4270805d165a 0xce59384bb1712) (w 0x1de00083f7095d 0x16ac3b089db0929 0x185c2968dad16ba 0xcfc3cb813f0896)))) (q (q (q (w 0x1b4c1fb863d134a 0xf3427084bb163a 0x24d205fc0330002 0x1e5c5ae86251326) (w 0x185c15085d30bda 0xe1475a8dad1366 0x138401980bf1922 0x2cd4000863d0976)) (q (w 0x88c13689348067 0xfdc4d98a71017f 0x3d602e8b2d0002 0x2fe00083f7017d) (w 0x1b4c6d680f50f2d 0x14a40658d3281f7 0xc3400981a702ae 0x214c11283f30ec6))) (q (q (w 0x2cb458e8b350b3e 0x303c296813f00ba 0x41fb89b30446 0x114594863d1b5a) (w 0x2f744a1827b193e 0xf3c36b8d411c02 0x1024004893500ee 0x2cd400084e71366)) (q (w 0x2cb41588dad163a 0x2c9c02e82c300ba 0x300c627840883a3 0x1b4c01981d10002) (w 0x2ca207dcb2f01f6 0x74659a80dd01c6 0x26cc36980bf1b59 0x1745968b2f0556)))))) (q (q (q (q (q (w 0x17b46c28d5e84db 0x2ca441f847084e3 0xf3659a848d03a2 0x209411c822f14b1) (w 0x1ec03f82871136 0x9642388fe50196 0x4402481110866 0x18e4429830f079a)) (q (w 0x9c401e8c9f0b3e 0x1b5c4de85011806 0x1b7451385af0af2 0x6040a486d3126a) (w 0x10241e78e030582 0x88c607852d0c3a 0xaac00083f71366 0x1e5c6d68b2d165e))) (q (q (w 0x2cd4246863d04da 0x1ee02e803301f6 0x1ec6a08ac51531 0x14b451986170ba6) (w 0x88c49a8c0f0dae 0x1e5c138803d1b5a 0x2cbc4d982ab04da 0xfdc31e80fb091a)) (q (w 0x2cb43698b350002 0x36b203dc03300ba 0x4946a440f581ea 0x170c03b82231a82) (w 0x2cbc07a879716be 0x32444be846f0196 0x2cb43698b350c7a 0xe14199803300ba)))) (q (q (q (w 0x26cc6d6837d0706 0x3d6593800100f6 0xa8413880bf0f2d 0x26cc07a8eb51922) (w 0xcc03d83831b5a 0x402e8b350da6 0x1ee03b88fe8067 0x243207ac1e31225)) (q (w 0x303c73280bf012a 0x28ac07a84510446 0x41fb805d0c7a 0x3ee2728000812b) (w 0x4960008405110d 0x399405f807b1219 0xfdc31e8223181e 0x1ee02e8a2b0002))) (q (q (w 0x26d457c841d1635 0x78e0198001080a 0x23c43e082b1017d 0x23e443a88ed11fa) (w 0x28e20f1c05d03c6 0x1ea43f58a2b0a5e 0x17431e87ef0fce 0x78c092800107ee)) (q (w 0x130c3d541258066 0x25403d87bd0f9a 0x167402e8a2b01ea 0x302204ac033024a) (w 0x1f5c3d487eb14e2 0x1f3c3f887e10fd2 0x26d204ac09500ba 0x42028b85138e))))) (q (q (q (q (w 0x223c0838b6681eb 0xfb2092c8db1012 0x3ec04a8033080a 0x1f9204ac00109ce) (w 0x35d447887c100ee 0x404a89b511f2 0x14bc35e40958066 0xfdc31e8c0f0b3a)) (q (w 0x88c02e89b7055a 0x45b280970f76 0x25c04a88d30066 0x41fb8732812b) (w 0x9b62ce803283c7 0xc7c15583090f9d 0x2b8c3b486e1126a 0x88c00083f70c7a))) (q (q (w 0x101c1368a4e8707 0x2542468f03136a 0x2312136c0010066 0x1eec5b288cd1db2) (w 0xf3613680971002 0x26e41e68e0d11a9 0x1014203809504da 0xce00080970066)) (q (w 0x139c21286b9028d 0x256019800109ca 0x27c06680d100f1 0x62410f81911386) (w 0x1b8c37687450a7a 0x1214241860b098e 0x19cc5c68e990742 0x1b6c36e89db125e)))) (q (q (q (w 0x353c3f58a910db2 0x20f445488ef101a 0x18f445e887b1226 0x143c02e8a2b07ee) (w 0x42738c9f012a 0x3a9c04a40798f8e 0x25600084e70066 0x38ec36b84c71575)) (q (w 0x2a4427684850906 0x24444808b8d1d32 0x22a4477880d0fd6 0xcc24b80791226) (w 0x25402e8a2b089e 0x1b3c22d40799212 0xcc0008ef7084a 0x1e603c8914812b))) (q (q (w 0x225204bc37d08dd 0x6463e4890b0eca 0x15fc2ba84c51735 0x2c1424c8a7f0a72) (w 0xc2401984971752 0xe0c3e5421f9756 0x64410f826d921a 0x28cc00083f71452)) (q (w 0x24bc36c89db0dae 0x2a4436e8a270db6 0x87e02e8a2b1756 0x19c55e8c7105d9) (w 0x12d41e384270762 0x139410f8115096e 0x113c019800100ba 0x2fc485421f80f2))))))) (q (q (q (q (q (q (w 0x88c3da43a18f92 0x289c3138ae305ee 0x18343c0878713b6 0x41fb863d0baa) (w 0x2fc3e543cd8aea 0xf3602e8a2b079a 0x3f4210fc095043d 0x1bb432e822f0602)) (q (w 0x180c2d785790aee 0x1b746078a270a76 0x121411184830db2 0x1fc43e68b8d126a) (w 0x41fb863d1026 0x23ec4578849121e 0x17444082ad1232 0x87c48d809500f2))) (q (q (w 0xcdc19d840880f3 0x261a03cc00100f2 0x116c212841b108e 0x403c84cd138e) (w 0x268400040798066 0x2be420d8226812b 0x42038405067e 0x1e40198095812a)) (q (w 0x78c2d0885a843f 0x1a842ce88e909da 0x23b447887c10246 0x14340a888f910ea) (w 0x87c0a98507029a 0x1e6019805d00f2 0x13343678ef71979 0x78e2468f030002)))) (q (q (q (w 0x49c25980a50811 0x3c0c04a800108e2 0x26210fc48d03c6 0x1ea43da82ab05ee) (w 0xcfc1e38b12844f 0x465e821f0836 0x78c529848d1e06 0x11ca117c0790066)) (q (w 0x323c584822f0a46 0x32f410f841b1e06 0xcc0f18a530002 0x379a10fc079091a) (w 0x17e416081951b6e 0x10245af83851d6a 0x12dc05283b100ce 0x174093812b08da))) (q (q (w 0x87c22d8a5309e6 0x123478180950002 0x296019807903c6 0xb0464f854d0c39) (w 0x9ec1878149028a 0x6c408a8e010c66 0x2bf45b984b7079e 0x300c21380a512fa)) (q (w 0x2540f1821f08b6 0x17403c848d1e06 0xe7203cc0330002 0x23c419f40958612) (w 0x78e05f8b4c814b 0x2d445a583a714e2 0x167c5a7421f80f2 0x3efc0dd8115068e))))) (q (q (q (q (w 0x1c9c17789bf1616 0x15cc31986390ba6 0x1b744978a270b5e 0x24d403b82230db6) (w 0x18f42098a71169a 0x2fd41d383f700ba 0x87c28a845b16a2 0x3ec01980790002)) (q (w 0x10842e985ce843f 0x2a7c59f89bf0456 0x29c406a84810612 0x233c019880d0fd6) (w 0x17443d891300f2 0x24542028407014a 0x1faa117c21f0002 0x16840be43478562))) (q (q (w 0xe7600084070366 0xd1e02e834710f5 0x276411b81151125 0x24442e984430d7e) (w 0x8bc07a8b5f068e 0x23c4489887b014a 0x1e4019805d119e 0x87c203840501f6)) (q (w 0x2a24448422f8002 0x6ec11783a1079a 0xd1e156805d00f2 0x29d21f6c3830f51) (w 0x3f405f87b5073a 0x1f021cec421096a 0x10141ce833f017e 0x1ea1cec001080e)))) (q (q (q (w 0x1f143f4807b8b3a 0x87c11782ad073a 0x1eca1cec0fb0066 0x28ac1ce8879017e) (w 0x2fa1cec22f00ba 0x9b443f40bf94e2 0x9b6117805d073a 0x28ac70a8a890741)) (q (w 0x1e40dd822f068e 0xf3443c434780ba 0x28ac1a383a11932 0x9b4117807900ba) (w 0x21fc05f822e84db 0x9b43e5890d00ba 0x1f3403d822e817f 0x2fc3f880bf043e))) (q (q (w 0x2fe1f584b680f7 0x3ec019807b022a 0x3b2203dc001043e 0x1f5c3f687d908aa) (w 0x17431e8b0b0c1a 0x9b4498887e84db 0x1b5c36d89bd125e 0x45451583ef0376)) (q (w 0x174c22189d901fa 0x271c5af89b501ea 0x1014203822f00f6 0x402e80fb043e) (w 0x355203dc0790066 0x224c6a7891101aa 0x3d602e887b0fd6 0xd5210fc3ed0fd1)))))) (q (q (q (q (q (w 0x89c11183831dd6 0x1e40dd821f01aa 0x1d94434421f80ba 0x64410f88790f66) (w 0x64600083f700ba 0x246440980d51ad1 0x64444087f11132 0x17403c81bb01ea)) (q (w 0x2d2c0f18b5081eb 0x145403c83a70556 0x198a0c8c0790826 0x17bc01786170a3e) (w 0x139427389b50846 0x1ec00084070066 0x3d403d805d03ee 0x347c800402f8322))) (q (q (w 0x139425b83c70762 0x45403c800100ba 0x3c0c4d040f58066 0xcc03d800109c2) (w 0xbc08a80f5017e 0x1722017c0330002 0x139c2a5815d04e2 0x133403d800100ba)) (q (w 0x1e42098033005e 0x10142038b7280f3 0x133403d89c70002 0x3d403c40338066) (w 0x3502017c02f0066 0x1722019c59700ee 0x185a03cc54b02ba 0x41c28eb51dc2)))) (q (q (q (w 0x36b203dc54b0d9e 0x26cc593802f0066 0x8b43464033965e 0x14c439740bf8186) (w 0xb040c080bf1ea6 0x130c31084c50be2 0x16040da861d0c2e 0x88c4bf852d19fe)) (q (w 0xbc00083f717d2 0x26cc09f8b35091a 0x1b7451386d913b6 0xaac17b863d063a) (w 0x36b402e8b2d165e 0x143c6f0836a817f 0x102c39885c109de 0x227c23884730cb6))) (q (q (w 0x34407e8103025e 0x35cc3c680cb019a 0x324411b8099152e 0x250c51980bf007a) (w 0xc7409f86d7137a 0xcc24682ab05ee 0x2cbc59a8b2d0ec6 0x402e863d0f2e)) (q (w 0x51a05fc02f0aa2 0xeac50e8af91d4e 0xbc7e484250746 0xbc5e48b508187) (w 0x6ec28a8bf5074e 0x17407d80bf0186 0x21ec16c891081eb 0x51e000802f00ba))))) (q (q (q (q (w 0x240a0c8c597005d 0xfdc0a38b9105b2 0xbdc18e86db125e 0x64420d840b0c7a) (w 0xbc00084e7177a 0x35cc28885c0828f 0x20444898be9046e 0x51c48287cb122e)) (q (w 0x2ef4205819114ce 0x197c07d80bf07ee 0x26f400084e701ea 0xbdc18e86d71466) (w 0x51e02e8a2b0c7a 0x86c0f080ef0141 0x2e4428885850512 0x1a5c3848c5d09de))) (q (q (w 0x19cc1e189e10c16 0x12144de8a33125e 0x1b744d482610906 0x175467486d70db6) (w 0x1fec44a83091716 0x21a444588830f6a 0xfdc31e8147112e 0x125c01785510002)) (q (w 0x3d432f844f017e 0x13ba050c05d1456 0x1cc42df85c109b6 0x12d432d8a330816) (w 0x34407e81030dae 0x26454b831d019a 0x226448c82f5046e 0x212445787cd1026)))) (q (q (q (w 0x18f4050891b1102 0x3ec05f802f0aa2 0x28602e8a2b01ea 0x294437681030cb5) (w 0x12141e180cd01a2 0x98404c88070906 0x20c427e8c0b1476 0x21d411b82f71146)) (q (w 0x3a2444688f500ba 0x28ac05088f911fa 0x29a204cc0f500ba 0x294451980fd1856) (w 0xbdc18e87cf0dae 0x8dc3f7863d1456 0x1f643f6805d0fae 0x2fc07a80990fe2))) (q (q (w 0x12345de409981f6 0xdec01f40a1884a 0x6d432e84c50dda 0x33fc29681890b02) (w 0x18f41118be90b5e 0x19e436c89db07ee 0x2e2c36e8a270db6 0x2d345a8800109ce)) (q (w 0x2841d382ab0a96 0x3546978d3b045a 0x209444d88b5074e 0x2842a582ff09ba) (w 0x6ec26e88850826 0x3ec02e80a10a2a 0x7d201fc099017e 0x2ef40c883110836))))))))) (q (q (q (q (q (q (q (q (w 0x286000848d197a 0x29b430b407980f2 0xcec19e8509167a 0x104a068c6010a1a) (w 0xfc06880a100f2 0xfe07d80bf0132 0x477b842517bd 0x1de03b819280f3)) (q (w 0x2d445a682230b2e 0x3ec061841317ea 0x36b2019c02f0066 0x1e5c09f8233088a) (w 0x2c5c02e8b2d0562 0x2c0c0e481d08133 0x10cc1e383cf08e2 0x324458e802f067e))) (q (q (w 0x2c9a050c001166a 0x2660198b2f0132 0x31c417681c90271 0x38c55e802f00ba) (w 0x454000897d0ada 0x2b5205fc33f005e 0x2fc0a9815104b2 0xbc08a8b3b00ba)) (q (w 0x12dc25a84270836 0x314c5a740c3822a 0x8ac17681a9038e 0x120451988b114d2) (w 0xc2454889bf0dae 0xbc31e854b169a 0x2fd42ea83a70562 0x30c20985150b92)))) (q (q (q (w 0x45407d84b50816 0xce01f80330132 0x28bc0da84c31ecd 0x4fc4d9852d0612) (w 0xaac10b8161181e 0x35046d68853091a 0x1e5c5978b35165a 0x41fb805d0c7a)) (q (w 0xbc019859b0b2e 0x34425d807a8133 0xbb42e381a480f7 0x12d425b856d0ad2) (w 0x2bfc03c851500f6 0x17404c81151676 0xfc019859701a2 0x160c54c4079805e))) (q (q (w 0x2cd42468cbd0cc6 0xbc2cb80d10002 0x2cec360800080f7 0xcc03c807b022a) (w 0x4b2019c02f007e 0x584092403f811e 0xcc2cc802e80f3 0x2b241ee8b268067)) (q (w 0x166c1388d411b5a 0xbc1fb805d0b2e 0x139c2728b2f0066 0x1e4429407b8002) (w 0xa14017859b0b2e 0xbd418e86d7137a 0x1d8c11b863d027e 0xaac01e805d165a))))) (q (q (q (q (w 0x28201ec05d165a 0x165c6488c031c12 0x42738b35005e 0xf6597807b007a) (w 0x271c0008ef71f8d 0xcc017803d099a 0x2d4403b8bf480f3 0x1742cd82711592)) (q (w 0x139c209803d099a 0x165c03c8b4d0002 0x206a03bc02f0066 0xeac6ac881f1aee) (w 0x32c09380e3096e 0xcc01784cd00ba 0x72c0f38b0280bb 0x10245d681f5079e))) (q (q (w 0x211c4be8afd1892 0x13344e380011806 0x13e4019802f007a 0x2dc405f84b680f3) (w 0x109c03c812700ba 0x165c5de8c031592 0x271c00088470b36 0xcc017803d099a)) (q (w 0x153c347400180ee 0x319c25a8a87001a 0xbc2a5815d022a 0x1724019803d099a) (w 0x3b244fc8aac8067 0x40198412807b 0x6017859900ee 0x190448a402f9276)))) (q (q (q (w 0x381c47240338c8e 0x239202ec90f1186 0xf241d640779f52 0x1ee7c888dc80f3) (w 0x266018802d08e5 0x28632086431225 0xdaa05fc40b1075 0x3944ba84730132)) (q (w 0x3460008bd68187 0x157470382cf15a1 0x24ec5538bb90f1e 0x15d43218ef512ca) (w 0x1ea077c3930002 0x1fc4c740f585ee 0x4960718d3681f7 0x4fe5ef840b1705))) (q (q (w 0x51e0008ef91d81 0x57646180bf17bd 0x64600081610d55 0x3db202ec72300b9) (w 0xbdc0a3419385ee 0x2034077880a834b 0x6d650e8c6481df 0x64a0ddc001163d)) (q (w 0x6944ed810701de 0x284077c4bb175e 0x3e341b541938002 0x3942398df90186) (w 0x64c3c880f48187 0x64e00080a10976 0x69617f8107028d 0x72e05084bb0ffe)))))) (q (q (q (q (q (w 0x28425d81a51019 0x1fe40b28d7a83a3 0xd1406185170a36 0x42c08485810bc2) (w 0x18a464684290a5e 0x2f7c40481470c56 0x1fcc3fe82f71906 0x72c6fc8597100a)) (q (w 0x1b8425d81a50326 0x2b945d789db0c7e 0x74416480a11346 0x12ec0d288110002) (w 0xd1462f41098142 0x165c0a088db0d76 0xcbc1fd85810bc2 0x320c646862b0c52))) (q (q (w 0x259437089db0e0a 0x154425d863f175e 0x22cc41688d7113e 0x237c050800105ee) (w 0x426084819311c6 0x3be2cb800101dd 0x37e433182f70e25 0x2ebc4ed8f030976)) (q (w 0x3be08480ef0002 0x198a085c59f00a5 0x191407741479e06 0x185c29085ca81df) (w 0x32c410b810a8327 0x64c237410b8002 0x696220844b0327 0x3d43cc86e10215)))) (q (q (q (w 0x3bc46f84bb0b2e 0x37e45f7814681eb 0xbdc46f86430976 0x408480ef01ea) (w 0x165c03b805c81df 0x3bc48a864b0976 0x4fc409405d8002 0x192c47284bb1bf2)) (q (w 0x4077805d122a 0x2a3c029405d89c6 0x3be1c98b9280ef 0x441d8bb31015) (w 0x11c40728d3881eb 0x280407a41098012 0x1ef207ac001175e 0x266440188dd07e6))) (q (q (w 0x1ee2085cbaf01ea 0x43ff88bd1b82 0x14c000810a827f 0x40da859f0816) (w 0x72e2978f208217 0x238c46d88df0f7a 0x449d80f50ebe 0x42c27b81090816)) (q (w 0x135425d82c9027e 0x230207ac05d09a6 0x3c1c07a41098c92 0x34e405985d081eb) (w 0x259c18e410b88e2 0x18fc3708a2b12c6 0x9a4406413f8002 0x12845d98fb71022))))) (q (q (q (q (w 0x11cc23883410816 0x1dfc572813f01ca 0x24ec4d18a010dc2 0x166c0298baf0c7e) (w 0x2430f82c90976 0x402e80f50b2e 0x1dc46f413f9e0e 0x440182f50b36)) (q (w 0x328a03bc0f5027e 0x85c18d40f581ce 0x17341478738827f 0x26942a18d7d09ee) (w 0x17b430b8f0313ca 0x78602e807703a3 0x159416085610a6d 0x26940f1cd7d01ca))) (q (q (w 0x17b45bd86171e06 0x17403b81e113ca 0x7860da84f680ef 0x7d619a83330b96) (w 0x2692085c1e10215 0x7de4d881e18916 0x176164805d00ee 0x22dc50e80bf11d9)) (q (w 0x2fe515832080ef 0x87e32286491235 0x1d243d084eb01dd 0x6ec3c7840b044f) (w 0x1fec449830904ae 0x87c44288911132 0x45158c38845b 0x3cea119c21f045f)))) (q (q (q (w 0x46a78cf91e86 0x27a47ef42578466 0x135c12b8ccb1956 0x174116859f02fa) (w 0x95e2718df90976 0xc8411188330f99 0x8cc6a7863f0dc2 0x814000821f1456)) (q (w 0x17411682570b46 0x194c46142058976 0x205c2438dec845b 0x8166fc82050882) (w 0x30c0298f4310d1 0x10a4000805d0b36 0x165c6fc84e317be 0x95e2208bc68467))) (q (q (w 0x17444b82331125 0x1b8405f4233840a 0x9a6000863f04c3 0x3945998af11ba5) (w 0x87c566826904db 0x138c6fc859b02fa 0xac61ff8c0e84d3 0x8142cb82690465)) (q (w 0x410f8bae840b 0xc2425d807b13b6 0x1ee10288e51006 0x237c2cd8a8f02f9) (w 0x2394401830900f6 0x1ee0008df9040a 0x2e2a0aec15d121d 0x191447242059a96))))))) (q (q (q (q (q (q (w 0x2561ff8094843f 0x22643fd88930f6a 0x28ea119c8851122 0xffc07d4269845a) (w 0x353c40587ab0726 0x6a41348a3b1c76 0x17443d282a100d2 0x149409581270c3a)) (q (w 0x11bc23885d30a46 0x45668c9f0326 0x1ee41558c0880d3 0x22ec45e87dd10da) (w 0x3ac430b40fb8ffe 0xe4c2e987c51212 0x276c513849f0c52 0x1b5c36c86dd132e))) (q (q (w 0x2b340008309063e 0x9a638d89628327 0x20343e783930556 0x19140c9880b0ff2) (w 0x1a407d840b0002 0x1fc6e286d680d3 0x1f341c98c1d07fe 0x243c48a88810fe2)) (q (w 0x1a600080691186 0x3ee07289e913dd 0x2464f823300d2 0x167c0be859f091a) (w 0x1e46fc805d0976 0x12340d284d707a6 0x264c77e400980f6 0xc2424a817d00d3)))) (q (q (q (w 0x237446f821f0b3e 0x12ec00488e51006 0x19145d740099bf2 0x192c0ae40798002) (w 0x12845008079122a 0x411983e101fa 0x17c454c840b091a 0x2a6424681470b8e)) (q (w 0x237c04a87bc80f3 0x22cc472880311ba 0x17425d800900f2 0x2a3a004c07b1bf2) (w 0x1e600088bd045a 0x5763e181610f65 0x64e1848c531af2 0x20243d5807f0321))) (q (q (w 0x2b3403c81930ff2 0x9b406140798c8a 0x307403f89ae8187 0x22043f887cd02c2) (w 0x1e44618907122a 0x37e40be8acd0186 0x170c2b8859b0352 0x2c1c26b83d1028e)) (q (w 0x165c54c82570852 0x1ec2468f030012 0x6fc3fa40099bf2 0x1e617482e70496) (w 0x1ee0bc80e71665 0x30e442883b1121 0x25c20beca3f15a1 0xa5a0c8c5d117aa))))) (q (q (q (q (w 0x64e1288ecb02e6 0xa92034c06915a1 0x71409c41a58c8a 0x8ce1568b30843f) (w 0x21ea12bcc1d0fe1 0x20ea136c90102c2 0x12ec0e888970c92 0x42c20588911112)) (q (w 0x22340f084d509a6 0x8cc36d83208217 0x14bc16cc217054b 0x223c0b088930623) (w 0xab42cd80530b2e 0x443488970c92 0x2de40f18616868b 0xd142f681e393ca))) (q (q (w 0x42c44681e1134a 0x42e02e8009110a 0x42cf8f4300a5 0x4041c886e4868b) (w 0x102c250849f020a 0x5942e984390b96 0x291c29782330c16 0x28041a284f71172)) (q (w 0x22f44d18baf125e 0x3d3443689a506e2 0x23043ff88bb0212 0x226c41288b71166) (w 0x400484bb116a 0x23e432480768213 0x44d1407791b2 0x1f141158240868b)))) (q (q (q (w 0x24240888217153a 0x3f92120c7e90e1a 0x85c54e822b1ece 0x20ec46f87e113e2) (w 0x167c0298c9f0482 0x41ad84730196 0x6d420584291e0e 0x12ec03b89a503c2)) (q (w 0x42c08484d309aa 0x98439242418012 0x85c0da840b093e 0x21e443d839303c2) (w 0x14c120887110ea 0x134c26a84bb0b3e 0x478381090012 0x1b1c0658c788483))) (q (q (w 0x102c31f8aed0ba2 0x98600084bb1076 0x64439481111c5d 0x64657685cb17aa) (w 0x14bc51c83ff0f89 0xd1e47f89090f8a 0x1ef429782230561 0xd1c41d88db11be)) (q (w 0x238c130890c868f 0x168c0c8840b068e 0x13dc78384d514e2 0x2425d807703c2) (w 0x6460008bce80ef 0x90408480770215 0x2f6c513846080ef 0x21fc43b887b0a5e)))))) (q (q (q (q (q (w 0x41208f0700ee 0x21b477382d880ef 0x3d3445e88b90a5e 0xa92084cf071182) (w 0x85c73a81610a5e 0x5340a888e911f2 0x13544d280a502a6 0x33dc3e3410b89a6)) (q (w 0x1a7437842419202 0x57c1ca8353037a 0xf8c1f281fb03b2 0xffc03f85af03fa) (w 0x8ca0dec0010f86 0x329c0fe42338a5e 0x9040de81610466 0x1b7449b89ff144e))) (q (q (w 0x2b2419086d70db6 0x14c783844f14e2 0xc420dec00106e2 0x236c46f82ad02c2) (w 0x17408581bd11c6 0x14c0848f070aa2 0x2403b85970b36 0xac43d9410b8002)) (q (w 0x21ec29782171456 0x3c1c085887f10ee 0x165c2cd80530212 0x1cda03bc00100ee) (w 0x12340e841098002 0x3dc2085c00900ee 0x78c4d241bd9d1e 0x159428385ed091a)))) (q (q (q (w 0x1de00480770216 0x102c44b86490185 0x102c13440c383ea 0x42cf81b500a6) (w 0x42c4a58f5a8217 0x1f6415d80c30ba6 0x224444b86490726 0x26940008893110a)) (q (w 0x12ec26a84d303ee 0x1744448009111a 0x258407a8cf48187 0x1ca44d281e11796) (w 0x42e3878ba30a1a 0x41c98b55093d 0x1ec66580fa836b 0x42c28384f703c2))) (q (q (w 0x30e06180770012 0x25820f1cb011d59 0xc1a0facbcb00c6 0x39423984530682) (w 0x223c449852f0c92 0x187c0fb8ccb0b2e 0x1dc06188970012 0x3d407d40c380ba)) (q (w 0x141c4d281e11996 0x1dc06180090216 0x42e18686b28187 0x17b40fb879f1349) (w 0x30c03b805d111a 0x64c747405d8012 0x4f40fa830b061a 0x1344214845900f6))))) (q (q (q (q (w 0x2f4c14c41938bda 0x13dc0858ecb13ca 0x116412884d10326 0x166c27b41938bda) (w 0x30c0c9805c83ef 0x2302004c00900ee 0x422e405d957e 0x30e00084a280ef)) (q (w 0x127a0c9c0010941 0x423142338002 0x9a6000846484c3 0x129a152c00108bd) (w 0x41f142b18002 0xc1e00083e485b3 0xf9a188c00107bd 0x450743478002))) (q (q (w 0xd560008b8086a7 0x24fa1adc00117a1 0x43d343838002 0xe76000863e8723) (w 0x25921d0c001175d 0x45ed43a38002 0xeae0008b9c874f 0xd321d6c0011799)) (q (w 0x460d434d8002 0x14e00080528763 0x27321e1c0010e9d 0x456543cd8002) (w 0xf4e0008c20879f 0x2e7a1eec0011765 0x44a343df8002 0xf960008c6e87c7)))) (q (q (q (w 0x263a1f3c0011299 0x45d843eb8002 0xfbe0008ebe87db 0x19921f8c0010d95) (w 0x478643f38002 0x104e0008ef48803 0x3c9220ec0011e2d 0x455c441f8002)) (q (w 0x10e6000897a8847 0x2832222c0011e55 0x460244478002 0x11460008b228897) (w 0x2742229c0011ae1 0x470844558002 0x11760008bf688b7 0x2a3a22fc0011e85))) (q (q (w 0x479344638002 0x12660008f7688cb 0x3e2a24ec001148d 0x44aa449f8002) (w 0x128e0008fac8943 0xfa2252c00119a1 0x44bc43e98002 0x12b60008df4894f)) (q (w 0x2a4a257c00112ad 0x3f415840018002 0x3541558a848963 0x136e5e082608967) (w 0x277226ec34904d1 0x394070836f86de 0xc4012838a89c3 0xe4c78288cc804b)))))))) (q (q (q (q (w 0x236c31888c48063 0x13be41b84e889cb 0x16c42d781df0a7d 0x14562cf80528a23) (w 0x148615e8e230c35 0x151466183690a55 0x18e45f5840886d3 0x9161228eba8a47)) (q (w 0x30ba294c0df143d 0x2c3c2d6453781ce 0x464698820a8a73 0x35f42a6453d838a) (w 0x153e11187c88a97 0x2b722a9c18503f1 0x14fa2b0c00d0e06 0x154c157456d831e))) (q (q (w 0x1b843578f34855f 0x160e0888d008aa7 0xe722c2c9db0741 0x6cc1d645918dc2) (w 0x16561778446875b 0x3bf2000c6490001 0x2edc18845c98612 0x17667568dd08baf)) (q (w 0x4da2edc24f1d55 0xa7414c8175049e 0x2f2c7f183148bbb 0x133412386b88bc3) (w 0x1bf416c4247862a 0x17be15f82988bd3 0x38d22f8c59b1469 0xa722f9c3f50b32)))) (q (q (w 0x1766071810d0bb2 0x34ac696814902fd 0x3e0c5d289e482ff 0x189620881088bff) (w 0x30da31ec4110561 0x321c53d463f89da 0x194e6ca84308c9f 0x9a232dce0504d1)) (q (w 0x28044e481931e3e 0x9a232fc6ff0e02 0x26345e0831114aa 0x3162331c6c30d8a) (w 0x13a4266859903a2 0x6947838f03136a 0x3c0c4da84e915ae 0xe8c1a51e0e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1139531660124684344),(4,1094496220117393614),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,80273610948624),(18,8560262142083443318919),(23,3383424),(24,6774904233079173723743311811403790),(25,16912490617),(30,34758831188952601950634006),(31,113809789468807),(32,14362820694),(41,1425454),(42,601708682971479263127449272524),(46,9298276038911934242894),(52,38690238422652148917960751),(54,16616688715103144019930474951534026758),(59,1540279456911474758),(60,73450656103665879947215002),(61,8966158069546815512711),(62,82209907568657337390530567),(74,37783101309053563033591825),(75,972895731106586825),(76,118761685377159),(80,16644055165),(82,116561924391024),(95,1441288232415264816),(97,1558296054712582170),(98,1035947225669755014),(99,32340979549718945017839630),(104,8389091376),(119,109412398870107956041179215),(122,972895730502393991),(125,8966085996559346057350),(132,576511335945879578),(133,9335147005211651268781),(145,1099011914909573335),(146,118209513709706),(155,91819019944070),(156,94018043199622),(157,98416089710726),(158,124804368777350),(159,11806492730052850417711),(160,14905419600110310195234),(161,13577857542692556046415),(162,95117554827398),(163,1121530463070650568),(170,990912328974688403),(173,120410416005259),(174,1035927973007777808),(179,10846928735012546469894),(180,10847144907794660253719),(181,10847144912192706764806),(189,2332724719933924086383570313297926),(190,13392899209596144156732),(191,623978908260229533159916683398),(200,8120623152),(201,1558296054712647706),(203,932343540901691539),(210,2064513),(213,626468388938756412872705859722),(216,120960977576075),(218,32342160285473544417697806),(220,163425616307353245215308726278),(221,2596457948433337581060219975884860),(222,76473745663674068514472104),(229,13577348635934461648913),(230,1053937981860438154),(231,1053944578930204810),(232,972895731240788097),(240,1139536064883138775),(241,9150679538086008168583),(250,1094478076094898315),(251,15436898479),(258,11806898060618396786717),(265,13577348635934796931113),(271,842269349062525062),(274,1450158),(275,562188345865896851137014916450586490265679),(276,12148154536),(278,138552290164797),(279,136351656706108),(281,1558296054712647754),(282,1089998668676251814),(285,344407132008025972183677077369175869145223),(286,11289668611578937106450),(287,76171477315281164491440278),(288,91282385387625001750233135),(290,968375087236817043),(291,329432215540722745225565854967342843445387),(299,11807051182457515073583),(300,1089971177462849682),(301,1089973376486105234),(302,52174511276858908223245567086349860904),(304,1540279456911376406),(308,1540278906820018198),(309,1139544860908798132),(310,1035927977369919527),(312,9335174031209676865718),(313,139102986346675),(321,977398780709626007),(330,842274297670394003),(333,1062978719843696715),(338,1540279456911474710),(339,123617129618052973334986786),(343,411078048925822023393198867443441444667426),(344,1558295504352788506),(353,16644513974),(354,1441222253261217809),(358,103367400792108542938767439),(360,7505387856700126030729720984199195),(364,1504246261309063182),(381,11585118260682304167978),(382,960671695881713977011655163933),(385,15089999657227509891106),(387,1504246261309030414),(392,1504246261309063238),(393,128106997809320),(408,14499591248083033849922),(418,3440768),(419,1504245711217672206),(422,12322888955985366491143),(424,12027664488512367419398),(425,8389001245),(426,563016481593032760),(428,7674777890850203615367),(429,576491542320398358),(436,5050891987919620723782104919621766),(438,842270998598467723),(439,4706088545755149215797724698706054),(443,2329668603827925542803029412029136331589442111276283396130),(447,8929210537655118815371),(449,576527280542253112),(455,2028466290842674116885172300431366),(456,4612231017761558331496),(461,12175256455500821782538),(462,3539072),(464,3408000),(465,3506304),(467,3473536),(469,35063091961364546388115530),(470,4722848400468722704410),(471,73148720008353628869181578),(472,100953275899619970961244239),(478,13429788193594314154028),(481,32342381650910976496189482),(482,11142189231282564972561),(486,100953792367898544210264078),(487,68723436568618),(489,4722780864068108902429),(493,138551150149809),(494,12765561280206010277917),(495,563012083009781840),(496,1135009922515615898),(497,4722884455657577693222),(498,576524531696156754),(499,544999334170386520),(500,188030850195478),(501,24181431311148993462222862),(502,576529479565672540),(503,563016481593065532),(504,576493741612089370),(505,27808651491857247890653210),(512,4612194984014454849553),(518,8633923006042299809964),(519,38689869442725882091987023),(521,28455182449),(522,1049465171377447046),(524,12470404365078758055954),(526,563012083009732650),(527,63145347830456800377835441619514777626),(529,4722848401019082522671),(539,921139219441970303187357696050),(540,563012083009585200),(542,11843327642267988451354),(546,68727060521007),(547,8590426160),(549,8458366497383761163934009743867930),(552,4722884455657577725994),(553,576487143736950822),(554,4722830383871055749134),(555,13651113095330943262770),(556,9335174031210079281335),(557,255041945181199821217651351566),(558,576493741612023834),(559,66528037232687),(560,1657437924784668726),(561,7583793199),(562,4722884429816101527578),(580,1121521666105204940),(583,9187568539678377894089),(586,14020088508102268911645),(588,623996742129907795524573659192),(590,4722911480553876947000),(591,4722929496602325114972),(592,4722875446807444709393),(593,846820508149126327687409426454),(594,576527279736946744),(595,70372502659089),(598,846824135369716858559388114966),(599,4722911480553876881456),(600,1558330689328922698),(601,31435871731111196889571353),(607,136128400889713847613745612530154444308486),(616,1099011913835569335),(620,34760233285634986286137366),(621,1932092624492609558),(622,12618036865013211848726),(623,1441222257623244817),(624,4706088545754927845858890942316695),(626,827013467521006100751174983694),(631,9187568538578396356792),(632,76171514204267911373545639),(633,16242262243),(635,15705358563),(636,16242229475),(637,1859759),(648,4103511361042210280158765329497078970909524002),(650,1892398),(656,1121515066753458342),(657,76472675630910159806070972),(660,972895731307700371),(666,13208413748962376736809),(667,972895730905047175),(668,911199132516133065542171721776),(670,542274261241364605049249054859),(671,297137347494716228791800496162),(672,891425031574052344718489354278),(676,136355080093896),(677,1049465171444301974),(678,128108541313192),(679,133048558297137),(681,130872972157224901929197582),(688,69521167655635012883234963),(689,9187505489833484738763),(690,9335174031210683580598),(694,297137347494716231541116469282),(695,8670992143371883397274),(701,111829881547431942942285874),(702,76473745605103084304244904),(705,129205167079563),(706,3121280),(707,2515288693821595256373964144181282),(708,1441222253194059793),(712,2629760),(713,138554371817644),(714,12684623920),(730,1121529912375042229),(738,9187573050425635963059),(740,11806492736653476880413),(747,12323415951908559994950),(748,7932942225992777425031),(749,842273747041968275),(750,6899911046515867697290),(752,4929195050789858443869563278016651),(754,5132066197011861529530559872229564),(755,13724918087124272185396),(756,1661872248267030542),(757,10884029392041627942946),(759,1121496924475957398),(760,8080619773467974385802),(761,8154397743114857177230),(762,1139544311555596466),(765,1117027414004367540),(766,9298262528113656627335),(767,626472924476817994562208727191),(786,4722884447410435317786),(792,12322888959833724805134),(798,12765664862997775466522),(799,2332742055024220923773504356761679),(806,14351864145614343323654),(807,599233709292125307270466068654),(808,14499438098204019736582),(809,8929210537655790100622),(810,14315123789751604543522),(811,2312442300355490579888528234397714),(812,14942159955973048975366),(813,1364638521352568854),(814,15089887040847405711394),(815,101252776682423326230593606),(816,101717040849064),(817,770065203435651097029996232726),(819,3547451),(821,108202661326189092844003375),(822,3186959),(823,3318031),(826,3514641),(827,3547409),(829,3514649),(830,3547417),(833,3547421),(834,14499591230488700059682),(835,9187573052623585460403),(836,14794739135668052885538),(838,126034796609696959604080660),(840,3186983),(844,3187015),(845,2150183023526277184971203076702218),(847,1026941675816779983),(848,1089970077414260850),(849,3219763),(850,1139547610627350707),(855,3547439),(856,145657470096019569166547280476480911769634),(857,8966176069101918019757),(859,1139544311555612853),(860,8634067138824709456011),(867,3547447),(868,1121515067961442473),(870,1026919682631098536),(871,125359158419656),(874,80273610948675),(879,129361814882706616266219546),(880,3547457),(881,14942313105852063088706),(882,2028448957264014187361744988487686),(883,1035908187906162790),(884,1089951383434608754),(885,80273610948720),(886,15052993570294320398402),(889,7627107077052457967525339045756980),(890,136904768422005),(892,927808049665204302),(894,3023183),(898,3514703),(902,1053922586415644778),(903,1094498968694874259),(910,69521315270132644193656966),(915,136355885244595),(917,1441220604195176496),(918,8634008574435555172495),(928,2271889873848535090615370251567138),(929,122408203798455938494070850),(933,32644945066125572801159182),(939,76473708765686721662124212),(940,284758853980834210783664201807),(942,118761216123083),(947,284757342233196325944452268046),(950,35063091988392191935791142),(951,35063092006408789468790858),(958,100949254004974105169363023),(961,1139547609419415733),(962,136128068501605072126751667825461067702278),(964,8929291605748087439565),(965,2842959),(969,990912328303599755),(973,12359881541468409315402),(974,101167352135815),(976,9298276039463033012434),(977,1121529911972389045),(978,7600864798369482096774),(983,9003105606939157643476),(1001,80273610948632),(1018,1026919683100868776),(1035,133605831188693),(1037,819735405792378934),(1041,1441222253462618141),(1043,927821796849270862),(1045,963869287847886934),(1047,981864992377716826),(1053,4722848418613416312911),(1055,1053958323832209555),(1057,1544798451580813394),(1061,1135006073687965820),(1166,1094495120471548102),(1167,11677868081),(1168,196819561537603),(1169,196819561537571),(1170,136347495833649),(1171,1094498968963309715),(1172,3383655),(1174,1117027414004408500),(1175,3449209),(1177,508937547372871694),(1179,3383599),(1180,13872496542763753201752),(1182,11142315338119445266446),(1184,316949223900487379383126261798),(1186,3481959),(1188,69520134534379144305860742),(1192,100615380738099),(1196,11142297321521979711530),(1197,103366642720795),(1198,126451958202425),(1200,1094478076094898346),(1201,175929444204591),(1203,7516692539),(1204,100617260548135),(1206,11142315338119512449038),(1207,911162559004888571988586995760),(1208,1094477525801844870),(1210,118209782169742),(1211,1396182408629731366),(1214,118211527385238),(1217,4722875449006535180336),(1218,139104596893867),(1220,1139547611231568050),(1221,963850593868234838),(1222,3481935),(1224,3449143),(1228,3416379),(1230,1134987379708313724),(1234,139103523545288),(1235,1121521666105155791),(1237,111225898279992691517685777),(1238,3481903),(1242,125358554357967),(1245,76473745663678469782593736),(1246,3383607),(1250,777500098112323837167787278395),(1251,16980418780),(1252,3449175),(1255,7302553858654636807934968194465862),(1257,2810191),(1259,307042983687456028022492430370),(1260,9335079442422691332250),(1261,3416445),(1263,113811198787734),(1264,14315123807345938333762),(1265,16980418748),(1266,1139547611231617208),(1267,133606032556210),(1268,8966085996559346000006),(1269,120409073827982),(1270,986407080079843475),(1271,824241204979908742),(1272,102814740168794),(1273,96217603424395),(1274,102816082477195),(1275,284757342233196325944452268058),(1277,1139547611231699122),(1279,3383631),(1280,3416411),(1281,27506309415048039130251290),(1282,1139547611231748312),(1283,16711983319),(1284,8929260079443331440723),(1285,16911933499),(1288,126456320278589),(1289,133053390143549),(1291,138554169442365),(1292,13208413754460270542886),(1296,1035923583082487942),(1297,8929210537655454359691),(1298,16711983288),(1299,3481969),(1301,16644489273),(1304,3449203),(1305,3383667),(1306,8634062630277010899082),(1307,846779546565034131),(1312,1914089222441615402),(1313,1661892041892446258),(1314,103366642786347),(1316,102816753819802),(1317,139104597278893),(1325,2170465435547780508135207559380998),(1326,3416435),(1328,1117021357562339383),(1329,117653516001335),(1330,4722636725238720970766),(1333,120409074057386),(1334,977399330868134008),(1335,9335174026259726770348),(1337,316944991036607069319193665562),(1340,130306826453197),(1341,120960977617083),(1342,11437445227251558113302),(1344,10334953487),(1345,13208332681418425950255),(1349,1441222257623359536),(1350,113643749955255696299327544),(1354,18136064262251954405949466),(1357,2028466291749516060052333485178886),(1362,66801232157986431163744398),(1363,3481963),(1364,139104060407989),(1366,11585073225236054728730),(1368,3416427),(1369,139104060145781),(1370,1103514963975757970),(1374,120409141239978),(1376,2941275),(1377,1058466323049865370),(1379,8633918497494601515146),(1380,1425457),(1382,401455),(1384,14020088508102268911676),(1385,3023191),(1387,9335079443522538561735),(1389,8486470663288824971407),(1390,8486470663288824971398),(1391,118211393167510),(1392,1094495120404332698),(1393,13577366650333239574576),(1394,3449191),(1395,120960977551507),(1397,118211594215559),(1398,8412710711340798935190),(1399,936862535503896711),(1401,120410617782426),(1404,125358889951436),(1405,968389382498336903),(1406,68916889258322026401718422),(1407,136904500256972),(1408,16644513965),(1409,1090000867967975594),(1414,930969599781064652067789275161),(1415,136903694680169),(1416,136903694032953),(1418,76473745663672971553325268),(1420,8486326530506415587462),(1426,13577380161132188794897),(1429,9298280542513307254996),(1433,1094477526070509718),(1436,100617260679225),(1437,129207314784410),(1440,1094477526070542490),(1441,103916131229862),(1442,1000352270272777460026809008157),(1443,1666466560019808338),(1444,9335169527061367455961),(1449,1139547611231781084),(1451,12618469225971206258775),(1455,1139544861848600780),(1457,1121530462131003561),(1460,963886330949066886),(1462,1094495120471548054),(1463,103366643761291),(1465,76473745623141674552754376),(1466,1094498968963555482),(1467,139104597270716),(1469,136905573990569),(1470,118211594494102),(1471,1094498968359362743),(1474,1139544312092729548),(1475,136903627784342),(1477,175930249510941),(1479,120409141239986),(1481,13356005721448725102666),(1482,124806851911818),(1483,134702725243050),(1484,842273746773524627),(1488,76472970648196653763477643),(1489,1099011914909311159),(1490,76473745663674071132086487),(1491,8929061902373466046630),(1498,145657470096019569166547312004427082432546),(1500,3514715),(1501,113809789468811),(1504,3514711),(1505,940909693458729988909940834361),(1506,1139547610359202005),(1509,1094478076094898330),(1514,118761685926023),(1516,127005942538375),(1518,1139544861982884040),(1519,8486475169637500305608),(1520,1121523865061089449),(1521,9187577553475574882504),(1522,136903963369680),(1523,8486331036855090659496),(1525,15906570445),(1528,13208413754460270772294),(1529,116010826260627),(1533,4464621029226359226415),(1534,1058466323049701515),(1535,1121529911972421813),(1536,76171514204267911373553831),(1537,14295900366),(1544,1040450275608510671),(1545,14295916750),(1546,1139544861915447469),(1548,896316943107276935),(1550,1441214006856900633),(1551,1121530462131069129),(1553,133603012305043),(1556,972895730300936330),(1560,6936818045462168944774),(1561,8929070911221921120426),(1563,2170475350252355925755882562535503),(1565,9335169527061367193780),(1566,1139531116543705242),(1567,13318846477486608433158),(1569,9298276039463032791218),(1570,103366642786331),(1571,120960977551547),(1572,76473708765686172980248776),(1573,3039579),(1576,2744641),(1580,8929206035155875692742),(1581,103375480398456633684475911),(1584,118207567044679),(1585,1630361895557636173),(1588,76473192009122789901680778),(1589,76473524199153047258488986),(1590,1135043461982617789),(1593,73146911988722182323912850),(1594,8929066404872709161106),(1595,8929206034605582499975),(1597,226507985715248),(1598,8929215044004330766538),(1599,1090000317138518221),(1600,101167351947411),(1605,599233709255209296722970951818),(1608,1089990971021205705),(1609,8929264583050610270409),(1610,1666466566462398514),(1611,599233709292125307270466224332),(1612,1117010367546597430),(1613,1094477526137757862),(1614,2150183021712667094620374800023562),(1615,127008090284167),(1618,8929061901822569136274),(1620,136905574121529),(1623,1441222257891827768),(1624,175930249535536),(1625,1139547610493149365),(1626,1139539913106481325),(1627,1139547609687875765),(1629,15089945614031377539106),(1630,1135044011537080521),(1632,247605539200129040543652315146),(1636,1094502817254269082),(1638,1121529913046376658),(1644,13355924648406880313355),(1645,1089990971155439762),(1646,1040450275608486035),(1647,1544798451580682290),(1648,1666466560019677234),(1649,76473708765685620539818156),(1650,12618090910408166268950),(1651,12618090910408166268998),(1653,136351656124432),(1654,9187568545176204550346),(1657,100059182407697),(1662,2535600816102142132265419658395682),(1665,14315123789751940145186),(1666,13429788193594314203180),(1667,1441222253462593561),(1668,102816485294234),(1669,819754099772031030),(1671,981904030141407378),(1673,282280555164959807612756787240),(1674,842273196279382070),(1675,1094478076094660755),(1676,139102986313901),(1677,1121529913046163637),(1678,103366643761299),(1679,117659959222411),(1680,1630433364417462314),(1681,35063091988392191936053318),(1682,1103514961828012178),(1683,1950085030084952078),(1684,8966144560948835467414),(1690,824256598410469415),(1691,98416425255046),(1695,1094498968963571890),(1697,3367548648892260790728930442054176270729756678),(1698,73450582456316567458594962),(1699,8929066404873044705419),(1701,119852807692343),(1703,16912351293),(1704,1441222253462552605),(1705,1139544861915775181),(1708,118207634554904),(1711,1139547611231649980),(1712,599232499111764944048062873734),(1715,111829918476942290041921591),(1717,1094503367748239538),(1718,15369437304),(1719,1878064824006098994),(1721,11437499272096421175334),(1724,4722636725238720970790),(1727,8929061902373466005673),(1730,1121530462130905270),(1731,134706416558269),(1732,102816753819818),(1733,69823878784448976383066262),(1734,1117020816129319062),(1738,120410684416142),(1739,1139547611231699154),(1740,100615448510550),(1741,15705333967),(1745,76171477315281164759916679),(1746,101167352037514),(1749,76473487157030168680571050),(1751,995415378779332754),(1752,1139544861848338604),(1753,1139531665762648237),(1754,1139539362880913579),(1755,833262149740863630),(1756,977399329055998120),(1758,134156727500975),(1761,968389380350853254),(1764,37783396502000237560561704),(1765,12322906976431257542726),(1766,55919534564749182701256838),(1767,96217066496016),(1769,73450729886136376067539078),(1770,118209245298823),(1771,968374534997622918),(1772,968374537145409671),(1773,950362337122140307),(1774,136903627686038),(1775,1067478470576758987),(1777,73146948904731627220058258),(1778,806229005225246854),(1779,70730720754632786724634790),(1783,1139547611231781052),(1784,8486321992267675230262),(1785,1139513522210095274),(1787,842270998598467727),(1789,1121530463070388391),(1790,13577348635934797389872),(1791,13577348635934797389871),(1792,1139540463399272636),(1795,12765628834750780792858),(1797,4908912642396202648349303235002568),(1801,9187528014429429596364),(1803,9150242661980829327447),(1804,891813343278465159),(1805,828762946549137542),(1811,8597218685024632193230),(1812,599229175598796675348692066443),(1813,968376736503939206),(1815,6936818041062713122950),(1816,1026942225773961431),(1820,73146875099735434166681735),(1823,129204830519342),(1824,13208386729564038815782),(1825,981886983415644295),(1827,108202698242195238399959087),(1828,4125806661722910743014263376384913609589063714),(1829,981899631557959818),(1830,74055635513298410416554126),(1831,599232499111769452597506064552),(1832,9298194954321929101383),(1834,599232500292500697545736077446),(1835,101167351849095),(1837,9187577528183787217063),(1838,133602945056915),(1839,9187577528183787217046),(1840,100616790794378),(1841,788210208736362608),(1842,9298276032309361516649),(1843,1099011915244781735),(1845,828762948495360138),(1846,1121523862846480534),(1847,9150675058121249792105),(1848,9150639029324163661929),(1849,9335174031209609511092),(1850,9150404814659709632569),(1851,100615649910926),(1852,136351186878542),(1854,13355924648408021327914),(1855,9150688575523980214422),(1856,465521978879489530049099808910),(1857,103366643605651),(1859,13651113095330339184727),(1861,76171477310752275358351477),(1862,4787228084062333391904306187575434),(1863,124806650757288),(1864,8412557571359201657000),(1865,1026919682631073959),(1866,1135041812513841332),(1867,1089984367172657233),(1871,15705333935),(1872,108203325485551235583762502),(1874,113643749955257346237980728),(1875,1094495120471548039),(1878,1094477526137757831),(1879,68915671629080378624761991),(1881,103367622207080622914215958),(1882,136903225057464),(1883,623997043402050974995499638963),(1884,76473708765685620539818161),(1885,968375087236792467),(1886,69823878640316744065187990),(1890,9298280542513306992820),(1892,11437499272096421175318),(1893,1121521114201645228),(1897,936862535504150679),(1901,98967590600728),(1902,833234658325659677),(1905,9003105611335123452051),(1907,8486430115490425069607),(1910,1089984367172116495),(1911,98967590600720),(1912,1035926881885814886),(1917,1139544311555645621),(1918,1441222257086529583),(1919,11437247068317056942099),(1920,828762948495401098),(1921,16711983320),(1923,2031745),(1925,124806113878154),(1927,2434178864865948503441732438204450),(1928,6863017558368784269427),(1929,1010195646232350740450671951938),(1932,113811198754843),(1933,14362353750),(1934,10067492891),(1936,1657386792259280913),(1937,8966135553199758000274),(1940,13872496542763753201720),(1944,549957784193497929607120731413282958934050),(1945,950361788171845811),(1947,73450287285873046319087750),(1948,1441290427814051887),(1950,1139547609419653304),(1952,2434178864865653283477311055216692),(1954,8634098644228005576842),(1955,13208332681419566997542),(1956,1053955570891857998),(1957,1117005962520502327),(1958,1117005969499996217),(1960,98967590600816),(1962,33853022344527157685223464),(1963,108203104088588605979025455),(1967,1053944574902657067),(1968,8670956114573656211590),(1969,1035889492785487943),(1970,4746623651983399795855580090941575),(1971,981897974504611855),(1977,69521167673662056447795350),(1978,9298276039463033053394),(1983,1040450275608486038),(1986,9335174031210347692199),(1987,69520577260745462375579798),(1988,916151800548492185391416082482),(1993,128658297176111),(1994,1040432681274458250),(1995,1094495120403906699),(1997,12618662935181008764995),(1999,842268248477089926),(2000,66526426882064),(2001,139102919524560),(2003,284758551601751309691830812694),(2007,111225787635561995961163824),(2008,100949475365900790123339790),(2009,827018908129880212049360511023),(2011,1035947767908229147),(2012,842273747645841542),(2014,66527970402391),(2016,118209849516210),(2017,19084608424911073897227272737965378333444705984738815713230877),(2019,601709891971126388097375912136),(2020,1094495670428688586),(2021,136354944974926),(2027,1035948324442980491),(2028,69521167570066619963170950),(2029,56524071293057988176167024),(2032,8929174493463661822102),(2035,73148683042805687247913099),(2037,842258351731556380),(2038,102814740168816),(2039,133049028067385),(2040,986406528176316550),(2041,842257802512646278),(2042,1116993322700849286),(2043,968374536943911051),(2044,932345739924947091),(2045,1116995522328051832),(2046,599229175598801197092744413318),(2047,626468388938715869480406302854),(2049,133605830647955),(2050,109412029908202684592807978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2538128 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x694332c59d1789 0x3c1c24681d11e0e 0x19a62d0822483a3 0x2dca339c64b0149) (w 0x1014339833d09a6 0x19e678381a5080e 0x237a340c64b1221 0x1a2e32588cf0822)) (q (w 0x273c1348021187d 0xe644a28bc10a3a 0x16ec1e187710ee6 0x237c484890109da) (w 0x233c41e88a911de 0x186c13a8f508043 0x1a3e5b189851b62 0x4041fa83410041))) (q (q (w 0x2ee40fd819300ea 0x16ec3ba87730d5e 0xf0c1c6868f0ba6 0x2034480837109da) (w 0x192c05288df1212 0x12ec0d486010d16 0x69427484d509a6 0x1a02010c5a100a6)) (q (w 0x2b3401083c3962a 0x134c27b85a100a6 0x744783867909d2 0xfca010c59d034a) (w 0x237c406889305ea 0x41c44943f38c96 0x192c1f988df101a 0x19e615587ea87e7)))) (q (q (q (w 0xfd2010c5990041 0x2c02b805b082a 0x18b40f88e8d0b3a 0x135430d84ef0c3a) (w 0x1ca02bc9e509d2 0x186c31681f100b2 0x89402b830d05d2 0x13a426a802103a2)) (q (w 0x16642d081a51e0e 0x16e3258f5080af 0x1a3e6b38c4b07b9 0x16c0a686c91349) (w 0x13a40d28f0700ae 0x15e0d28f070f06 0xbd42f982e91125 0x1b5c0fe831900ea))) (q (q (w 0xa2436189bd135a 0x16840298ac902c2 0x185c2a183811202 0xaf43f5887b01aa) (w 0x8478385f904ea 0x74446780570542 0x203426984d5014a 0x1a5e0d284e90c96)) (q (w 0x1c6402986c714f9 0x240434582690b42 0x3541a083570d02 0x21ec3f5838b140a) (w 0x3d4415f81a10346 0x192c46780a50d2e 0x13542698f0703a2 0x15c15081a509d2))))) (q (q (q (q (w 0x1a5e172889286af 0x170417782f50456 0x1c7c3708a310632 0xba234ec64b0e4a) (w 0xf7407e8893061a 0x1a2c276869d0326 0x168456487af0d02 0x237c26984bb03a2)) (q (w 0x6942cc8909101a 0x24042cc84f70c96 0x8478386170a86 0x2941ab80570542) (w 0x13a426984d50c96 0x1a741ee46ab834a 0x1645d084ed1126 0x167403989091202))) (q (q (w 0x89456481f10b32 0x1a0434582c10b42 0x1aac2f6862d0c5e 0x54432588df101a) (w 0xa841ab814f0292 0x13a425d84d500ae 0x8478381d1034a 0x15e11b88928043)) (q (w 0x101c20286650ce5 0x860108f07034a 0x186c525827500b5 0x133c31b835796f6) (w 0x1a7a332c1a50bee 0x6947818665099a 0x3c1a010cf070042 0x1a7601086658926)))) (q (q (q (w 0x3c1c26689c715fd 0xe7e0d28021073e 0x366c18782730b99 0x357c6a9858f188e) (w 0x31f419f89bb0bda 0x3c1c2668491138e 0x69434e802103a2 0x1014339439f873e)) (q (w 0xfd45e08b56880b 0x31c16b80750da2 0x3d7c406810705ea 0x21ea2c7c9091126) (w 0x17040b0822b0476 0x1c444a28a5d0a3a 0x31467380350e2a 0x104448084770682))) (q (q (w 0x35426c423b919e 0x2b1c0d5822b10f6 0x23c094808b1ffe 0x13b42c7823b07ea) (w 0x24240298b150d02 0x24042d08ac909ee 0x237c3f5859d0b32 0x19cc26a864b119e)) (q (w 0x6947838491080a 0x1a74010847703a2 0x6b44eb423b873e 0xc642af82b70566) (w 0x1dd43b886e1154e 0x1044276876f0b76 0x237c3f589011212 0xbbc32588cf107a)))))) (q (q (q (q (q (w 0xf2431986390ba6 0x19cc34083b70796 0x13dc5668491162a 0x16842cc80531e0e) (w 0x840e881a50c3e 0x8ec1c6839f0d3a 0x192c44940218b3a 0x8ee325880c83a3)) (q (w 0x1faa1cfc64b11bd 0x104434044058c96 0x3c6c0d2839f162a 0x1a765dc8e068b1f) (w 0x325a34fc115158d 0xa8418c46ab899a 0x8cc20585cf0b8a 0x1d4c3a886e11772))) (q (q (w 0xbbc27584f70ab2 0x17b46af8b150ae6 0x19cc26a848d16a6 0x6943328f070922) (w 0x17161c984970aa2 0xc340b5818100b5 0x6a432c82e90d2a 0x1d40fe81fb025e)) (q (w 0x69407e8105025a 0x48407583188d6b 0x16fa090c40505de 0x15cc2e9855d148a) (w 0x1ad409086390c6e 0x124433984d5196e 0x1b8456681a50cca 0x2a9c39286830d5e)))) (q (q (q (w 0x33c0658a310e42 0x1c7c4e48ce501aa 0x101423b84110466 0x486783848d1e36) (w 0x4840e881b307e5 0x272462d8f9b059a 0x8cc390871f131a 0x2b342e286810822)) (q (w 0x123478d84770476 0x4861c984971e0e 0xfce325859f1201 0x8cc38f89c9059a) (w 0x3c6c23b86810822 0x2c522aecf07091a 0x14c2ae85c59d3e 0x3c1c248848d0242))) (q (q (w 0xe4c24b8551034a 0x124424685c48243 0x125c2a881a51e0e 0x171632589008abb) (w 0x76400e80ab0371 0x12c26c855f05a2 0x13b41a487590a3a 0x26344548901079a)) (q (w 0x297438a8aa7128a 0xa943888a010562 0x192c055c3930822 0x7cc23b80210b3e) (w 0x123478d855d0d02 0x1d478e41b99e0e 0x32c1f9876713ee 0x11dc2ae86810372))))) (q (q (q (q (w 0xe4c783848d1e36 0x3a4415f8ebc8373 0x76617482ed061a 0x3e541a086150a55) (w 0x4340888a0302f2 0x3d7c0ec80fd1fda 0x13cc20884770352 0x12fc15841d98b66)) (q (w 0xff43538a010476 0x2b341db83eb03f6 0x3c1c24886650ce6 0x21ec3e381d900fe) (w 0x192c41e88a911de 0x32c06780d301aa 0x1244339833b080a 0xe4c2a881a50cca))) (q (q (w 0x10440dc80530242 0x766783848d1e36 0x4742a28ca901ed 0x16fc11d805b0ba6) (w 0xbb4174822b061a 0x297438c867d080a 0x123478d82a50e22 0x135465b80fd08ee)) (q (w 0x199478384910ce6 0x6a40d981d1034a 0xac40dc80530242 0x76415287111402) (w 0x123478d841108ee 0x1f1a07bc3931e0e 0x3dc3258acd078a 0x76415287190d5e)))) (q (q (q (w 0x123478d84770822 0x3de0dc80531e0e 0xc64150851f0c31 0x13546af82ef0bda) (w 0x19942488673034a 0x1d4c3708acd1e0e 0x2c542b984eb0ab2 0x123407b868116a6)) (q (w 0x3c1c248867309aa 0xe4c24b81a50cca 0xf0a07bc1b900a6 0x192c3e3807f0ece) (w 0x14c07b84f70b8a 0x11dc24b83930372 0x3c1c248848d1e36 0x31a07bc551034a))) (q (q (w 0x357c0e880fd05de 0x123463e8c47096e 0x19cc0d284d5159a 0x47678384910cca) (w 0x1c143aa8c5b0c99 0x1aa43568d051392 0xfac0e980ff0206 0xc3c063874b12da)) (q (w 0x69430f81d11ebe 0x3c1c2468f1b08ee 0x8ec454883d0aa2 0x2aa431c864f05de) (w 0x4741c683cb16a6 0x12340f98acd00fe 0x1f1c07b839f0aa2 0x199433981a509aa))))))) (q (q (q (q (q (q (w 0x37da063cf070922 0x2d4c21886530176 0x311c53d81150796 0x4864218076823b) (w 0x55c15582371529 0x4a4735820b10f6 0x102c57980fd021e 0x17141a484ed0242)) (q (w 0xbbc0f381eb0b3e 0x1a0418785d30c26 0x2d4c55486330c72 0x101478d84770796) (w 0x14c08e81d10362 0x3dc1cf864b018e 0x1244332867309aa 0x4860d28f07091a))) (q (q (w 0x17b473982731b79 0x14c08e812118fa 0x19cc26a848d018e 0xe7c3328f070922) (w 0x31e32581a501ee 0x3de010864b1179 0x21ea08ec59b00a5 0xaac0ab822b052e)) (q (w 0x297418c81fd0b7e 0x1c6438886e10d5e 0x165c2e241218c96 0x1f1c03f8121059a) (w 0x10442cd80531592 0x174c30982ef073e 0x18cc31c868118fe 0x192c484858b16a6)))) (q (q (q (w 0x10142468f1b08ee 0x3c1c248867309aa 0x3dc06381a50cca 0x4866258d66818f) (w 0x1044188878b0465 0x165c48441b98692 0xe7c32581d98726 0x1bc0358a9a859b)) (q (w 0x19dc500809d0562 0x1fc16c87070dfe 0xb342cf80531592 0x13a41fb88ef107a) (w 0x17141a1834b073e 0x8ec32587c70692 0xacc036406b818e 0x27c04e8319030e))) (q (q (w 0x1abc33b82ef03fa 0x6a438382e90dc2 0xe4c03f83eb05b2 0x167c48480531592) (w 0x41c08081d10b2e 0x1f1c11d806b01fa 0x192c47788a9107a 0xe7c06384e907ee)) (q (w 0xd242e2834b080a 0x242403f811c80d7 0x3a3a037cdcb060e 0x9c43d181a303de) (w 0x281458a8b531abe 0x102c208868113ca 0xe7c0638f07034a 0x1304372409d889e))))) (q (q (q (q (w 0xe3c1588233020a 0x33c069847f08f6 0x272404e826900ee 0x1bc37f87011402) (w 0x1ac3e38c030476 0x23bc454883d0042 0x31c27483f70c96 0x20fa035c405073e)) (q (w 0xac204ec59f0b2e 0x2740e8810703b2 0x1bc11d86ff1402 0xe7c06384e907ee) (w 0x341b5840b0c96 0x10245f58b530866 0x694239897d08e2 0x1f1c03588cf1e0e))) (q (q (w 0x13a40108c030c96 0x1fc1f5409d818e 0x14c56481a90726 0x165c2cf82ed1212) (w 0x3b24115836b03a2 0xa1c3408c591922 0x21ec13886c70556 0x49c07180e50e0e)) (q (w 0x300c04e80cb00de 0x3c1c01081a50f8e 0xe7c06384e907ee 0x192c03588cf080a) (w 0xafc0f7805a813b 0x2d4c6af82710b6a 0x2741a08c5913ca 0x69403588cf1806)))) (q (q (q (w 0x13a43258f070042 0x9d45bb406b818e 0x30647f8409d8bf2 0x2fac31c830d04b6) (w 0x25f457e8409096e 0x844f680e508e6 0x192c06384e911e2 0x27402d8a4b0bda)) (q (w 0xb0478381a500d6 0x694783806b013a 0xc646288630820b 0x14c56485c500fe) (w 0x74417a859b0b2e 0xf1c64b8cb50476 0x17b40828f1b18fa 0xa8404e805b1496))) (q (q (w 0x1ac1fb8f070042 0x31c27487c7034a 0x327c375409d8c96 0xf1c5738c7d0362) (w 0x187475a84090a9a 0x3c1c010809d13ca 0x31c27481a500d6 0x25f4291409d8c96)) (q (w 0x12dc6238127061e 0x69406384e90042 0x19c6e68de6820b 0x1bac0cd819509e6) (w 0xdf41c28eb51ec2 0x39406e812b01c6 0x4141e38afd014a 0x17b40a4814b0042)))))) (q (q (q (q (q (w 0x23c478381a516f6 0x192c03580c709d2 0x5840294105813a 0xd2433182890b36) (w 0x21ec2cb80d50b8a 0xe1475a8be10542 0x31f41e380a5192e 0x17b420281051e36)) (q (w 0x3c1c010809d16f6 0x31c27483f70c96 0x2dda04ec1a500d6 0x69404e85f706ae) (w 0x1ae0358f07018e 0x24240da807f0a29 0x165c50284f30b1e 0x31c1a485c50a86))) (q (q (w 0x23c44d284bb1e0e 0x13341cf84d30c96 0x27678d81a500d6 0x29c052c0d3071d) (w 0x16fc119826908f6 0x174c3458ce7080a 0x31c50286170d02 0xdc425d88ef107a)) (q (w 0xe7c32588f1134a 0x3c6c0d2806b099a 0x40405240d39e0e 0x6e40c9826908f6) (w 0x23bc41e868b19ce 0x23c44d283710976 0x8ec266839f0c96 0xf0c78d81a500d6)))) (q (q (q (w 0x1714202851709d6 0x2b94069852d0a86 0x1c045008a5d1392 0x3c1c04e806f0dfe) (w 0x13341cf84d3134a 0x69447887c700d6 0x25840e8406f8c96 0xbbc17a887b0352)) (q (w 0x1abc18c824103f6 0x2b2439e807f0dc2 0x17142cd851700a6 0x14b42a184eb09ee) (w 0x279450282a1162a 0x134c26689a51e0e 0x192c06388f10f8e 0x2760d2806b0476))) (q (q (w 0xc6402d82ef1829 0x1b8415082bd1592 0x242439e861b0b36 0x348c61b85170ba6) (w 0x31c266839f0976 0x269478385470a5a 0x192c47881a500d6 0x58c23d8784814b)) (q (w 0x7f41e68ce704d2 0x1cec35787051782 0x34e477883d0e7a 0xe34030865f068d) (w 0x135425d8571075e 0x69403584cd073e 0x70c3088ba680c3 0x16c2c68061130a))))) (q (q (q (q (w 0x34c28d81570a42 0x166c0298ac900fe 0x8405284ed1212 0x1f1c266839f06e2) (w 0x13e42e28681018e 0x269478385470a5a 0x192c47881a500d6 0x14c259887a814b)) (q (w 0x18fc484859b014a 0xe7c25d864b0a5a 0x1a040d2806b099a 0x9472140a58b8a) (w 0x1841b7805b0386 0x3c6c78382bf09c2 0x269403783f7018e 0x1a04345864b11e2))) (q (q (w 0x840d2806b099a 0x196c120402589f2 0x1fc012887b01aa 0x1f1c2cd80531592) (w 0x185c31685f90c3a 0x1334340868b014a 0x3c6c3258405013a 0x69403580c71e0e)) (q (w 0xe4c27683aa804b 0x185c2e980251212 0x3c1c06385c5014a 0x101478d839f0976) (w 0x274340868b0c96 0x960d2806b099a 0x167c1a3807f00a5 0xe4c1198721131a)))) (q (q (q (w 0x1a2c01285971212 0xe7c25d809d0d02 0x69403587c7099a 0xa402140258c96) (w 0x18741c582350342 0xd242e28543140a 0x1bc1fb80250682 0x1ac4d28f07018e)) (q (w 0x3c6c32588f1034a 0xd1c0d4829a804b 0x14c564807f03f6 0x16ec27689090b36) (w 0x1c7c357898d1462 0xa63e387250e42 0x166c17381c90f49 0x7441c982e91212))) (q (q (w 0x64c1ee823301fa 0x8ec1cf84bb0052 0x324c27c85c50d02 0x18b42e9835d0682) (w 0x31641c086170c5e 0x134c26680210012 0x1ac7838025134a 0x694063864b11e2)) (q (w 0xbd4083803c8053 0x49c43d8de303a2 0x2bb406580e501ba 0x18bc15080290816) (w 0x31641c086170c3a 0x8ec01280090d02 0x133426984d5073e 0x192c478806b134a)))))))) (q (q (q (q (q (q (q (w 0x31c01081a51e0e 0x9671386168043 0x3da014ce0b0859 0xbc63d40218042) (w 0x10e0888ba0807b 0x9a202dc4110325 0x164418e40618822 0x16c4017875e80d7)) (q (w 0xf4513896e80df 0x88c0c8409d874e 0x31e261844a814b 0x189a069cbc104d1) (w 0xc346d940f78b0a 0x41610b803c8203 0xe82018c03105b1 0x66e20881639ade))) (q (q (w 0xe9a0d0c021088d 0xa0c30e41a3931a 0x29041d341a5853a 0x6e65318320836b) (w 0x3da0e8caa7074d 0x96207bc5750c86 0x29c32b41d98176 0xc74142828904be)) (q (w 0x88410e86e10d8e 0x26d211dc03d073a 0x90627486370bee 0x6e212dc14f14dd) (w 0x8436b886f0446 0x6e6010802f0f76 0x1502141c18d0e81 0x6e4467427f84fe)))) (q (q (q (w 0xa6e017877e8373 0x6d2166c4cd188d 0x2e421741b58726 0x114a18cc4410956) (w 0x1fc22a434b82c2 0x10441c982b086af 0xdae438886d10f2 0x2d221b7c5850c55)) (q (w 0x2a3443b41e183c2 0x1df21c5c87f0c8e 0xfe4376438f8346 0xbd422e439f87f6) (w 0xbd40d043ab820e 0xf7626d83a28787 0x88c06843f38692 0xdbe17b836e87f3))) (q (q (w 0x30c21f6c5d507d9 0x3d421fec1751fda 0xff4202c30b061a 0x9d47ed43fd82da) (w 0x10b60ba816d1ea2 0x3e22217c1751fd9 0xa8414c822b09e2 0xe7451886e1063a)) (q (w 0x2d042cd82ef068a 0x10b40f38021085e 0x30c21fec3fd02ee 0x5d47f683fd02ea) (w 0x36dc5cc8e6287fb 0x3e22216c9f507fa 0x10be75c83451462 0xf2225c9f50bb9))))) (q (q (q (q (w 0xb6c2164497841a 0x90c4788e9119c6 0xd145188f890896 0x2ccc2cd859f0042) (w 0x82a16dc22b07fa 0xc34217842d811a 0x28c47c482db037e 0x2ccc2cf859b068a)) (q (w 0x1bac121822b07fa 0xb6e01089f5049e 0x8401e820d0859 0xafc7a881bf0542) (w 0x1bac121844b05b6 0xa7c1fe89f5049e 0x3fb41b642db87fa 0xb6c06d80e10dd6))) (q (q (w 0xff616d828f06db 0x237c1bf83a5048d 0x120410580ab03d6 0x36943f588cf0112) (w 0x166c45e890901ca 0x32c0f985a10b3e 0x90c2ed891307fa 0x94448882db0526)) (q (w 0x2dbc73540ab86da 0xff416d85db0156 0x2ac0e28e608157 0x2c3c28b40ab85b6) (w 0xd141f98ae508ee 0xb6a1b6c34909da 0x396a216c3fd1e02 0xb8c5d08c0104f6)))) (q (q (q (w 0xb6c478829302da 0x3fb45a080ab07fa 0x10b40e2859f0016 0x136435c88de85c7) (w 0x186423b8ab51b0e 0x7ac7a8819f0c3a 0x24242d084ed05d2 0x166c105822b0486)) (q (w 0x244448082e3052e 0x2244678b410b3e 0xb6c06580e51fda 0x4400580ab07fa) (w 0x202a055c42d038a 0x157a16dc90f0986 0x72463941d183a2 0x841d042e38b06))) (q (q (w 0x10b610b81f887fb 0x5ac0c2818701f1 0xcac2ac88a681f3 0xaac3f6416b864e) (w 0x10be21d85e6830f 0x1e3c17b836f0c4e 0x61c01e444b805e 0x12ce2f485ae830f)) (q (w 0x4408b883f1469 0x30cc0328da4822f 0x7245b744bf85d2 0xcd41c48eb68983) (w 0x90c1288ec50a9a 0xe721c4c28f0b3e 0x15ec45844d99a4e 0x22cc45f88bb1172)))))) (q (q (q (q (q (w 0x10c421f861a89b7 0x85c57144e19d2a 0x1861a4806089f3 0x146e4da89a71789) (w 0x3c4d2810116e5 0x147e11a85450a86 0x3ee2080c4d50201 0x115c46e452181c2)) (q (w 0x3e9c42b445791c2 0x218c42a885f10ba 0x200410a83528a47 0xbbc0d0452b91aa) (w 0xfd22aec2e90a8b 0xbbc174806709ce 0x22c0108acd088e 0x148400580c50222))) (q (q (w 0x16c46a7458581ca 0x2b343af84470a36 0x28941fb8021005e 0x13bc25f458f8a5a) (w 0x90c2c783f500ce 0x105630e84150116 0xa4c2d085230b0a 0xa3c11582510196)) (q (w 0x12fe07285210016 0x1052277c0210745 0x14840058293051e 0x12fc23b825101ca) (w 0x10562ce85a100a6 0x339425fcad31e41 0x240c46d88b90f86 0x145c27687c48a47)))) (q (q (q (w 0x1c5451389451e42 0x22ea2c2c4a30692 0x16162c288b31f4e 0x23843e484bf0959) (w 0x12fe2918585117e 0x1eec2768a431e41 0x234446688cb1162 0x15e46604585897e)) (q (w 0xc8c2d78e7d0566 0x1dc43708a27154e 0x13b41ff85bd0eea 0x232c45888c50f76) (w 0x843ef88d1119a 0x16fc20884568647 0x12b425188b288af 0x128e22b87731782))) (q (q (w 0x3a5c25689d30ef9 0x128c48588bf11c2 0x282466f8ce48947 0xc8c251890311b6) (w 0x30c417785850a02 0x168c10681f30156 0x8d40228181034e 0x11dc24985d30086)) (q (w 0x187430c8ec5034a 0x444024800b0592 0x28cc6704045944a 0x3c8423b875f0c36) (w 0x22e43e18a090a46 0xe22024c9011206 0x714105819f0086 0xa3c51285210526))))) (q (q (q (q (w 0x115c52e83a0833f 0x94411580210ba6 0x186c23b84be834b 0x1142968049034a) (w 0x1484121829301ca 0x944065828f082a 0xdb445e41a58456 0x12401081a51212)) (q (w 0xa4c07280450a5a 0xa3c20a85210486 0x69611582510196 0x3a5c79086fd0ef9) (w 0x22fc47089110f92 0x14b402481a51216 0x14840728415008a 0x90c065828f0526))) (q (q (w 0x218a024c22b04a2 0x111a0d2c91108c6 0xbbc11ac0211592 0x1fd40e082e90647) (w 0x2c02483690b3e 0x1054512811109e6 0xa3c149852101ca 0x2152024c2510486)) (q (w 0xb6403a807f033e 0x3c841ff875f13fe 0x22c446287bb0726 0x14b402488cd119e) (w 0x9441158415008a 0xa4c14780cb0486 0x1302022c52101ca 0x1484022859b0646)))) (q (q (q (w 0x150c3678a7a808b 0xda40218ec509c2 0x90c1278a251fae 0x13cc0058293051e) (w 0x288c1bf81111fce 0x1484022825101ca 0x14f40f582468093 0xdfc51183a50092)) (q (w 0x1147f38ffd1c52 0x93c12880e50222 0x116290800b0486 0x7c2024c4430865) (w 0x124479e419f8382 0xe042f98ba08383 0x91e5128eb50a8e 0xc1a147c3090f55))) (q (q (w 0xde42b6432387fe 0x65452486cc86d3 0xdfe06a826086db 0x18721c4caef0539) (w 0x2e6441343a595fe 0x312104c08d0412 0x11414e40c588d6 0x10a406f8474882b)) (q (w 0xd4599436186c2 0x79c741446b806e 0x3a3c4f344918bb6 0x9445a081e706da) (w 0x4e21b6c275032a 0x2dfa251c9611d06 0x176c05a84911e16 0xdb45e544918022))))))) (q (q (q (q (q (q (w 0xdb61288299053e 0x400c27d85271ba5 0x34248829f06da 0x454459449184a2) (w 0x1b6446187ff018e 0xbbc747831b0216 0x22f44b08d89042e 0x14c27b85990ad6)) (q (w 0xa8401084fb0a4e 0x94414f8299032a 0x3c8a063c36d01fa 0x184c23984ad822a) (w 0xdb4248830d1b46 0x9dc286800f08d6 0xa7c14c81950b9a 0x94425644bf84a2))) (q (q (w 0x14dc30982c6895b 0x12fc35985a3095a 0xdb42488179001e 0x9dc286829f032a) (w 0x12b612882990b9a 0x12b425fc111026d 0x31c14f836d0922 0x5d425f40c784a2)) (q (w 0x94414f836d018e 0x39479b40c78922 0xf84088811501c2 0x1244128814f061a) (w 0x36f47338a20895b 0x9ee0a5827b1686 0x167402984631179 0x4e225fc2ef0b3e)))) (q (q (q (w 0x3cda270cb410bc2 0x12fc2708111022a 0x94407080e504f6 0x9ee06384ad0922) (w 0x9ec0fa80e10945 0x19b439f40c7818e 0x13b40278541010e 0x22e4108821508a2)) (q (w 0x5e421681f903fe 0x64730829f02ae 0x1abc45f81a90c02 0x841a28ae5073a) (w 0xb9c03188bb1f3e 0x1baa043c2e50386 0x8458c80b1020a 0x2b34229427b80a6))) (q (q (w 0x9ec070829f02ae 0x21c2ce8be70542 0xb9c17281a900c6 0x52402980c70042) (w 0x2bfc12086aa80c7 0x53c6d54087899a 0x2d7c39382ec84f7 0x12d425b879300ce)) (q (w 0xa5a251c119099a 0x3840964415882a 0x1052256c115011a 0x13860b884bf857e) (w 0x3d7a279ce830259 0x121c5364521842e 0x14f60888fea8a47 0x3f622a0c3391709))))) (q (q (q (q (w 0x132c0d84547801a 0x132e006871c8363 0x3bf22b6c645195d 0xcec6a945798c96) (w 0xf461e887888b0b 0x27a22c7c00d1291 0x192c2e445918016 0x16ee3208b0c8b6b)) (q (w 0x137a0d5c0110355 0x278c70044df8c92 0x6ee32181ba8b7f 0x3272034c64300d1) (w 0x140414145c58262 0x127e321849e8507 0xb8a257c647095d 0x168410442e38022))) (q (q (w 0xce01984988413 0x31224cc021063d 0x191c24e40c5806a 0xfb632083ec893b) (w 0x15f21b7c64506dd 0x37c2b0457d857a 0x826044820881bf 0x82a019c6010065)) (q (w 0x14a2b0c08d02de 0xc2c74745c98b42 0x83c14145db861a 0x7846ef84b68507) (w 0x16e473e41e1899a 0x2431945dd8562 0x1786286850b11ea 0x236a018c03109c9)))) (q (q (q (w 0x23143de88df1f62 0x179e0ab841489cb 0x3ec22f4c07f0f8d 0x54457f45f98346) (w 0x297422b8a088c2b 0xaac035445782c6 0x1f6415d88968c57 0x10a412a85d08c6f)) (q (w 0x276111809c8c7f 0x190e43d82ad1225 0x7be6af81ef16a5 0x282c3fd83091131) (w 0x19261a480768c8b 0x1f9a237cad708dd 0x3d8c45e464f81aa 0x3d607a81448ca7))) (q (q (w 0x1924152864f10ed 0x1440ea85c48c9f 0x3f02028c2d505a6 0x7344b041d58542) (w 0x3ab46e942d583ea 0x10a41b08d6a8b8b 0x32641c5465b84a6 0x1fc10c845a8717)) (q (w 0x21e4545890c8433 0x197e010803c88b7 0x135426981511c25 0x2acc1f246639a32) (w 0x7ac0f680210822 0x3edc174888e8ccb 0x13b4010862501fa 0x12ec0f281eb0cca)))))) (q (q (q (q (q (w 0x19963318d19099a 0x3f408382e91121 0x19ce01086248cdb 0x794332880b0cda) (w 0x199668c84bb03d6 0x16843af89ab1165 0x1ef40108225005e 0x199446f852d041a)) (q (w 0xe9a112cd19099a 0x3a5c3be46658042 0x24441eb8665131a 0x19b668c84cd11c2) (w 0x242c3368669117d 0x7ac0f68def1206 0x2342112c663044a 0x55c3b6466d98b2))) (q (q (w 0x184417284150456 0x6e431a84ed0ba6 0x14b402088cb119a 0xe04112866d18b2) (w 0x7940a88663134a 0x7ac0f68def09a6 0x1a3a112cd19099a 0x22143ff886d0822)) (q (w 0x841e946639166 0xf4e3fc887110d2 0x391c33bc9450cc9 0x223c09082328cfb) (w 0xf4c33e88db1412 0x19f443e41218cc6 0x14c0908903117e 0x31642608e4f0082)))) (q (q (q (w 0xe042cd83af0b32 0x174c30889a50a86 0x8945818635071a 0x5440a4814f0a5a) (w 0x135426984bb03ca 0x13340f581ed1bde 0x28041fe41219a32 0x896150865e83cb)) (q (w 0x486090820d0c3a 0x21ec3d9807f1f61 0x8424b423390ee 0x134c090875687a7) (w 0x53c0f681eb1a32 0x7ac334800883d7 0x3a820f5cd19099a 0x201c4d244978692))) (q (q (w 0x198e2a189a48c23 0x1ffa334c5ed16f5 0x6cc45d467d85ea 0x11760d9845c8d03) (w 0x1f22341c4970dcd 0x22fa345c9111e42 0x66e45888b30336 0x8418e85790c85)) (q (w 0x1a9e1ff8b248d1f 0x9060cd8aff0481 0xe1c0a2828d0071 0x4a42048eb506fa) (w 0x9041eb8aff09d2 0x5240248b870086 0x174c080802102a2 0xba41158d1d1496))))) (q (q (q (q (w 0x18e40f482e5008a 0x2bfc07a4145861a 0x51408c808716e6 0x292c08081510bee) (w 0x7a41748d1d196a 0x2af2043c30d0c72 0x3d6186863903d2 0x237c484857b1201)) (q (w 0x300a08cc8cf1222 0x16bc08c41458b42 0x9061fb80211592 0x289c120859d1805) (w 0x5141a283a71462 0xb9411585730042 0xc3431c8cb503d2 0x21c49684e90bf6))) (q (q (w 0x3d607a814f1496 0x21c07a81271cfd 0x7a41748a4b029e 0x17ca043c30d0c72) (w 0x49c30b8b011f0e 0x16840a484e30252 0x16b429680870b3a 0x28c45138119042e)) (q (w 0x18b40108345074e 0xb9411585a100a6 0x15cc0f4830d05d2 0x3d604384cd0b3a) (w 0x54407a80e515d9 0x347426984330202 0x21c26681e9061a 0x21c2698151136a)))) (q (q (q (w 0x91c1d983f481eb 0x1d430e83130702 0x844b185530542 0x14c10b86e1099a) (w 0x8ac51881190b42 0x11bc031839d068a 0xf5c0a4858f0092 0x21c26984cd136a)) (q (w 0x168430a81510042 0x53c07a8c3b0c6a 0x126080859d061a 0x1684024804500c5) (w 0xc340a780f51876 0xeba024c59907ae 0x4042c681c30982 0x18e04384cd061a))) (q (q (w 0x16457f8121033d 0x166186810102a2 0x48410086130829 0xba402c807303e2) (w 0x30ec31a85a3037e 0x18c1868101029e 0xe4c25940f58092 0x88c1ff870d105e)) (q (w 0x1d41048dcf011a 0x168c0558e5f1d02 0x34741728021008a 0x168c5808e6a8243) (w 0x236a090cd1d0242 0x238c46e88c5092e 0x7a40218120828b 0x3d42b9862d03da))))))))) (q (q (q (q (q (q (q (q (w 0x133418681510292 0x3d60248063010e 0x66a090caf91925 0xb9c4c2822b0ba6) (w 0x22c431280fd05d2 0x22cc45f89a50242 0x12ec186810102a2 0x31140b1419b899a)) (q (w 0x12ec18684110c4a 0x67e04385d30042 0x67c467810510a9 0x2bfc2a1861d0542) (w 0x134c080814f0bf6 0x269401080f50b3e 0x2c020cfc08702a2 0x4ec146835f0a3e))) (q (q (w 0xb9468e80431f2a 0x5240a7819f130a 0x269403180f5061a 0x381a0cfc08702a2) (w 0x2ee44d682af12b6 0x13bc18083a7007a 0x218c48581a5042e 0x23cc4208911101e)) (q (w 0xc3413e81d3033e 0x66c2cf850f0976 0x21c024806301ea 0x147c61d419f8042) (w 0x3ffc0f4817906be 0x53c1748ba10356 0x167c031830d0292 0x21c0a889a501ea)))) (q (q (q (w 0x6a47b381fa834b 0xa341af851e8387 0x150c02c861d0276 0x4040a78c3b15fe) (w 0x269407a8063061a 0x1660d2808702a2 0x1642b986a70f79 0x26b40e182e51a3a)) (q (w 0x215c10b83a7144e 0x1334186819f11be 0x12407a819b0b3e 0x269202cc021010e) (w 0x54407a80590242 0x16604384cd0202 0x7a409c8def03c5 0x1644b081f50922))) (q (q (w 0x2b840044059861a 0x21e15d87ce80c7 0x156207ac0d71dfd 0x1462090c3b90782) (w 0x6f20c2c18f030a 0x27943348f0304ea 0x1164187419b9abe 0x67e35b81ef1abe)) (q (w 0x69644884ed111d 0x25620decdf110f1 0x7bc0cd41c38366 0x74e070803e8337) (w 0xc2440441e3822a 0xd41c441ed920e 0x168456441ef87ea 0xa84010803d0403))))) (q (q (q (q (w 0xccc1c28f648413 0x13842a642418016 0x166472b82410a92 0x23cc74388c68483) (w 0x91e28284ff11ae 0x78c104859d0481 0x9d629587ba8483 0x18f447283531005)) (q (w 0x84566803c851b 0xc3e22b83a08603 0x245c48c8faf1215 0x348431a43139206) (w 0x174c20b827514b6 0xbbc13285bd0b82 0x129c23184ed030a 0x232c44e88c5119a))) (q (q (w 0x251402980190f76 0x46412383a7154e 0x842d083a114ba 0xf5c06381e30b3a) (w 0xbbc0248db0830b 0x9d61eb80c708c6 0xb60f7802d0711 0x7be3e1857b0f89)) (q (w 0x12bc31186191235 0xe3401683f70b5e 0x3f4231828d03da 0xc3c2e9827503a6) (w 0x14c1048241030a 0x1d7c1d18bb91592 0xe8452e8119005e 0x78c2ce80210b42)))) (q (q (q (w 0x1a82016c3d7018e 0x1262708cb30092 0xf9c5a285770e85 0x174c02489171bfe) (w 0x203c2da891904ea 0x22ac48188d11216 0x90408c802d1082 0x1d7c1ce86e100a6)) (q (w 0xe8452e8247005e 0x31c010859d0b42 0x1e72016c1e307ae 0x1664104802d0456) (w 0x126564803c805b 0x3471c41858542 0x826246853683c7 0x34005811b03a5))) (q (q (w 0x16840c283888237 0x139c07080210ac6 0x616104802d0236 0x23c40e9c2230785) (w 0x90644687c1100e 0x616104802d030a 0xa8426689e50bc9 0x111c01e82ef0c8a)) (q (w 0xb408d80210402 0x46e0c28f030412 0x3c8c05c80b506d9 0x2b0a0c2c25116fe) (w 0x8a2100c0b50162 0x7d432242098296 0x3dd45ea422985de 0xae4303837684eb)))))) (q (q (q (q (q (w 0x97c798428d856a 0x182c752853b19fa 0xa342c085d50c8e 0x1e3c518857f0dc6) (w 0xd141f783ed0ebe 0x1ff43f98805005e 0xd7e2ea849f0c8e 0x175432380870c19)) (q (w 0xa6e40886470536 0x1f3a1bbc4850f9d 0x1dfc1bb835f0906 0x2044323829b005e) (w 0x191c04e87aa8537 0xa6c25d84e907ee 0x2044043835508ee 0x21c2dd87ce813b))) (q (q (w 0xd7e1fb8be48537 0x2f7a1bbc2230f89 0xec03e4097812e 0x1f63bd844a8077) (w 0x156c1e78cbb0b6e 0x104c553857505f6 0xbdc07b839d0cce 0x1f665d807c870b)) (q (w 0xe142db8f410b59 0x289c17d855b079e 0xe743338413154e 0xefc17b80f70876) (w 0x2ed217dc57506de 0xaa41df82fb06f2 0x289c39584390b5a 0x10ec1ce86e10826)))) (q (q (q (w 0x15d41b782f701ee 0x155c1888fca85f7 0x6c13043798e0a 0xe6c20c8659060e) (w 0x17045c9849b015a 0xdec298890506f2 0x22b442286ed06ea 0xe8c5e0870511ee)) (q (w 0xe8452e8413154e 0xbdc07b843b0142 0x225c0db857506de 0x14fa00dc70b0df6) (w 0x6c1978c6309da 0xdbc2098aa70b52 0x2842ba807d1976 0x211410e8141112e))) (q (q (w 0x39e200dc8f70442 0x2ab400d83df073e 0x32ec03e8053046e 0x211417d8217070a) (w 0xe7433388f7115a 0xbdc07b843b0142 0x225c486857506de 0x6c151856c8037)) (q (w 0x225c050839d0dc2 0x111c11189128037 0x225c16780210f96 0x28608886e880fb) (w 0xa7a0dbceed09b1 0xc5c12e42619cc2 0xbee0828910859f 0x75c44a85e703f1))))) (q (q (q (q (w 0x83c223886305e6 0x841d389ad10c6 0x84415b803c860f 0xcbe01084a68423) (w 0x18c407c436f90c6 0x39434880f311a2 0xec04f81fd0196 0x1c144d685530caa)) (q (w 0xe7418386750cf6 0x21f448b83a3074e 0xaac15b82bb0566 0x22fc776836f0542) (w 0x8447988410b32 0x1fb43e48863042a 0xec74b89108077 0xb3c0db403b8b32))) (q (q (w 0x199c47988950366 0xc1c0108211073a 0xaec48b82ab10fa 0xa84431803b1216) (w 0x3bb40fe409f8fda 0x218c010839d0d5e 0xa8404f841502ae 0xaec48b82ab10fa)) (q (w 0x8543e4409f8fda 0x1f2204fc863013e 0x1b841eb809f058a 0x27e0108863073a) (w 0x3ce431802105f5 0x6a412780a105d1 0x55c02c81f9081a 0x284c18484151232)))) (q (q (q (w 0x85422382ef101e 0x21f448b811b0f92 0x3cc15082ab0576 0x1abc3f6809f117e) (w 0x218c010803b073a 0x161a04fc59b0077 0x168401d40a18782 0xbc3af868a81e7)) (q (w 0x22fc02280211cde 0x16846a382ed1222 0x44401d81c50b3e 0x1fb4315887c81f3) (w 0xec71782ef01b6 0x3e437480b10042 0x240c26e88be81f3 0x195c2cf85a1015e))) (q (q (w 0x1ac0c1825f03b6 0xaac01e8289050e 0x32c01d88f31082 0xe7436383a31782) (w 0x1fb443e88d10042 0xb2401d8e1901c6 0x9e07c8027006a 0xdfa057c59f0075)) (q (w 0x16413d40f98902 0x5b425f41b7837e 0xb945cb8e9119c6 0x153c01e41db9b62) (w 0x99c03541f98c96 0x84665d830301ee 0x1f241118021030d 0x1df433641879222))))))) (q (q (q (q (q (q (w 0x99e057890311c2 0xbbc2b98eb50b7d 0xf422385af0542 0x84017875f07ee) (w 0xaec0fc427b8a9e 0x244413d89170fda 0xaec240800084f7 0x23841c68cec858b)) (q (w 0x23441a4877d0622 0x3cc45f88f5091a 0x166c48580af1206 0xe0413342cf8076) (w 0x13a430e89a5099a 0x7042cd890b059e 0x7e41508fef122e 0x1c1413d803b11ea))) (q (q (w 0x3cc45f80210746 0x3cc74b41c19222 0xca079c9110382 0x11dc07989171fde) (w 0x10bc07b41c1815e 0x84418b877b15a2 0x3cc48c88f31082 0x7e6010802f0f1e)) (q (w 0x14b40138e6d1d89 0x7e406885ad112a 0x1d7c15082b3056e 0x61c43e8021005e) (w 0x180407989190aea 0x9c5c5880e804f 0x1b5c48581c10fda 0x84488802f013e)))) (q (q (q (w 0x14e2013c0f31232 0x166c48583130aea 0x246401d803d0542 0xbc3af802701e6) (w 0x153c01080af1222 0x133425b40279222 0xf62cc87dc8077 0x27e2d685a1123d)) (q (w 0x174c3af8bdd0ae6 0x122c23b83e7005e 0x1f743f5852f0c8e 0x1f9c24687ef0fca) (w 0x14bc2ba809e815f 0x1904017875f0fd6 0x1fa43ee80af0fe2 0x167424687ef0fce))) (q (q (w 0x14a01ec03d0fba 0xbc3af859b1bfe 0x27e3f786470ae6 0xf9c03785df073d) (w 0xbbc31c87f10606 0x191c3f187db0fa2 0x1b8418f82170a5e 0x85c5fd82b9073a)) (q (w 0x11dc04f859b00a6 0x2424687ef0c8e 0x122c7e3803d07ae 0x1f9c01e83d70fca) (w 0x1fc42ea83e6813f 0x1fbc3f280271892 0x121c2458477013e 0x165c3f5848d0fce))))) (q (q (q (q (w 0x12f41538f12813f 0x372424f83830c12 0x1dfc07781b5035a 0xbc3af85750426) (w 0x2be32383a7154e 0x18e437082ef063d 0x12cc16c85730e0e 0x1ea410b83ff00fe)) (q (w 0x782077c6470726 0x128c08a8d591a52 0x1fbc4d280ef0fc2 0x167c3f587d50fd2) (w 0x122c3f2803d013e 0x117c3eb40ef891a 0x1fac24687ef00f6 0xa845ec8a2a81e7))) (q (q (w 0x1f4c079802706aa 0x11dc36781170f26 0x1fbc3f28af90916 0x1f5401e83d7091a) (w 0xfec35840f3813e 0x6d415a82b9097a 0x191c1aa83ed0872 0x2cca08bc575042e)) (q (w 0x31b42688e6708d2 0x94424887d303ea 0x1f5c08b802700f6 0x1fc407987e1015e) (w 0x167c3ea87eb01de 0x11dc3f187db0fa2 0xedc24687ef090e 0x1fa401e87e515f2)))) (q (q (q (w 0x271203dc50f013e 0x3dc3f540af884a 0x1754057802681df 0x12343f780ef0ba6) (w 0x122c3f286cf0fb2 0x1fa403d839d0cce 0xbfc3e740af813e 0x2be03d87d9015e)) (q (w 0x12340f0842513b1 0x117428a40ef8916 0x3cc17a87ce81e7 0x27c03d87d90fd2) (w 0x2bc3f880ef01fa 0x191c3f540af8fca 0x2be24687ef015e 0x1f3c17a810714e5))) (q (q (w 0x1f642cf87d5042e 0x1fa405787e100f6 0x1ee3f58021013e 0x1e3c2058227004d) (w 0xc2424a81bb07da 0x3da04fc5750986 0x3c843d440af8baa 0xf4017875f01df)) (q (w 0x1fbc3f5852f0c8e 0xf603d87e7091a 0x38ba03dc1a31b95 0x2c4fa81110b2a) (w 0x1c141d840f38042 0x1f741ff80210746 0x356401e89df022f 0x1fac3d4822301e6)))))) (q (q (q (q (q (w 0x1fa41ff807a830f 0x11cc2cd87dd0682 0x61c08a87e10b42 0x1ea411180f31ab2) (w 0x3ce01087eb007a 0x841b183570fb9 0x1fac3eb8473042e 0x61e01e8c9f0fce)) (q (w 0x61c2ec82a10209 0x3cc3ea80210fd6 0x61e6ac810d0fa6 0x27bc0498cdd0a8d) (w 0x11543f341ad8132 0x84006809319ba 0x1d43f587d5042e 0x61c09681ad0fae))) (q (q (w 0x6b601e80f31ab2 0x4b40d680990fa5 0x1ea46ac803d030e 0x4ac04581168133) (w 0x85c2ae41178222 0xb343f041878fd6 0x10041f587f10726 0x6b63f583ff00fe)) (q (w 0x1f742ce834b0fcd 0x19c0e487e9035a 0x38ac3eb81870352 0x2c08887a9022e) (w 0x3cc3ea82170132 0xf601087eb007a 0x1fac3d481d30f9d 0x281201ec03d0fb2)))) (q (q (q (w 0x1ea204cc19b0cc6 0x8411740f38446 0xbdc5e1856c822f 0x13ec0918008830f) (w 0x159401341ad8b42 0x6ee69f8026836b 0x7063f580d510f5 0x12d20e4ca810515)) (q (w 0x310c01341e1899a 0x8462e8802683f3 0x84e20584eb0b72 0x862113c989004d) (w 0x841ce421987fe 0x99e4928912845f 0x156441d862107c9 0x841c983a7154e))) (q (q (w 0x4fe010813e84f7 0x2422037c02100dd 0x17541f242a79ce2 0x142166c0210822) (w 0x1460c582370546 0xb3e01080cb06b5 0xbee0ae807f1dcd 0x9a181c5e91179)) (q (w 0x92c0134307884a 0x93612680268497 0x9a189c5cd004d 0x173c013431f8b96) (w 0xd5e27a80268697 0x9a1b1c971004d 0x84190436f8b86 0xc6e010831a8643))))) (q (q (q (q (w 0x10ca12cc5b304b1 0x17b401343758b66 0xdee010860e86f3 0x9a1bfc0210c15) (w 0x16cc21843818842 0xe1e2d98434870b 0x9a1c4c42b004d 0x171c013439b8852)) (q (w 0xe7e01085ae873b 0x16b21d0c0210b55 0x8431343a38042 0xebe0108628874f) (w 0x9a128c251004d 0x94c013425584aa 0xc76010831c84a7 0x2caa1d8c0210b61))) (q (q (w 0x2dd401343b78b66 0xefe3d080268773 0x9a1adc02106b5 0x2ccc01343c196a6) (w 0xf9e2a0802687bf 0xe0a017c021005d 0x841a243838042 0xfae010883a868b)) (q (w 0x9a1f6cc23004d 0x247401343fb902e 0x104e5d280268803 0x32f220bc5b318f9) (w 0x1ebc01344198b66 0x109663580268843 0x123a207c021081d 0x8468344298b66)))) (q (q (q (w 0x10be0108a648857 0x3582218cd45004d 0x16cc65244338b66 0x10e622c8026886b) (w 0x351a223cd1b004d 0x846a8444b8b66 0xf8e01083e288af 0xf9222ccd17004d)) (q (w 0x27ec01343e58042 0x11be6de802688bb 0x9a240cea7004d 0x16cc74541238246) (w 0x12165d180268907 0x9a243c961004d 0x16cc726448f9936 0x126e2fa8026892b))) (q (q (w 0x338a24fc5b30bf9 0x2ffc01344a38b66 0xfc601083f0894f 0x9a257ccc9004d) (w 0x3bec01344b39a52 0x12fe7718026897b 0x108a20fc021083d 0x357c01344238042)) (q (w 0x134e4f2802689a3 0x9a26cc6b7004d 0x8437944dd9e46 0x13c62d984f089d7) (w 0x114211fc23f004d 0x8422944518042 0x1156010845488a7 0x30ca27ac0210b11)))))))) (q (q (q (q (q (q (w 0x844a045198b66 0x119601084648a3f 0x3f0a019c5b30065 0x16cc727452b8042) (w 0x128601084a08a6f 0x9a29ccfc7004d 0x84252453b9f0a 0x14fe7cb8026894b)) (q (w 0x9a2a0c5b31afd 0x249c01345438e1e 0x153601086de8a93 0xf422a7c0211af1) (w 0x16cc7f043d18b66 0x15662d98c768aaf 0x9a2aec5b31ca9 0x16cc51145658b22))) (q (q (w 0x15fe80180268aeb 0x2fa004c009004d 0x3f2401340bf8042 0x7d60fa80268b03) (w 0x9a03cc079004d 0x3ec013410b8216 0x15602a802681f7 0x9a084c0210211)) (q (w 0x1a1c013427184e2 0x1762d9805c8b0f 0x9a288c0210a21 0x16cc64545899682) (w 0x163e2d986aa8b1b 0xa22a9c0210aa5 0x2c5401340298b66 0x16566cb80268b23)))) (q (q (q (w 0x34922d1c5ff004d 0x8411d45a98b66 0x16ae01088228477 0x7421f9c02107e5) (w 0x2f2c01341d18042 0xb8e2d982e28b5b 0xf721c7c021071d 0x31c01343dd8042)) (q (w 0x136e2d984da818f 0x31d21b6c36d004d 0x16cc66d45af8b66 0x124624880268b63) (w 0x17e20b1c02102c5 0x8479c45b78042 0xd861b080268b73 0x9a235c46b004d))) (q (q (w 0x16cc08c45bb999a 0x18e03180268233 0xeaa16ac2d5004d 0x8403543ab8042) (w 0x16fe010898280d7 0xeb22e1c0210d4d 0x19a401343ad8042 0x172e32d80268b8f)) (q (w 0x9a2e6c63f004d 0x8422d45c58b8a 0x8a6114802688b7 0x122082c0210209) (w 0x8418740498042 0x16cc123430f8b66 0x78e2d981e2848f 0x9a0cdc19b004d))))) (q (q (q (q (w 0x16cc0ec45cf96da 0x9d613a802683b3 0x9a0cfc19f004d 0x39740134185830a) (w 0x6de2d981b68ba3 0x1ea0edc5b303b5 0x264013407b8042 0x61e01081868133)) (q (w 0x68a013c1ad004d 0x259c44940218042 0x235c11d88de8347 0x8b20d6c871105a) (w 0xac403582db0726 0x13bc5dc81ad0326 0x3a4c0808af88327 0x28ac0c984bd0bc2))) (q (q (w 0x2bac20585b1091a 0x5d401b816f1852 0x3400582c902ae 0x166c2d084fb01fa) (w 0x197a0b7cdd5022a 0x11bc2e9838304ce 0x11c0ce820b05c2 0x122c2338a2b0072)) (q (w 0x69a01cc477091a 0x1024080800f07a6 0xac1618d8d1456 0x11cc13884e906ba) (w 0x2425e85e10072 0x13ec0068c1306ea 0x375408a85a10b3e 0xae04680e302de)))) (q (q (q (w 0x28ac32f800104cd 0x2f545c3847709c6 0x76a015c0e30056 0x16416e82e113c6) (w 0x375401583df1bb2 0xae0b7859b01c6 0x152c6dc8617058d 0x9bc170849f1b6e)) (q (w 0x375414e83df1bb2 0x234071816f0b3e 0xf6c28c40398056 0xdd20c9c20b0412) (w 0xf54291419d9826 0x138c2738a2b0066 0x6745ea8b8708ee 0x64c0df80710b26))) (q (q (w 0x16841da859f001a 0xe40b7859b0016 0x454015808d01c6 0x27c3d540339baa) (w 0x88c3e587cd0f7a 0x1ac50b822d1a9e 0x28ac13a8c130cbe 0x372c11187bc80e3)) (q (w 0x1ac50b822d1a9e 0x27e27787050cbe 0x1874155852d08c1 0xbc04f875f0542) (w 0x12341af84730682 0xe4019800900e2 0x13ec071803d0056 0x375408a859b0b42)))))) (q (q (q (w 0xce1c985dc8057 0xebc01cc02f0f1d 0x1a7427740718ba6 0x794158409f8986) (w 0xe4c07e82110816 0x166c38689f1104e 0xac09d813d0b42 0x1aa0b7c10d0222)) (q (w 0x356468a81938556 0x4542d0855d01ca 0x43408882ef02de 0x4ec172859f0056) (w 0x444015810d043e 0x6760158ff302df 0x2f422482790191 0x17541bf41a788e2))) (q (q (w 0x81c6ed8dc2835b 0xac0ce80dd025a 0xe6c0d3419d82de 0x69e06e825508b2) (w 0x29ec0bf862f004d 0x112c044802b060e 0x71417482ed1fee 0x5fa013c16f033a)) (w 0x71417482ed0112 0xac0b7819d1fee 0x57 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1139531660124684344),(4,995415378846400626),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,80273610948624),(13,74962034730071763123576887),(16,335),(18,75264635318065312367788238),(19,120410953179311),(20,569518312498392242719450267763),(21,138552895037615),(22,963884132261617799),(23,413),(24,827014676889565655717609332750),(25,7343088965789655503642497999257626),(28,381),(29,139102919409818),(30,1761304),(31,113809789468807),(32,14362820694),(33,9335079424828693086347),(34,1121499123834839191),(36,1425464),(40,52174531574135881641439197620817240110),(41,1425454),(42,571997215002210520882378014834),(43,837732760126152755),(44,139100771770541),(45,12765664863547799822362),(46,9298276019114752237646),(48,103367400792108542871592982),(49,8154429267762761384050),(52,4612194984015327363119),(53,491576),(54,16616688715103144019930474951534026758),(55,62129386946608),(56,134698563764284),(59,1540279456911474758),(60,68915708536074926610923634),(61,481935193277063238),(62,1116994970222682139),(67,8120639516),(74,37783101309053563033591825),(75,8486475169637500330190),(76,9335174024613143969906),(78,1116961434783064092),(79,4612167953620597448730),(80,2515288693821595278891962281033762),(82,66528037232657),(85,102816619552880),(87,4612231017211802509372),(95,175938504933424),(97,1558296054712582170),(98,126458401448087),(99,102816619053134),(104,8389091376),(105,1932092074401251350),(111,8486470661088258408595),(119,1657386792259280920),(121,7583703064),(122,11437373171306787553299),(123,563013732679901244),(124,12618117929805699014681),(125,7932942225440538411122),(128,139101979762861),(130,7583760431),(132,50583642456090),(133,9335110950026084720754),(139,16644489276),(140,916146359718113035512695357490),(141,136903090692231),(142,1925166),(144,1630361895557537869),(145,1099002568590942322),(146,118209513709706),(155,91819019944070),(156,94018043199622),(157,98416089710726),(158,124804368777350),(159,1441214007192518703),(160,14905419600110310195234),(161,13577857542692556046415),(162,59487983428382150590640564383324520527),(163,1121530463070650568),(170,990912328974688403),(173,120410416005259),(174,1035927973007777808),(177,63779392602162),(179,10846928735012546469894),(180,10847144907794660253719),(181,199027308986435),(183,118210050777243),(189,2332724719933924086383570313297926),(190,13392899209596144156732),(194,8338910223695779127410),(195,114859759901112008570535995),(200,8120623152),(201,4026982425),(203,932343540901691539),(205,1139547609688113266),(206,118210050777226),(207,9335174021863827759218),(208,491568),(209,12483166269),(210,8634112156672665083962),(211,968376734557823090),(213,76473192009125538680750227),(214,13872514559911175979064),(216,14698520715),(218,9335174026812032729202),(219,1139513521807401075),(220,14362787926),(221,1017933926738837618),(222,8634112154473641828406),(224,100063075033111),(225,91277847448039477437923375),(228,11437674910282462576655),(229,13577348635934461648913),(230,1053937981860438154),(231,1053944578930204810),(232,58830449360938),(233,62126366629905),(234,118209782366265),(236,950359589014364275),(240,139102919475354),(241,6863013050369096867955),(245,1139529467410391213),(246,138553900974141),(247,916146359717649097129231532048),(250,846779546564911218),(251,15436898479),(252,9298276030114432434290),(256,1058466322848080019),(258,11806898060618396786717),(264,124258908258418),(265,97863179329587),(268,34155954825249060334985233),(271,842269349062525062),(274,1515568),(275,1139547609016713330),(276,1135007720740372541),(278,138552290164797),(279,432),(281,100953792259798408720990255),(282,1425468),(286,11289668611578937106450),(287,76171477238696330990370930),(288,1876154),(290,968375087236817043),(291,1666451723256750181),(293,102816485367922),(294,99517816004722),(296,102816619585650),(297,100617327632498),(298,102816350888050),(299,11807051182457515073583),(300,819754100241612915),(301,1139547610627408053),(302,52174511276858908223245567086349860904),(304,824256599820648586),(308,1540278906820018198),(309,1139544860908798132),(310,1035927977369919527),(313,139102986346675),(317,37783175096033157212422223),(319,59822521210098784730594229708680224808),(321,277330306866150144393750110242),(326,34714767393886764328940354632340517085829910700066),(327,8389107728),(330,842274297670394003),(333,13872514559911175839772),(338,1540279456911474710),(339,1117021365884239977),(343,411078048925822023393198867443441444667426),(344,1558295504352788506),(354,1139531660124676121),(358,4612231017210795745367),(359,83016886444082),(360,7505387856700126030729720984199195),(362,70729097265501268822294642),(364,1504246261309063182),(365,1135035756072116315),(369,8670811987839701573747),(381,8486430115488344629263),(382,960671695881713977011655163933),(384,458799),(385,113257214238735),(387,120410953375858),(391,70730646931578211273465906),(392,1504246261309063238),(393,134155586650226),(396,121510397894811),(397,175925887434800),(398,21475328056),(399,134155586912370),(400,21475295280),(401,12322933991431280402446),(407,3758481425),(408,14499591248083033849922),(418,420),(419,1504245711217672206),(421,134154512908402),(422,12322888955985366491143),(424,12027664488512367419398),(425,8389001245),(426,563016481593032760),(427,129208120270962),(428,7674777890850203615367),(429,30790016974870),(431,136903963369553),(432,8523364149785433104498),(433,842271545871089778),(436,297137347494756763937762803746),(437,7018293144695921571928420030791706),(438,842273745968218226),(439,134705409843314),(442,981901281160478835),(443,128650444619825),(444,139104933027954),(445,1693419987324829752),(448,120410819158130),(450,963886882650996851),(451,981902380672106611),(452,120410684416114),(453,931005871429888218022766116918),(455,3948067152569081397327),(456,4612231017761558331496),(462,134704335839346),(463,1657386792527724592),(464,1657386792527921232),(465,1657386792527921200),(466,1121523865866567864),(467,1711436585663037500),(469,50031738830877),(470,481917599077490714),(471,1711436585662906428),(472,1657386792259289136),(475,9298280537014675341427),(476,1017933926604423282),(478,13429788193594314154028),(479,9298276030116244635762),(480,1139547610761887858),(481,3959816221),(482,11142189231282564972561),(486,100953792367898544210264078),(487,68723436568618),(488,1067473522573025395),(494,48384350666774),(495,842273746773524594),(496,1135009922515615898),(497,517972787932479526),(498,63779392733266),(499,139103926132850),(500,188030850195478),(501,481935743771099215),(502,101167351881842),(503,563016481593065532),(504,32989308665882),(505,463919145969901590),(508,68727060520977),(509,124259646742642),(510,416),(512,986407080079966322),(514,1139514622124294256),(518,8633923006042299809964),(519,4243215057748501389391),(521,76473745596115128784969842),(522,1121499123901980838),(523,8117553798412569755763),(524,1135044009322422387),(526,563012083009732650),(527,7708172341677700124820318760296474),(528,9003029041347177382002),(529,481918149437308975),(530,76472675608380615521681522),(532,9187460451637516640371),(533,175925820301337),(534,1360149213027319846),(535,270242369075757070),(536,68312389450507019835555954),(537,569508639874179046496250413171),(538,6863013045421294633075),(539,921139219441970303187357696050),(540,9335174021861613166706),(542,11843327642267988451354),(546,68727060521007),(547,1121520564580032626),(549,6899902034917157068915),(552,517972787932512298),(553,26391433527334),(554,463901001410535438),(555,175925820260381),(557,11807033228536776048688),(558,1139547610090455154),(559,66528037232687),(561,7583793199),(562,517946946456313882),(565,896319142465953906),(576,986407080079450226),(577,76171477031524700146016371),(578,1099002566443196530),(579,846779546565165170),(580,1121521666105204940),(583,842274297670320242),(584,102816619323506),(586,74053569468954403721560179),(587,886401642377635721902182555727),(588,21475328048),(589,1139534962686836850),(590,544997684231733304),(592,508963937799495697),(593,76473708729631534216478835),(594,66527433523256),(595,1121511768487010418),(598,986391135013691527),(599,1049459124130234482),(600,1558330689328922698),(601,8412701704137785655410),(607,9003065053099081228402),(608,129205234262155),(613,8486488680436113793171),(616,1139547609687883890),(617,1139547609419415666),(620,1139534962821079154),(621,7505070978810781986970028349177906),(622,8338910223695174844530),(623,175929980952593),(624,1121499123834757255),(626,100953792421997815033094158),(629,931043344219167655751412285492),(631,428),(632,76171514150199426742018163),(633,846779544618819726),(634,175925551767569),(635,15705358563),(636,13577366650333239574575),(637,1859759),(648,500915584819723041118006952914951292125218),(650,1892398),(652,6936818044912748806259),(653,9335174024063388098767),(655,36573843430029008950460454),(656,1053944570674798635),(657,119311441690744),(660,972895731307700371),(661,2329664114094884505091516547099688827202001722914122252317),(666,13208413748962376736809),(667,569508639911113083534869594227),(668,581901340111458274521409716338),(669,9335174024060434964594),(670,102814740168732),(671,986406525961592946),(672,6863017558368448749683),(673,1017931725567844466),(674,1548336),(675,8486470650642897944723),(676,1017933924591100018),(677,1049465171444301974),(678,15791237168294584082458),(679,270242369075757094),(681,15975704609030874193934),(683,7785363769252576936051),(684,8043748803866770071667),(686,569518312461471699435135221875),(688,792729753094529159),(689,9187505489833484738763),(690,968376736503914610),(694,175930249535544),(695,8670992143371883397274),(698,8080637788417044865139),(700,175929444237359),(701,111829881547431942942285874),(702,9335174024060367970472),(703,124255217016946),(704,990912328974811250),(705,129205167079563),(706,139104597401805),(707,9187537010630480781426),(708,842273747041992818),(710,579422134970316159343226077299),(711,626468390119487666072776704115),(712,76473745587107379573063794),(714,1139547610090717298),(721,626472923923406659102272839794),(724,1103481976277581939),(725,175925820325917),(726,846779546565034098),(727,6899902032168378056819),(730,1441220607818981405),(731,4169428079254035374094),(732,175938772336687),(733,1121520566325100658),(735,508966136889966640),(737,1657386792527716369),(738,69520134538887693346193522),(739,1139547609419292786),(740,1695790),(741,8634044614227690414194),(742,1017931725836279922),(743,986407080079573106),(744,100616455217266),(747,12323415951908559994950),(748,7932942225992777425031),(749,1139535512979595432),(752,9335083945472898482290),(757,10884029392041627942946),(759,1121496924475957398),(760,8080619773467974385802),(776,139103053611036),(795,136351924568121),(798,12765664862997775466522),(801,136351656575033),(802,16912957501),(804,12618036865563303231567),(806,14351864145614343323654),(807,103371643899028217363316815),(808,14499438098204019736582),(809,1035941171509780551),(810,14315123789751604543522),(812,14942159955973048975366),(814,15089887040847405711394),(815,458800),(816,101717040849064),(818,424),(819,3547451),(821,108202661326189092844003375),(823,3318031),(825,517964540790104090),(827,359),(828,7516659767),(830,113254932652091),(832,8634004010904221769771),(833,487322567697236210098364656279447784841295),(834,14499591230488700059682),(836,14794739135668052885538),(838,126034796609696959604080660),(839,1441288232414707759),(843,846774597889949754),(844,3187015),(845,2150183023526277184971203076702218),(847,8634062617630748295306),(849,3219763),(850,1139547610627350707),(855,3547439),(867,3547447),(870,1026919682631098536),(874,80273610948675),(880,3547457),(883,1035908187906162790),(885,80273610948720),(890,136904768422005),(892,927808049665204302),(898,3514703),(902,1053922586415644778),(918,8634008574435555172495),(942,118761216123083),(961,1139547609419415733),(973,12359881541468409315402),(978,7600864798369482096774),(1001,80273610948632),(1037,819735405792378934),(1043,927821796849270862),(1045,963869287847886934),(1047,981864992377716826),(1055,1053958323832209555),(1061,1135006073687965820),(1168,196819561537603),(1169,196819561537571),(1172,3383655),(1175,3449209),(1177,508937547372871694),(1179,3383599),(1180,13872496542763753201752),(1182,11142315338119445266446),(1186,3481959),(1192,100615380738099),(1196,11142297321521979711530),(1198,126451958202425),(1201,175929444204591),(1204,100617260548135),(1206,11142315338119512449038),(1210,118209782169742),(1211,1396182408629731366),(1221,963850593868234838),(1222,3481935),(1224,3449143),(1228,3416379),(1230,1134987379708313724),(1234,139103523545288),(1238,3481903),(1242,125358554357967),(1246,3383607),(1251,16980418780),(1252,3449175),(1261,3416445),(1263,113811198787734),(1264,14315123807345938333762),(1265,16980418748),(1269,120409073827982),(1271,824241204979908742),(1272,102814740168794),(1273,96217603424395),(1274,102816082477195),(1279,3383631),(1280,3416411),(1283,16711983319),(1288,126456320278589),(1291,138554169442365),(1292,13208413754460270542886),(1296,1035923583082487942),(1298,16711983288),(1299,3481969),(1301,16644489273),(1304,3449203),(1306,8634062630277010899082),(1307,846779546565034131),(1325,2170465435547780508135207559380998),(1326,3416435),(1328,1117021357562339383),(1333,120409074057386),(1340,130306826453197),(1341,120960977617083),(1345,13208332681418425950255),(1362,66801232157986431163744398),(1363,3481963),(1368,3416427),(1376,2941275),(1377,1058466323049865370),(1379,8633918497494601515146),(1380,1425457),(1382,401455),(1384,14020088508102268911676),(1389,8486470663288824971407),(1390,8486470663288824971398),(1391,118211393167510),(1394,3449191),(1398,8412710711340798935190),(1401,120410617782426),(1405,968389382498336903),(1407,136904500256972),(1408,16644513965),(1416,136903694032953),(1420,8486326530506415587462),(1436,100617260679225),(1437,129207314784410),(1441,103916131229862),(1443,1666466560019808338),(1455,1139544861848600780),(1460,963886330949066886),(1465,76473745623141674552754376),(1469,136905573990569),(1470,118211594494102),(1475,136903627784342),(1477,175930249510941),(1479,120409141239986),(1481,13356005721448725102666),(1482,124806851911818),(1500,3514715),(1501,113809789468811),(1504,3514711),(1518,1139544861982884040),(1519,8486475169637500305608),(1521,9187577553475574882504),(1522,136903963369680),(1523,8486331036855090659496),(1528,13208413754460270772294),(1529,116010826260627),(1534,1058466323049701515),(1544,1040450275608510671),(1550,1441214006856900633),(1551,1121530462131069129),(1556,972895730300936330),(1566,1139531116543705242),(1584,118207567044679),(1588,76473192009122789901680778),(1600,101167351947411),(1610,1666466566462398514),(1615,127008090284167),(1624,175930249535536),(1627,1139547609687875765),(1644,13355924648406880313355),(1650,12618090910408166268950),(1651,12618090910408166268998),(1653,136351656124432),(1657,100059182407697),(1665,14315123789751940145186),(1668,102816485294234),(1669,819754099772031030),(1671,981904030141407378),(1673,282280555164959807612756787240),(1674,842273196279382070),(1678,103366643761299),(1679,117659959222411),(1683,1950085030084952078),(1690,824256598410469415),(1691,98416425255046),(1697,3367548648892260790728930442054176270729756678),(1701,119852807692343),(1703,16912351293),(1718,15369437304),(1721,11437499272096421175334),(1730,1121530462130905270),(1733,69823878784448976383066262),(1738,120410684416142),(1740,100615448510550),(1751,995415378779332754),(1752,1139544861848338604),(1754,1139539362880913579),(1755,833262149740863630),(1770,118209245298823),(1771,968374534997622918),(1774,136903627686038),(1778,806229005225246854),(1785,1139513522210095274),(1789,1121530463070388391),(1790,13577348635934797389872),(1803,9150242661980829327447),(1804,891813343278465159),(1805,828762946549137542),(1811,8597218685024632193230),(1816,1026942225773961431),(1823,129204830519342),(1824,13208386729564038815782),(1828,4125806661722910743014263376384913609589063714),(1829,981899631557959818),(1832,9298194954321929101383),(1840,100616790794378),(1842,9298276032309361516649),(1845,828762948495360138),(1850,9150404814659709632569),(1851,100615649910926),(1857,103366643605651),(1864,8412557571359201657000),(1865,1026919682631073959),(1879,68915671629080378624761991),(1881,103367622207080622914215958),(1885,968375087236792467),(1892,11437499272096421175318),(1893,1121521114201645228),(1897,936862535504150679),(1901,98967590600728),(1902,833234658325659677),(1907,8486430115490425069607),(1911,98967590600720),(1912,1035926881885814886),(1925,124806113878154),(1927,2434178864865948503441732438204450),(1928,6863017558368784269427),(1932,113811198754843),(1936,1657386792259280913),(1940,13872496542763753201720),(1945,950361788171845811),(1954,8634098644228005576842),(1955,13208332681419566997542),(1956,1053955570891857998),(1957,1117005962520502327),(1958,1117005969499996217),(1962,33853022344527157685223464),(1963,108203104088588605979025455),(1967,1053944574902657067),(1971,981897974504611855),(1977,69521167673662056447795350),(1983,1040450275608486038),(1993,128658297176111),(1994,1040432681274458250),(2000,66526426882064),(2001,139102919524560),(2009,827018908129880212049360511023),(2011,1035947767908229147),(2012,842273747645841542),(2014,66527970402391),(2016,118209849516210),(2038,102814740168816),(2040,986406528176316550),(2042,1116993322700849286),(2043,968374536943911051),(2044,932345739924947091),(2045,1116995522328051832),(2047,626468388938715869480406302854),(2050,109412029908202684592807978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2538128 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4c6db85a3022d 0x112c2d085e109f6 0x22417780271a12 0xac1868ff713ea) (w 0x5bc0ce81c505d2 0xbfc20f82d68027 0x1f62013c1070986 0x27cc09b402b8556)) (q (w 0x28ac32f416f9baa 0x676357822e82ff 0x223a0edc02f0dad 0x39020f2c89107c6) (w 0xda41d142098a5e 0x52c2be423b873e 0x223c7ab886884cf 0x1ddc21b42719122))) (q (q (w 0xb0e11b83ac84eb 0x21fc23b8a2b06a9 0xb5c000888085af 0x21fc27184771456) (w 0x33cc05f4001891a 0x21e216bc02f0dae 0x6a4027823b08a2 0x146432c85730b16)) (q (w 0x1b40a0809b0c72 0xacc07682ef060a 0x21ec111865f0342 0x40465b8d0b0302) (w 0xb5c3008aff09aa 0x21d4435881910e6 0x8c017875f0ce2 0x1f5c06787f919ce)))) (q (q (q (w 0x21c42778bc119ca 0x13e00081b908ee 0xadc075806d023d 0xbd408385ab0856) (w 0x2064439804f10d2 0xbc33f86d710d6 0x33c3fc8ce70046 0x13bc5e08ce50fae)) (q (w 0x40dc847710e2 0xb143eb40238f66 0x133400081b910fe 0x33cc24c404f8046) (w 0xf4431c82ef0f66 0x133443a804f15fe 0x401786d70046 0x1ecc67983528003))) (q (q (w 0x4011c8810ff2 0x13e4e483448003 0x102c18f406d99ca 0x33e112861a8137) (w 0x18ea03ec07d05a5 0xbd421e40eb8c22 0x202c44881070b56 0x9fc21b40ed91ba)) (q (w 0x1a2432e87770e8e 0x1aa08fc2a30552 0xaac3f3414185de 0xa1c0b482848303) (w 0x9fe0af8a5a82d3 0x6ec2bf80b30965 0x3b741d240b38862 0x13343fc8881077e))))) (q (q (q (q (w 0xee425a8af30976 0x48c2e98307095e 0x29ea15bc87509ee 0xb4e43a80b3060e) (w 0x15440d8bfd056d 0xc1c57984890902 0x21d405981bb04aa 0x21d408a80b280ab)) (q (w 0x15426683be8167 0xb4c059830707f6 0xd9429c84f680ab 0x21d423a8afb06ba) (w 0x2ce0718055060e 0x194059810f1035 0x1961838581096a 0x206a059c8751c62))) (q (q (w 0x2b0c10081bb8226 0x1541838c1109ee 0x80605985cf0902 0x15a403180b10375) (w 0x173c100852509ee 0x19405984810802 0x28c41a2405580aa 0x196088844a80c7)) (q (w 0xcba058c2f31c91 0xaac19740b38576 0x806156831c8377 0xc6a069c0d309dd) (w 0xe456842b783b6 0x1b603688d88073 0x3ca2169c4cd138d 0xa3623c847d051a)))) (q (q (q (w 0x168425d83eb116d 0xb5e2cd88ed138e 0x212c13d85a1116d 0x3bc4276841105ae) (w 0x4c2cf88ed1056 0x5440a681530b36 0x141c286848511b2 0x2c64065806c85af)) (q (w 0x22dc1db802d08ee 0xb3413d822b11f2 0xcf477884ed0af6 0x2364208884b0a12) (w 0x54441583451462 0x1434242814d02a6 0x130c403406d8a0e 0x1b42ce88b707d6))) (q (q (w 0x2364208884b05ae 0x5340a981511056 0x1b6283850d090a 0xedc47c84830519) (w 0x24bc4ed8a2708ee 0xd141fe8665081e 0x165c45b88f11de2 0xcf403688ed0b32)) (q (w 0x228c418850909fa 0x544415884b11b2 0x1434242814d02a6 0x148c1db406d8a0e) (w 0x142419e833b11f2 0x201c261830907de 0x54c0a6884b00da 0x143424288d902a2)))))) (q (q (q (q (q (w 0xaec6b6406d8a0e 0xbbc3f2806b0542 0x142c286806d0c6a 0xbd407588fc80db) (w 0x143419b82ef05ee 0xa8415b40eb8a16 0x54c10a8eee84f7 0x902146c151029a)) (q (w 0x2bc476406d80da 0xa845128e74815f 0x9060a8814d02a6 0x2e2c17789e311f9) (w 0x8bc370824100d6 0x2ba036c80700da 0xa3402988f10b36 0x212c50388f90342))) (q (q (w 0x1b4286812305a6 0x5440a681530a0e 0x48e1848806815f 0x534169884b015e) (w 0x2be036815102a6 0xb4c425812300d5 0x1b413e82410247 0x9060a6815302a2)) (q (w 0x5340a9812300d9 0x2fcc1c2412382a2 0x14342428a7b067a 0xa341a942b78a0e) (w 0x5440a682d31096 0xa36036880702a6 0x166c476803911e1 0xadc25d828d00a6)))) (q (q (q (w 0x48c15088070612 0x2bc03682d31096 0x21d40a6815302a2 0x3ac0d0406d8482) (w 0x3bba036c06d111a 0x53403688f10446 0x25d2036c15102a6 0x39c0f140af81fa)) (q (w 0x39e073855881d7 0xf5c0638575070d 0x13e02782a48247 0x13a20a6c1051125) (w 0x2b2424c4151954a 0x106c4da815082a7 0x1d741d9415180da 0x28ac02441e387ea))) (q (q (w 0x101c2ce81470483 0x26d42d0843f0886 0x19842d1428d80da 0x135c120845d0b8e) (w 0x54427b83750792 0x16742d0844107ea 0x11a423684e90256 0x4ae036828d016a)) (q (w 0xfd427484a903c5 0x54423b804e82a3 0x2da4005808f006a 0x102c065812b0372) (w 0x8d201ac599051a 0x31c027c5a10c8a 0x11046d78385099a 0x39405a83d709d2))))) (q (q (q (q (w 0x158c7fa412b806a 0x314769806d0752 0x2d40958d0f0b3a 0x31601a80e501c2) (w 0xe1c1f382290469 0x385c09186448257 0x2f0417782a5187a 0x54620584ef046a)) (q (w 0x4ae0a8812b1fe9 0x2d402081231b31 0x33c095412381ca 0x14c566843f0886) (w 0x16642d0806d136a 0x39406281270246 0x2d4065803501c2 0x316155865e806b))) (q (q (w 0x349a067c3750011 0x48e229822f05f6 0x2692095c06d067d 0x1b45f1415180da) (w 0x9060368afe83c7 0x3a00ac06d0029 0x1b45ee400f80da 0xade0368488851b)) (q (w 0x104a166c06d16e5 0x1b46c542d380da 0xc160368e9085af 0x2bb218dc06d1d5d) (w 0x1b4259431f80da 0xcee03686cc866f 0x1e219ec06d0a71 0x1b4021407980da)))) (q (q (q (w 0xcfe0368e928087 0x2621aac06d0a35 0xbe417e406d80da 0x40c07f84230c9a) (w 0x5640af82c3046e 0x68421d8f0e8133 0xe607b803900d6 0x53c15e831b0829)) (q (w 0x14c0d981d081ef 0x220c07fc32b064e 0x304401a8f7e8207 0xbe617b820082b3) (w 0xbdc2b680511961 0xca419280d280a3 0xc9c78c82b085fb 0xc94541431b8652))) (q (q (w 0x75c34d435d8656 0xd7633b835c86cb 0xd1c1b4c07f0f6d 0x167444d8665131a) (w 0xc9c192835d114a 0x166444d435d90a2 0xdfe2cc88a686eb 0x32c18d43838206)) (q (w 0xc9427780d31772 0x16841ae43858652 0x16942cd816a870f 0x263455385170622) (w 0xc941a2866515ca 0x22941ae832b064e 0xe1e1c3889b1152 0xc9418883f71f45))))))) (q (q (q (q (q (q (w 0x18c2e0439b864e 0xd742cf838680c7 0x22a40be8b9286bb 0x12ec26688af0452) (w 0xd74435832b064e 0x1624081417d914e 0x5f408984b700ce 0x165c453835d10d6)) (q (w 0x220c128869e82fb 0x229c1ae886b01fe 0x3fe2cf817d0b2e 0x11dc1bd82bb0fb5) (w 0x22bc2d0889b0736 0x1c14558877f1726 0x14bc39d87351252 0xcac193832517e2))) (q (q (w 0x15cc0b5417d9152 0x2e4c45784cd0782 0x5ae453832b064e 0x59c34a866f0109) (w 0xc9428b851d0a66 0xd7400280030656 0x1c14188834707fe 0x5ac3a6875115ca)) (q (w 0x5f445685a11136 0x7cc1938325114e 0x166c07f88a51152 0xc441ff87b6800b) (w 0xc9c1928665131a 0x21645485991136 0x9440e881a914d5 0x21ac19583270206)))) (q (q (q (w 0x214453800506ba 0x21626782cc800b 0xfdc457879b0621 0xc942468be50336) (w 0x24454832b064e 0x229c063800507ae 0x16b207fc35d10d6 0x4fc15882ef01fa)) (q (w 0x1d4c3a886e11772 0x3b2c02c88af1726 0x149c428848f0542 0x3fc0c284f709f6) (w 0xca41958327114e 0x21ac4548005113e 0xbbc13d40ff86ba 0x52429d8314827f))) (q (q (w 0x4fc5f382970296 0x140c2856b090e 0x214410b859704a2 0xd7443580ff0b36) (w 0x9447e0413f9152 0x52609f835d10d6 0x288401b82911bb9 0x4fc07f859b0b2e)) (q (w 0xd744358149057e 0xdc072829e806f 0xd744358251027e 0x2804258836c806f) (w 0xc9406983fd0196 0xd744358329064e 0x229a07fc005113e 0x2fc45c988a506ae))))) (q (q (q (q (w 0xac43908945154e 0xc941b6823f01fa 0x22a4194832b064e 0x22b41ae886b04a2) (w 0x1444f88af006e 0x21ac07f889d01ca 0x39443540ff86ba 0x34c44e413f86ba)) (q (w 0x32c1948325027e 0x52629383de827f 0x1b5419f830d03e9 0x5e40a485cd09b2) (w 0x94414c819501fe 0xd74435813f07be 0x1c1423b85d68293 0x2fc4297873b0a3e))) (q (q (w 0xc940048149114a 0x22b4002832b064e 0xa841ef8157006e 0x21ac128813f0532) (w 0xde45483d706ba 0x121c0fa80591e15 0x1401b81850bb6 0x94414c819501fe)) (q (w 0xd74435813f07be 0xde1ae886b018e 0x227c01b83850705 0x3fe44d889d000a) (w 0xac2045c08b1135 0x22c3a88bb9015e 0x172c0d986d50abe 0xcac1938375114e)))) (q (q (q (w 0x227c01b88830652 0x21ac08d80ff000a 0x1532045c89b06ba 0x3f45dc87fd05ea) (w 0x220c0728ff70636 0x226c002889f006e 0x2be1ae886b01fe 0x172a09fc08b10a2)) (q (w 0x4fc36a41498b36 0x46c04588510292 0x3fc44d835d10d6 0xdfc01b81028117) (w 0x2c62057c0af1136 0x23c36a825306c2 0xd7443580e50122 0x23e05780ff1136))) (q (q (w 0x22941588ac117e1 0xc944ba859d01fa 0x21ac194832b064e 0x1444f88a906ba) (w 0x22c45680ff1136 0x1b8422b408b811e 0x1ff43db87250446 0xc9c4ba80fd0562)) (q (w 0xdc44188a90652 0xd744358005113e 0x2804258812c806f 0x227406983fd0196) (w 0xca41938325006e 0xd1a002c005113e 0x1403a80218042 0x1619383250116)))))) (q (q (q (q (q (w 0x14194832b00c5 0x18e08288a8806f 0xda419383250041 0x18c07887da8117) (w 0xbf42778bc100ee 0xa0a031c329064a 0x197c08284a504c6 0x1f6c15d803707ca)) (q (w 0x56423b848d115a 0x22c44d8063113a 0xcb419488210656 0x18e428850f000a) (w 0x2b9428e80e512d1 0xc9401b83450456 0x21ac03188a50656 0x185c456408b86ba))) (q (q (w 0x248423b86030a5a 0x2f042e98ae500ee 0xc9427783e5068a 0x229400283290656) (w 0x18e045889d00c6 0x1a1411e82f300d5 0x59c30286930d46 0x2b9428e89210312)) (q (w 0xdc1f2834504c6 0x2084450832b064a 0xd7419480070006 0x2294002806303e6) (w 0x167c0314003915a 0xfa2001c003000f 0xa7c30b80cb091a 0x147449081570a5a)))) (q (q (q (w 0x2f0411585d315ca 0x13bc01b83e5068a 0xcac1928007114a 0x21ac00180050652) (w 0x138419d400386ba 0x18b4274400581ee 0xde270800e800f 0x224a031c0ab1125)) (q (w 0x245443d891305f2 0xbc36b868e80ef 0x22f47a681048117 0x2465158104811f) (w 0xc04180810c99 0x6a416586968103 0x97c681808103fe 0xa140c8822b014e))) (q (q (w 0x9b448986430512 0x244477883d10f6 0x26b41a28991011e 0x20604582ef0cca) (w 0xda041c0db0929 0x14bc1bd403781ee 0x2be1f38590814f 0x4bc09a8f471069)) (q (w 0x3c1828df281e3 0xc0c56481fa801f 0x68c03540f780a6 0x40e0f98b1881ff) (w 0x126418e818b04b9 0x2b1a09fc6e10cce 0x93416041498156 0x1c41a5861b16f6))))) (q (q (q (q (w 0x904406891505fe 0x12d425d8af303c2 0x5664498389021e 0x5ae1c4810f03c1) (w 0x5ac48a82f700d5 0x5ae13e88930c86 0x94c1a582f700e1 0x5aa038c9150712)) (q (w 0x224a0acc87b02b2 0x12d425d84cd00e2 0x1c61c48159021e 0x341b1856f0421) (w 0x43c1c484b900e2 0x167c56341598022 0xd8c0ac821109ee 0x43c1c48071001a))) (q (q (w 0x43c2f840718022 0x343d280bb0022 0x132a0acc10f0022 0x340088d3705ae) (w 0x14a0b5c10f0176 0x24042288f5f13be 0x242400680111a6e 0x12e41c680711586)) (q (w 0x5642ce810f0176 0x5e6087819682b3 0x7ec0fe82a304fd 0x1f1c566832f09ea) (w 0x1b5c47789eb00ea 0xc33289ad005e 0x2b0c484817900a6 0x340088d370146)))) (q (q (q (w 0x2ec0ac824f10f6 0x19e403540a3821e 0x1c428c82ef02f3 0x564127824910f6) (w 0x19944d680f682fb 0x28d40be81a9038e 0x43c05d80110146 0x93c0a440a382b2)) (q (w 0x3fe402940f78022 0x240427681d11ebe 0x1c40878ac31212 0x12e41c680f70b3a) (w 0x277a07bc10f1586 0x8d405ac0b5021e 0x2ee05d8b8f05de 0x25b20a4c0751b29))) (q (q (w 0x14c0acc909033a 0x2d40298acd0b32 0x2d60a480bb1126 0x72449e40bb81ee) (w 0x21ec11b880d0132 0xd144d689910176 0x23bc41e80530cca 0x2d4561890900e2)) (q (w 0x16840018893021e 0x440518ac680e3 0x2d456185a100e2 0x28c1734071821e) (w 0x11340644099821e 0x2d653d80bd04f2 0x2d4730817910f5 0x264177801114d6)))))))) (q (q (q (q (q (q (q (w 0x7040694099821e 0x24c055859f0ca6 0x233c2058011001a 0x2646ca8071084e) (w 0x13b448440998146 0x2d615080fe8147 0x264038816b1d76 0x4400680928177)) (q (w 0x36c087812d00e2 0xe345f984b8817b 0x3fc150859f079a 0x264277870500e2) (w 0x2ec467812d00ea 0x1c606d810f017a 0x203205dcacd0189 0x21ec05ec2ab0b56))) (q (q (w 0xbc36b87eb00e2 0xfc2038c0991126 0x26608385ab12a2 0x1b5c164880d0346) (w 0xaac2d540c5805e 0x1b5c05e87ea8193 0xb1a05ec87b005e 0x31207bc45d0936)) (q (w 0x2f403888df01b6 0x36c2f78912817b 0x64c035887b0576 0x1fac17382ef080a) (w 0x31605e8893021a 0x1b5c43d806302a5 0x3146a7802f0326 0x233a031c0bd0fd6)))) (q (q (q (w 0xd6c02981c10026 0x3ee443d82ab0176 0x4400680630456 0x18e05e88930fd6) (w 0x278205ec00314b5 0xc19840c58006 0x526001864c821f 0x350a0a9c0030ca1)) (q (w 0xc295416b8006 0x8bc36382888007 0x5e643d805304da 0x4c029832f0f8d) (w 0x1220bec87b0556 0x1fac48982bb0026 0x11ac0be4049891a 0x62407d817c8313))) (q (q (w 0x126024847300c6 0x14c3f580bb10f5 0x12602487ea8177 0x12407280130175) (w 0x2ee0678dae8093 0x44c0ad80350971 0x52406240cf8752 0x12746308a18818b)) (q (w 0x44e10a83c481f7 0x1aa0adc6771c81 0xbc4288417d8542 0x197c0d0875f031e) (w 0x246a037c02f00de 0x26a0c4c7f10576 0x26e49c86490ba6 0x1a320c7c39719b1))))) (q (q (q (q (w 0xad42f180c10462 0x54c087868505e2 0x1faa060c1670d26 0xbc432a8149019a) (w 0x33641e88ef1126 0xbcc4a28a31023d 0x19941a2865f09da 0x24240c880d10342)) (q (w 0x1952087c83d11de 0xd2401041538292 0x15e02b887a8043 0x65e13b826f0695) (w 0x276409809d1019 0x14a00dc01b1235 0x71e106819d8416 0xa22092c12514d5))) (q (q (w 0x162c1e041c98556 0x18bc1d7890e83eb 0x82e17784bb0ba6 0x7600e801f07c5) (w 0x64a00fc1bf00a5 0x8ac10941bf85ee 0x8460b0866b0516 0x16ea109c2f3055d)) (q (w 0x1c437542298702 0x174c115830e80e3 0x297402b81188463 0x1b5c028405787fa) (w 0x1461fe8999005e 0xbdc01c4119888a 0x21a443c887b0073 0x5a211ec8731032)))) (q (q (q (w 0x83c09f41698bd6 0x7fc29081fc827f 0x140428183a283ff 0xbc41108168841f) (w 0xbd408b423f85e6 0x8fc10042498ff2 0x4bc216883c847f 0x34417b813e849b)) (q (w 0x224c47789151ebe 0xab400d413f845e 0x117c11f424f8c86 0x21dc11b8191055a) (w 0x1b5c48088e7106a 0x8fe1a28991005e 0xb2c2ad83bd03a1 0x19743ad877b086e))) (q (q (w 0xd1451882f105e6 0x6bc0ee855a83a3 0x6340c1815a83bb 0x13b4035865f03a2) (w 0xec40ef80a082b7 0xad415c83171bfa 0x1f8c3e887e70a5e 0xe82050c2bb0fd6)) (q (w 0x2d7a090c1210aee 0x1dec275418d8796 0x140c1d341d18cba 0x2df419e425d8a0a) (w 0x884190425f860e 0xaf412242638552 0x7d415b819a848b 0x9be15f854083eb)))))) (q (q (q (q (q (w 0x920fbc1f70b29 0x9de183837905a6 0x13b40ad81dd023d 0x56e5888516823f) (w 0x1464758051121d 0x2d1a13cc3cf120d 0x2f7c0a3827b8816 0x47e08f810e828f)) (q (w 0x102c5af8a790c65 0x9fe2de85c10ba6 0x4d441c841d1091 0x6fc3f541358262) (w 0x2202142c9150507 0x6cc4054291813e 0xaa637c88c0852f 0x29a0b1c5d302c5))) (q (q (w 0x22e44608f4b0552 0x9c40640a7917a 0x3ccc2ca42af922a 0xa6c40842b788ba) (w 0x1eac01387bc8537 0xffc1c740278f9a 0x243407c87e88573 0x23941ff807a81f3)) (q (w 0x24543e688c31ca2 0x5b60b680528593 0x14a0bac17500a5 0x7cc049408d811a) (w 0x7360f981cc8127 0x14a0e2c1c500a5 0x224029417782ee 0x81e10380528113)))) (q (q (q (w 0x14a101c20300a5 0x7cc41f42cd89f6 0xb5e0f9843285a7 0x31a217cc44b00a5) (w 0x386402942fd83e6 0xc6e6db805285ff 0x12fa192ce6b00a5 0x7cc29b432783e6)) (q (w 0xcae0f985468653 0x14a196c1f31ffd 0xa54029433193ea 0x1e603c8052852b) (w 0x37a19ec1f3158d 0x7cc0d540df83e6 0xcfe0f9840c8357 0x14a055c0ab00a5))) (q (q (w 0x12b402943478ac2 0xb560f982d48697 0x171211ac1f30469 0x6dc029435783e6) (w 0x87e10f8052836f 0x14a0b7c16f00a5 0x19402940138026 0x5e60f9817880cb)) (q (w 0x14a0f9c26f00a5 0x3ac02941f783ee 0x87417881d080a7 0x644035877f0442) (w 0x3fa075c2ad005e 0x64608e82ad08be 0xbc36b85ab1021 0x47410b80be83a3))))) (q (q (q (q (w 0xbc36b891304fa 0x325471341918322 0x22137c61d0c36 0x5aa0fac1f504ee) (w 0xa2c07a813101b2 0xd9207ac16112b2 0x223c22a8959009a 0x20d4724404d903a)) (q (w 0x13411b82f301ea 0x118c131810504ca 0x1abc01786d7042e 0xd14518822f0d8e) (w 0x141427f85bc81eb 0x9b433c8d7284cb 0x98c151804c84db 0x224c0a6821708c6))) (q (q (w 0x1abc01786d71116 0x1234137404d845e 0x41407a82a10372 0x28c4132860104fa) (w 0x13411b826d068a 0x187c2a8827d0b32 0x64408e822f0d8e 0xa8408280fe81eb)) (q (w 0xde42c2824109a6 0x3d60c8811d01ea 0x64632281930079 0x2452136c4450505) (w 0xbc36b825784ae 0x474026826d023a 0x64a026c0f50aa2 0x197a07ac7f10c8a)))) (q (q (q (w 0x165c026426d8446 0x60c0978168809b 0x197c6b982f305e2 0x99411786c700d6) (w 0x5a611b83451462 0xf920c1c2170745 0x41420882a10dea 0x13a213bc8931112)) (q (w 0xac082428382a2 0xa8c058402b9126 0x2c6082846304c6 0x2412042c3350109) (w 0x6040b4423f847e 0x54a0c0c4ed02d3 0x594054821d05e2 0x3b2432f806b025e))) (q (q (w 0x99411786c71ae6 0x98c1a28a31046e 0x2402054c02f0dae 0x2ac4572883d023e) (w 0x28c411b826507fa 0xaac136411f868a 0x4be44987d90f6a 0x202a051c0a31201)) (q (w 0x9fc0c087e90192 0x28c401786d7099a 0x4bc11b804d068a 0x241c1fc87c28193) (w 0x63c15580a882a7 0xff455888c30fe2 0xd1451884ed0b82 0x3cc0684181846e))))))) (q (q (q (q (q (q (w 0x1440a98181037e 0x13406480518b92 0x4bc0648285025e 0x9624680248193) (w 0x6060268a6101d9 0x123413782a101d9 0x3543f440ed809a 0x60407681b900c2)) (q (w 0x9f445d88ff11ba 0x28c411b84ef1782 0xd42076c04d068a 0x2a40b28373031e) (w 0xab41048bf1093a 0x1a2434c8777086e 0xff45588ae50caa 0xbc36b826304ca))) (q (q (w 0xd1451884ed0b82 0x60617982f1046e 0x4c441690051049 0x80403e846484df) (w 0x8bc333802f0dae 0x51426d407d846e 0x1f40c0844f0af6 0x2b9413e823f04de)) (q (w 0xff455883451462 0x2a203ec237009a 0x136c2bd818f1a96 0x102c2e980250372) (w 0x9f427685c10b7a 0xff455883451462 0x3b403e8169046e 0x32409785c90c3e)))) (q (q (q (w 0x5940664025809a 0x8044bb818f1d92 0x28c0ee8535055a 0x242408788bd023e) (w 0x1b5c30f80251202 0x2b9411786c7005e 0x1341fe8ab1068a 0x962e4812f046e)) (q (w 0x146097804d00a2 0x94028819100ad 0x96026827d0192 0xc427283ff03dd) (w 0x1a2411c827480a3 0x10b40eb801d017a 0x14cc2bc82a303fe 0x224c0a681610a5e))) (q (q (w 0x223c0d282711122 0x1b5c13e881d1116 0x2b9411786af005e 0x9402683451462) (w 0x307402687e8803b 0x9401786d71212 0xc5c6b94057809a 0x8dc21181610386)) (q (w 0x15c2118a1100fb 0x1b1c357801d046e 0x7630f8025045e 0xfdc03a83f51109) (w 0x7fc1a0838d07b2 0x5845418b9309f2 0x69444888931132 0x1abc017875f111e))))) (q (q (q (q (w 0x2ac41a28ae5045e 0x74012804d07fa 0x6cc03e82788153 0x740548057046e) (w 0x8bc35786c7004a 0x932012c515003b 0xac01240578262 0x242410b845a8057)) (q (w 0x203413e809080fb 0x22e13e808b05ea 0xbc36b80b11211 0xd14518823704ca) (w 0x24611786af00ae 0x52405681630c69 0x8ec0af804b0ae6 0x258c216896d0caa))) (q (q (w 0x1d7c36b821704c6 0xd145188265005e 0x6cc11786af00ae 0xbcc17882ef0586) (w 0xbd440682370846 0x22c30080910846 0x7430f82370a1e 0x76015804d004a)) (q (w 0x9944848119121d 0x12e1a28a31046e 0x12c0d983cf04ad 0x1b5c0158237003a) (w 0x760268025005e 0x9f422e86a5056d 0xb34012c01d009a 0x12e32284628057)))) (q (q (q (w 0x1fc1ff855505b1 0x3aa045c1130b86 0x399407540918a5e 0x93c00d856d11f6) (w 0x1b5c03b8135003a 0x4bc026827d005e 0x20143f980908037 0x16ac0e880ff1422)) (q (w 0xbc36b8a2b00d6 0x7430f812f0a2a 0x6a015c02b04fa 0xe200dc02b0a2a) (w 0x9743f487eb0fa2 0xbc3c782f7037e 0xac03bc12f01ea 0x7400d8601009a))) (q (q (w 0x1b5c56680be8037 0x6c13e802b805e 0x2a617782348123 0x1b4249815109a2) (w 0x7401284f7015b 0x6e026801b0122 0x24400e860100ed 0xada00dc01b009a)) (q (w 0xe0425a401d84e6 0x2ee4168863c804b 0x2ac41a28a3109de 0x342026c41107fa) (w 0x21203bc90f06ee 0x18dc13640858672 0xa0a048c8930f6a 0x2c6246842906aa)))))) (q (q (q (q (q (w 0x25d408180b705ad 0xf0c04340b781ca 0x21e0488acd0602 0x204205ec6370299) (w 0x2fe48982170786 0x3260828d350859 0x3363f582bb01fd 0x2f405f80870b91)) (q (w 0xbc410940878b92 0x8bc23181050d5e 0xbd423140bd842e 0xe2411340bf8ff2) (w 0x4ec18940d184a6 0x46c06780d1027a 0xbbc21740d186f2 0xd456f81e281d7))) (q (q (w 0xf9c27b85950842 0x3442ce80ed86f2 0x6c05f887a81a3 0x20c38640bf8b92) (w 0x10b40ff81b300ea 0xa8478881571bf6 0x46c0678071020a 0x8bc35780bf04ce)) (q (w 0x102038c0870b92 0xb2c03a830f016e 0x37ec21681ff0ba6 0x118c1508f1102ae) (w 0x2fc133811b020a 0x21c2e4822f0d5e 0x320473b40b780e2 0x4142a982a100ea)))) (q (q (q (w 0x3d610b80db045e 0x2fe00d80bf10d1 0x66407282770081 0x3c4419482d7019e) (w 0x69415080f51c36 0x16642e48893029a 0x3d604380bf0236 0x237c7af83ab1019)) (q (w 0x16642e480b700e2 0x21c05f826701ea 0x12c09f404f809e 0x21c06885c90036) (w 0x12e0278599017e 0x13e17a82970179 0x5ba025c59d0095 0x157407284cb1fe2))) (q (q (w 0x14c072843502ee 0x1a0444240718096 0x73c18d40878096 0x2f205bcb01058e) (w 0x2094442801b010e 0x21a2043c04b116a 0x1c205ec01b0492 0x1f7205fc04b0996)) (q (w 0x3ba068c8c1058a 0xb143f3852f058a 0x1f2c0e9881081df 0x133406880ef01eb) (w 0xe42068c02f0ebe 0x125c02e88c31e92 0x17633289450a5e 0x1743e583f91235))))) (q (q (q (q (w 0x474068815300ee 0x2fc020804b0122 0x88c3d5405d817a 0xa84048865f0b56) (w 0x39456e855d17e6 0x8bc37080bd00a6 0x1ed2029c04b00ba 0x225c442888f0396)) (q (w 0xd3c06040d18096 0x4840ef84030732 0x6841d8804d17e2 0x137c27682091bfa) (w 0x1ee445d88b30446 0x289c1fe804b0036 0x248c11786e1154e 0x13633289450a5e))) (q (q (w 0x47402684970285 0x19944a28a270a5e 0x257432f404d81ea 0x13448287c30446) (w 0x91c3328a2701a2 0xd1451880530082 0x18c21a404d80ba 0x32c7de83f280a7)) (q (w 0x24241f1815700a6 0x2fc0208653023a 0x240402588bd017a 0x103a02ec04d1226) (w 0x237c03880411f7a 0x22f4480891300ba 0x12c05e804d00c6 0x25c13d8b5e809b)))) (q (q (q (w 0x51c19984e90832 0x1761a28a31091a 0x12ec26681871101 0xbc02e86d70f1e) (w 0x2fc08e8869037a 0x134025801b091a 0x77c15985ea80bb 0x170c32f81a102ce)) (q (w 0x1ed411183ff069a 0x69428b85330fb2 0x22141a4811d03ca 0x12c00d881d1116) (w 0x19944a2898d144e 0x16ac0de815a817f 0x21b43fc8349023a 0x2514025801b0002))) (q (q (w 0x30611786e10cca 0x1ee4111867d0341 0x20c00b40ef8096 0x1d41ff861305fe) (w 0xc442748367008e 0xf1c19981b10042 0x21420b858f071a 0x263413384cd04d6)) (q (w 0xd2408e81f30cca 0xa010c04b0082 0x1eac3e685310b4e 0x87411185170f7e) (w 0x1dc0d084ed0442 0x3c41a480210c8a 0x2fc060811d01de 0x199455389450082))))))))) (q (q (q (q (q (q (q (q (w 0x13402e802f0f1e 0x88c50881a08007 0xc023c7c30043 0x68411187b28007) (w 0x21a43fc82f500bb 0x18441340838036 0x82c0f84085905e 0x1c1f1820300e6)) (q (w 0x55c4ba833317ca 0xd041be811d03d6 0x155c05c80290c2e 0x2e1c2a58473076e) (w 0x4412280150a52 0x1e3c246807101ca 0x1e0f9804b005e 0x3c8423b8b110cbd))) (q (q (w 0x22243da840f0446 0xbc3af804b110a 0x1eac17a8098802b 0x125430c40298f7a) (w 0x197c03a852d0542 0xa411185b71e42 0x3bc017875f0dae 0x74c3de4073802a)) (q (w 0x1cc06580611006 0x1c020801501de 0x1342778bc10106 0x8401440078006) (w 0x223c00d887701ca 0x1ea00ac22f0dc2 0x47403788ff0686 0x1043e1822307fe)))) (q (q (q (w 0x20d44478601002a 0x1c46d804b1172 0x1872001c04d0006 0x32c1ee8477016a) (w 0x145c0ab852d00a6 0x194c48480a307c6 0x19940208945023a 0x21ec031890100e2)) (q (w 0x12c00d804d0006 0x1e266819e8007 0x97c29f8197016d 0xc1c0728f7315b6) (w 0x56025801b00aa 0x14bc04d8f211f41 0x289c3bf8bc101ea 0x199401784ef01de))) (q (q (w 0x104048802189ee 0x11c0018015023a 0x540668912802b 0x1174266801c802b) (w 0x180400d823d1102 0x1efc01c87cc803b 0x88c1bb87b50f5a 0x180400386450342)) (q (w 0x3d5201cc2cd023a 0xdc410d84c7098a 0x90409587c7030e 0x1fac192842b0362) (w 0x2454370878f0316 0x8bc01783c30542 0x224c40680ff000e 0x8a400e85490072))))) (q (q (q (q (w 0xc00a811d059a 0x5611584dc800f 0x197c1e182bb1021 0x394014803d0446) (w 0x289c068822f0dc2 0x7605e80070cca 0x8ac5088fb707e1 0x7402084dd0042)) (q (w 0x199451380d109ee 0x760038003023a 0x1dc24c8223004d 0x8bc33386e10c8a) (w 0x13bc5dc802f0f1e 0x9e0ca80f68043 0x741f685d104a6 0x289c06884f70042))) (q (q (w 0x1c001811d0cca 0x6bc689401d817a 0xeac15a82b107e2 0x12640c58393020e) (w 0x22f446f89131212 0x203407f88ef1126 0x1b8400d801d0346 0x4742778bb9045e)) (q (w 0x7600180070096 0xfc4440822b08b9 0x1fe417a8601047a 0x13dc083801b10d2) (w 0x21a471f88710ff2 0x7400380030036 0x2bc2a180ba8053 0x13dc0fb83e7033e)))) (q (q (q (w 0x843da4039823a 0xabc48440218446 0x684010889311be 0xc08e80390c8a) (w 0x8bc3338029000e 0x13bc5dc802f0f1e 0x1282001c01d0096 0x144c0fe40078a26)) (q (w 0x1ed4790807f0646 0x760258885111e 0xc8c0fe80071421 0xbd43d580ef00fe) (w 0x8d45668a27003a 0xc33289ad131a 0xe00182350346 0x165c0ac40078a2a))) (q (q (w 0x12c0018acd0606 0x13c231401d9126 0x19945138217041e 0x1ed404588908043) (w 0x15c2cb80870042 0x1c14001850f0036 0x19944d68a2709de 0xe003801d000e)) (q (w 0x1f743f080610fcd 0x6e2d48db0800f 0x243c1538a610359 0xbc3bf8879121a) (w 0xbe40ec8a34803b 0x860018d0905da 0xa014c2430005 0xc2c00140398496)))))) (q (q (q (q (q (w 0x11e1b180028083 0xa025c1150005 0xb84001404d8222 0x14e16e8002809f) (w 0xa02ac10d0005 0xba4001406185ca 0x1c6175800280df 0xa039c2e70005)) (q (w 0x944001407785da 0x7e00f800280f7 0xa041c1c50005 0xc34001408784aa) (w 0x26616f80028123 0xa04dc9f10005 0xf7c00140a38e5a 0x2de1698002816b))) (q (q (w 0xa05cccb70005 0x345400140bb884a 0x2fe4f58002817b 0xa060c4390005) (w 0x111c00140cd9a3a 0x3be17e800281a3 0xa078ca370005 0x2ff400140f5860a)) (q (w 0x3fe242800281ef 0xa081c4870005 0x129c0014107891e 0x43e1938002821b) (w 0xa088c32b0005 0xcc40014113865a 0x46614a8002822b 0xa08dcffb0005)))) (q (q (q (w 0x1e4001411f8a7a 0x4861f0800280f3 0xa097cfed0005 0x14640014131867a) (w 0x4f62c18002826b 0xa09fc5d90005 0x10c00141438356 0x51e19f80028087)) (q (w 0xa055c0ab0005 0x3a0c00141498b5a 0x54e1718002829b 0xa080c1010005) (w 0x55400141598982 0x31e063800282ab 0xa0adc5db0005 0x1054001415f8696))) (q (q (w 0x116022800282c3 0xa0b1c4f30005 0x16bc001416586da 0x5a65c7800282cf) (w 0xa0b7c4910005 0x164001417788d6 0x60616a800280b3 0xa0c3c3570005)) (q (w 0xb40014185830a 0x62e0db8002805b 0xa0c7c5650005 0x29ac001410b8216) (w 0x65610f80028323 0xa0cbc1a70005 0x19400140138026 0x6667dc800280cb))))) (q (q (q (q (w 0xa002c0050005 0x3c0014037806e 0x1260248002801f 0x21ea001c1250005) (w 0x12ac268405d80ba 0x244007412580a6 0xafc0b681608123 0x67e278816082db)) (q (w 0x21b20d1c2ef00dd 0x69643b8871200a 0x6e066801b00c1 0x336459814511bd) (w 0x5820a2c22b00e5 0x7c101833b057a 0x140ca416d82da 0x347c08a4005803e))) (q (q (w 0x384046812c803f 0x6ae1038d94834f 0x2fa042c0850dcd 0x20e041816d1cc2) (w 0x64402281150331 0xc92041c15f0106 0x1324012415f8232 0x18cc0c684b6804b)) (q (w 0xc2424c416d899a 0x21e20c6c7f91102 0x76c0c641a5834a 0x11740928594835b) (w 0x5161778144824b 0x6be03982311b61 0x4741bc812502d9 0x307c0f14125859a)))) (q (q (q (w 0x28d40d5858c8363 0x12c00985c90042 0x19608e802180ca 0x6bc08bc2ef022d) (w 0x4c08e81b90316 0x2e2c04e41ab80ca 0x28ac0d5801d0592 0x8bc37085c90372)) (q (w 0x760328013023a 0xc41ec839301f1 0x12ec27480a707ee 0x3f41b586730c7a) (w 0x2f0438281b9003a 0xbc3bf84ef1772 0x19944a285c9019a 0x760098065023a))) (q (q (w 0x209a018c64f014d 0x2053c70d0d06 0x104400e84770062 0x2f043bf8945019a) (w 0x6e4277802f0cca 0x4c032811d0b92 0x78408b80ba8003 0x2943d4401d899a)) (q (w 0xc60e080d50fde 0x1dfc0dc81c10716 0xd240f64065805e 0x34c15282a900d6) (w 0x741df840b00ca 0x13dc01284ef1782 0x12c2e4811d1456 0x7600981b90002))))))) (q (q (q (q (q (q (w 0xc72012c38b10f5 0xa1c115807305de 0x1dfc5158065004a 0x8bc01786e10d8e) (w 0x5414340658026 0x8bc36381b90062 0xbc3bf8a2b004a 0x13dc00e80010026)) (q (w 0x60328055023a 0x5624c819301e5 0x11dc5bd8d8500f1 0x23405f80cb054a) (w 0x28d4023840b073a 0x7a00ec0130372 0x74090401f8026 0x401080d1024a))) (q (q (w 0x13bc5e0801f09ee 0xb3a00ec11d0b92 0x1c1558193028a 0x694046812d0196) (w 0x6e40b381a9032a 0x199455384ef1782 0x4742e48013003a 0x1c0c9805c8043)) (q (w 0x4b40b180cb05de 0x692003c4ef1782 0x1cc0d482ef002a 0x2a9c11786e100ee) (w 0x14426d40158cca 0x1c03a80150456 0x13bc382802100c6 0x47400e83451462)))) (q (q (q (w 0x1e00981b90b92 0x1f9c3d482b90fd1 0x352c15587dd0fd6 0x2340968023059e) (w 0x7c26e822b008e 0x427b8007015e 0x6e408e85c9003a 0x21c09040158026)) (q (w 0x1c06880af002a 0x47427b801d0026 0x64c3ee40078002 0x10441f24015845a) (w 0x22e445988bb09da 0x1ef46a5826c803b 0x11ec062401f91be 0xeec1ca87e908fe))) (q (q (w 0x19cc31e80330c9e 0x8e400e801f0822 0x642e9830f0266 0x6a404c81951b62) (w 0x19945538bc100aa 0x3f42778bb906d6 0x12c1a28a31048e 0x6e4003811d0b92)) (q (w 0xd1a00ec18b0026 0x126476d87d3041a 0x6c17780410326 0x62c00e822f0dc2) (w 0x2ee41b58055009a 0x172402580fd09de 0x4c0dc8007023a 0x18f41c982da8037))))) (q (q (q (q (w 0x814401401d8ce6 0x5400e801f91ca 0x8bc37084ef1772 0x3f40dc836b0036) (w 0x12c2e484ef1772 0x6e009811d000e 0x763f48a170325 0x203440482b90f55)) (q (w 0x7c00e82c9013e 0x8bc37081b9002a 0x13dc2e4801b015e 0x1c07e804b0002) (w 0x21b200ac013023a 0x21c443c87f90522 0x172400d80af002a 0x4c00380fd0096))) (q (q (w 0x608e84f70002 0x1e3e580fb0f85 0x5ea00ac175026d 0x4241b888b11052) (w 0x12ec0a8805b0186 0x128a00dc4ef1772 0x3c200ec02900a6 0x65408c82a10282)) (q (w 0x1dc00fc001034e 0x8340d181a08043 0x4540448293033a 0x69c00f80210332) (w 0x13c130401f8002 0x7c0268055002a 0x38414f40218002 0x46c053898a8047)))) (q (q (q (w 0xa72012c055009a 0x2340ce820d044a 0x25142e4802501c2 0x2ac009811d0cca) (w 0x1ec0118ff4804b 0x15400a8021004a 0x86000801f009a 0x32c07080851b31)) (q (w 0x197c04681c68047 0x2f04011829f0332 0x1400a82a109de 0x13402a85c902be) (w 0x47427b8185003e 0x400980210106 0x26b40fd40018a2a 0x84413440058cca))) (q (q (w 0x5603a80048027 0x98c10b820f02d5 0xbc3af86d708c6 0x1fc200fc22f0d5e) (w 0x86472891b1d66 0x8e15f817302c1 0x23ba012c04104b5 0xc628085030306)) (q (w 0x406781990261 0x4e40a680c88067 0x118c17780610352 0x128a020c1990002) (w 0xa602c81470052 0x2f40978c1d0fa5 0x1ca023c055009a 0x3792027c2590152)))))) (q (q (q (q (q (w 0x34028c0010126 0x4027801101de 0x1cc0d480ea809f 0x6a400a40538322) (w 0x56177806f02c6 0x1baa027c025009d 0xc2403440418082 0x9640a781cc80b7)) (q (w 0x68202ec13102ce 0x16d43e74015802a 0x16e415587f10fd6 0x4e409d807080c7) (w 0x375c2ce811080cb 0x1a600080e51776 0xb2039c225027d 0x7243ee407981ce))) (q (q (w 0x2bcc18f40839dce 0x17405b80dd02aa 0x1512042c001019e 0x5c0328087842a) (w 0xd2400940658002 0x226049812c8027 0x165c046cacd0245 0x1dc049c1a90002)) (q (w 0x562028c15300a2 0x8bc35780410a8a 0x22203bc001159a 0x1dc04cc01101b6) (w 0x1462cc800100a2 0x4028804f0055 0x6b43708062809f 0x16a03bcacd045e)))) (q (q (q (w 0x1dc000405b8986 0x1ac14787cc813f 0x296150806b865e 0x1aa027c04f013d) (w 0x18c0c640a79456 0x37404440ab959a 0x2a403740118022 0x4407289ef00be)) (q (w 0x504038401192ea 0x66409c81371672 0x8c7c9405f809e 0x2a401440238002) (w 0x1eec05987de8053 0x8c014406f91a6 0x1c2014c0010086 0x1d40d4812d008a))) (q (q (w 0x5840ab81fd08a6 0x197c35782ef0542 0x4566822f046a 0x1ea415d87ca808b) (w 0xa6c0358353042a 0x2260c4802f0efe 0xa4022806f00d6 0x144027801100be)) (q (w 0x402780990002 0x2b34058817e8023 0x4042809f0b3a 0x192014c01100a2) (w 0x4401480e91776 0x456680148053 0x2a425140158052 0x50c08980430296))))) (q (q (q (q (w 0x54022800100b2 0x84037402980a2 0x2f04566809d06a6 0x1945dd80cb09de) (w 0x1a402280290066 0x40288011002a 0x840518e768043 0x460288011002a)) (q (w 0x44006809302cd 0x2c000805d0b32 0x154a005c011001a 0x4b403a822f159a) (w 0x4008800b01c2 0x3604586428017 0x4e400b808700c1 0x15402680010276))) (q (q (w 0x138c3c140118016 0xbbc15081350172 0x2340d482350602 0x16401b40158b2e) (w 0x67c14c4015802a 0x1dc03582a10043 0x42cb8127002a 0x200ac00b0022)) (q (w 0xae00a80298056 0x2840378fb31225 0x1d7c11a830100e6 0x2b34277802f0e0a) (w 0x430f802b0b2e 0x5400580110aa2 0x1ac1a981888023 0x540088acd013a)))) (q (q (q (w 0x6c7b340118002 0x48c0028639193e 0x4040d481e90482 0x8d4177814700c2) (w 0x9400c82590062 0x15407e8acd008e 0xbc3af822f0dc2 0x4008800b0096)) (q (w 0x411786e10156 0x5c59c832e800b 0x3d401b8015826e 0x154026802300b2) (w 0x1400080110016 0x4bc26180948033 0x1c344138017133a 0x154026809b023e))) (q (q (w 0x1347ca80208037 0x384052800b00aa 0x64000800b0036 0xa4002c011000a) (w 0x409d80148033 0x560058055009a 0x5c402c801d053d 0x73400a80e1001e)) (q (w 0x44026801900b2 0x4600580050002 0xa8409f808900dd 0x29c00a80a700d6) (w 0x2c00080050022 0x197c0068cea800b 0x1c14566807d011e 0x8bc35786e109de)))))))) (q (q (q (q (q (q (w 0x12006c02f0ebe 0x6ec00b40118b32 0x15402687d31036 0xecc1ac812a802f) (w 0x51c09a81011b6a 0x14025804d0002 0x2a4005805504b2 0x167400b812906aa)) (q (w 0x940058001000a 0x1abc02040118022 0x2c4008822f005a 0x12c02a804d0b3a) (w 0x4601480050016 0x4400ac0790029 0x46002800b0096 0x12c000801500ed))) (q (q (w 0x1600880050016 0x4342b3831900e1 0x56c16086350072 0xde426985c70336) (w 0x1614120400b836a 0x1f74155886c8023 0xaac00987e6802b 0x2b944e489910002)) (q (w 0x4c01e87de8027 0x2e540c340138556 0x42c06085971d96 0x1403d813d0002) (w 0x6447308164802f 0x66002807b0096 0x3dc07181390005 0x12c1838197066e)))) (q (q (q (w 0x165c04080008007 0x57403f80528037 0xa1c04182890456 0x1ea200ec04b0002) (w 0x3543ee87e70432 0x4c00e40218382 0x7600080210106 0x27fc00e823310d9)) (q (w 0x2ac36b86db137a 0x2b3412081b90016 0x40258b3b0006 0x7ea001c0050b2e) (w 0x15c40d4842d05f6 0xe7c09e85731c96 0x24dc513858706de 0x1b5c36e81b1012e))) (q (q (w 0x307410b8be506be 0xf424680490012 0xc00280010b2e 0xde4008800a8007) (w 0x7040bc4009800a 0xa0400f400b820a 0x15c0e080d701b2 0x1abc00a80130546)) (q (w 0x6e411783450016 0xe00085970006 0x4600281f50359 0x85c00880090359) (w 0x42cb800310f6 0xde40b640038036 0x40018077000a 0x4001800d0096))))) (q (q (q (q (w 0x4608280488013 0x1400080ad1f25 0xbc36b80628027 0x40018013002b) (w 0x1ecc1ff85be8027 0xa34268857305de 0xde4036849302a2 0x443d8217000a)) (q (w 0x6c02d88808037 0x21e43fc887b10e2 0xc7c9801310da 0x42004c0090002) (w 0x2008c001000a 0xe0048003001a 0x10b2004c17d020d 0x1b5c00789370352))) (q (q (w 0x2d44b1815702e2 0x75406f804913de 0x1ec09e800101ca 0x362cb80050216) (w 0xa6402a8f45004d 0x63c0728131016a 0x14001807b0002 0x262938008801f)) (q (w 0x3fc0fc86131851 0x15409b8f4502ee 0x39409880b50532 0x1403d8001031e) (w 0x40c0b880908027 0x614070856b016a 0x5c00680191fea 0x140b7807b027a)))) (q (q (q (w 0x644033803a801b 0x1403d804b0032 0x5c0048184802f 0x3c7c9818105de) (w 0x140018059001a 0x24a400340098002 0x30a436b807f091a 0xa840bb83211266)) (q (w 0xa644f7821702ae 0x39402480df016a 0x14063807b0002 0x7f40828302800f) (w 0x16e436b8acd126e 0x2d414c81570542 0x640038185172a 0x403d813d0b2e))) (q (q (w 0x55c5a14007800a 0xbbc56683150a9e 0x6440b481a903ce 0x36000800500f6) (w 0x400280a90291 0x2e547a280b4801f 0x614007804d00aa 0x240038013001a)) (q (w 0x1664001c003000a 0x2600581b8800f 0x44a005c59d0005 0x402580cf007e) (w 0x1654087803501da 0x1427b800106f2 0x1c0018015001b 0x6b2007c00b0002)))))) (q (w 0x31c007887b042e 0x34002800107ae 0x1e00380030016 0x28ac00080110011) (w 0xf5c063800b000e 0x50006 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h55 h59 h61 h76 h79 h80 h95 h97 h111 h112 h120 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u80 (R u79 Z807 79) 80) 112)
  have u72 := (R u112 (R u80 (R u79 Z812 79) 80) 112)
  have u96 := (R u112 (R u80 (R u79 Z813 79) 80) 112)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2538128 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3950 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u119 Z1162 119),Z2027,Z3071⟩,⟨⟨Z316,Z4049,Z316,Z316⟩,Z1349,Z2233,Z3452⟩,⟨⟨Z625,(R Z4154 u120 120),Z625,Z625⟩,(R u32 Z1512 32),(R u34 (R u18 Z2557 18) 34),Z3683⟩,⟨Z970,(R u98 Z1828 98),Z2768,Z3859⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3989,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u32 Z1200 32),Z2096,Z3194⟩,⟨⟨(R Z379 u16 16),Z4087,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1394,(R Z2299 u61 61),Z3524⟩,⟨(R Z694 u16 16),(R u32 (R (R Z1631 u16 16) u31 31) 32),Z2623,Z3738⟩,⟨(R u82 Z1010 82),Z1882,(R u127 (R u119 Z2852 119) 127),Z3883⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4011,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1260,(R u98 Z2148 98),(R u63 Z3265 63)⟩,⟨⟨Z469,Z4112,Z469,Z469⟩,(R (R Z1441 u76 76) u96 96),Z2338,Z3575⟩,⟨(R u18 (R Z900 u2 2) 18),Z1746,Z2673,Z3794⟩,⟨Z1057,(R u34 Z1917 34),(R (R Z2938 u59 59) u61 61),(R Z3911 u72 72)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4030 u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1296 18),(R Z2194 u59 59),Z3333⟩,⟨⟨(R u79 Z555 79),Z4130,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1490,(R u112 Z2472 112),Z3619⟩,⟨Z935,Z1789,(R u119 Z2727 119),Z3827⟩,⟨(R u18 Z1095 18),(R Z1981 u55 55),Z2978,(R Z3930 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3955 u78 78),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u119 Z1174 119),(R (R Z2060 u72 72) u120 120),(R Z3092 u59 59)⟩,⟨⟨(R u79 Z340 79),Z4055,(R u79 Z340 79),(R u79 Z340 79)⟩,(R (R Z1366 u31 31) u59 59),Z2252,Z3491⟩,⟨⟨Z637,(R Z4158 u120 120),Z637,Z637⟩,(R u32 Z1516 32),(R u98 (R u82 Z2583 82) 98),Z3697⟩,⟨(R u18 Z974 18),(R u98 Z1839 98),Z2779,Z3864⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3995,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R (R Z1234 u72 72) u96 96) u120 120),Z2106,(R Z3200 u61 61)⟩,⟨⟨(R u1 Z421 1),(R Z4095 u120 120),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u32 Z1399 32),Z2307,Z3539⟩,⟨(R u80 (R u79 Z752 79) 80),(R u34 (R u1 Z1668 1) 34),(R u119 Z2639 119),Z3756⟩,⟨Z1023,Z1893,Z2878,(R (R Z3895 u72 72) u76 76)⟩⟩,⟨⟨⟨Z194,Z4015,Z194,Z194⟩,Z1267,(R u98 Z2158 98),(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨(R (R (R Z511 u66 66) u76 76) u78 78),Z4117,(R (R (R Z511 u66 66) u76 76) u78 78),(R (R (R Z511 u66 66) u76 76) u78 78)⟩,Z1447,(R u112 Z2356 112),Z3589⟩,⟨(R u82 Z906 82),Z1763,(R Z2694 u120 120),Z3801⟩,⟨Z1069,(R u98 Z1936 98),Z2958,(R Z3915 u72 72)⟩⟩,⟨⟨⟨Z244,Z4034,Z244,Z244⟩,(R u18 Z1306 18),Z2200,Z3341⟩,⟨⟨(R Z562 u76 76),Z4142,(R Z562 u76 76),(R Z562 u76 76)⟩,(R (R Z1497 u95 95) u125 125),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3635⟩,⟨Z940,(R Z1794 u97 97),(R u119 Z2738 119),Z3832⟩,⟨(R u82 Z1109 82),Z1985,Z2990,(R Z3935 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3959 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u32 Z1187 32),Z2076,Z3112⟩,⟨⟨(R u79 Z346 79),Z4060,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1375,(R u112 Z2261 112),Z3498⟩,⟨⟨(R u79 Z658 79),(R Z4162 u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,(R (R Z1549 u78 78) u96 96),Z2598,Z3718⟩,⟨(R u18 Z986 18),Z1860,(R Z2800 u120 120),Z3874⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4002,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1241,(R Z2114 u97 97),Z3223⟩,⟨⟨(R u65 Z443 65),Z4103,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1404,(R (R Z2323 u111 111) u125 125),Z3553⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R Z1729 u2 2) 34),Z2653,Z3774⟩,⟨Z1037,(R Z1901 u97 97),(R Z2884 u55 55),(R Z3900 u72 72)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4020,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1274,Z2171,Z3319⟩,⟨⟨Z520,Z4121,Z520,Z520⟩,Z1464,Z2363,Z3595⟩,⟨(R u82 Z912 82),Z1768,Z2700,Z3808⟩,⟨Z1075,(R u98 Z1948 98),(R (R Z2964 u123 123) u125 125),(R Z3920 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),Z4040,(R (R (R Z294 u66 66) u72 72) u78 78),(R (R (R Z294 u66 66) u72 72) u78 78)⟩,(R u82 Z1319 82),(R (R Z2219 u111 111) u123 123),Z3392⟩,⟨⟨Z575,(R Z4146 u120 120),Z575,Z575⟩,(R u32 Z1501 32),Z2512,Z3644⟩,⟨Z951,Z1799,(R Z2751 u125 125),Z3839⟩,⟨Z1126,(R u119 Z2000 119),Z2995,(R Z3939 u76 76)⟩⟩⟩,⟨⟨⟨⟨Z88,Z3983,Z88,Z88⟩,Z1192,Z2086,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z366,Z4064,Z366,Z366⟩,(R (R Z1390 u95 95) u123 123),Z2278,Z3512⟩,⟨⟨Z664,Z4166,Z664,Z664⟩,(R u32 (R (R Z1627 u16 16) u31 31) 32),(R (R Z2616 u55 55) u59 59),Z3724⟩,⟨(R u82 Z1000 82),Z1872,(R u127 (R u119 Z2846 119) 127),Z3879⟩⟩,⟨⟨⟨Z139,Z4007,Z139,Z139⟩,Z1251,(R u34 Z2131 34),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4108,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u32 Z1412 32),(R (R Z2328 u111 111) u125 125),Z3564⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1739 98),Z2664,Z3789⟩,⟨Z1044,(R u34 Z1906 34),Z2932,(R Z3906 u72 72)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4026,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1285,Z2183,Z3325⟩,⟨⟨Z532,Z4126,Z532,Z532⟩,(R (R Z1473 u31 31) u61 61),(R u63 Z2394 63),Z3615⟩,⟨Z922,Z1779,(R (R Z2721 u55 55) u61 61),Z3816⟩,⟨(R u18 Z1083 18),Z1971,Z2969,(R Z3924 u76 76)⟩⟩,⟨⟨⟨Z304,Z4045,Z304,Z304⟩,(R u82 Z1331 82),Z2226,Z3434⟩,⟨⟨(R Z590 u16 16),Z4150,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1506,(R Z2538 u97 97),Z3668⟩,⟨Z963,(R u34 Z1811 34),Z2757,Z3848⟩,⟨(R (R Z1151 u31 31) u55 55),Z2014,Z3004,(R Z3944 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3951 u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1167,Z2030,Z3085⟩,⟨⟨Z319,Z4051,Z319,Z319⟩,Z1355,Z2239,Z3458⟩,⟨⟨Z626,Z4155,Z626,Z626⟩,(R u32 Z1513 32),(R u34 (R u18 Z2560 18) 34),Z3684⟩,⟨(R u18 Z971 18),(R u98 Z1836 98),Z2769,Z3860⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3991,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u32 Z1202 32),Z2097,Z3195⟩,⟨⟨Z406,Z4088,Z406,Z406⟩,(R u32 Z1395 32),(R Z2300 u61 61),Z3528⟩,⟨(R Z695 u16 16),(R u32 (R Z1632 u16 16) 32),(R u119 Z2626 119),Z3739⟩,⟨(R u82 Z1011 82),Z1886,(R (R u119 Z2855 119) u120 120),Z3884⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),Z4012,(R (R (R Z188 u66 66) u72 72) u76 76),(R (R (R Z188 u66 66) u72 72) u76 76)⟩,Z1262,(R u98 Z2151 98),(R u63 Z3266 63)⟩,⟨⟨Z471,Z4113,Z471,Z471⟩,(R (R Z1443 u76 76) u96 96),Z2339,Z3577⟩,⟨(R u82 Z901 82),Z1751,Z2681,Z3795⟩,⟨Z1058,(R u34 Z1922 34),Z2946,(R Z3912 u72 72)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4031,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1297 18),(R Z2195 u59 59),Z3335⟩,⟨⟨(R u79 Z556 79),Z4131,(R u79 Z556 79),(R u79 Z556 79)⟩,(R Z1494 u95 95),(R u112 (R u80 Z2474 80) 112),Z3620⟩,⟨Z936,Z1790,(R u119 Z2729 119),Z3828⟩,⟨Z1100,(R Z1982 u55 55),Z2981,(R Z3932 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3956 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1176 u95 95),Z2064,(R Z3093 u59 59)⟩,⟨⟨(R u79 Z341 79),Z4057,(R u79 Z341 79),(R u79 Z341 79)⟩,(R (R Z1367 u31 31) u59 59),(R u112 Z2254 112),Z3493⟩,⟨⟨Z638,Z4159,Z638,Z638⟩,Z1533,(R u98 (R u82 Z2586 82) 98),Z3706⟩,⟨(R u18 Z981 18),Z1850,Z2787,Z3866⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3996,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1235,Z2109,(R Z3201 u61 61)⟩,⟨⟨(R u1 Z423 1),Z4097,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u32 Z1400 32),Z2309,Z3540⟩,⟨(R u80 (R u79 Z755 79) 80),(R u34 (R u1 Z1669 1) 34),(R Z2644 u123 123),Z3763⟩,⟨Z1025,Z1898,(R Z2880 u55 55),(R (R Z3896 u72 72) u78 78)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4016,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1268,(R u98 Z2160 98),(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z512,Z4118,Z512,Z512⟩,Z1452,(R u112 Z2357 112),Z3591⟩,⟨(R u82 Z907 82),Z1764,(R Z2695 u120 120),Z3803⟩,⟨Z1070,(R u98 Z1937 98),(R (R Z2959 u123 123) u125 125),(R Z3916 u72 72)⟩⟩,⟨⟨⟨Z249,Z4036,Z249,Z249⟩,(R u18 Z1308 18),Z2205,Z3353⟩,⟨⟨Z568,Z4143,Z568,Z568⟩,(R Z1498 u125 125),Z2488,Z3639⟩,⟨Z941,(R Z1795 u97 97),(R u119 Z2739 119),Z3833⟩,⟨(R u82 Z1113 82),(R u119 Z1987 119),Z2991,(R (R Z3936 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3960 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1189,Z2077,Z3113⟩,⟨⟨(R Z349 u72 72),(R Z4061 u120 120),(R Z349 u72 72),(R Z349 u72 72)⟩,Z1381,(R u112 Z2266 112),Z3500⟩,⟨⟨(R u79 Z659 79),(R Z4163 u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,(R (R Z1550 u78 78) u96 96),Z2604,Z3719⟩,⟨Z995,Z1866,(R Z2801 u120 120),Z3875⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4004,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1242,(R Z2115 u97 97),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u65 Z446 65),Z4104,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u32 Z1406 32),(R Z2324 u111 111),Z3555⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1735 98),Z2654,Z3784⟩,⟨Z1038,(R Z1903 u97 97),Z2912,(R Z3901 u72 72)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4022,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1277,Z2175,Z3321⟩,⟨⟨Z521,Z4122,Z521,Z521⟩,(R (R Z1469 u31 31) u61 61),(R u112 Z2367 112),Z3596⟩,⟨(R u82 Z914 82),Z1770,Z2707,Z3809⟩,⟨Z1076,(R u98 Z1949 98),Z2965,(R Z3921 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),Z4042,(R (R (R Z295 u66 66) u72 72) u78 78),(R (R (R Z295 u66 66) u72 72) u78 78)⟩,(R u82 Z1323 82),(R (R Z2221 u111 111) u123 123),Z3395⟩,⟨⟨Z585,Z4147,Z585,Z585⟩,(R u32 Z1502 32),Z2513,Z3651⟩,⟨Z952,(R u34 Z1801 34),Z2753,Z3840⟩,⟨Z1129,(R u119 Z2003 119),Z2997,(R Z3941 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3984,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u32 Z1196 32),Z2091,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R Z374 u16 16),Z4079,(R Z374 u16 16),(R Z374 u16 16)⟩,(R Z1391 u123 123),Z2281,Z3517⟩,⟨⟨(R Z669 u78 78),Z4167,(R Z669 u78 78),(R Z669 u78 78)⟩,(R u32 (R Z1628 u31 31) 32),(R (R Z2619 u55 55) u59 59),Z3733⟩,⟨(R u82 Z1007 82),Z1874,(R u127 (R u119 Z2847 119) 127),Z3880⟩⟩,⟨⟨⟨Z146,Z4008,Z146,Z146⟩,Z1254,(R u34 Z2134 34),(R Z3229 u128 128)⟩,⟨⟨(R u65 Z452 65),Z4109,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u32 Z1413 32),Z2329,Z3566⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1740 98),Z2665,Z3791⟩,⟨Z1046,(R u34 Z1910 34),(R (R Z2933 u59 59) u61 61),(R Z3907 u72 72)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4027,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1286,Z2188,Z3327⟩,⟨⟨(R u79 Z550 79),Z4127,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1478,(R u63 Z2396 63),Z3616⟩,⟨Z924,Z1780,(R (R Z2722 u55 55) u61 61),Z3817⟩,⟨(R u18 Z1087 18),Z1973,Z2971,(R Z3926 u76 76)⟩⟩,⟨⟨⟨Z306,(R Z4046 u120 120),Z306,Z306⟩,(R u82 Z1332 82),Z2227,Z3437⟩,⟨⟨(R Z591 u16 16),Z4151,(R Z591 u16 16),(R Z591 u16 16)⟩,Z1507,(R Z2539 u97 97),Z3670⟩,⟨Z964,(R u34 Z1813 34),Z2762,Z3849⟩,⟨(R (R Z1153 u31 31) u55 55),Z2017,Z3015,(R Z3945 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z3953 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u119 Z1168 119),(R u112 Z2039 112),Z3086⟩,⟨⟨(R Z321 u15 15),Z4053,(R Z321 u15 15),(R Z321 u15 15)⟩,(R (R Z1363 u31 31) u59 59),Z2243,Z3488⟩,⟨⟨Z627,Z4156,Z627,Z627⟩,(R u32 Z1514 32),(R u34 (R u18 Z2561 18) 34),Z3686⟩,⟨(R u18 Z972 18),(R u98 Z1837 98),Z2776,Z3861⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3993,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R (R Z1232 u72 72) u96 96) u120 120),Z2102,(R Z3198 u61 61)⟩,⟨⟨(R u1 Z417 1),Z4091,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1397,(R Z2301 u61 61),Z3536⟩,⟨(R Z697 u16 16),(R u34 (R u1 Z1663 1) 34),(R u119 Z2632 119),Z3741⟩,⟨(R u82 Z1012 82),Z1887,Z2871,Z3885⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u72 72) u76 76),Z4013,(R (R (R Z189 u66 66) u72 72) u76 76),(R (R (R Z189 u66 66) u72 72) u76 76)⟩,Z1264,(R u98 Z2154 98),(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨Z472,Z4114,Z472,Z472⟩,(R (R Z1445 u76 76) u96 96),Z2348,Z3578⟩,⟨(R u82 Z902 82),Z1752,Z2682,Z3799⟩,⟨Z1063,(R u34 Z1924 34),Z2947,(R Z3913 u72 72)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4032,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1299 18),(R Z2196 u59 59),Z3337⟩,⟨⟨(R u79 Z557 79),Z4132,(R u79 Z557 79),(R u79 Z557 79)⟩,(R (R Z1495 u95 95) u125 125),(R u112 (R u80 Z2476 80) 112),Z3632⟩,⟨Z937,Z1792,(R u119 Z2730 119),Z3829⟩,⟨(R u82 Z1103 82),(R Z1983 u55 55),Z2984,(R Z3933 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3957 u78 78) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1182,Z2065,(R Z3094 u59 59)⟩,⟨⟨(R u79 Z343 79),Z4058,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1369,(R u112 Z2255 112),Z3495⟩,⟨⟨(R u79 Z656 79),Z4160,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1535,(R u98 (R u82 Z2587 82) 98),Z3708⟩,⟨(R u18 Z983 18),Z1852,Z2788,Z3868⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3997,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1236,(R Z2111 u97 97),Z3220⟩,⟨⟨(R u1 Z424 1),Z4099,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u32 Z1401 32),Z2311,Z3542⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u34 Z1714 34),Z2647,Z3765⟩,⟨Z1027,(R Z1899 u97 97),(R Z2881 u55 55),(R Z3898 u72 72)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4017,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1271,(R u98 Z2161 98),Z3317⟩,⟨⟨Z515,Z4119,Z515,Z515⟩,Z1453,(R u112 Z2358 112),Z3593⟩,⟨(R u82 Z909 82),Z1765,(R Z2696 u120 120),Z3805⟩,⟨Z1072,(R u98 Z1942 98),(R (R Z2960 u123 123) u125 125),(R Z3917 u72 72)⟩⟩,⟨⟨⟨Z261,Z4038,Z261,Z261⟩,Z1311,Z2211,Z3382⟩,⟨⟨Z573,Z4144,Z573,Z573⟩,(R (R Z1499 u95 95) u125 125),Z2499,Z3641⟩,⟨Z948,(R Z1796 u97 97),(R u119 Z2742 119),Z3835⟩,⟨(R u82 Z1115 82),(R u119 Z1990 119),Z2992,(R Z3937 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3981,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u32 Z1190 32),Z2080,Z3117⟩,⟨⟨Z354,Z4062,Z354,Z354⟩,(R Z1388 u95 95),(R Z2273 u76 76),Z3505⟩,⟨⟨(R u79 Z660 79),(R Z4164 u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,(R (R Z1552 u78 78) u96 96),Z2610,Z3721⟩,⟨(R u82 Z998 82),Z1867,(R Z2802 u120 120),Z3876⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4005,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1247,(R Z2116 u97 97),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4106,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u32 Z1407 32),(R (R Z2325 u111 111) u125 125),Z3559⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1736 98),Z2656,Z3786⟩,⟨Z1039,(R Z1904 u97 97),Z2920,(R Z3902 u72 72)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4023,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1280,Z2177,Z3323⟩,⟨⟨Z522,Z4123,Z522,Z522⟩,(R (R Z1470 u31 31) u61 61),(R u112 Z2369 112),Z3613⟩,⟨(R u82 (R Z916 u66 66) 82),Z1777,Z2710,Z3810⟩,⟨(R u18 Z1077 18),Z1955,Z2966,(R Z3922 u76 76)⟩⟩,⟨⟨⟨Z300,Z4043,Z300,Z300⟩,(R u82 Z1325 82),(R (R Z2222 u111 111) u123 123),Z3397⟩,⟨⟨(R Z586 u16 16),Z4148,(R Z586 u16 16),(R Z586 u16 16)⟩,(R u32 Z1503 32),Z2525,Z3661⟩,⟨Z960,(R u34 Z1802 34),Z2755,Z3841⟩,⟨Z1130,(R Z2006 u111 111),Z2998,(R Z3942 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3985,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u32 Z1197 32),Z2093,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R Z377 u16 16),Z4081,(R Z377 u16 16),(R Z377 u16 16)⟩,(R (R Z1392 u95 95) u123 123),Z2291,Z3519⟩,⟨Z678,(R u32 (R (R Z1629 u16 16) u31 31) 32),(R (R Z2620 u55 55) u59 59),Z3735⟩,⟨(R u82 Z1008 82),Z1877,(R u127 (R u119 Z2849 119) 127),Z3881⟩⟩,⟨⟨⟨Z158,(R Z4009 u120 120),Z158,Z158⟩,Z1256,Z2140,(R u63 Z3235 63)⟩,⟨⟨Z455,(R Z4110 u120 120),Z455,Z455⟩,Z1424,Z2335,Z3572⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1742 98),Z2670,Z3792⟩,⟨Z1048,(R u34 Z1911 34),(R (R Z2934 u59 59) u61 61),(R Z3908 u72 72)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4028,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1290 18),(R Z2191 u59 59),Z3328⟩,⟨⟨(R u79 Z551 79),Z4128,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1479,(R u63 Z2399 63),Z3617⟩,⟨Z926,Z1781,(R (R Z2724 u55 55) u61 61),Z3823⟩,⟨(R u18 Z1089 18),Z1976,Z2972,(R Z3928 u76 76)⟩⟩,⟨⟨⟨Z307,Z4047,Z307,Z307⟩,Z1341,Z2231,Z3439⟩,⟨⟨Z618,Z4152,Z618,Z618⟩,Z1508,Z2541,Z3680⟩,⟨Z966,(R u98 Z1826 98),Z2763,Z3854⟩,⟨(R (R Z1154 u31 31) u55 55),Z2018,Z3016,(R Z3947 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3954 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u119 Z1171 119),(R u112 Z2042 112),Z3091⟩,⟨⟨(R Z322 u15 15),Z4054,(R Z322 u15 15),(R Z322 u15 15)⟩,(R (R Z1364 u31 31) u59 59),(R u112 Z2250 112),Z3489⟩,⟨⟨Z628,Z4157,Z628,Z628⟩,(R u32 Z1515 32),(R u98 (R u82 Z2577 82) 98),Z3688⟩,⟨(R u18 Z973 18),(R u98 Z1838 98),Z2778,Z3862⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3994,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R (R Z1233 u72 72) u96 96) u120 120),Z2103,(R Z3199 u61 61)⟩,⟨⟨(R u1 Z420 1),Z4093,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1398,(R Z2302 u61 61),Z3538⟩,⟨(R u80 (R u79 Z751 79) 80),(R u34 (R u1 Z1666 1) 34),(R u119 Z2633 119),Z3753⟩,⟨Z1021,Z1892,Z2872,Z3886⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),Z4014,(R (R (R Z193 u66 66) u72 72) u76 76),(R (R (R Z193 u66 66) u72 72) u76 76)⟩,Z1265,(R u98 Z2157 98),(R u63 Z3269 63)⟩,⟨⟨Z475,Z4116,Z475,Z475⟩,(R (R Z1446 u76 76) u96 96),Z2349,Z3579⟩,⟨(R u82 Z903 82),Z1754,Z2693,Z3800⟩,⟨Z1064,(R u98 Z1932 98),Z2948,(R (R Z3914 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4033,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1303 18),Z2198,Z3339⟩,⟨⟨Z558,Z4141,Z558,Z558⟩,(R (R Z1496 u95 95) u125 125),(R u112 (R u80 Z2479 80) 112),Z3633⟩,⟨Z938,(R Z1793 u97 97),Z2733,Z3830⟩,⟨(R u82 Z1107 82),(R Z1984 u55 55),Z2989,(R Z3934 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3958 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u32 Z1184 32),Z2070,(R Z3096 u59 59)⟩,⟨⟨(R u79 Z344 79),Z4059,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1370,Z2257,Z3496⟩,⟨⟨(R u79 Z657 79),Z4161,(R u79 Z657 79),(R u79 Z657 79)⟩,(R (R Z1547 u78 78) u96 96),Z2594,Z3716⟩,⟨(R u18 Z985 18),Z1854,Z2799,Z3873⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3998,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1239,(R Z2112 u97 97),Z3222⟩,⟨⟨(R u1 Z426 1),Z4101,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1403,Z2320,Z3543⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1719 34),Z2652,Z3773⟩,⟨Z1032,(R Z1900 u97 97),(R Z2883 u55 55),(R Z3899 u72 72)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4018,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1273,Z2170,Z3318⟩,⟨⟨Z516,(R Z4120 u120 120),Z516,Z516⟩,Z1455,Z2361,Z3594⟩,⟨(R u82 Z910 82),Z1766,(R Z2699 u120 120),Z3806⟩,⟨Z1074,(R u98 Z1943 98),(R (R Z2961 u123 123) u125 125),(R (R Z3918 u76 76) u78 78)⟩⟩,⟨⟨⟨Z262,Z4039,Z262,Z262⟩,(R u82 Z1316 82),(R (R Z2217 u111 111) u123 123),Z3388⟩,⟨⟨Z574,(R Z4145 u120 120),Z574,Z574⟩,Z1500,Z2511,Z3642⟩,⟨Z949,(R Z1798 u97 97),Z2745,Z3837⟩,⟨(R u82 Z1120 82),Z1997,Z2994,(R Z3938 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3982,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u32 Z1191 32),Z2083,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z357,Z4063,Z357,Z357⟩,(R (R Z1389 u95 95) u123 123),Z2276,Z3510⟩,⟨⟨Z663,Z4165,Z663,Z663⟩,(R u32 Z1617 32),(R (R Z2615 u55 55) u59 59),Z3722⟩,⟨(R u82 Z999 82),Z1868,(R u127 (R u119 Z2843 119) 127),Z3877⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4006,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1248,(R u34 Z2125 34),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4107,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u32 Z1411 32),(R (R Z2326 u111 111) u125 125),Z3560⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1737 98),Z2657,Z3787⟩,⟨Z1043,Z1905,Z2921,(R Z3904 u72 72)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4024,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1282,Z2181,Z3324⟩,⟨⟨Z528,Z4125,Z528,Z528⟩,(R (R Z1471 u31 31) u61 61),(R Z2380 u78 78),Z3614⟩,⟨Z917,Z1778,Z2719,Z3813⟩,⟨(R u18 Z1081 18),Z1958,Z2968,(R Z3923 u76 76)⟩⟩,⟨⟨⟨Z303,Z4044,Z303,Z303⟩,(R u82 Z1329 82),Z2223,Z3399⟩,⟨⟨(R Z588 u16 16),Z4149,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u32 Z1504 32),(R Z2537 u97 97),Z3665⟩,⟨Z961,(R u34 Z1810 34),Z2756,Z3847⟩,⟨Z1141,Z2011,Z3003,(R Z3943 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3986,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u32 Z1199 32),Z2094,Z3177⟩,⟨⟨(R Z378 u16 16),Z4083,(R Z378 u16 16),(R Z378 u16 16)⟩,(R (R Z1393 u95 95) u123 123),(R Z2297 u61 61),Z3521⟩,⟨(R Z692 u16 16),(R u32 (R (R Z1630 u16 16) u31 31) 32),(R u119 Z2621 119),Z3737⟩,⟨(R u82 Z1009 82),Z1880,(R u127 (R u119 Z2850 119) 127),Z3882⟩⟩,⟨⟨⟨Z159,(R Z4010 u120 120),Z159,Z159⟩,Z1259,(R u98 Z2145 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z460,Z4111,Z460,Z460⟩,Z1429,Z2336,Z3574⟩,⟨(R u18 Z891 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2671,Z3793⟩,⟨Z1051,(R u34 Z1916 34),(R (R Z2935 u59 59) u61 61),(R Z3910 u72 72)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4029,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1293 18),(R Z2193 u59 59),Z3331⟩,⟨⟨Z554,(R Z4129 u120 120),Z554,Z554⟩,Z1481,(R (R Z2404 u15 15) u48 48),Z3618⟩,⟨Z934,Z1782,(R (R Z2726 u55 55) u61 61),Z3826⟩,⟨(R u18 Z1094 18),(R Z1979 u55 55),Z2977,(R Z3929 u76 76)⟩⟩,⟨⟨⟨Z310,Z4048,Z310,Z310⟩,Z1343,Z2232,Z3451⟩,⟨⟨Z624,Z4153,Z624,Z624⟩,Z1510,(R u34 (R u18 Z2551 18) 34),Z3682⟩,⟨Z967,(R u98 Z1827 98),Z2767,Z3858⟩,⟨(R (R Z1155 u31 31) u55 55),Z2021,Z3017,(R Z3949 u78 78)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
