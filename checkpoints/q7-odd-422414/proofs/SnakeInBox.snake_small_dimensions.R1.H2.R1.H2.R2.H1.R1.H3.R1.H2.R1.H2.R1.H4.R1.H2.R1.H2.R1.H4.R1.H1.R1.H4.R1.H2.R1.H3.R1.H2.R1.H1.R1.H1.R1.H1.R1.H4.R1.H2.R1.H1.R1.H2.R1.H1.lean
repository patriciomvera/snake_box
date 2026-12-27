import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s2399720 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 14564335817) (lf 13872528070710125199416) (lf 141838208024582)) (node (lf 7748434236364146507923) (lf 5839167571) (lf 3408207) (lf 7748434236364146507923)) (node (lf 12416524455) (lf 794717) (lf 117658213859356) (lf 12416524455)) (node (lf 133052988022930) (lf 1080992019110232232) (lf 133052988022930) (lf 133052988022930))) (node (node (lf 5033287691) (lf 14832738507) (lf 1711438234930479164) (lf 5033287691)) (node (lf 5973155863) (lf 7852499029) (lf 3490145) (lf 5973155863)) (node (lf 128654538801323) (lf 778327) (lf 1966192) (lf 128654538801323)) (node (lf 101167352037526) (lf 1941613) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 43433863536647) (lf 936862535504150670) (lf 3482023) (lf 43433863536647)) (node (lf 1261718) (lf 118211661586583) (lf 3441009) (lf 1261718)) (node (lf 1360112928808026126) (lf 63229100089443) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 172626681348122) (lf 13577380161131920359472) (lf 172626681348122) (lf 172626681348122))) (node (node (lf 44532435656719) (lf 132505178595533) (lf 3359031) (lf 44532435656719)) (node (lf 56628540203047) (lf 136903762043093) (lf 3359103) (lf 56628540203047)) (node (lf 132503030849681) (lf 128108608413863) (lf 132503030849681) (lf 132503030849681)) (node (lf 47834057990151) (lf 16309313747) (lf 47834057990151) (lf 47834057990151)))) (node (node (node (lf 9799024774) (lf 5302231115) (lf 136904835801273) (lf 9799024774)) (node (lf 47832446984211) (lf 12470512451469814947858) (lf 3162451) (lf 47832446984211)) (node (lf 11879653513) (lf 6510321741) (lf 136349911810076) (lf 11879653513)) (node (lf 16443187381) (lf 59930565173291) (lf 16443187381) (lf 16443187381))) (node (node (lf 11476787339) (lf 15906513101) (lf 25636634718) (lf 11476787339)) (node (lf 237595) (lf 14295916693) (lf 3309923) (lf 237595)) (node (lf 90673421238059478307651596) (lf 53332555735073) (lf 131955220676686) (lf 90673421238059478307651596)) (node (lf 66524279136297) (lf 7315742765) (lf 66524279136297) (lf 66524279136297))) (node (node (lf 11745239183) (lf 1712209) (lf 3522845) (lf 11745239183)) (node (lf 2214830097) (lf 118761685827734) (lf 3391859) (lf 2214830097)) (node (lf 96768768688294) (lf 15705358563) (lf 96768768688294) (lf 96768768688294)) (node (lf 12685050028) (lf 132506990739632) (lf 12685050028) (lf 12685050028))) (node (node (lf 936828446616682632) (lf 123709085573265) (lf 3522871) (lf 936828446616682632)) (node (lf 127005875314855) (lf 136904298930389) (lf 3473791) (lf 127005875314855)) (node (lf 1080961229026295952) (lf 127558852591782) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 127008023109831) (lf 8121131123) (lf 127008023109831) (lf 127008023109831)))) (node (node (node (lf 11208351879) (lf 12175328513094859710474) (lf 1121530463204868280) (lf 11208351879)) (node (lf 118209782145171) (lf 133605092909203) (lf 3359067) (lf 118209782145171)) (node (lf 1400875) (lf 123709890863261) (lf 126456051843126) (lf 1400875)) (node (lf 1396146674501828646) (lf 1630362445917274154) (lf 1396146674501828646) (lf 1396146674501828646))) (node (node (lf 13624500363) (lf 12322848423588720623630) (lf 8658034801) (lf 13624500363)) (node (lf 10537361547) (lf 16443482325) (lf 3457383) (lf 10537361547)) (node (lf 15906250925) (lf 106390194929471083827036192) (lf 136354475212896) (lf 15906250925)) (node (lf 101717040857256) (lf 132507057873069) (lf 101717040857256) (lf 101717040857256))) (node (node (lf 13892706443) (lf 53331750412305) (lf 3326245) (lf 13892706443)) (node (lf 1417385) (lf 53332287348809) (lf 3342709) (lf 1417385)) (node (lf 1450033) (lf 57731273482279) (lf 1450033) (lf 1450033)) (node (lf 1679561) (lf 1990771) (lf 1679561) (lf 1679561))) (node (node (lf 5570256915) (lf 132505178579089) (lf 3522875) (lf 5570256915)) (node (lf 127005875298439) (lf 6376104019) (lf 1179664) (lf 127005875298439)) (node (lf 7717953587) (lf 62129454243913) (lf 7717953587) (lf 7717953587)) (node (lf 1035941177416278150) (lf 13724918087124272185396) (lf 1035941177416278150) (lf 1035941177416278150)))) (node (node (node (lf 13356032135) (lf 113263389532298) (lf 7852630109) (lf 13356032135)) (node (lf 118209782145159) (lf 133055269986450) (lf 3490139) (lf 118209782145159)) (node (lf 7181033515) (lf 121510263619740) (lf 1753174) (lf 7181033515)) (node (lf 101717107957911) (lf 15906726059) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 1171471) (lf 114912858300559) (lf 3293443) (lf 1171471)) (node (lf 990878240020267148) (lf 12617996333166656798742) (lf 3457387) (lf 990878240020267148)) (node (lf 26941189316623) (lf 15101296848) (lf 136355548954736) (lf 26941189316623)) (node (lf 4093992987) (lf 1974385) (lf 4093992987) (lf 4093992987))) (node (node (lf 113811198697607) (lf 62128917192777) (lf 3457327) (lf 113811198697607)) (node (lf 1368103) (lf 66526963769429) (lf 3187075) (lf 1368103)) (node (lf 97318524526737) (lf 1612345848116297766) (lf 97318524526737) (lf 97318524526737)) (node (lf 1630279) (lf 1666395641519685682) (lf 1630279) (lf 1630279))) (node (node (lf 14161207443) (lf 132506252353681) (lf 3293509) (lf 14161207443)) (node (lf 1035927981531652230) (lf 1558297154291318810) (lf 136349106503696) (lf 1035927981531652230)) (node (lf 100617462112403) (lf 132506789404873) (lf 100617462112403) (lf 100617462112403)) (node (lf 7047094345) (lf 134706416484532) (lf 7047094345) (lf 7047094345))))) (node (node (node (node (lf 1138823) (lf 15638077641) (lf 13872528070710125068344) (lf 1138823)) (node (lf 116560313360530) (lf 7718215763) (lf 3440975) (lf 116560313360530)) (node (lf 11342766217) (lf 6510321693) (lf 123155772080156) (lf 11342766217)) (node (lf 7852171315) (lf 1117020816129196200) (lf 7852171315) (lf 7852171315))) (node (node (lf 9597722763) (lf 15906480331) (lf 1711438234930348092) (lf 9597722763)) (node (lf 1269787) (lf 14564368595) (lf 3514795) (lf 1269787)) (node (lf 128654404575370) (lf 778319) (lf 1982578) (lf 128654404575370)) (node (lf 100617260679318) (lf 7584194667) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 9731956875) (lf 114363102478478) (lf 3514795) (lf 9731956875)) (node (lf 1261710) (lf 118761685926086) (lf 3457393) (lf 1261710)) (node (lf 97318524477583) (lf 194620672491619) (lf 97318524477583) (lf 97318524477583)) (node (lf 499765) (lf 132507057856721) (lf 499765) (lf 499765))) (node (node (lf 44533509398543) (lf 123709085573321) (lf 3408183) (lf 44533509398543)) (node (lf 56628003266567) (lf 123709622509769) (lf 3383707) (lf 56628003266567)) (node (lf 132503030833297) (lf 127008828350631) (lf 132503030833297) (lf 132503030833297)) (node (lf 56630687883271) (lf 16309182643) (lf 56630687883271) (lf 56630687883271)))) (node (node (node (lf 11208302727) (lf 7181279307) (lf 136905574121688) (lf 11208302727)) (node (lf 47832446984199) (lf 133605092925651) (lf 3408215) (lf 47832446984199)) (node (lf 15637815465) (lf 6510321693) (lf 1425454) (lf 15637815465)) (node (lf 12685058197) (lf 59930564976683) (lf 12685058197) (lf 12685058197))) (node (node (lf 13624270987) (lf 15906611405) (lf 1056889) (lf 13624270987)) (node (lf 221203) (lf 14832836821) (lf 3342691) (lf 221203)) (node (lf 11879686315) (lf 106390194929471084095537232) (lf 136353267253326) (lf 11879686315)) (node (lf 8120639543) (lf 7584194637) (lf 8120639543) (lf 8120639543))) (node (node (lf 13892722831) (lf 53331750412365) (lf 3178789) (lf 13892722831)) (node (lf 6509830173) (lf 118211594469526) (lf 3424627) (lf 6509830173)) (node (lf 96768768688270) (lf 16242229475) (lf 96768768688270) (lf 96768768688270)) (node (lf 12685050012) (lf 1085497268139327664) (lf 12685050012) (lf 12685050012))) (node (node (lf 936845489248256140) (lf 132505178595473) (lf 3359035) (lf 936845489248256140)) (node (lf 100617059360903) (lf 136904298930377) (lf 3506559) (lf 100617059360903)) (node (lf 1080961228892078224) (lf 127008761233574) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 118211393151111) (lf 66528306159669) (lf 118211393151111) (lf 118211393151111)))) (node (node (node (lf 13355835527) (lf 129206509478091) (lf 136904768684216) (lf 13355835527)) (node (lf 12282159239) (lf 133055269994707) (lf 3391835) (lf 12282159239)) (node (lf 3154485291) (lf 123160135106764) (lf 128655075131446) (lf 3154485291)) (node (lf 1396146674501828630) (lf 1630361895557480490) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 112709673787531) (lf 12322848423588720590862) (lf 8658034785) (lf 112709673787531)) (node (lf 85772310036618) (lf 14832803989) (lf 3506535) (lf 85772310036618)) (node (lf 15906349229) (lf 123709890961617) (lf 128658296356966) (lf 15906349229)) (node (lf 136351858475188) (lf 132507057627309) (lf 136351858475188) (lf 136351858475188))) (node (node (lf 113811198697611) (lf 62127843434513) (lf 3457325) (lf 113811198697611)) (node (lf 1482921) (lf 66526963769431) (lf 3375481) (lf 1482921)) (node (lf 62125695688749) (lf 57731273252903) (lf 62125695688749) (lf 62125695688749)) (node (lf 1745097) (lf 64329148424243) (lf 1745097) (lf 1745097))) (node (node (lf 10134659219) (lf 132506252353737) (lf 3350935) (lf 10134659219)) (node (lf 819750800968704134) (lf 6241804315) (lf 113259361976336) (lf 819750800968704134)) (node (lf 3691405331) (lf 66528037642281) (lf 3691405331) (lf 3691405331)) (node (lf 1035945575462789254) (lf 136905641320661) (lf 1035945575462789254) (lf 1035945575462789254)))) (node (node (node (lf 109960827576454) (lf 128656552321162) (lf 7852499005) (lf 109960827576454)) (node (lf 963870385950048390) (lf 1744981) (lf 3539291) (lf 963870385950048390)) (node (lf 96218878664843) (lf 794719) (lf 1835104) (lf 96218878664843)) (node (lf 101717107859607) (lf 15772442795) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 25839664226311) (lf 114912858267791) (lf 3326211) (lf 25839664226311)) (node (lf 990895282651873420) (lf 12617996332616565440534) (lf 3285391) (lf 990895282651873420)) (node (lf 1360113478899417126) (lf 15101264080) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 172627352502314) (lf 13577380161132188991568) (lf 172627352502314) (lf 172627352502314))) (node (node (lf 13892968591) (lf 62127843385361) (lf 3506479) (lf 13892968591)) (node (lf 30239724216359) (lf 66526963769417) (lf 3375485) (lf 30239724216359)) (node (lf 132503030849709) (lf 1612345848116068390) (lf 132503030849709) (lf 132503030849709)) (node (lf 47834058006599) (lf 1666395090623021106) (lf 47834058006599) (lf 47834058006599))) (node (node (lf 12013756563) (lf 8265082710607389065360) (lf 3342661) (lf 12013756563)) (node (lf 7046832169) (lf 1558297153620230170) (lf 100066027552796) (lf 7046832169)) (node (lf 133602945179827) (lf 136904835915945) (lf 133602945179827) (lf 133602945179827)) (node (lf 14027399367) (lf 136355885252788) (lf 14027399367) (lf 14027399367))))) (node (node (node (node (lf 1204359) (lf 15638143177) (lf 13872528070709319761976) (lf 1204359)) (node (lf 1237015) (lf 7718232147) (lf 3457359) (lf 1237015)) (node (lf 15637749927) (lf 761885) (lf 128653330300956) (lf 15637749927)) (node (lf 12416622771) (lf 1117024664621220008) (lf 12416622771) (lf 12416622771))) (node (node (lf 10403029131) (lf 13758980237) (lf 1711438234393477180) (lf 10403029131)) (node (lf 1946378259) (lf 14832804051) (lf 3539297) (lf 1946378259)) (node (lf 4094042157) (lf 6376054863) (lf 2031736) (lf 4094042157)) (node (lf 1515577) (lf 62129722712141) (lf 1515577) (lf 1515577))) (node (node (lf 96216999387275) (lf 114363102445710) (lf 3547567) (lf 96216999387275)) (node (lf 1228942) (lf 972895731106496662) (lf 3482023) (lf 1228942)) (node (lf 96218744414351) (lf 194621209362531) (lf 96218744414351) (lf 96218744414351)) (node (lf 499757) (lf 132506789224625) (lf 499757) (lf 499757))) (node (node (lf 44533509529617) (lf 132505178595529) (lf 3424567) (lf 44533509529617)) (node (lf 100617059377319) (lf 136904298930391) (lf 3408255) (lf 100617059377319)) (node (lf 797232803100295312) (lf 127558852821190) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 118211393167559) (lf 1099011914909499570) (lf 118211393167559) (lf 118211393167559)))) (node (node (node (lf 13355786375) (lf 7181295691) (lf 136905574121656) (lf 13355786375)) (node (lf 12282159251) (lf 118211795902611) (lf 3424599) (lf 12282159251)) (node (lf 15637881001) (lf 6241820701) (lf 136351119769646) (lf 15637881001)) (node (lf 9002857885867424759956) (lf 1630362445917470794) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 11476885643) (lf 1695823) (lf 1056881) (lf 11476885643)) (node (lf 221195) (lf 16443449557) (lf 3359079) (lf 221195)) (node (lf 15906218155) (lf 106390194929471084095537184) (lf 123159664394326) (lf 15906218155)) (node (lf 136901614297269) (lf 7584194605) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 113811198713999) (lf 53331750412361) (lf 3260709) (lf 113811198713999)) (node (lf 6509830161) (lf 1777753) (lf 3277173) (lf 6509830161)) (node (lf 96768768655502) (lf 16242262243) (lf 96768768655502) (lf 96768768655502)) (node (lf 12684984476) (lf 132506990543024) (lf 12684984476) (lf 12684984476))) (node (node (lf 936845489248256136) (lf 132506252353741) (lf 3391803) (lf 936845489248256136)) (node (lf 127005875364007) (lf 1117012018962530504) (lf 3539327) (lf 127005875364007)) (node (lf 1466419) (lf 1908841) (lf 1466419) (lf 1466419)) (node (lf 127007486173319) (lf 8121131093) (lf 127007486173319) (lf 127007486173319)))) (node (node (node (lf 11208417415) (lf 113813212455051) (lf 1990891) (lf 11208417415)) (node (lf 14429642887) (lf 117661972979858) (lf 3440987) (lf 14429642887)) (node (lf 7181017131) (lf 123160135106716) (lf 131953610063926) (lf 7181017131)) (node (lf 1396146674501730326) (lf 15906726115) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 95118293049483) (lf 12322848423038629232654) (lf 8657969249) (lf 95118293049483)) (node (lf 51129505521691) (lf 12617996333166656897094) (lf 3342697) (lf 51129505521691)) (node (lf 8707709976289488486540) (lf 123709823844560) (lf 133056342933606) (lf 8707709976289488486540)) (node (lf 136351858475176) (lf 130307833036972) (lf 136351858475176) (lf 136351858475176))) (node (node (lf 11745222791) (lf 62128917192781) (lf 3359023) (lf 11745222791)) (node (lf 1482925) (lf 6510288983) (lf 3424633) (lf 1482925)) (node (lf 62125695688745) (lf 56631493189671) (lf 62125695688745) (lf 62125695688745)) (node (lf 1745101) (lf 1666395641519816786) (lf 1745101) (lf 1745101))) (node (node (lf 10403111059) (lf 123709085524113) (lf 3547567) (lf 10403111059)) (node (lf 1035923583082487942) (lf 1558297154291384394) (lf 123154966773776) (lf 1035923583082487942)) (node (lf 7717969971) (lf 13282160193960348811304) (lf 7717969971) (lf 7717969971)) (node (lf 5436416071) (lf 136905641320629) (lf 5436416071) (lf 5436416071)))) (node (node (node (lf 109962438189190) (lf 5436448843) (lf 7315628093) (lf 109962438189190)) (node (lf 5972877333) (lf 7852433491) (lf 3318163) (lf 5972877333)) (node (lf 129204361732267) (lf 6510338135) (lf 1884262) (lf 129204361732267)) (node (lf 101167352135846) (lf 15772246187) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 43433863553039) (lf 113813078204559) (lf 3350935) (lf 43433863553039)) (node (lf 8117414155484147122316) (lf 119311441748119) (lf 3375473) (lf 8117414155484147122316)) (node (lf 1360113478899417102) (lf 123709823844560) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 172627352502298) (lf 13577380161132188991536) (lf 172627352502298) (lf 172627352502298))) (node (node (lf 44531361898509) (lf 62128917192721) (lf 3522863) (lf 44531361898509)) (node (lf 56628003282983) (lf 8120967257) (lf 3391869) (lf 56628003282983)) (node (lf 97318524493969) (lf 1612345298024710182) (lf 97318524493969) (lf 97318524493969)) (node (lf 56630687899719) (lf 16443662563) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 14161240211) (lf 8855378520966094717072) (lf 3162443) (lf 14161240211)) (node (lf 7046897705) (lf 1810525) (lf 1277980) (lf 7046897705)) (node (lf 133602945163411) (lf 136905372803273) (lf 133602945163411) (lf 133602945163411)) (node (lf 14564270279) (lf 2039929) (lf 14564270279) (lf 14564270279))))) (node (node (node (node (lf 1204363) (lf 1663051) (lf 136905641107641) (lf 1204363)) (node (lf 5838921751) (lf 5839151123) (lf 3490127) (lf 5838921751)) (node (lf 12416589993) (lf 6510321749) (lf 131951865233436) (lf 12416589993)) (node (lf 16443154611) (lf 1925227) (lf 16443154611) (lf 16443154611))) (node (node (lf 10403045515) (lf 14832771277) (lf 1056863) (lf 10403045515)) (node (lf 1946378251) (lf 16443416787) (lf 3260771) (lf 1946378251)) (node (lf 7315267629) (lf 1843297) (lf 128656685744206) (lf 7315267629)) (node (lf 66524279136309) (lf 7315742797) (lf 66524279136309) (lf 66524279136309))) (node (node (lf 9731956871) (lf 113813011087502) (lf 3383707) (lf 9731956871)) (node (lf 10335993998) (lf 118761685926038) (lf 3359091) (lf 10335993998)) (node (lf 792729753094504590) (lf 133606435250403) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 499741) (lf 132506990739664) (lf 499741) (lf 499741))) (node (node (lf 792713258540826760) (lf 132506252353743) (lf 3473719) (lf 792713258540826760)) (node (lf 127005338443943) (lf 136903762043081) (lf 3441023) (lf 127005338443943)) (node (lf 1080961229026328720) (lf 127558852821158) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 127008023060679) (lf 2007157) (lf 127008023060679) (lf 127008023060679)))) (node (node (node (lf 10134610055) (lf 5302214667) (lf 136905573990584) (lf 10134610055)) (node (lf 14429642899) (lf 133604958691475) (lf 3490135) (lf 14429642899)) (node (lf 8560118009301034123400) (lf 123709890928797) (lf 1490998) (lf 8560118009301034123400)) (node (lf 1499191) (lf 1630362445917470762) (lf 1499191) (lf 1499191))) (node (node (lf 13624369291) (lf 12322848423588720623686) (lf 1056865) (lf 13624369291)) (node (lf 10537361555) (lf 14564368533) (lf 3424615) (lf 10537361555)) (node (lf 12685025453) (lf 106390194929471084095471648) (lf 136353804124246) (lf 12685025453)) (node (lf 136901614297257) (lf 132507057873101) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 11745222795) (lf 62128917192783) (lf 3309861) (lf 11745222795)) (node (lf 160532187676712) (lf 53332287348821) (lf 3309941) (lf 160532187676712)) (node (lf 96218677297294) (lf 1892455) (lf 96218677297294) (lf 96218677297294)) (node (lf 178126521466952) (lf 132506722107568) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 1204243) (lf 123709085556881) (lf 3506491) (lf 1204243)) (node (lf 127005338427527) (lf 1117015867454554312) (lf 85771570872336) (lf 127005338427527)) (node (lf 3691421747) (lf 66528037642343) (lf 3691421747) (lf 3691421747)) (node (lf 963883583378350214) (lf 8121131061) (lf 963883583378350214) (lf 963883583378350214)))) (node (node (node (lf 13355901063) (lf 129206509461643) (lf 1982698) (lf 13355901063)) (node (lf 14429905047) (lf 133055135768722) (lf 3473755) (lf 14429905047)) (node (lf 3154468875) (lf 123160135041180) (lf 1687630) (lf 3154468875)) (node (lf 1396146124410372118) (lf 130307900334251) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 112710479093899) (lf 114912858300615) (lf 3162371) (lf 112710479093899)) (node (lf 85837127663781805736280084) (lf 12617996333166656897046) (lf 3391851) (lf 85837127663781805736280084)) (node (lf 1433647) (lf 15101296856) (lf 136355146301546) (lf 1433647)) (node (lf 136351858458792) (lf 131957301805228) (lf 136351858458792) (lf 136351858458792))) (node (node (lf 13892706439) (lf 62127843418129) (lf 3440943) (lf 13892706439)) (node (lf 12081004712) (lf 8120901719) (lf 3449251) (lf 12081004712)) (node (lf 62125695688721) (lf 1612345848116297798) (lf 62125695688721) (lf 62125695688721)) (node (lf 14228750536) (lf 1666395641519816754) (lf 14228750536) (lf 14228750536))) (node (node (lf 12013723795) (lf 132505178546321) (lf 3178821) (lf 12013723795)) (node (lf 1035927981128999046) (lf 1558297154291384346) (lf 131951059927056) (lf 1035927981128999046)) (node (lf 11289920813158069854226) (lf 136905372803303) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 7047028807) (lf 134706483601589) (lf 7047028807) (lf 7047028807)))) (node (node (node (lf 1138699) (lf 14027432139) (lf 1711438234930479196) (lf 1138699)) (node (lf 5972959255) (lf 7852466261) (lf 3375457) (lf 5972959255)) (node (lf 129204361715851) (lf 6510338127) (lf 1917034) (lf 129204361715851)) (node (lf 101167352135830) (lf 1062978719843958954) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 43433863536651) (lf 114363102478534) (lf 3449251) (lf 43433863536651)) (node (lf 10403111055) (lf 119311441649815) (lf 3408241) (lf 10403111055)) (node (lf 1360113478899384334) (lf 1859683) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 172627352436762) (lf 13577380161132188794928) (lf 172627352436762) (lf 172627352436762))) (node (node (lf 26940249612303) (lf 123709085573325) (lf 3326259) (lf 26940249612303)) (node (lf 30239724199943) (lf 123709622509781) (lf 3416479) (lf 30239724199943)) (node (lf 132503030849705) (lf 128108608643271) (lf 132503030849705) (lf 132503030849705)) (node (lf 56630687948871) (lf 16443662547) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 14161436819) (lf 1728595) (lf 3359055) (lf 14161436819)) (node (lf 11879653543) (lf 6510321741) (lf 113260167282716) (lf 11879653543)) (node (lf 100067639189650) (lf 136905372803241) (lf 100067639189650) (lf 100067639189650)) (node (lf 15638012103) (lf 13872528070710125199448) (lf 15638012103) (lf 15638012103))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14ee27881570a15 0x90a29ec20103ad 0xf0229fc24703f6 0x135c22b45418a76) (w 0x15161a383648a87 0x10a22a3c4e308a9 0x127a2a4c44709c2 0x138c270454b89c6)) (q (w 0x153e214849f0a9b 0x138c23545518662 0x154e22084b088d7 0x10a42a6c54d09a5) (w 0x155e08283848aab 0x12f22acc21f0a79 0x1576270855b89c6 0x12f22afc0e10275))) (q (q (w 0x13ac21445478a8e 0x15061b785408ac3 0x31a2b1c1190279 0xd841c14565812e) (w 0x6241fd456783fe 0xfbc0e1842087f7 0xdcc1de45698856 0x2c00e437382aa)) (q (w 0x7ec10082c88017 0x15b62ad84ac8ad7 0xf220bfc18502fd 0xa8c2ac456f86ee) (w 0x15ce07683668ae3 0x30a2bac2670675 0x128c250457780b6 0x121626284848943)))) (q (q (q (w 0x121a2bcc2730675 0x116e22d84878946 0x12422bdc43f08c9 0x110c237449189c6) (w 0x15f626f846c8887 0x136a221c4430931 0x10f423d457f8922 0x8fa2c0c451039e)) (q (w 0x139c214458383d2 0x1616220845889cf 0x145c2c3c25f03ad 0x123626b848c8b13) (w 0x10a422c84c509d1 0x1176222845c88b3 0x68a2c5c48d0905 0x137c26e458d81da))) (q (q (w 0x164602880c28b1f 0x11422c9c477039d 0x30a21ec0cf087a 0x1440044451809e) (w 0x165e02780c68b2b 0x31a2cac5950a2d 0x15f4231459980b6 0x166e0cb81bd08c7)) (q (w 0x124a2cec4e308fd 0xbdc245849389be 0x168621585248b3f 0x168e217842b0a61) (w 0x75a2a1c54308c9 0x169619c823f0442 0x53a2d3c0ed06d1 0xa1429145a981da))))) (q (q (q (q (w 0xdbc1ad45ab882a 0x16be14682c68b5b 0xf3a275c4a309d5 0x130a2d8c201040a) (w 0xc1428144c38882 0x16ce11483b68a07 0x16d60e38119037d 0x6ce0da80d30365)) (q (w 0x86a0dac4d70995 0x91412384cb843e 0x131e27184c68b6f 0x12f2271c10702c9) (w 0x134c20244c7898e 0x16ee04780088b73 0x150c0c845bd812a 0x150e0ba81190282))) (q (q (w 0x112c21bc4d9086d 0x1322225c0cf0002 0x4640a044c989be 0x17060fd81f28b7f) (w 0xf6225fc58f097d 0x170412145c387d2 0x4ac09145c1848e 0x171e13281d68b8b)) (q (w 0x108a222c44508e1 0x214063447187d2 0x11ae23584da8b93 0x16e22e5c0570189) (w 0xdbc20245b986de 0x11fe2ad847e8b9b 0x150a231c4630321 0x131425c454381c2)))) (q (q (q (w 0x156e07f814a8973 0x4641c845cf81ee 0x12de26f84b68ba3 0x4f22e9c4450375) (w 0x136424445478a8e 0x136423e448988ee 0x1366133833488fb 0x6522e6c4270b99)) (q (w 0xe8c21245d581b2 0x14941b6840a8baf 0x14822ecc5410782 0x6ac29245db878e) (w 0x177e04680c08bbb 0x105a2f0c3210a31 0x75c16582130522 0x2416f82e30122))) (q (q (w 0x8e411e802b066a 0x79416f81d68bc7 0x105a2f2c2cb058e 0x75c109834907ca) (w 0x79417282df07f6 0x1f416582c703d2 0x67c063802f0012 0x178e2f080970bc6)) (q (w 0xb1c2f3c1fd03e1 0xc8c28b45e98596 0x31c11e82ca8bd7 0x31a2f6c07b00fe) (w 0x17b40048595005e 0x17ac11680970bc6 0x1f400445e38bc2 0x79416445ef805e)))))) (q (q (q (q (q (w 0x8dc16441e585c6 0x75c15182a5066a 0x178a11bc1e50bca 0x17ac04b82370442) (w 0x178e2f0831b0a36 0xa8c2ac80110489 0x178400c82c90596 0xc8c28b85e3002a)) (q (w 0x6400882470ab3 0xe8c1df45e38bd6 0x12be26b84ae8be3 0x135e2f080970181) (w 0x17ce07a8101033d 0x145c2ca805b00f6 0x97c26b8243012e 0x156416585e503d2))) (q (q (w 0x25c19185170bc6 0x135e18d851b0bc2 0x135c03e85950189 0x178404b83230bc6) (w 0x4042c180f48beb 0xa3403f8589033e 0x17d4063859500b6 0xc6c28d81e509ae)) (q (w 0x178c2ac85e1012e 0x162226bc3230a2e 0x13f22acc51704c6 0xb7c19b4589838e) (w 0x17d616385e08bc7 0x3dc2fbc02d0ab5 0xb0c0f480c301f2 0x17d404785bd0b2a)))) (q (q (q (w 0x15642f082df09ae 0x6416245f5845a 0x156416f85f5002a 0xb2a2fac22d0bc2) (w 0x75a2fcc0150032 0x15ac16385fb8556 0xc6c28d45fd844e 0x3e22fac5f50bff)) (q (w 0x90c11f805b03d2 0x17d426b85e10bf2 0x180602d82428beb 0x3e22fac5f50bd5) (w 0x90c2c1860100ae 0x178419185170ab2 0x15c2ca460389ae 0x17dc06345958a2e))) (q (q (w 0xb0400480f901ee 0x1654123801903d2 0x180c14683230a2e 0x17fc2fa84d70bc2) (w 0xc6c2f2851a8beb 0x31c2f781230426 0x17840a580310b7a 0x3dc06880ff0bea)) (q (w 0x135c2f081e901f2 0x173c07c45ef8032 0xfa420585248b9f 0x17bc2f545f787ce) (w 0x17bc11e85ea8bdf 0xd341b245ef8bea 0xa4414681d70426 0x16f407982cb020a))))) (q (q (q (q (w 0x135c191851700b6 0x17d401580090bde 0x16f40f246038bc2 0x178418d82190a36) (w 0xac30181d10bea 0x16c2f541e58bea 0x3e626b81e501f2 0x156414682df0589)) (q (w 0xc6c28b851b048a 0x17bc2f085bd0646 0x17fa0f2c00901f2 0xc8c28b824504c6) (w 0x5aa162c0f90bde 0x103c0a581b101aa 0xd94082838501e6 0xb0c14582a7069a))) (q (q (w 0x99c13482df0b9e 0x8b412282170ab2 0x3e42f784d70bc2 0xc6c28d82c50062) (w 0xc8c28b85f503ca 0x17e42b882c881f3 0x542f785f50bc2 0xe241de41e581f2)) (q (w 0x912162c13b06b2 0x3e400885ef03ca 0xdb42ed40f98bd6 0xe0a0f2c4050b9a) (w 0xd661e383cd0216 0x75a1c4c2130bd5 0x86226bc2df05c6 0x8dc28d4571805e)))) (q (q (q (w 0x15c4190831b0a32 0x68428743898712 0x146a2b8c1a50356 0xc6c110821f0672) (w 0x31c1c4802f0436 0xe2617581d6843f 0x143c1b585430a39 0xa440d18523069a)) (q (w 0x149416585ed0ae2 0x84c19a851f05ca 0x8f401c80f90442 0x165419085190472) (w 0x87c02d850b045a 0x17fc1908519046e 0x15c123421f8bd6 0xa342ac823e846f))) (q (q (w 0xc6c28d82470b2a 0x145c10f83210a32 0xc8428c82cb0646 0x104c0c483f88473) (w 0x109c0f2423d8816 0xcfc1cf851e83cb 0x5041ae81110232 0x134c2238455095a)) (q (w 0x8ac292857103ca 0xcec16684d705ca 0x180428581d901f2 0xe410f85830a3a) (w 0xce419182390a2e 0x3020f2c3210a32 0x143c0d1835d80f6 0x3e42ca81e501c2))))))) (q (q (q (q (q (q (w 0x160c28e86010a16 0xc8428c83230a2e 0xc8c28b8243043e 0x3440b341e5843e) (w 0x109c2ec416782d2 0xdb408741698a76 0x3840c8835b034a 0x6040d1850f02ea)) (q (w 0x8e40ec80f901a6 0xfa4200410f8a46 0x102c292836f0ae2 0x12b426a810f0702) (w 0x1304223843f08c2 0x109c00d8169097a 0x147429081fb0492 0x53c0b3850b0a46))) (q (q (w 0x8e411d8009005a 0x794133826901f2 0xa3414582a7018e 0x7a40f582df0bca) (w 0x97c11c823b0ab2 0xc8c2f081e50a2e 0x131c1df401b8bfe 0x109c2fb83a307aa)) (q (w 0xc6c19d851a821f 0xdb41f3840a82cf 0x12f426d83bd083e 0xdb42094169884e) (w 0x12b40ca835b034a 0x5a60b4844708c2 0x12f422b84b10589 0x119c223843f0882)))) (q (q (q (w 0xdbc0ca846108ca 0x79607084270356 0xafc26b82150481 0xc6c28d851702ce) (w 0x23c19185950b7a 0x4341c041678036 0x14940f5c40b081e 0x14ec1b5851d03ca)) (q (w 0x53c28f834d0a16 0x21407c8031042e 0x148413482630036 0xa2c153824704ce) (w 0x23c2ca85bd0586 0xb7c00d80970a1e 0xc8c28b81670ab2 0xd6a10fc31b0a36))) (q (q (w 0x8e621383c10ada 0xe8c0b482f1021d 0x102c1f985230682 0x6c042823906da) (w 0x41c0858412821f 0x5340a7811b02d6 0x14ec070810e8237 0x148407c811b0a16)) (q (w 0x46e0ab81e4821f 0x142c0a7802d0185 0x3e408785250236 0x9242ca801b010a) (w 0x148413484f10ab2 0x146c191851704ce 0x47c0a7410f8636 0x102c15883368237))))) (q (q (q (q (w 0x8e41b6836f0a4a 0x46c285853b01c2 0x7a428e810f0a3e 0xb7c290821f03b2) (w 0x9242ac826904ce 0x23c2ca850f02ce 0x145c28d80970b7a 0x6c07c83230636)) (q (w 0x3e625c83908037 0x161a00dc01b0bc1 0x16c123410f84c6 0x5a6133823e82cf) (w 0x1ec0f2c5f30345 0x11da10fc08d0182 0x8e60e78001086e 0x8ee0b781730895))) (q (q (w 0x30a162c27303ad 0x89c19b42f18086 0x75417683bf8676 0x1d406242ed83a2) (w 0x109e2c080ce87ab 0x10de19c8201066d 0x7ba21fc0790135 0x75418b444183fa)) (q (w 0x4342074315862a 0x9bc19c43178816 0x10a42a68402888f 0x153c196445587d2) (w 0x118624984e488af 0xc04232c42905ea 0x8e2233c31b085e 0xb1a104c209041e)))) (q (q (q (w 0x8ac1da420f85ca 0x12b61bb83ce88ef 0xa0614382810471 0xb12143c2e90711) (w 0x4c423b42c584da 0xb2a1c4c3cf078e 0xc0417c447783d2 0x13062ad814e8963)) (q (w 0x131e01780270485 0xdc61b882590775 0x3d226ac24d0661 0x13ac247454381fe) (w 0x139421444eb8852 0x156618084568a9b 0x10a426e84df09c9 0x73a20fc41f09bb))) (q (q (w 0x144063447b88f6 0x156e028824689cb 0xcaa1e1c3c30815 0x123a270c4e10a96) (w 0x1114276448f8946 0x11a20e0c4290382 0x64c276846988ea 0x5c163454b8852)) (q (w 0x4c11f456d8586 0x71c0de45718486 0x13a627484288b03 0x15b62b681f10585) (w 0x15c611f857103e5 0xcd20f5c2e503d5 0x1574214458785ca 0x173608381a08abb)))))) (q (q (q (q (q (w 0xd9a2e7c079033d 0x640f745d981d2 0x17861b285db86ce 0x155e1b2855706d5) (w 0x11b623684df0a99 0xddc20544df837e 0x17ae10985708bcb 0x73a2f6c1d7021e)) (q (w 0xb942b6447988f2 0x138627084288bdf 0x12620e7c489039d 0x11b40de44898946) (w 0x12662a7832e88db 0x1186214846105ed 0x128e19c82ab0675 0xb0a2a7c1df045d))) (q (q (w 0xddc1e345f383d2 0x30401380c48beb 0x2e081800a8bf3 0x12c2081c04f0235) (w 0x10c41b9411b8636 0x12c618d855886e7 0x221cc4390001 0x113406740018876)) (q (w 0x33e22780ce8877 0x10a2094c4530251 0x1314094442989da 0x112623a84488253) (w 0x10ea226c4bb094d 0x127421c443b8976 0x113e24e84788873 0x2229c47308bd)))) (q (q (q (w 0x4142b3400188e6 0x11ce218854088bf 0x153a23ac42f0961 0xe0c1e74479841a) (w 0xe0e1da813101a2 0x5fa24ec0a90b01 0xbf419c44a78332 0x12ee249854c8963)) (q (w 0x792232c20d08c9 0x30a262c00500f2 0x86a276c0390146 0x1506122823f0056) (w 0xf1c1e781310769 0x2a425d82f88a9f 0x10942bf82f88977 0x159e0e383050152))) (q (q (w 0xeea2c0c3f30bc9 0x1e414a45ff8aba 0x1cc0c580828c03 0x1ce06080b90176) (w 0xda205cc311088d 0x2ee0ec836d01b2 0x2ca0c5c0a30b91 0x2340cf4447800a)) (q (w 0xddc1c4460382fa 0x181e17485808c0b 0x2a4211857f05ed 0x7cc122457f838e) (w 0x86c015c02b0006 0x12741e982f68c13 0x21c15b43d38846 0x182e00880088847))))) (q (q (q (q (w 0x76e0f081db0411 0x3120f0c0470189 0xc142bf42098126 0xeb41d584268aff) (w 0x109e1bb85e0875b 0xf4a306c27f058d 0xcda1e9c3050152 0x1fc262460f85d2)) (q (w 0x184600982ca898b 0x13820e7c1cf0511 0x3f41ba4289849e 0x76413f82c281fb) (w 0x1e414b437585ea 0x100a309c2c90586 0xd0a07ec3ff01fa 0x76416444038952))) (q (q (w 0xdac0ff83668c2b 0x186603d819e8c2f 0xad230dc2c50671 0xeac1dd461d83be) (w 0x178e2f1861a8757 0x187e0e981fb0c25 0x18860e883790a9d 0x12ea311c27f07b1)) (q (w 0x6407944bb841a 0x602079c36706ca 0x18960d181a1030a 0xb22078c09301e2) (w 0x103a0f3c1e705ce 0xb1a313c1a5059a 0xdf40eb45bb8b76 0xb9c17081d68c53)))) (q (q (q (w 0xd940fe85e085c3 0x18b6158823c8c57 0x14f2317c3770bca 0x8f229ec2ab044e) (w 0xf1a318c1d306fa 0x6b42074633875e 0x1876142861c8c6b 0x302319c2c50c65)) (q (w 0x13ac30e46378146 0x18d61fa863489d7 0xf4a041c0830179 0x7f42b843d3838e) (w 0x2bc0604639847e 0x11f4108463b811e 0xddc07a42118b26 0xb54211447d86fe))) (q (q (w 0x164e04884768847 0x133e22784cf07e1 0xda22fdc2210bf5 0x244163463d86da) (w 0x88c1e3463f8522 0x9841bb85830c83 0x6942ea83688b07 0x84c11f45d583b2)) (q (w 0x171e13085c6847f 0x75c132837d0a9d 0x191614882c68c87 0xf3a2f5c1d10bd5) (w 0xbc0614647820e 0xe0a325c2470c93 0x19042a743838446 0xd661c183588c83)))))))) (q (q (q (q (q (q (q (w 0x10542a081ff0a9d 0x10121c1c26503a2 0x7b412344058aaa 0x1556025824483db) (w 0x155a326c2a3052d 0x90a2abc365040a 0x8a40eb464f8096 0xdec0d7840c8ca3)) (q (w 0x195614282b68ca7 0x16e232bc2850569 0x110c0df45b98a92 0x196e05482f68cb3) (w 0x19760eb822b078d 0xa1a32fc37706c9 0x71c212466184be 0xfbc1f683ac8cc7))) (q (q (w 0xfbe03c8008875b 0x2bc0044665802a 0xc3c0eb46678162 0x5840a546698622) (w 0x19b61e2814c8cd7 0x91a337c15b0295 0x3dc0a7467180a6 0xa142cf46738982)) (q (w 0x17140a7459f8cae 0x18cc14345c5829a 0x39c1b3463385d2 0x19d602d82448caf) (w 0x3da300c2a30c01 0x4c1644105820a 0x39c0a44677818a 0x26e003809a8cf3)))) (q (q (q (w 0x53a33dc0a90b69 0x11ac2eb467d81b2 0x102a2dac1c70b6a 0xf9c208462d8c5a) (w 0xb0c33282c88cff 0x64e0ba81928d03 0x151a341c3c50295 0xb222a3c5f10232)) (q (w 0x25400446858c9a 0x1a2603b80088d0f 0x132e0b384cb0489 0x1a2e0a7802d0b89) (w 0x682346c3a90841 0x144325468f81da 0x1a4604a80c48c97 0x6f2349c0570411))) (q (q (w 0x7a41b5446388c6 0x166e0e3859a8d2b 0x6040cf469782ea 0x189407a80d30202) (w 0x38c06e844a81eb 0x10541a5839e81bb 0x132626483d88697 0x64234cc45d0275)) (q (w 0x7fc164469b82ea 0x4c2f34205840a 0x18522f3c2cb058e 0x4c1b54615859a) (w 0xaac163469d8022 0x234004469f851a 0x26a351c0930d43 0x24c344409b8006))))) (q (q (q (q (w 0x912352c1a1033a 0x153e132854f03fe 0x6ea353c37706cd 0x43a0b7c16f0386) (w 0x67a0e1c33b061e 0x3121aec08d06ba 0x88410d46a9802a 0x1ab603d80b28d57)) (q (w 0x35a357c1ff03e5 0x2c40614135826a 0x1ace1be83c68d63 0xf0235ac1df0465) (w 0x11640a046b784a6 0x116621683ba8283 0x182a2e9c5d30851 0x182e0a58149004e))) (q (q (w 0x15400446b982b6 0x8a611483b48d77 0x1aea1dac3c9079e 0x185c0f743c9809e) (w 0x14740ef85188d77 0x41c08081488d7b 0x53c08e85c48203 0x94412e85288d7f)) (q (w 0x159e10685668d83 0x1b0e21e84ab0689 0x22117c20d045d 0xc62023c043008e) (w 0x1442362c337077e 0x74c18c45118682 0xc04281431983a2 0x10de18c84368a07)))) (q (q (q (w 0x1b1e34e80ef0299 0x1b26137827503ad 0x1b2e00780150299 0xef2366c1d504f5) (w 0xb1431046cf86de 0xd7c161462183a6 0x1b4e16283348da3 0x75a36ac20d05f1)) (q (w 0xac436246d784ee 0x140f846d9866e 0x17fa309c2970c26 0xe3a2ffc42d0746) (w 0xdec1b346db8232 0x72c06a81cc86f7 0x7cc11085408397 0x10bc28d41cd8ae2))) (q (q (w 0xc00c86808443 0xb5c16a85308a83 0x14b616e852c8a63 0x1a0610186830701) (w 0x1a0e0e981d504f9 0x14b6298852d0a5d 0x15b2297c1870339 0x5220ffc2c303fe)) (q (w 0x1dc0c045318052 0x53236ec1a1033a 0x1a0412245318a62 0x7442a746df8d5e) (w 0x74410d853e8a9f 0x1b8e1bf83b48dc3 0x1802372c4d70675 0x10b42f842bd857a)))))) (q (q (q (q (q (w 0x99613286b28be3 0x175a238c42b08e1 0xc8432a45d7885a 0x195608e866e8c03) (w 0x187a23cc32308f1 0xc8c30e42018402 0x3c600280f08c3b 0x16d2275c32309d5)) (q (w 0x34437145b5885a 0x115621584548c3f 0xdc2144c4350511 0xc742114371886a) (w 0xa2618f8288863b 0x167a211c32308c9 0x16c26544358642 0x132e216854688cb))) (q (q (w 0x18422a3c4c10dbd 0x3ac312459f801e 0x15141a385da8c23 0x111e00184468a8b) (w 0xd8600c83610209 0x176e277825109fd 0xb22337c1df06b5 0x3c0d046b383e2)) (q (w 0x1b7e05785de8343 0x1b8e046817d0345 0x1b840f946e78792 0xc42e041f388ca) (w 0x1b861ce821a88cb 0xe12374c0cb09f9 0x1ac21c2c3670c2e 0x9f419a4617809e)))) (q (q (q (w 0xcd60e981d5054a 0xa02375c3770819 0x3ac00441dd83ba 0x12406246ed8d4a) (w 0x10340c3819e8ddf 0x10360e38470830f 0x186235dc6bb06d5 0x85c2e04619811a)) (q (w 0x18642cc46f18006 0x31a30cc6ed0d46 0xfdc1f246f3811a 0x1bd618884d687ef) (w 0x142237bc2a707f1 0xa9c0c646f9860a 0x1640f642a78552 0x175c25f85f080b3))) (q (q (w 0xaa612985f083db 0x68225fc2d70c01 0x2440cf41a18022 0xa401882428df7) (w 0x10ac26e84708dfb 0x105e1e8841688e3 0x3ca26ec2e50675 0x46428940f386ee)) (q (w 0x1c0604282c68dff 0x8c2381c4330aa1 0xe4222dc13d08b6 0x1a642144705840e) (w 0x1c1e13583ce8d33 0xfea384c42d09d1 0x5cc0cb42ad855a 0xfc422984d087f7))))) (q (q (q (q (w 0x4d20bbc18302ee 0x1482014c0290046 0x38429941358a76 0x60e09f85630a26) (w 0x19aa229c3a30db5 0x196417c44d18092 0x1966183844e8a67 0x11ea1d5c2550755)) (q (w 0x1352183c309060e 0xc2432c42db85b6 0x6a40d3843c89ab 0x19ae02480c28cb3) (w 0xcba385c4b9071d 0x1a7435d470d8602 0x1c4605882f08e1f 0x1c22073c0e706f5))) (q (q (w 0xbe21bdc3a30e16 0xb1217cc4250716 0x974386438b8c0e 0xf9c311470d885a) (w 0x183e307861a8c47 0x75a389c17508d9 0xf342d887158456 0x6a406d81908b63)) (q (w 0x37c06d823a8323 0x174a38bc113022e 0xa1c19d45d38232 0xc3c188810f0e33) (w 0xcec1888286821f 0x9e419c471b8672 0x16c615585b08e3b 0xf341e783b30c51)))) (q (q (q (w 0xecc13886d68767 0x18a608c81ba84e3 0x67429886cb0d11 0x17620cec0ed0d1e) (w 0x9dc1e745d9821a 0xe4062427786f2 0x174610685d086f3 0xcda072c0e50db9)) (q (w 0xb1438d46d7850e 0x534285471f861e 0xe406c81390e43 0x764120413982a2) (w 0x1c8e02984c08483 0x4be099812f0add 0x1b04279824f09ed 0x13ce0ac814a8267))) (q (q (w 0x13de28b803d09e1 0x1b7213dc22704f5 0xddc20946c181d2 0x19be070866e8e4b) (w 0x149e29383a30a51 0x14a60ba828507b5 0x2ae05580ad0871 0xae221cc16d08c5)) (q (w 0x13f20eec2b703ba 0x4ac06b43038606 0x118e16e852a8257 0x118c12882dd09f1) (w 0x13ba231c32d065e 0x118a277c0cb019a 0x32c27f44638602 0x4cc18084e08e4f))))))) (q (q (q (q (q (q (w 0x141a270c3270a5a 0xd405e40cb8196 0x2f604c8008806b 0xb22283c0d30d81) (w 0xafc22046c183d2 0x157435b42bf802e 0xe8c20f444182ae 0x157618585da883f)) (q (w 0x14022c8c0b10b21 0x140c144450185aa 0x10c3244503864e 0x192604981e08bb7) (w 0x115c06585030e4d 0x140e04b80c48197 0x4dc09a4047808e 0xc9619286b4826b))) (q (q (w 0x61a117c323045d 0x10b41d54187835a 0xb6e18f82da8757 0x1c3218fc4310d9d) (w 0xa8c19a431b8636 0x77619081dc866b 0x1b5216dc43305b5 0x58c13843218646)) (q (w 0xc8e0e986cc84e3 0x167e2cf80130d09 0x174c23680a90a09 0xd740d0800888db) (w 0x25c06080c5004e 0xd7638880088343 0x114c1b985690d85 0x94c19243738746)))) (q (q (q (w 0x132e12984ca88a7 0x392282c0530de1 0x55c26540e581a6 0xab615683e48ad3) (w 0x1032342c2cd0c19 0xa442c9440d860a 0x1ad601e85628b27 0x1bea361c3c90d61)) (q (w 0x33427846cd82fa 0x1b3e2ef8008819b 0x1566193852d0ab1 0x1386021805109c1) (w 0xcac15c82490481 0xc0401780850196 0x138435880c3018a 0x15242b0849f091e))) (q (q (w 0x1464065c3270a5a 0x138610f80088483 0x12427742418482 0x23436f84ef818a) (w 0x146412080cb0012 0x17e400440cb8ab2 0x32c10f80970483 0xf2403e85e68a5b)) (q (w 0x25c06280c100b6 0x1892065c0cb0a5a 0x3d2296c1a300fe 0xbc4066455987a2) (w 0xb4c16385188bcf 0x2c437445f9859a 0x1c3602785648dab 0x122422b868505ed))))) (q (q (q (q (w 0xb3438046858ac2 0x74c15186b28e4f 0x25c07a41d3852e 0x7d41404297800e) (w 0x14d415c82b703c6 0x1c07a42818c02 0x123c17f8281010a 0x7c2b084570e06)) (q (w 0x17a2151c51905a6 0xa5c15141d383a6 0xa040428596852f 0x115c381848f05fe) (w 0x1464169801f0ac2 0x11d2140c2970e1a 0xa8e28c829785a6 0x25c2fc83e303c9))) (q (q (w 0xa0623a82810546 0xa0414b870d0a31 0x1fc2e742818d9e 0x3d626280f4852f) (w 0x170215bc6bd0a2d 0x1a1217fc02f004e 0xa0405180970602 0xab437d42818546)) (q (w 0x177c2f380088547 0x1b5427042ad8502 0x13ba270c281055a 0x1b540048075015e) (w 0xa062708281055a 0x167a156c0050c21 0x5ec1fb44e1800a 0x7ae1f981ea87ef)))) (q (q (q (w 0x13be121839d0245 0x149c27f83050cc5 0x141e2ec850689ff 0x143429c803d0ad1) (w 0xf6295853709f2 0x19120f0c09503c1 0x5fc1f244f9811e 0x5fe1f9828b081e)) (q (w 0x187a286c3770c55 0x3cc1bb836701fe 0x102c1ef82c281e7 0x17ba1b3c20303f6) (w 0x149e17285810516 0x14ae15282b107c9 0x1a7a29ac0950ced 0x2ce36280b3011e))) (q (q (w 0x75a2b4c6870189 0x2bc2b480bf0ad6 0x2fe11380b3061e 0x72c0c681c70871) (w 0x36427e81b30a1e 0x1ae4260814f01ae 0xb405880070146 0x10ac26f418d804e)) (q (w 0x147c29281c70232 0x15220d9c01b09fa 0x1c5c0ca44398036 0x139c26f846d0af6) (w 0x6cc285446d8036 0x63605880a3031a 0x6340d9c5dd0a1d 0x14840e381ec831b)))))) (q (q (q (q (q (w 0x182c0a884fd0a3e 0x14e42da850883db 0x16d428a44c18a6e 0x8ea27dc51309f6) (w 0x152c0ca80db038a 0x6c273857b08da 0x13fc11980410356 0x10e427484db090a)) (q (w 0x142c26084fb0856 0xb0c0ec818d03da 0xa941598085012e 0x9c36286d9018a) (w 0x1c00f80b1005a 0x28c20a82fd017e 0x9e00d833b0492 0xb0c1af809702fd))) (q (q (w 0x7ac20580070bfa 0x1b6405982a50a4e 0x9c1b3866903ae 0x302013c33b044e) (w 0x12ea059c0270b7a 0x13f428f85170856 0x149c05fc01b0a4a 0xcec1df86c504fa)) (q (w 0xbc420a82fd0632 0x60a0bfc0270166 0x10ac2748585026a 0xd9c00d850b007a) (w 0x7ec16183e106ca 0x25c162827d0406 0xcec06084510072 0x5fc18786b10622)))) (q (q (q (w 0x105401380b305e2 0x4c00782c8804f 0xe8c21685668027 0x148427e851f0a2e) (w 0x117c0d1403d8036 0x25c16382c907c6 0xb2400981f08167 0x1012009c0970aca)) (q (w 0x6cc292851b05ba 0xdb4059817f8036 0x9c11084150712 0x31433285c4831b) (w 0x3540b283c90d86 0x2c42a0800883d7 0x6c404b80130346 0x103c11583cd03d6))) (q (q (w 0xa941f183df0626 0xdfc1be81ff0522 0x9c18a818d0c0a 0x5fa009c4150712) (w 0x2ce1b680b30b46 0x18140ff82910011 0xe2400987110166 0x14d40138315082a)) (q (w 0xa9438885ba8027 0x4c11383130646 0x4e01383150a6a 0x16742488375045d) (w 0x1582059c01b041a 0x636250817f8036 0x17c405884510a75 0x2cc25e85210012))))) (q (q (q (q (w 0x146c099851f0a6a 0x13e429a835d0a2e 0x4c18a841505fa 0x13b41904013804e) (w 0x8342ce84910462 0x19a405f40278036 0x105417e82e505c6 0x14ca059c51b0026)) (q (w 0x2fe00d80a9038e 0x6e42eb4133841a 0x122426d83910642 0x1c242b085490972) (w 0x83400d83a3085a 0xf240c1850a8347 0x304061808f0072 0x28c190851e8307))) (q (q (w 0x10a4244845d0306 0x181420481a10ac2 0x10bc0e882fd05de 0xc9c18982270712) (w 0x54428b801b0556 0xc4c11384150b62 0x2cc00982ab064e 0xcac013849e8307)) (q (w 0x147c00d8521049e 0xbf40c18517059a 0x2cc2178013082a 0x9e00d84568027) (w 0x2ce00d842f08ad 0x5020c1c3f50bc9 0x13c20a0c01b01c2 0x1dc25341a18636)))) (q (q (q (w 0x6e6216852080ef 0x17420f5c01b0931 0x152c28741ed8746 0x9da0f8c01b0366) (w 0x33428d420382c2 0xa94155856c819b 0x9de00d84e6844f 0x67a13ec01b08c1)) (q (w 0x89c309419f857a 0x1272152c0130ada 0xad2159c40d08d6 0x6c19842b58036) (w 0xb0e00d832c857b 0xbd2177c01b05ed 0x6c19742f18036 0xbde00d832a85eb))) (q (q (w 0xaea15cc01b0571 0x6c17d42bb8036 0x8c600d823085f7 0x8d2119c01b0465) (w 0x6c22a42358036 0xc4e00d854a861f 0x10a218ac01b0afd 0x6c2a6431b8036)) (q (w 0xcb600d84e88657 0xf4a0e0c01b0381 0x6c2a8432f8036 0xd7e00d865a8663) (w 0x116a1b3c01b0bfd 0x6c23843758036 0xf4e00d8702877f 0xbe21bdc01b06f5))))))))) (q (q (q (q (q (q (q (q (w 0x6c2e942f98036 0xf8600d869887bf 0x1c4a1f1c01b09bd 0x6c2dc44298036) (w 0x107e00d841e88ab 0x118a220c01b0881 0x6c20244578036 0xa0600d8280880b)) (q (w 0xbea00dc01b0195 0x88c30440cb8146 0x88e13383cd0ae2 0xf9217dc48f0571) (w 0xc1405f419f833e 0x116e08c855e817f 0x1c52230c05b0a15 0x118e20583c707e6))) (q (q (w 0x147c27e81c70c51 0x81c2b8851688d7 0x1aaa05fc0bf0266 0x11b60e685710006) (w 0x8d41ad80390cf9 0xc8424b84850aa6 0x46428582b7041a 0x13f405480bf0222)) (q (w 0x2fe28b851d0a3e 0x118c302836d08da 0xbf42918669082a 0x10541c444638c1e) (w 0x183c291846306fa 0xdb420a80be86fb 0xbf43348639078e 0x17d417585fb0a46)))) (q (q (q (w 0xdf430782870456 0xa435640bf89ba 0x72c03b80c50182 0x10541a4852b030a) (w 0xc5c20783c3078a 0x19a41f986070816 0x2fc1398333058a 0x3da014c60f0a46)) (q (w 0x110c1af40118022 0x3e00784e0817f 0x179439281890ded 0xcce0c481b08457) (w 0xda61b481d90465 0xdd6106811906e9 0xdf60d6852f081d 0x16ba1c4c1790df5))) (q (q (w 0x8141c043c38122 0xf1e08380e48703 0x110e0d6852f0dd5 0x4c62fa81310959) (w 0x118e00284c50bd1 0xbda1d8c3b10add 0x63621982d3031a 0x702236c58f0655)) (q (w 0xa0429244718232 0xc942c5861c8923 0xdae076836a892f 0x9f224cc2670261) (w 0x1bb4285427d850a 0xd7c38d84fc894f 0x187424584930962 0xa1428e85ed0a2e))))) (q (q (q (q (w 0xb34014863306ee 0xb9428c82e905d6 0x6e42d0828704da 0x11f435244bb8442) (w 0x190410a80570812 0x9b433a8169048a 0x15c28682b680af 0x18040ec80870a1e)) (q (w 0xd3414382cd056a 0x146414283d10976 0x16840dc802905ca 0x18142b840578442) (w 0x81c10685170c36 0x15c245849305e2 0x9b417482eb0962 0xa1425d851f050e))) (q (q (w 0x6e401482e50a32 0x88202bc2210b42 0x5a602b81b90aea 0x123405b809d0575) (w 0x10d424d84950892 0x13f4054835f038e 0x16840dc8029050a 0x15c19d409d8442)) (q (w 0xf4431640b78442 0x15c2d08029042b 0x15c19b81b90442 0x4fc285426d8442) (w 0x19a404f809c850f 0x125c15d833705fa 0xc94241848d050a 0x9b41bb851d03be)))) (q (q (q (w 0x15c2d080290072 0x9240b485170a32 0x8840dc80b704e6 0xbbc0c582ba813b) (w 0x12042418493091a 0x111c36580c6813f 0x53406b81ad01ee 0xc9427b850b0caa)) (q (w 0xc5c20783c5013e 0x27413c82490c5a 0xb14158866905fa 0xf44317851d03be) (w 0xa140b4851700ae 0xa428c80b704e6 0x27611085a10372 0xcda04fc65501ad))) (q (q (w 0x2761108057013a 0x7640ef865f0a39 0x145c28c85a10372 0x121c11740f782d2) (w 0x9b41b683570966 0xd0407b82490a2e 0xf441a684270a3a 0x147c0b480b704e6)) (q (w 0x16840dc8029013a 0x18bc113409d8442 0x18c413382c50bc6 0x88401483d1013a) (w 0xcec0dc85a100ae 0x1192014c0570442 0x484091800300a6 0x75c2fa85ea80a7)))))) (q (q (q (q (q (w 0xc8202bc2650b8e 0x21c287409d8912 0x3de3098292816f 0x13920b4c28505dd) (w 0xa1415d418b898e 0x1404986248373 0x17840fd83648443 0x8be08e84f2844f)) (q (w 0x1082132c48f0575 0x1324195426d88da 0xa4e242832c84e7 0x1ca07cc0f90659) (w 0xc0416142b18d06 0x102c1998412856b 0xba625c832c8577 0x9b61d1842d04d9))) (q (q (w 0x460a580110291 0x7aa07cc20d01f1 0xb4423d414b8602 0xa4c23c42f1859e) (w 0x10bc18581ea862f 0xc561f48314864b 0x77c199c2fb02fd 0xd7e02a869086af)) (q (w 0x90c12281fd0bf5 0x161c17282a483fb 0x102e175833a86cb 0x16a2177c60d05dd) (w 0x1140b544218d3a 0xe4a022c531029e 0x5d40e042e985d2 0xe4e216817e8383)))) (q (q (q (w 0x16c263802d0d01 0x14140298546886b 0x186400184350aca 0x354069805b035a) (w 0x1bf4082866c80a7 0x13ba082c05b0006 0x1b84123443580b6 0x9841e2814d06c2)) (q (w 0x41602d8105086a 0x53c34083610ce9 0x16c1bb8053020a 0x15a029c0d501a6) (w 0x56c06b4057875e 0x19a405c86d6820b 0x6e60ef81b88173 0x5fa0efc6010a31))) (q (q (w 0x91e17d817f8052 0xfcc0d8c1b10dd5 0x9c606880d504e2 0x8ca17dc38b0261) (w 0xfd437543af84a6 0x67c31a4435835a 0x5ee0d6817b07ea 0x67e0fa81f70775)) (q (w 0xb540fac0870571 0x16c1ea857683ef 0x141408f85a88777 0xf5602d80970d46) (w 0xf3a17fc00305fd 0x98c205444786fe 0xad621782b484c7 0x4ca140c4330501))))) (q (q (q (q (w 0x10ac18a4133860a 0xae0158570862b 0x124210fc005043d 0x16c0f9440b8052) (w 0x107e216841e83e7 0x193a0f8c02903e1 0x10c422a442b84d2 0x2460488462885b)) (q (w 0x15bc25682710451 0x14fc32882428453 0x10c60e2868c84e3 0xc9619883250a01) (w 0x9a219c29308a5 0xaf2013c3310aba 0x42c33c433185aa 0x3fc2e6410b8cae))) (q (q (w 0x114e07785c48893 0x842082c15f0209 0x1ac40044211843a 0x87611686df0b2a) (w 0x2400a839d029d 0x3141dd81670c96 0x1a5c291401580b6 0x40c20a84fd01b2)) (q (w 0x5400b80090162 0x28c1dd83d50a1e 0x16c06280850186 0xaac29e865c802b) (w 0x1484127851682cf 0xe760af8446849f 0xc1a022c11f0089 0x93616182bd049a)))) (q (q (q (w 0x2e638d82750171 0x5f4366840707c9 0x164c1a482a30c7e 0x9d631f817d0522) (w 0x16da148c1750565 0x121411a42a38006 0x83411842b3865a 0xb0e08c83e2857b)) (q (w 0x83419684b90719 0xaa2183c0290a3e 0xaa629084f1026a 0x5021c6c3d10c61) (w 0xfea01fc117007e 0x75402b40898112 0xf56288851280af 0x53c33980190545))) (q (q (w 0xa418d42a380b6 0xf8e33483388637 0x83401486bd0565 0x85c33842b38a3e) (w 0x148409a85f087f7 0x43c3308336880f 0xdfc3238412821f 0xe40a1836886ff)) (q (w 0xda603e85e88287 0x52a223c47f0d6d 0xa421c414b885e 0x6560d58194885f) (w 0xcea0d5c2d703e9 0xd8412241f583fa 0x8fa0fec3cf029a 0xdb40a1423f84be))))))) (q (q (q (q (q (q (w 0x2341e485a88287 0x47c35142458b1a 0xeba122c58d048a 0x7ec1e585210526) (w 0x1240ec81ef09e2 0xe5c0a685a70072 0x112408681010a2e 0x1ec0db85990bb2)) (q (w 0x1a243528009030a 0xa41fe80f10206 0xf02080c24501da 0xcb425e84850286) (w 0x4360a882530872 0x4340a1c05b0a2d 0x4140ac852109e2 0x35c08e86bf0292))) (q (q (w 0x1c0bc86dd035e 0x149412280ed0052 0x11437641b78202 0x34c06a81ad0886) (w 0x40429281b70302 0x34e285824501da 0x91406b81790791 0x11dc08685168203)) (q (w 0x1484278807700fe 0x56c0ac86dd0302 0xa42d4810101aa 0x10541e3824501da) (w 0x5e405e862480ef 0xf1c03b811f0256 0x1de20a824501da 0x47406b839b0bb1)))) (q (q (q (w 0x1dc0ce8149030a 0x3b4122841501a6 0x83411a40778a16 0x76403b851f0a2e) (w 0x121402d850b06d6 0xd3401c8029065a 0xdf203fc50b00ee 0x2f61b580ed057e)) (q (w 0x146419982cd06f9 0x76401480bd0d2a 0x3b403b834d06d6 0x1aea05ec0850a16) (w 0xe141e282430aca 0xb40188625017a 0x17140958003000e 0x3b4283807f029a))) (q (q (w 0x142c03b834d0ae6 0xc402785a88063 0xd3421086a10a16 0x1fe285803100ee) (w 0x13c40a18447075d 0x35c08281590a42 0x1fc347858d030a 0x524085803902a2)) (q (w 0xdb40ec80310b52 0xa41a6857306d6 0x1b9c03b850b01da 0x1142018c50b01da) (w 0x142c01885a9005a 0x142c07680310b8a 0xb5c123403180ee 0x1fe09781c880ef))))) (q (q (q (q (w 0x158a05ec0a909f9 0x105429140d3826a 0x4160e383be8203 0xefc21482f304e5) (w 0x1c1a085c3e902ea 0x99c121410d82c2 0x50e11d81ba823b 0x526098818301ad)) (q (w 0x148a0bcc1db0461 0xf94291418187ea 0x6161a385228307 0xd320cec3d107f1) (w 0xf7429141b787a2 0x72601483fe8377 0x148a0edc0290801 0xa3c29141ef8516))) (q (q (w 0x8c61e8829883f7 0xef211dc0290849 0xa417a42458052 0x97e01482f6848f) (w 0x148a145c3f30a45 0xa41e0417d82fa 0x8f61e8823c851f 0x148a149c0290625)) (q (w 0x181c29142998b02 0x3f601480fc857f 0xcaa13bc02904ed 0xa419642f38052) (w 0xbde014842285eb 0xcba189c6030a45 0xf44317432b8052 0x3c61e880f0865b)))) (q (q (q (w 0x13aa100c3d10401 0xe0c291432f8052 0xd1e1e886248667 0x148a1a6c0290d6d) (w 0xa40f543618a8a 0xbe601482f883d7 0xf821b5c02907bd 0xa4214437d8052)) (q (w 0xe1601484408707 0x10121cbc02908ad 0xa433143bd8052 0x3961e880e48783) (w 0x3d200dc0290035 0xf4400740f587a2 0xf1e1e8852c801f 0x148a0e9c3d103a5))) (q (q (w 0x4c29143cb87ee 0x50601481408027 0x8aa1e7c4f90a45 0xf44110422b87a2) (w 0x9f6014827c8443 0x70207bc3d101ed 0xa41ab41c18052 0xba601482e886af)) (q (w 0xc5a07cc02901f1 0xa419843178052 0xf7621a85228663 0x148a114c2290a45) (w 0xa40cf42fb85f6 0xc960148324833f 0x9a1efc3d10c99 0xa413940278052)))))) (q (q (q (q (q (w 0xf86014843284e7 0x148a1f2c0290861 0xa4238417b82f6 0x936014824c87e7) (w 0xfa13ac2750a45 0xa4161403f8052 0xab61e882ac8587 0x148a1c5c38b0a45)) (q (w 0xa408543d18dc6 0x42e0a485228053 0x136a0a4c53b050d 0x2740bf4287885e) (w 0xbe40df409d860a 0x6fe0548305038e 0x15f40df861709f9 0x5fc17984db0912))) (q (q (w 0x35a17cc51f085e 0x114a0acc15d02b2 0x7aa0aec0090792 0x18ec27e43f584a2) (w 0x122421784db037e 0x574179857d02fe 0x12720aec51f05f2 0xad428d40bf817e)) (q (w 0x11bc29284a1041e 0xb1c24e8291059a 0x40403e84fd02ea 0x1f62de80c1015e) (w 0x16f403e83c90189 0x13f40e3838280fb 0x71e2cb80a30162 0x185c051859b09f9)))) (q (q (q (w 0x5d40e3808508a2 0x40403e810301b2 0x47c339407d82ba 0x145a001c003009e) (w 0xcac27e415d87ea 0xa460df84fc838f 0x1c2a064c0c909f9 0x48215ac2f50682)) (q (w 0xb41cc812d08a2 0x4861cc812d0246 0x147c28b813309f9 0xf741a4817a8247) (w 0x4ce0f0835c825b 0x18020bdc2cd0165 0x142a17cc17f091e 0x70c19b434180aa))) (q (q (w 0x43e087871a8387 0x14221ccc28504e5 0x13dc15940a98152 0x95412f42b38a2e) (w 0x186030856284ab 0x146a099c63b0265 0x2dc0dc43dd8dd2 0xfde124833087eb)) (q (w 0x35a1fcc2d509e9 0x56c39285e50312 0x9940bf418982be 0x109c286838c84cb) (w 0x5a6182816887ff 0xe0c13e841b04e5 0x175a200c175050a 0x2641564287850e))))) (q (q (q (q (w 0x1de03b85248133 0x992202c0970a31 0x764202827f010a 0x1e404980090c96) (w 0x1e4118810084cb 0xa560ea82948463 0x26c14a82310435 0x16f203cc26500f2)) (q (w 0x1e603c82c10c96 0x99400b82c1087d 0x86e124814a802f 0x8c603c80170ab5) (w 0x1e4118823707dd 0xd240c14017802e 0x19a430d40798202 0x6520c1c1d503a2))) (q (q (w 0x5e41194195810e 0x17cc00b86c082f3 0x8c62c182e1002f 0x135a11bc2e5002d) (w 0x40413a423f847e 0xbe41f3862684cb 0xd7213ac2730526 0xd542df42938c92)) (q (w 0xa4a11ac4f7046a 0x117411a82938dbe 0x5fc18d82e9090e 0x14741c3822d0246) (w 0x112a11ac20d0232 0x1464337808901f6 0xe1c091816f0266 0x10411684f7007e)))) (q (q (q (w 0xc6c22284690282 0x3e40938277095e 0x143c08c80e106fa 0x48a020c51d046a) (w 0x3e611683870232 0xc94013825107f1 0x3ee1288330804f 0x792091c1e90aad)) (q (w 0x1c7c3074127826e 0x8d61c1850e83cb 0x94621686150b59 0xce214ac5c50a15) (w 0xd4412241f583ea 0xb06217837d097a 0x2217cc1190a3d 0x2140dc43318d52))) (q (q (w 0xad61d082b486ab 0x142a1a8c35107ad 0x1bd4039422f845e 0x804334407385be) (w 0x1c9c0c942018026 0xf7c16542df861e 0x132c28f42cb8592 0xe42ca84f10a42)) (q (w 0x1542f1850b026a 0x172c06280cd0026 0x1604a800503c2 0x31202ac0c909e1) (w 0x12007c095001e 0x4aa002c00f0202 0x3e0a6814f020e 0xf7204ac0f90a3d)))))))) (q (q (q (q (q (q (q (w 0x42400e40c98266 0x4d200ec06900d6 0x332034c151079a 0x80419b406b8192) (w 0x32602a84d70386 0x24058803700e5 0x14188863b067a 0x2201bc0550dca)) (q (w 0xac2039c63b000a 0xc4406441078bc6 0x16443588023020e 0x15401b80730162) (w 0x1344285403780d6 0x326009833880e7 0x41627e81050a49 0xb9419c82fd0dea))) (q (q (w 0x72064c33b0192 0x1417184d7044a 0x324025842b0676 0x2404785ae8193) (w 0x9bc26b80050d92 0x23e01b806b0192 0xf405e82350201 0x11c388858904f2)) (q (w 0x1ac01b808f000e 0x135c019801c800f 0x10c002833b05c6 0x141348006800b) (w 0x160358037011e 0x1e2003c1470a15 0x142a019c1ef0516 0x49411d403782c2)))) (q (q (q (w 0x116412280cf0652 0xfb41d583ad089e 0x63420c845880d7 0x69c0e4806b04b2) (w 0x163c25e84d30352 0xb4c179842f077a 0x36431e83bc80d7 0x23e1dd850a80f3)) (q (w 0x1472064c15b0a15 0xa22083c51706ae 0x42629085170602 0x432092c39d0a15) (w 0xdbc035410d86ee 0x4ae00b851880d7 0x8fa0a3c2cd05a6 0x5a0a6c01703d2))) (q (q (w 0x40428f40178246 0x92c18482468247 0x56e178824c829f 0xb6c23d82d90499) (w 0xab4285418d829e 0x3640d28250834f 0x17a40e983c7052e 0xea41c741a98132)) (q (w 0xb3423a4115822a 0x153c1ac811c8387 0xdfc085411d84ce 0x7860d683888217) (w 0xe32090c1210799 0x6bc07241e985ce 0x80c1b0822881cb 0x2fa0b0c37702c2))))) (q (q (q (q (w 0x2ec1d740bf860a 0xdea100c13f069a 0xf5428985150dfe 0x1403585188407) (w 0x9ac02681fc80d7 0xeec198868a809b 0x50202dc57700b6 0x18e08c845b00c6)) (q (w 0x100429480ab0805 0xa8c016805a8157 0x17409441fd8aee 0x1761b98563038a) (w 0xb7a094c3690181 0x14641a184ab0cb2 0xe641eb81c504fe 0xd3c1f480290b86))) (q (q (w 0x6d418d846902ea 0xc2c1e0402984ee 0xd440ed42258746 0x4040ba83e90d36) (w 0x1bd42bc866883b7 0x15c38c42298bc6 0x47c285405784ce 0x3ae075850a823f)) (q (w 0x142a077c0ef0a15 0x4dc0b2415f82be 0x3b6076850a82cb 0x142a027c04f0a15) (w 0x51428540498092 0x8d609b8472828b 0x142a11fc13709c5 0x4dc2ac41038206)))) (q (q (q (w 0x92e1e4850a848f 0x142a126c6cb0a15 0x7cc28542518dde 0x966391850a83e7) (w 0x87a07ac13701e9 0x1144285421f826e 0x9be2cb850a84d3 0x3ca144c1370a85)) (q (w 0x39c28540f3826e 0x27e04f850a81cf 0x24214bc66b0a15 0x442854091826e) (w 0x14e029850a8023 0x142a00ac0150a15 0x1b1c2854045808a 0xab630b850a8547))) (q (q (w 0x142a09bc1370291 0x56428541498312 0x6261fd850a82b3 0x142a03ec07d0a15) (w 0x1a2c28540038006 0x436086850a8563 0x142a007c00f0a15 0x13428542df86be)) (q (w 0x396072850a809b 0x142a0d4c1a90a15 0x164285405b80b6 0x5860b0850a80b3) (w 0x142a0fec1fd0a15 0x1428c40998132 0x1b400686ae85c7 0x1b602886f0801b)))))) (q (q (q (q (q (w 0x175a13ac28504e9 0x1820e2c373038a 0x14a40c2406180ca 0xb540954065867e) (w 0x76403c412b859a 0x4e00985e280f3 0x146c0c2c2dd08e9 0x146c035852085bb)) (q (w 0x1ae29282dd0a3a 0x146416f83cf0011 0x76a16ec2cd05ae 0xc6c234842f09a6) (w 0x14740d98277036a 0x2dc28c41db831e 0x1492173c22905bf 0x188c0ff41db83b6))) (q (q (w 0xc720ffc413081e 0xb940ff4305850a 0x69416fc2df03ff 0x1474070869b032e) (w 0x9cc1b6867e8613 0xb1c0ec827f06b6 0x11a40cb80850592 0x76613b84af0636)) (q (w 0x93e28d824f0295 0x2840cb42c9802a 0x28623a80e10d36 0xc6c23481750a3a) (w 0x7da164c2c90a36 0x5415b8393091e 0xb8c002851b0a42 0x18dc200430b8592)))) (q (q (q (w 0x14740708197010a 0xb8c18d846902ea 0xb2618582c9061f 0xcd407b82050479) (w 0xb942de8251041e 0x3dc1fa851881ef 0x63c00180150a2e 0x14841c9848f0592)) (q (w 0x13f2001c1db0a3a 0x69416f849d021e 0x1474070869b032e 0x11a4164818f02ea) (w 0x9dc0da831b088a 0xe08081db0006 0x49415d8053013d 0x11d40a582cd0492))) (q (q (w 0x5d4050818f08c2 0x11a4001851d0a36 0x27e08081db0636 0xc3c06680370099) (w 0x4040c78003013e 0x15e0028056809b 0x43c2c480bd0705 0x13608081db009a)) (q (w 0x27e28d82b703ed 0x124062824d0ccd 0x13f42788297006e 0x146c180832b02ba) (w 0xc6c222842f09b6 0xc026817f0912 0xb8c002809e8143 0x28404fc17f091e))))) (q (q (q (q (w 0x56a050c101009a 0x53c044808b0002 0x14640e181d881ef 0x65c34d81a501ee) (w 0x145c0ba80e1007e 0x10bc24f851d0a36 0x76c026831b08d2 0x404026809f0142)) (q (w 0x92c1e28720807f 0x9cc06c828d0bee 0xd9413f869b0da6 0x7a42b681a5054a) (w 0xfc00182e503fe 0x6d418d846902ea 0x27e0ed804d04ee 0xcac0dc82e709f9))) (q (q (w 0x123c244809f0a32 0xc6c0bf84db088a 0x63c28e8517085e 0xe01f804d0006) (w 0x11a401f818f0611 0x13413b81b50636 0x404001817503b6 0x14941c380288007)) (q (w 0x37c0cb40298006 0x26c137403f8116 0xa60148100809b 0x104204dc0650005) (w 0x6941f3827f0da2 0x5d40c983d707b6 0x6d418d8469067e 0x23c004409f84ee)))) (q (q (q (w 0x1141b1839e811f 0x47c12c82170312 0xb84380809e808b 0x5d419f83db04fe) (w 0x146204fc277036a 0x6d4001809f0136 0x13204dc02904ee 0x65a017c219005e)) (q (w 0x1aec06c81450b92 0x28c14b816b0546 0xbc1cf81110382 0x11a404d80e700fa) (w 0xc014818f0636 0x13600a8175076e 0x28c06181450e1d 0xbc1cf81110382))) (q (q (w 0x9dc0da8065031e 0xb8c00283b70006 0x23a017c015009a 0x7542308271008a) (w 0xc017821300b2 0x123c182851a805f 0x136171804582fe 0x11d2017c02f049e)) (q (w 0xc02cc51b0256 0x6d401f80aa80cb 0xb8c18d827708d2 0xe1c032803f82ea) (w 0x93c032c003069e 0xd3c1c3802f007e 0x11428c402f8006 0xc01780290462))))))) (q (q (q (q (q (q (w 0xb340a4856e808b 0x1f41ff8475072a 0xa401780030a36 0x1cc066408f808a) (w 0x23c00283ff0736 0xa4001802f008a 0xb341bf82ba808b 0x146c0a584750492)) (q (w 0xa4001818f06ee 0xe1c01f402f805e 0xc022802f069e 0xfe0328014805f) (w 0x6740d84045849e 0x4c41d881630646 0xa40c7803f008a 0xbc06880d50006))) (q (q (w 0x2fc27e402f809a 0x14640ba810f0b56 0xc014802f046e 0x2ac0458274807f) (w 0xe1c03e8519008b 0x9dc0da8175069e 0x4fc05d823280cb 0x92409a84f7051e)) (q (w 0x127427e871b0172 0x1174222848700ca 0x10bc18d817f097a 0xc290851702ea) (w 0xfe01f8029005e 0x183a032c2e50a31 0xc1bb8633042a 0xbe017803f0052)))) (q (q (q (w 0x9dc0da81750089 0xbc171834f070e 0xe08080030052 0xa6001818f03f9) (w 0x105a017c0490199 0xdb41b3403f8006 0x11638d8249044e 0x1484278825d080d)) (q (w 0x2e415485168117 0xa7c1f8408f821e 0x1ad204dc41f0166 0x614292409f82ae) (w 0x51c23a40a18a36 0x149418081c48157 0xab402d81088167 0x149411282d309fa))) (q (q (w 0x147c17185210a36 0x284001842f09b6 0x1484059851a8177 0x136c25b806b069e) (w 0x2ec21782f3097a 0x1ae001803f0a3e 0x11d2014c029049d 0x1f4059c51905aa)) (q (w 0x41a014c0290a36 0xb8c0fe808705aa 0x146c001818f0052 0x1d40778008810f) (w 0xab406180c5052a 0x89427e8087005e 0x1484014842f09b6 0xa628d80030a3e))))) (q (q (q (q (w 0x10ec26a84cd0135 0x5bc0aa8153019e 0x12f422282c106e2 0x1474217831b06f6) (w 0x146c03583fd007e 0xa408c85210746 0x26a03ac0030a3e 0x5bc22684cd0602)) (q (w 0xc6c1bd8445068a 0xfc03a834f0232 0x147c290806b07fa 0x1d6014851b0006) (w 0x54c22581e303ed 0xb04044802102aa 0x11a417180e10282 0x21e0bf848f0636))) (q (q (w 0x107c12a829d099d 0xc740fb819f09aa 0x21c1a284a905aa 0x123c25b816f0722) (w 0xdec24f84bd088a 0x10bc18d817f05e6 0xa408c807505c6 0x148428f851b0746)) (q (w 0x1ac1fe8003007e 0x13f415682dc8053 0x14740d9842d037e 0x149428f8521007e) (w 0xc6c222842f09b6 0xc0c7817f0912 0xb5c03c81aa80d7 0x146403ac1b3032a)))) (q (q (q (w 0x123c035807980fa 0x149418d817f08d2 0x43c1484087831e 0xb9418b85188113) (w 0xbf438d83370492 0x22428b803d0346 0x21c28f85210a3a 0x111421784db0052)) (q (w 0xc0bf84890636 0xc1c19f80448137 0x22403e8517007a 0x136c22284890136) (w 0xe8c217831b02fe 0x21c001851f0a42 0xab402d40458052 0x101c18f805c80b7))) (q (q (w 0xe8c08c813509e2 0x21e0f6851680bb 0x81c04dc05d0856 0xfc29283a30722) (w 0x136c25e82f50052 0xbcc25b831b08ba 0x10bc28f81190a42 0x8e205dc0450006)) (q (w 0x7e412b803b014e 0x5cc1868563048a 0x101c27882c30476 0x162423584fd026a) (w 0x12f4014810f0856 0x111422e842f09b6 0x4641c882070636 0x12dc290851f0746)))))) (q (q (q (q (q (w 0xc02280bb05e6 0x12dc290851f010e 0xee001804505e6 0xc6c247846900e9) (w 0x63c035852502fe 0xaf2022c03b05c6 0x92427885f100be 0x145c01e871b0172)) (q (w 0x111424384890112 0xc6c0bf84bd09b6 0xa4290851f085e 0x11602280030076) (w 0x12f417a809b0a49 0xc6c22e842f09b6 0x14841d18391040e 0x1ae17984b70232))) (q (q (w 0x13f416180b5050d 0x1ac04780878b12 0x148428f842f097a 0x11401d8029007e) (w 0x342aa40298006 0x36025870704d6 0x3241d9403b8266 0x4940908010808b)) (q (w 0x13c4029815c8023 0x32401b82bb01ae 0xb3412481250022 0x1494180847503d6) (w 0xa40c7851b030a 0x146416e83568023 0x16c11482ad0a2e 0x63c0df84fd05ce)))) (q (q (q (w 0x111428e851f0052 0x122421784db0636 0xfe001803f02fe 0xfc29281e50521) (w 0x111421784db0a3e 0xc0bf84890636 0x46008803f8052 0x145c27e803b09e1)) (q (w 0x52c020867b00c6 0x54422280290a36 0x4428f851d08b6 0xee001831b08ba) (w 0xb0a029c0410a2d 0x18e2c4805b817a 0xec029811d021e 0x147408c81410072))) (q (q (w 0x4400180290a3e 0x28c19085168023 0xbc06181fd0602 0x147c0bf8489031e) (w 0xbe28d80110006 0x17c278800d00a5 0x46422d814102a2 0x1174014851d005e)) (q (w 0xc28f80050636 0x4601f800d8022 0x50401c811d00a5 0xa428f851d0232) (w 0xbe008800d0006 0xa428f81e500c5 0x34008802f0006 0x3403c8524801b))))) (q (q (q (q (w 0x5fc247831b08d2 0x7e407e4011831e 0x145c0a383d30392 0xf9421e84b5031a) (w 0xee40ba83e90322 0x127c006834f0052 0x11a421784db09a6 0xc6c222811902de)) (q (w 0xee055800c805f 0xbdc0e780710641 0x11d418082d905a6 0xec28b814f05b6) (w 0x1224217849f005e 0xf8c031402f82fe 0xc006862104ce 0x13dc0bc403b8052))) (q (q (w 0x92413c829b02e6 0xf8c0eb851903e2 0x3e40c1822905ce 0x146c310803b0a2e) (w 0x121c0068525005e 0xc014851f02fe 0x1492008c011031e 0x11a4006818f00ea)) (q (w 0xb8c0bf848f0636 0x1f400640118022 0x134017c51b0166 0x33408681608077) (w 0x63c01780050076 0xbe008800d0052 0x69439280b700c9 0x1a9c06c869b032e)))) (q (q (q (w 0xee0c781b702ea 0x2dc37585d50571 0x35c16685190302 0x57c0a486050b0e) (w 0xbec15f83b5058a 0xddc0c7802f0076 0xc6c234800d0022 0xc014817f091e)) (q (w 0x97c17882e2805f 0x10f40a1841d03d6 0x4ec01080db01be 0xe2c0a8851b0ac6) (w 0xe9c2fa856f0492 0x45436d82e90742 0x46419f81b702de 0x111425b802f01e6))) (q (q (w 0xc6c179849f08ba 0xa40c7851f085e 0xe008800d0006 0x6c28d400d8a1e) (w 0x6e23085028023 0x6c0f982ff04d1 0x105a00dc6930202 0xc4006801b002a)) (q (w 0x99c0fa4015801a 0x49c03d82468037 0x1bca010c0970aca 0xa1400482070196) (w 0x8428c806d0b82 0xa0c1ec4021802a 0x41f5817108f6 0x96c08b811301ba)))))))))) (q (q (q (w 0x1bc071813d04ae 0x4dc09a84f1046a 0x8401c804b0b2a 0x148428e85250d26) (w 0x12f40bf8489045a 0x6d418d845d085e 0x600a800d04ee 0xa6046817d024d)) (q (w 0xfca000c0010201 0xbe09380a302da 0x31a01dc0970aca 0x82c1c8402f805e) (w 0x7c16b81dd074a 0x23403b800903c6 0xec28c802f010a 0x149428e851f0a42))) (q (q (w 0x5fc247800105f2 0x3400a82f3096e 0xe402580d2803f 0xfc104801e807f) (w 0x5428f831b08ba 0x13f2000c00d0002 0x842ca832b0dbe 0x5fc244822d0202)) (q (w 0xc6c222842f09b6 0xad41e8401f801a 0x16fc2b180d900d2 0x47401c804b0b2a) (w 0x117400f851f05f2 0x102c28d831b04ce 0x400a822d0a3a 0x1801a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,136354878578822),(1,55),(2,1761313),(3,792727004046802990),(5,13423141001),(6,182),(7,833264898251276334),(8,9150666050929377599622),(9,1085491219684507762),(10,1695790),(11,9150666051479267893455),(13,132506252337294),(14,7674746334312771190918),(16,856725540063820129338311884915),(19,4543789651820224060597919485124640),(20,8486326513461300707375),(21,8486466158589753491595),(23,69519986811790173666107439),(24,15503646766),(25,9187514494833447551090),(26,66497856833785376934101131),(27,132503030603822),(29,69521167552029678780637231),(30,131957100495004),(31,11142914398240189014063),(32,126451018489903),(34,9187564032779745599534),(35,118209782104209),(36,9731956782),(39,9597706286),(42,10470162465),(43,9187564045425270448161),(44,127008627089440),(45,85769088106543),(46,4739425645037308030211781111363522038126698543),(48,11142315350214073131025),(57,132502560841774),(59,136345280888854),(63,1121528813870096564),(65,544757697290793402271590924428),(67,702623671457800225),(69,13577884581332817551407),(72,8486470661088258187311),(74,128653330079791),(76,968374534259236910),(78,58829173923866),(79,11142342386107636113425),(80,16644833312),(84,136349911810075),(85,1040445321497026592),(92,136904298438801),(94,1277979),(102,15033565217),(114,1121496923871535150),(117,100616522227758),(118,127005875298350),(120,127005875036275),(122,69521019978081487150800943),(124,85769088262191),(125,12986944724889436946449),(128,1925234),(129,129203757473838),(130,136349911769180),(133,9187564043225643221106),(135,136904298848413),(141,190222021771290),(143,129204093018158),(144,132505111232683),(145,933994),(148,8486470661086043594886),(150,9187564044872695849074),(151,1121528813870096557),(152,1121528813870252205),(153,14429692049),(154,131951059410991),(155,11142482000992471924750),(156,3288653839),(165,6510215200),(166,1058472921126330575),(172,98967925956654),(174,927794855726546961),(178,797231703320035375),(179,1085495068377948360),(180,1558308698827497498),(187,36272091640008663909163026),(189,119303521927200),(190,100617327632498),(191,428),(195,1121523862846480534),(197,114363102052491),(208,1585346241255710752),(211,824241204241522734),(212,487322569096890847406083955707374627250222),(219,15705333875),(220,12618090917005168861206),(221,16443531378),(225,14563418144),(227,1711558094985855091),(229,1548444),(230,579425459774610575093317304454),(233,69521167655616869062197363),(239,1540348728023121942),(240,1121514516997644435),(242,136905372737693),(243,1121523315238314134),(247,118211795902578),(253,117112149532786),(256,61151262878699353175269125449089949710),(257,72544183289032224123830319),(260,12282085511),(263,1121520016703504534),(264,32039633637626512138633226),(269,14026547232),(270,113811735683206),(271,126456119320623),(272,100616455118963),(273,596757829582516449792287637680),(274,1711429987989200925),(276,132506252402845),(277,9187564043225643245683),(279,1058441029919817774),(280,1121528813870309583),(286,1121523865061326963),(287,833263249386504239),(288,10067525766),(291,69519986811792372689428527),(293,9799065646),(295,131956429406240),(296,10067517486),(305,136904298848457),(306,968387731620257906),(310,63779258589244),(317,8265136755452319170704),(318,63228093325338),(320,1035928528602734689),(323,62129588371516),(324,1035925232282550319),(325,136905641074802),(327,1657386792259289136),(329,12282208401),(331,10335952942),(332,9187564043225643262066),(339,7859263338288086687922),(342,10537230382),(344,1053933582672838702),(345,8634112172071935148079),(347,126458200178759),(350,1504261104783187982),(353,58827899002906),(354,132506252378321),(357,968382781603332211),(368,136903762043084),(369,704545),(374,136354543091917),(375,12766119794734088814618),(377,416),(378,424),(380,15703859243),(385,10469777501),(393,101167351881842),(394,66528171671581),(396,14832705692),(397,432),(401,1008923428546789520),(402,963856088674467872),(405,1711558094985519133),(406,9187564043225978830963),(407,517970587902730319),(409,132505044328562),(416,9597673518),(419,824250001341431923),(421,1062978720112394410),(426,12618253053189897773135),(430,86321461862534),(437,58827899027503),(442,3947963563177964593166),(444,1228815),(448,8855486620552029077654),(450,508963937799495697),(459,12987624833858474352672),(471,12322933991431280402446),(479,66528171753532),(481,972895731307700371),(485,8338887703498350567538),(488,100616455217266),(494,15033663521),(496,4169428079254035374094),(497,123709018407069),(507,1585381974309789728),(518,208915330392093),(523,1917043),(533,123708951314577),(535,413),(539,15101141148),(546,3547451),(558,3547439),(559,136355079839911),(563,6510231626),(570,6510280736),(578,3481935),(579,3514703),(580,3514715),(583,3514711),(588,9187564043226247192749),(592,3514721),(593,15101239504),(595,828762946549137454),(598,1121528813870252208),(603,3416427),(607,1540297600732422166),(609,3481969),(620,1085491220020134095),(635,113259361722383),(681,3481959),(696,8486466158589753508040),(698,132506252411087),(702,3416379),(706,3481903),(708,1278013),(711,3416445),(714,9799065678),(722,8301989710653403234502),(725,15771295827),(729,131957301846188),(739,132505379938511),(749,13624287371),(770,9187564044875917402320),(775,136905372737756),(784,1085496168560730313),(800,1085496168627699915),(801,9187564044874642219212),(804,12282110087),(809,1121530463137489065),(829,172630506594333),(841,13893034119),(849,12282159242),(850,101167352037514),(851,1121528813870399654),(879,12282208403),(885,1121530463808970936),(892,136349911810141),(898,1630414672786972714),(904,10537279627),(910,132506252443793)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2399720,get4 s2399720 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2399720 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x600086930019 0x7e28d85250156 0xa1418a821d09f9 0x146401cc00101e2) (w 0x400f814d009b 0x132029c101001a 0x5e00081b7002e 0x10aa026c053082d)) (q (w 0xbe402e83a30e0a 0x17600a85210a3e 0x12f426d845d096e 0x10bc18d82f305ea) (w 0x13600f804d00a6 0xf8c2c4805b0a3d 0x14c02682670c42 0x149400f8001002a))) (q (q (w 0x33414983dc803f 0x14e349821c809b 0x16e349821d07b9 0x143c080803905c5) (w 0x9f201cc003003e 0x14c01c80a90df2 0xc287810105c6 0x143c00b8039803e)) (q (w 0x117425b805d0006 0xbcc17a84bd09b6 0xe402d842f0636 0x149400f80030a1e) (w 0x117c20b83d0802f 0x1442d281670012 0x6c31083390946 0xe400b82670aea)))) (q (q (q (w 0x7c287869300b6 0xb1a000c0030002 0x103c01981ef0332 0x5e32182e10516) (w 0x68200dc6410485 0x1a4c29080210096 0x5fc28d84890942 0xc101401f801a)) (q (w 0xb540ef4021802a 0xec0178519010a 0x1a4c28f851b007e 0xc6c22e817f091e) (w 0x7e00f8021002a 0x402010c29309f9 0x84045401f803e 0x54290851f044a))) (q (q (w 0x146c21784bd09b6 0x7e02c801f001a 0x25c07a81c3058d 0x1a4c00f80150462) (w 0x842010c001001a 0x119c05682d1059e 0xc0413e84750296 0x8b401085190b56)) (q (w 0x8628d8101070e 0x9840c5402f882e 0x25c1328009002e 0x86c01540178d26) (w 0xccc01080170012 0x40068693005e 0x1a4c00a8029003e 0xd2014c02f001a))))) (q (q (q (q (w 0x35c33d84fd0162 0x129432982ab088a 0xfdc1458299055e 0x242ca801b0b8e) (w 0x1a4c00a822d0a3e 0xbc096807f06ee 0x8c428c800d0042 0x6e000801f0052)) (q (w 0x2bc28f867b09f9 0xabc2528081088a 0x171c1fb81fb0532 0x5f40d780d70262) (w 0x146400d808d0626 0xbc09680290462 0x4006801f002a 0xcaa00dc51b0042))) (q (q (w 0x136c0bf84450912 0x43c217831b09fa 0x8600d8001003f 0x2940bb40298202) (w 0xa1c161836b0542 0x43c27e858904da 0x5400185210a3e 0xa400d800107fa)) (q (w 0x102435240298042 0x88c32084d90512 0x5c2b8802b039a 0x3434981010666) (w 0x5401482670042 0x1a9a00bc0010036 0x59437580ff0376 0x42c0b3871d047e)))) (q (q (q (w 0xddc24c84ad0042 0x5c131802904ce 0x5e00080150036 0x6e026801f0201) (w 0x148428f810f010d 0xc287804d0036 0x5600a8001002e 0x183c17586050399)) (q (w 0x5402b82670aea 0x142878693009a 0x60018001002e 0x3b40e94015849e) (w 0x404c8097068e 0xd040d6800e802f 0x3e00484a701d6 0xa4c09a84f706e9))) (q (q (w 0x143c000851701f2 0x4e41ad401b8006 0xf8425e8553051e 0x10bc17a836f04a6) (w 0x147429284f1056e 0x7e28c80010a2e 0x428e81a90a49 0xbd42a9800d012e)) (q (w 0x7c1aa82508043 0x123c00085170a3a 0xf82014c51902fe 0x84014402b86f2) (w 0xbe16b832e8043 0x145a010c0210a41 0x1464019c0010372 0x123c1288085012e)))))) (q (q (q (q (q (w 0xe0411e403582fe 0xb9400b80970786 0x214015403981ca 0x428b803309e2) (w 0xce04981a68057 0xee36f82ad0011 0xd401c802b0a31 0x840bf848f001a)) (q (w 0x86290851d002a 0xab412582090011 0xf401ac6df0057 0x8400681010002) (w 0x19c00580068043 0xa5c012802d086e 0xeba003c159009e 0x13dc1c2813706a6))) (q (q (w 0x21403b400b89e2 0x146415b8043018a 0x192410f80470012 0x14941b7838509e2) (w 0x429085170a3a 0x74c00c8346805b 0x404b80910596 0x3401680208033)) (q (w 0x10419581228073 0x1224000851709fa 0xbcc2c7857d02fe 0xe401080150172) (w 0x145c005851c8073 0xe4005c0010a42 0x8417a8585090a 0xe600680310043)))) (q (q (q (w 0xfe07682210075 0x13f2020c0310019 0x14941498043881a 0x13c427b8200808f) (w 0x11c027c1350097 0x121c28b8021001a 0xbd42c284c302fe 0x401c82f30b1e)) (q (w 0xa4c080809480a3 0x13c404f812280a7 0xbd42c2805100a6 0x428b8039001a) (w 0x2e40e340518a42 0x8400a804f00af 0x130c0bf8489090e 0x163c2be82f50b0a))) (q (q (w 0x145c01c805105e6 0x2e407c40218002 0x40428f809f09e2 0x161400a85170042) (w 0x401c805105ea 0x94c00d40158a42 0x428b84f10a3e 0x4632480108037)) (q (w 0x143c00880cd0029 0x74400e40118006 0x941a583b70b66 0x8bc35185db023e) (w 0x12414b82510c92 0x540028028803b 0x66c15383ca8043 0x1c21b82b103ae))))) (q (q (q (q (w 0x72c0de816d05da 0x84179857d0b12 0x741a480350012 0xa5c024808d0146) (w 0x1924008800504a2 0x1e00180150a1e 0x1c001802d0a1d 0x1c002801e800f)) (q (w 0x1b7c1ae4005802a 0x1a8c08182b0800f 0x94414b80ed0092 0xbcc2c780468023) (w 0x145a00ec0030a1e 0x46008800100a6 0xc2878005003a 0x40258516803b))) (q (q (w 0xbd42618585090a 0x14018801f826a 0x1600e80030a1e 0x148200dc1010035) (w 0x1342874005800a 0x163c02b401d8006 0x5fc17984890afa 0x40401e4021803a)) (q (w 0x7400080b90042 0x3a010c015000a 0xc28786df055a 0x1614010800a801f) (w 0x1400782f5090a 0x148400f803e800b 0x14001850f0042 0x1400d802a800b)))) (q (q (q (w 0xc28785210dbe 0x5401080550042 0x127c1cb851a800b 0x3e217800b8002) (w 0x3429286490501 0xaca007c51b001e 0xc0c08240158002 0x3c4003801b8a36)) (q (w 0x10bc005800f001a 0x136c01a8042800f 0x2e292800d085e 0x428b802f0a39) (w 0x3400c8519003f 0x21425f400b8016 0x146400480b10182 0x123c00282290dbe))) (q (q (w 0x3400580f102fe 0x10bc26d8043000e 0x3c412040078a4a 0x123c25f801f010a) (w 0x1b7c171852502fe 0x2e00180070a1e 0x16241df401b8036 0x154002871d05fa)) (q (w 0x149400d800b000e 0x34019803a800f 0x146c07d84f08017 0x20a00dc0010a2e) (w 0x4c4097832304f6 0x31c0c3802301ae 0x2c41bb81e701d2 0x25c0048247068e))))))) (q (q (q (q (w 0x436f80050266 0x10bc24f801a803f 0x24388801b8a32 0x79400e801f0dbe) (w 0x2c0068007000a 0x192400c801a8013 0x2c006800901e2 0x1c00281e5003a)) (q (w 0x25c09480168013 0x145a005c0330002 0xdc090401b8002 0xc94013824900e6) (w 0x146419380050002 0xc9c00e800b0036 0x2e28d8009001a 0xf0c06b82c50089))) (q (q (w 0x1400b82e503c2 0x5e003800d01ca 0x6e27e80bd02d1 0x5fc24485190012) (w 0x1462005c00b002e 0x5fc24480178036 0x2e020800a8037 0x5fc2448019002d)) (q (w 0x2e006800b0012 0x2f4181817b05dd 0x25c0bf84890a36 0x8aa00bc009001a) (w 0x25c00b820f05ca 0x2c00680050036 0x59a00bc0070012 0x74307832d0632)))) (q (q (q (w 0x240058377002e 0x52003c005000e 0x40401a82930026 0x1c0008005001e) (w 0x27428f4009801a 0x428b84fd017a 0x1c004800b8202 0xf8c12482bc8013)) (q (w 0x13dc0bf80f9090e 0x145c00880410a3e 0x3408086210002 0x1c00480050142) (w 0x117403082bc8013 0x13dc0bf831b090e 0x428b851f09e2 0x143c08080350526))) (q (q (w 0xe00380030012 0xc004c0070015 0x46c14980bc8007 0x5fc0ae848909e2) (w 0x40428f820d0602 0x428b8007001a 0x22000c01d0a36 0x14001800103ca)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h29 h31 h32 h55 h59 h61 h62 h76 h79 h80 h95 h96 h97 h109 h125 h126 h128
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R (R (R Z3925 u32 32) u76 76) u96 96)
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u45 := (R (R (R Z4069 u32 32) u96 96) u109 109)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2399720 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u98 Z1836 98),(R Z3093 u59 59),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z455,(R u45 Z2065 45),Z3682,Z455⟩,⟨(R u82 Z998 82),(R u62 (R u45 Z2332 45) 62),Z3950,(R u82 Z998 82)⟩,⟨(R (R Z1286 u81 81) u93 93),(R Z2696 u114 114),(R (R Z1286 u81 81) u93 93),(R (R Z1286 u81 81) u93 93)⟩⟩,⟨⟨(R u1 Z207 1),(R u98 Z1936 98),(R u62 (R Z3199 u61 61) 62),(R u1 Z207 1)⟩,⟨(R u12 Z575 12),(R u34 Z2134 34),Z3762,(R u12 Z575 12)⟩,⟨(R (R Z1071 u81 81) u93 93),(R u63 (R u45 Z2394 45) 63),(R (R Z4075 u32 32) u96 96),(R (R Z1071 u81 81) u93 93)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2753,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z319,(R Z2006 u111 111),Z3335,Z319⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z2211,Z3828,(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2499,(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,⟨(R (R (R u29 Z1473 29) u31 31) u61 61),(R Z2884 u55 55),(R (R (R u29 Z1473 29) u31 31) u61 61),(R (R (R u29 Z1473 29) u31 31) u61 61)⟩⟩,⟨⟨Z362,Z2040,Z3572,Z362⟩,⟨Z935,Z2252,Z3880,Z935⟩,⟨Z1218,Z2630,Z1218,Z1218⟩,⟨Z1764,(R u125 Z2955 125),Z1764,Z1764⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u45 Z1854 45),Z3117,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z528,(R Z2088 u33 33),Z3697,Z528⟩,⟨(R u82 Z1008 82),(R u62 Z2343 62),Z3959,(R u82 Z1008 82)⟩,⟨(R u82 Z1329 82),Z2707,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1943 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u65 Z232 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R u98 Z2152 98),Z3773,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1100,Z2450,Z4110,Z1100⟩,⟨Z1403,(R u62 Z2762 62),Z1403,Z1403⟩⟩,⟨⟨(R u79 Z334 79),Z2011,Z3458,(R u79 Z334 79)⟩,⟨(R u12 Z788 12),(R (R Z2221 u111 111) u123 123),Z3835,(R u12 Z788 12)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R (R Z1548 u93 93) u96 96) u126 126),(R (R Z2907 u119 119) u128 128),(R (R (R Z1548 u93 93) u96 96) u126 126),(R (R (R Z1548 u93 93) u96 96) u126 126)⟩⟩,⟨⟨(R Z401 u80 80),Z2046,Z3579,(R Z401 u80 80)⟩,⟨Z952,Z2261,Z3884,Z952⟩,⟨(R Z1233 u96 96),(R (R Z2645 u119 119) u123 123),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z1789,(R u62 Z2966 62),Z1789,Z1789⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1875 u33 33),(R Z3121 u123 123),(R u65 Z126 65)⟩,⟨Z554,Z2106,Z3733,Z554⟩,⟨Z1023,Z2370,Z4044,Z1023⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z2724 u55 55) u61 61),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1982 u55 55),(R u63 Z3269 63),(R u65 Z239 65)⟩,⟨(R u79 Z646 79),(R u98 Z2160 98),Z3789,(R u79 Z646 79)⟩,⟨(R u82 Z1115 82),Z2460,Z4139,(R u82 Z1115 82)⟩,⟨(R (R Z1441 u76 76) u96 96),Z2783,(R (R Z1441 u76 76) u96 96),(R (R Z1441 u76 76) u96 96)⟩⟩,⟨⟨(R u79 Z341 79),Z2020,Z3496,(R u79 Z341 79)⟩,⟨(R u82 Z906 82),Z2228,Z3849,(R u82 Z906 82)⟩,⟨Z1182,Z2598,Z1182,Z1182⟩,⟨(R u98 Z1735 98),Z2912,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u1 Z424 1),Z2053,Z3596,(R u1 Z424 1)⟩,⟨Z963,(R u45 Z2277 45),(R (R Z3903 u32 32) u96 96),Z963⟩,⟨(R u29 Z1242 29),Z2653,(R u29 Z1242 29),(R u29 Z1242 29)⟩,⟨(R Z1795 u97 97),(R Z2989 u50 50),(R Z1795 u97 97),(R Z1795 u97 97)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z1900 u97 97) u109 109),(R u62 Z3194 62),(R u65 Z130 65)⟩,⟨Z558,(R (R Z2116 u97 97) u109 109),Z3739,Z558⟩,⟨(R u29 Z1038 29),(R (R Z2380 u109 109) u126 126),(R (R Z4068 u32 32) u96 96),(R u29 Z1038 29)⟩,⟨Z1370,(R u125 Z2735 125),Z1370,Z1370⟩⟩,⟨⟨Z300,Z1988,Z3325,Z300⟩,⟨(R Z719 u80 80),(R Z2195 u59 59),Z3806,(R Z719 u80 80)⟩,⟨Z1135,(R (R (R Z2485 u80 80) u111 111) u128 128),Z4163,Z1135⟩,⟨(R u29 Z1455 29),Z2859,(R u29 Z1455 29),(R u29 Z1455 29)⟩⟩,⟨⟨Z345,Z2028,Z3540,Z345⟩,⟨Z917,Z2235,Z3866,Z917⟩,⟨Z1211,(R (R Z2616 u55 55) u59 59),Z1211,Z1211⟩,⟨Z1746,(R (R Z2935 u59 59) u61 61),Z1746,Z1746⟩⟩,⟨⟨(R u65 Z447 65),Z2057,Z3639,(R u65 Z447 65)⟩,⟨(R Z969 u81 81),(R (R u45 Z2300 45) u61 61),Z3916,(R Z969 u81 81)⟩,⟨Z1264,Z2679,Z1264,Z1264⟩,⟨(R u34 Z1811 34),(R (R Z3016 u114 114) u126 126),(R u34 Z1811 34),(R u34 Z1811 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1837 98),(R Z3094 u59 59),(R u65 Z24 65)⟩,⟨(R (R Z509 u66 66) u76 76),(R u45 Z2070 45),Z3683,(R (R Z509 u66 66) u76 76)⟩,⟨(R u82 Z999 82),(R u45 Z2333 45),Z3952,(R u82 Z999 82)⟩,⟨(R u18 Z1297 18),(R Z2697 u114 114),(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨(R u65 Z221 65),(R u98 Z1937 98),(R u62 (R Z3200 u61 61) 62),(R u65 Z221 65)⟩,⟨Z618,(R u98 Z2145 98),Z3763,Z618⟩,⟨(R (R Z1074 u81 81) u93 93),(R u63 (R u45 Z2396 45) 63),(R (R Z4076 u32 32) u96 96),(R (R Z1074 u81 81) u93 93)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u62 Z2755 62),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z2008 u111 111) u119 119),Z3337,(R u79 Z328 79)⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R (R Z2217 u111 111) u123 123),Z3829,(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨Z1161,(R (R (R Z2511 u17 17) u33 33) u50 50),Z1161,Z1161⟩,⟨(R u62 (R u29 Z1507 29) 62),Z2897,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩⟩,⟨⟨Z363,Z2042,Z3574,Z363⟩,⟨Z936,Z2254,Z3881,Z936⟩,⟨Z1224,Z2636,Z1224,Z1224⟩,⟨Z1766,(R u125 Z2957 125),Z1766,Z1766⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u45 Z1860 45),(R (R Z3118 u123 123) u128 128),(R u65 Z117 65)⟩,⟨Z532,Z2093,Z3718,Z532⟩,⟨(R u82 Z1009 82),(R u62 Z2345 62),(R (R Z4019 u32 32) u96 96),(R u82 Z1009 82)⟩,⟨(R u82 Z1331 82),Z2710,(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1948 98),(R u63 (R u62 Z3265 62) 63),(R u65 Z233 65)⟩,⟨(R u45 (R u29 Z637 29) 45),(R u98 Z2154 98),Z3774,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u82 Z1103 82),Z2456,Z4112,(R u82 Z1103 82)⟩,⟨(R u12 Z1404 12),(R u62 Z2767 62),(R u12 Z1404 12),(R u12 Z1404 12)⟩⟩,⟨⟨(R u79 Z335 79),Z2013,Z3488,(R u79 Z335 79)⟩,⟨(R u12 Z790 12),(R (R Z2222 u111 111) u123 123),Z3837,(R u12 Z790 12)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R (R (R Z1549 u93 93) u96 96) u126 126),(R Z2908 u119 119),(R (R (R Z1549 u93 93) u96 96) u126 126),(R (R (R Z1549 u93 93) u96 96) u126 126)⟩⟩,⟨⟨(R Z403 u80 80),Z2047,Z3589,(R Z403 u80 80)⟩,⟨Z960,Z2266,Z3885,Z960⟩,⟨(R Z1234 u96 96),(R (R Z2646 u119 119) u123 123),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z1790,Z2969,Z1790,Z1790⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1881,(R (R Z3122 u123 123) u128 128),(R u65 Z127 65)⟩,⟨(R u79 Z555 79),(R (R Z2111 u97 97) u109 109),Z3735,(R u79 Z555 79)⟩,⟨(R u29 Z1025 29),(R (R Z2376 u109 109) u126 126),Z4045,(R u29 Z1025 29)⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z2726 u55 55) u61 61),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z277,(R Z1983 u55 55),(R u63 Z3270 63),Z277⟩,⟨(R (R Z669 u93 93) u109 109),(R u98 Z2161 98),Z3791,(R (R Z669 u93 93) u109 109)⟩,⟨(R u82 Z1120 82),Z2472,Z4153,(R u82 Z1120 82)⟩,⟨(R (R Z1443 u76 76) u96 96),Z2795,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩⟩,⟨⟨Z342,Z2021,Z3531,Z342⟩,⟨(R u82 Z907 82),Z2229,Z3858,(R u82 Z907 82)⟩,⟨Z1186,Z2604,Z1186,Z1186⟩,⟨(R u98 Z1736 98),Z2922,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u65 Z434 65),Z2054,Z3613,(R u65 Z434 65)⟩,⟨(R Z964 u81 81),(R u45 Z2283 45),Z3906,(R Z964 u81 81)⟩,⟨(R u29 Z1247 29),Z2665,(R u29 Z1247 29),(R u29 Z1247 29)⟩,⟨(R Z1796 u97 97),Z2994,(R Z1796 u97 97),(R Z1796 u97 97)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),(R (R Z1903 u97 97) u109 109),(R u62 Z3196 62),(R (R Z189 u66 66) u76 76)⟩,⟨(R Z562 u76 76),Z2117,Z3741,(R Z562 u76 76)⟩,⟨Z1052,(R u63 (R u45 Z2385 45) 63),(R (R Z4070 u32 32) u96 96),Z1052⟩,⟨Z1375,(R u125 Z2744 125),Z1375,Z1375⟩⟩,⟨⟨Z306,Z1991,Z3327,Z306⟩,⟨(R Z721 u80 80),(R Z2196 u59 59),Z3823,(R Z721 u80 80)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R (R Z2486 u80 80) u111 111) u128 128),(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨(R (R (R u29 Z1469 29) u31 31) u61 61),(R Z2880 u55 55),(R (R (R u29 Z1469 29) u31 31) u61 61),(R (R (R u29 Z1469 29) u31 31) u61 61)⟩⟩,⟨⟨(R u79 Z346 79),Z2030,Z3542,(R u79 Z346 79)⟩,⟨Z922,Z2240,Z3873,Z922⟩,⟨Z1212,(R (R Z2619 u55 55) u59 59),Z1212,Z1212⟩,⟨Z1751,(R (R Z2938 u59 59) u61 61),Z1751,Z1751⟩⟩,⟨⟨(R u65 Z449 65),Z2059,Z3641,(R u65 Z449 65)⟩,⟨(R u18 Z983 18),(R (R u45 Z2302 45) u61 61),Z3944,(R u18 Z983 18)⟩,⟨Z1265,Z2682,Z1265,Z1265⟩,⟨(R u98 Z1826 98),(R (R Z3017 u114 114) u126 126),(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1839 98),(R Z3096 u59 59),(R u65 Z25 65)⟩,⟨Z512,(R u45 Z2076 45),Z3684,Z512⟩,⟨(R u82 Z1000 82),(R u62 (R u45 Z2339 45) 62),Z3956,(R u82 Z1000 82)⟩,⟨(R u82 Z1316 82),(R Z2699 u114 114),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z225 65),(R u98 Z1938 98),(R u62 (R Z3201 u61 61) 62),(R u65 Z225 65)⟩,⟨(R u29 Z624 29),(R u98 Z2148 98),Z3764,(R u29 Z624 29)⟩,⟨(R u18 Z1087 18),(R u63 Z2399 63),(R (R Z4077 u32 32) u96 96),(R u18 Z1087 18)⟩,⟨Z1394,Z2756,Z1394,Z1394⟩⟩,⟨⟨Z329,(R (R Z2009 u111 111) u119 119),Z3339,Z329⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R Z2218 u111 111),Z3830,(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨Z1167,(R (R (R Z2512 u17 17) u33 33) u50 50),Z1167,Z1167⟩,⟨(R u62 (R u29 Z1509 29) 62),Z2904,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩⟩,⟨⟨Z373,Z2043,Z3575,Z373⟩,⟨Z948,Z2255,Z3882,Z948⟩,⟨(R Z1229 u96 96),(R (R Z2641 u119 119) u123 123),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z1777,(R Z2962 u123 123),Z1777,Z1777⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u45 Z1866 45),(R (R Z3119 u123 123) u128 128),(R u65 Z118 65)⟩,⟨(R u79 Z550 79),Z2094,Z3719,(R u79 Z550 79)⟩,⟨(R u82 Z1011 82),(R u62 Z2348 62),Z4032,(R u82 Z1011 82)⟩,⟨Z1337,(R (R Z2721 u55 55) u61 61),Z1337,Z1337⟩⟩,⟨⟨(R u65 Z237 65),Z1958,(R u63 (R u62 Z3266 62) 63),(R u65 Z237 65)⟩,⟨(R u45 (R u29 Z638 29) 45),(R u98 Z2157 98),Z3784,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u82 Z1109 82),Z2458,Z4115,(R u82 Z1109 82)⟩,⟨Z1424,(R u62 Z2768 62),Z1424,Z1424⟩⟩,⟨⟨Z336,Z2016,Z3493,Z336⟩,⟨(R u12 Z795 12),Z2223,Z3847,(R u12 Z795 12)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R (R (R Z1550 u93 93) u96 96) u126 126),(R (R Z2909 u119 119) u128 128),(R (R (R Z1550 u93 93) u96 96) u126 126),(R (R (R Z1550 u93 93) u96 96) u126 126)⟩⟩,⟨⟨(R Z404 u80 80),Z2051,Z3591,(R Z404 u80 80)⟩,⟨Z961,(R Z2273 u76 76),Z3886,Z961⟩,⟨Z1235,Z2647,Z1235,Z1235⟩,⟨Z1791,(R u62 Z2977 62),Z1791,Z1791⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1882,(R u127 (R u125 Z3161 125) 127),(R u65 Z128 65)⟩,⟨(R u79 Z556 79),(R (R Z2112 u97 97) u109 109),Z3737,(R u79 Z556 79)⟩,⟨(R u29 Z1032 29),(R (R Z2378 u109 109) u126 126),Z4046,(R u29 Z1032 29)⟩,⟨(R (R Z1366 u31 31) u59 59),(R u125 Z2731 125),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z281,(R Z1984 u55 55),(R u63 Z3272 63),Z281⟩,⟨Z675,(R Z2191 u59 59),Z3800,Z675⟩,⟨Z1126,(R (R Z2482 u111 111) u128 128),Z4155,Z1126⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R Z2804 u114 114) u126 126),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩⟩,⟨⟨(R u79 Z343 79),Z2025,Z3536,(R u79 Z343 79)⟩,⟨(R u82 Z910 82),(R u12 Z2230 12),Z3860,(R u82 Z910 82)⟩,⟨Z1189,Z2610,Z1189,Z1189⟩,⟨(R u98 Z1739 98),(R (R Z2933 u59 59) u61 61),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R u65 Z443 65),Z2055,Z3620,(R u65 Z443 65)⟩,⟨(R Z966 u81 81),(R (R u45 Z2297 45) u61 61),Z3909,(R Z966 u81 81)⟩,⟨(R u29 Z1248 29),(R Z2670 u50 50),(R u29 Z1248 29),(R u29 Z1248 29)⟩,⟨(R u34 Z1800 34),Z2995,(R u34 Z1800 34),(R u34 Z1800 34)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),(R u34 Z1906 34),(R u62 Z3197 62),(R (R Z191 u66 66) u76 76)⟩,⟨(R u12 Z569 12),(R u34 Z2125 34),Z3756,(R u12 Z569 12)⟩,⟨Z1053,(R u63 Z2388 63),(R (R Z4073 u32 32) u96 96),Z1053⟩,⟨(R (R Z1389 u95 95) u123 123),(R u125 Z2746 125),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z310,Z1997,Z3328,Z310⟩,⟨Z722,Z2200,Z3826,Z722⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2487 u80 80) u128 128),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨(R (R (R u29 Z1470 29) u31 31) u61 61),(R Z2881 u55 55),(R (R (R u29 Z1470 29) u31 31) u61 61),(R (R (R u29 Z1470 29) u31 31) u61 61)⟩⟩,⟨⟨Z357,Z2031,Z3543,Z357⟩,⟨Z924,(R u12 Z2242 12),Z3874,Z924⟩,⟨Z1214,(R (R Z2620 u55 55) u59 59),Z1214,Z1214⟩,⟨Z1754,(R u125 Z2943 125),Z1754,Z1754⟩⟩,⟨⟨(R u65 Z450 65),Z2060,Z3661,(R u65 Z450 65)⟩,⟨(R u18 Z985 18),Z2329,(R (R Z3946 u32 32) u96 96),(R u18 Z985 18)⟩,⟨Z1277,Z2690,Z1277,Z1277⟩,⟨(R u98 Z1827 98),Z3071,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1852,Z3113,(R u65 Z28 65)⟩,⟨(R u12 Z522 12),(R u45 Z2077 45),Z3686,(R u12 Z522 12)⟩,⟨(R u82 Z1007 82),(R u62 Z2341 62),Z3957,(R u82 Z1007 82)⟩,⟨(R u82 Z1323 82),Z2700,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1942 98),(R u63 Z3235 63),(R u65 Z231 65)⟩,⟨(R u29 Z626 29),(R u98 Z2151 98),Z3771,(R u29 Z626 29)⟩,⟨(R u18 Z1089 18),Z2435,Z4109,(R u18 Z1089 18)⟩,⟨Z1398,(R u62 Z2761 62),Z1398,Z1398⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z2010 u111 111) u119 119),Z3341,(R u79 Z331 79)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R (R Z2219 u111 111) u123 123),Z3833,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R Z1176 u95 95),Z2525,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z2906 u119 119) u128 128),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩⟩,⟨⟨(R Z400 u80 80),Z2045,Z3577,(R Z400 u80 80)⟩,⟨Z950,Z2257,Z3883,Z950⟩,⟨(R Z1232 u96 96),(R (R Z2642 u119 119) u123 123),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z1780,Z2965,Z1780,Z1780⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u45 Z1867 45),(R (R Z3120 u123 123) u128 128),(R u65 Z125 65)⟩,⟨(R u79 Z551 79),Z2100,Z3722,(R u79 Z551 79)⟩,⟨Z1021,Z2368,(R (R Z4035 u32 32) u96 96),Z1021⟩,⟨Z1341,(R (R Z2722 u55 55) u61 61),Z1341,Z1341⟩⟩,⟨⟨(R u65 Z238 65),(R Z1979 u55 55),(R u63 (R u62 Z3267 62) 63),(R u65 Z238 65)⟩,⟨(R u79 Z645 79),(R u98 Z2158 98),Z3787,(R u79 Z645 79)⟩,⟨(R u82 Z1113 82),Z2459,Z4122,(R u82 Z1113 82)⟩,⟨Z1429,Z2782,Z1429,Z1429⟩⟩,⟨⟨(R u79 Z340 79),Z2019,Z3495,(R u79 Z340 79)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2224,Z3848,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2594,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2910 u119 119) u128 128),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨Z406,Z2052,Z3595,Z406⟩,⟨Z962,(R Z2275 u76 76),Z3896,Z962⟩,⟨(R u29 Z1236 29),Z2652,(R u29 Z1236 29),(R u29 Z1236 29)⟩,⟨(R Z1794 u97 97),(R u62 Z2978 62),(R Z1794 u97 97),(R Z1794 u97 97)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1894,(R (R u125 (R (R Z3175 u93 93) u109 109) 125) u126 126),(R u65 Z129 65)⟩,⟨(R u79 Z557 79),(R (R Z2115 u97 97) u109 109),Z3738,(R u79 Z557 79)⟩,⟨(R u29 Z1037 29),(R (R Z2379 u109 109) u126 126),(R (R Z4067 u32 32) u96 96),(R u29 Z1037 29)⟩,⟨(R (R Z1367 u31 31) u59 59),Z2733,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨Z282,Z1985,Z3317,Z282⟩,⟨Z694,(R Z2193 u59 59),Z3803,Z694⟩,⟨Z1129,(R (R (R Z2484 u80 80) u111 111) u128 128),Z4160,Z1129⟩,⟨(R (R Z1446 u76 76) u96 96),(R (R Z2805 u114 114) u126 126),(R (R Z1446 u76 76) u96 96),(R (R Z1446 u76 76) u96 96)⟩⟩,⟨⟨(R u79 Z344 79),Z2027,Z3539,(R u79 Z344 79)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u12 Z2233 12),Z3861,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1192,(R (R Z2615 u55 55) u59 59),Z1192,Z1192⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2934 u59 59) u61 61),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨(R u65 Z446 65),Z2056,Z3632,(R u65 Z446 65)⟩,⟨(R Z967 u81 81),(R (R u45 Z2299 45) u61 61),Z3914,(R Z967 u81 81)⟩,⟨(R Z1259 u17 17),Z2678,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u34 Z1802 34),Z3001,(R u34 Z1802 34),(R u34 Z1802 34)⟩⟩⟩,⟨⟨⟨Z194,(R u98 Z1932 98),(R u62 (R Z3198 u61 61) 62),Z194⟩,⟨(R u12 Z572 12),(R u34 Z2131 34),Z3758,(R u12 Z572 12)⟩,⟨Z1065,(R u63 Z2390 63),(R (R Z4074 u32 32) u96 96),Z1065⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z2749 u119 119),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z316,(R (R Z2005 u111 111) u119 119),Z3333,Z316⟩,⟨(R u79 Z761 79),Z2205,Z3827,(R u79 Z761 79)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2488,(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨(R (R (R u29 Z1471 29) u31 31) u61 61),(R Z2883 u55 55),(R (R (R u29 Z1471 29) u31 31) u61 61),(R (R (R u29 Z1471 29) u31 31) u61 61)⟩⟩,⟨⟨Z361,Z2039,Z3561,Z361⟩,⟨Z934,Z2250,Z3875,Z934⟩,⟨Z1215,Z2623,Z1215,Z1215⟩,⟨Z1763,(R u125 Z2944 125),Z1763,Z1763⟩⟩,⟨⟨(R u65 Z452 65),Z2064,Z3680,(R u65 Z452 65)⟩,⟨(R u82 Z997 82),(R u45 Z2331 45),Z3949,(R u82 Z997 82)⟩,⟨(R (R Z1282 u81 81) u93 93),Z2691,(R (R Z1282 u81 81) u93 93),(R (R Z1282 u81 81) u93 93)⟩,⟨(R u98 Z1828 98),(R Z3092 u59 59),(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
