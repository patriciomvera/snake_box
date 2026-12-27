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
private def s2261234 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16643981379) (lf 90119) (lf 90119)) (lf 96218677297294) (lf 12617996332616565440534) (lf 3482023)) (node (lf 43431850270727) (lf 12416639157) (lf 121510263619740) (lf 3293509)) (node (lf 963870385950048390) (lf 14564270279) (lf 132506789404873) (lf 3375481)) (node (lf 56628540153895) (lf 53331750412305) (lf 16309313747) (lf 123155772080156))) (node (node (node (lf 79187223900077411688054791) (lf 128657222615126) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 7717969971) (lf 53332287348761) (lf 3408153)) (node (lf 13892968591) (lf 499765) (lf 123709823844560) (lf 3408215)) (node (lf 10537361547) (lf 129206509478091) (lf 1630361895557480490) (lf 3383707)) (node (lf 8486322021408760414342) (lf 123709085556881) (lf 136905641074869) (lf 737315))) (node (node (node (lf 1138699) (lf 131956428636256) (lf 1138699) (lf 1138699)) (lf 12416622771) (lf 136904298930389) (lf 3211559)) (node (lf 10403094675) (lf 1745097) (lf 958565) (lf 3490145)) (node (lf 1228942) (lf 14832771277) (lf 62129722466349) (lf 9664503824)) (node (lf 3154468875) (lf 102158438020455122562727954) (lf 136904768684216) (lf 11677491246))) (node (node (node (lf 13624500363) (lf 136354877866086) (lf 13624500363) (lf 13624500363)) (lf 101717107957911) (lf 53332555817037) (lf 3408183)) (node (lf 1237015) (lf 113812943986823) (lf 127558852821190) (lf 3375473)) (node (lf 368681) (lf 114912858300615) (lf 16175145169) (lf 15033171992)) (node (lf 11068532865973856059404) (lf 14295916693) (lf 1056863) (lf 123157516910646)))) (node (node (node (node (lf 1138823) (lf 13825253454) (lf 1138823) (lf 1138823)) (lf 1974447) (lf 118211661586583) (lf 3424519)) (node (lf 9961593089371192508422) (lf 16711622837) (lf 6376087639) (lf 3162443)) (node (lf 48932092911641) (lf 15638077641) (lf 136905372803241) (lf 3473785)) (node (lf 56628540137479) (lf 62128917192777) (lf 1099011914909499570) (lf 128653330300956))) (node (node (node (lf 11208351879) (lf 15033172058) (lf 11208351879) (lf 11208351879)) (lf 133602945179827) (lf 53332287332377) (lf 3375389)) (node (lf 44532435656719) (lf 4094009373) (lf 1859683) (lf 3539287)) (node (lf 85837127663781805736280084) (lf 128656552321162) (lf 15772442795) (lf 3506559)) (node (lf 7046897705) (lf 8265082710607389065360) (lf 66528306077785) (lf 1335397))) (node (node (node (lf 5033287691) (lf 15436914790) (lf 5033287691) (lf 5033287691)) (lf 12416622741) (lf 1117015867454554312) (lf 3375405)) (node (lf 12013723795) (lf 1876181) (lf 2007269) (lf 3260771)) (node (lf 53328528777233) (lf 14832738445) (lf 132507057627309) (lf 131951059927056)) (node (lf 90068884478223274941366282) (lf 117661972979858) (lf 8658002013) (lf 123156980039726))) (node (node (node (lf 9887797121271134814221) (lf 133057014022256) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 101167352135830) (lf 6241869901) (lf 3522871)) (node (lf 47830433718279) (lf 118211393151111) (lf 127558852591782) (lf 3482023)) (node (lf 1417379) (lf 114363102478534) (lf 64329148555315) (lf 15704342552)) (node (lf 1417357) (lf 16443482325) (lf 1056865) (lf 128655075131446)))) (node (node (node (node (lf 1335435) (lf 131955220676686) (lf 1335435) (lf 1335435)) (lf 1384593) (lf 118761685827734) (lf 3326221)) (node (lf 11745239183) (lf 4094058523) (lf 53332555800657) (lf 3440975)) (node (lf 1269787) (lf 1663051) (lf 9150666052578913616040) (lf 3219847)) (node (lf 100616656707719) (lf 132505178595533) (lf 66528306159669) (lf 11677319203))) (node (node (node (lf 13356032135) (lf 15704342618) (lf 13356032135) (lf 13356032135)) (lf 1482805) (lf 66526963769369) (lf 3178785)) (node (lf 14026940559) (lf 1548473) (lf 106994141370980030466244642) (lf 3440987)) (node (lf 990878240020267148) (lf 7315497035) (lf 1941613) (lf 10939924496)) (node (lf 1515689) (lf 50033618231379) (lf 13872528070710125068344) (lf 15704342563))) (node (node (node (lf 80396297311661228071944203) (lf 16108003440) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 9002857885867424759956) (lf 51133398278171) (lf 3440943)) (node (lf 14161436819) (lf 56630151028807) (lf 1612345848116297798) (lf 3457383)) (node (lf 319523) (lf 44535523139655) (lf 62129722695761) (lf 286744)) (node (lf 1053937981860438178) (lf 5973385299) (lf 7852630109) (lf 128654538260526))) (node (node (lf 112710479093899) (lf 31339772813337) (lf 6510321693) (lf 3391803)) (node (lf 10256777027746147745798) (lf 1035941177416278150) (lf 62129454243913) (lf 3391859)) (node (lf 1876137) (lf 113813011087502) (lf 1666395641519685682) (lf 10469269532)) (node (lf 25841409253391) (lf 52232775721043) (lf 3162371) (lf 13825065027)))) (node (node (node (node (lf 1543626759) (lf 123159664394326) (lf 1543626759) (lf 1543626759)) (lf 1466419) (lf 66526426882133) (lf 3227925)) (node (lf 113811198697611) (lf 172627352502298) (lf 106390194929471084095537184) (lf 3162451)) (node (lf 6107144219) (lf 50033081278475) (lf 59930564976683) (lf 3441021)) (node (lf 127005338427527) (lf 132506252353743) (lf 8121131061) (lf 13825064995))) (node (node (node (lf 40133852274697) (lf 15033213024) (lf 40133852274697) (lf 40133852274697)) (lf 4094107701) (lf 136903762043093) (lf 3227941)) (node (lf 3422773267) (lf 680003) (lf 1089999767986790562) (lf 3318163)) (node (lf 10403111055) (lf 14027432139) (lf 7315742797) (lf 113259361976336)) (node (lf 1400875) (lf 63227757748243) (lf 136904835801273) (lf 16241279011))) (node (node (node (lf 11476787339) (lf 16644874360) (lf 11476787339) (lf 11476787339)) (lf 1396146674501828646) (lf 12765570287955624935450) (lf 3162419)) (node (lf 10182981059645553156114) (lf 56630151012359) (lf 128108608643271) (lf 3457387)) (node (lf 1368227) (lf 12322848423588720623686) (lf 1657395039200706640) (lf 548888)) (node (lf 3020251149) (lf 7852466261) (lf 1711438234930479196) (lf 12214362166))) (node (node (lf 1171471) (lf 66524279136281) (lf 123709890863261) (lf 3522875)) (node (lf 12282159239) (lf 5973286983) (lf 66528037642281) (lf 3277173)) (node (lf 1026919682631073954) (lf 44535523155985) (lf 16443662515) (lf 10469531676)) (node (lf 166029410222094) (lf 52232641470487) (lf 3326211) (lf 15435874371))))) (node (node (node (node (node (lf 286727) (lf 117661569302606) (lf 286727) (lf 286727)) (lf 1433773) (lf 119311441748167) (lf 3514795)) (node (lf 43433863553039) (lf 136901614297269) (lf 6510338139) (lf 3342661)) (node (lf 48929945346069) (lf 15638012103) (lf 136904835915977) (lf 3408249)) (node (lf 30239724199943) (lf 62127843434513) (lf 16309313715) (lf 10469810204))) (node (node (node (lf 10134560903) (lf 131955757547606) (lf 10134560903) (lf 10134560903)) (lf 7717937171) (lf 66526426882121) (lf 3424537)) (node (lf 7600842263877932630150) (lf 499757) (lf 15101296856) (lf 3424599)) (node (lf 85772310036618) (lf 113813212455051) (lf 15906726115) (lf 3408255)) (node (lf 1384489) (lf 132506252353737) (lf 1103514964915290292) (lf 1335386))) (node (node (node (lf 2885787659) (lf 133055940280416) (lf 2885787659) (lf 2885787659)) (lf 12685058227) (lf 136904298930377) (lf 3326247)) (node (lf 12013707411) (lf 1876169) (lf 1876195) (lf 3514795)) (node (lf 10335993998) (lf 15906513101) (lf 110016382146554406048989228) (lf 15369109520)) (node (lf 7181033515) (lf 133605092925651) (lf 1990891) (lf 113261375242286))) (node (node (node (lf 15944059559947) (lf 131957099724906) (lf 15944059559947) (lf 15944059559947)) (lf 101717107859607) (lf 6510321755) (lf 3424567)) (node (lf 30238247673875) (lf 127008023060679) (lf 127558852821158) (lf 3408241)) (node (lf 434221) (lf 114912858300559) (lf 132506990739664) (lf 827416)) (node (lf 1417387) (lf 14832836821) (lf 25636634718) (lf 12214640694)))) (node (node (node (node (lf 1204359) (lf 15369617486) (lf 1204359) (lf 1204359)) (lf 1417361) (lf 118761685926086) (lf 3211529)) (node (lf 9731956875) (lf 16711622825) (lf 6376087631) (lf 3342667)) (node (lf 84628054252200188107210772) (lf 15638143177) (lf 9150666052579048063144) (lf 3506553)) (node (lf 88859811084653856798556166) (lf 62127843385361) (lf 2007157) (lf 131951865233436))) (node (node (node (lf 13355835527) (lf 827482) (lf 13355835527) (lf 13355835527)) (lf 133602945163411) (lf 66526426865689) (lf 3391773)) (node (lf 10035389081661512728584) (lf 12685058205) (lf 63229100089443) (lf 3178841)) (node (lf 85837127663781805736280076) (lf 1679437) (lf 129207851638955) (lf 3539327)) (node (lf 1384615) (lf 8855378520966094717072) (lf 66528306077753) (lf 1876131))) (node (node (node (lf 2885902347) (lf 15704342629) (lf 2885902347) (lf 2885902347)) (lf 16443187381) (lf 52233044189259) (lf 3457325)) (node (lf 14161207443) (lf 125358554317000) (lf 1892455) (lf 3309923)) (node (lf 53328528744465) (lf 15906480269) (lf 1067481769849749676) (lf 133050571571216)) (node (lf 129204361732267) (lf 133055135768722) (lf 8658001981) (lf 11677769774))) (node (node (node (lf 86321394720907) (lf 136355548954736) (lf 86321394720907) (lf 86321394720907)) (lf 101167352037526) (lf 6241869853) (lf 3211577)) (node (lf 47832447000599) (lf 127007486173319) (lf 127008761233574) (lf 3506545)) (node (lf 1482915) (lf 936862535504150670) (lf 64329148424243) (lf 16107044888)) (node (lf 1941677) (lf 14832803989) (lf 8658034801) (lf 131953610063926)))) (node (node (node (node (lf 1335443) (lf 133054732320846) (lf 1335443) (lf 1335443)) (lf 1974441) (lf 118211594469526) (lf 3211535)) (node (lf 13892722831) (lf 4093992987) (lf 53332555800609) (lf 3457359)) (node (lf 1946378259) (lf 50033081294923) (lf 1925227) (lf 3375485)) (node (lf 127005875314855) (lf 114912858316945) (lf 7852679253) (lf 11678277678))) (node (node (node (lf 13745036271623) (lf 16107044954) (lf 13745036271623) (lf 13745036271623)) (lf 3825639475) (lf 66526426767385) (lf 3244321)) (node (lf 936828446616682632) (lf 1540280) (lf 133606435250403) (lf 3473755)) (node (lf 990895282651873428) (lf 6241787981) (lf 7584194667) (lf 95667175669776)) (node (lf 1384585) (lf 63228026200147) (lf 13872528070709319761976) (lf 15704809578))) (node (node (node (lf 9597722763) (lf 16241279077) (lf 9597722763) (lf 9597722763)) (lf 1499191) (lf 50033349713947) (lf 3457327)) (node (lf 15944596496403) (lf 43435608825863) (lf 1612345848116297766) (lf 3211625)) (node (lf 352291) (lf 44535523139599) (lf 70926084186193) (lf 1335320)) (node (lf 1053936882281627786) (lf 6241820755) (lf 7852630077) (lf 131953073193006))) (node (node (lf 112710479126669) (lf 66524279136309) (lf 6241820701) (lf 3440955)) (node (lf 12282159251) (lf 1035945575462789254) (lf 66527500755017) (lf 3424627)) (node (lf 1482925) (lf 1712209) (lf 1666395090623021106) (lf 10940022812)) (node (lf 1360112928808026126) (lf 48934106587207) (lf 3187075) (lf 14362001475)))) (node (node (node (node (lf 2617368583) (lf 14362124374) (lf 2617368583) (lf 2617368583)) (lf 3691421747) (lf 48934106603545) (lf 3293461)) (node (lf 11745222791) (lf 172627352436762) (lf 106390194929471084095471648) (lf 3195219)) (node (lf 6107127827) (lf 58829979607051) (lf 1630362445917470794) (lf 3473789)) (node (lf 127005875298439) (lf 123709085573265) (lf 112434528969722038816768052) (lf 13825761358))) (node (node (node (lf 9740205152083120300038) (lf 15369764960) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 7852204085) (lf 123709622509769) (lf 3309861)) (node (lf 5570256915) (lf 811075) (lf 827491) (lf 3375457)) (node (lf 10335993998) (lf 14832738507) (lf 7315742765) (lf 117657408552976)) (node (lf 3154485291) (lf 63228026183699) (lf 136905574121688) (lf 16241680498))) (node (node (node (lf 13624270987) (lf 128658296356966) (lf 13624270987) (lf 13624270987)) (lf 1396146674501828630) (lf 12765570287405265141786) (lf 3326259)) (node (lf 99516339626131) (lf 98531217785703672605851654) (lf 128108608643239) (lf 3244397)) (node (lf 1400995) (lf 12322848423588720623630) (lf 1657395039200673872) (lf 13825064984)) (node (lf 7315234859) (lf 7852499029) (lf 1711438234930479164) (lf 113261912113206))) (node (node (lf 25839664226315) (lf 66524279119897) (lf 123160135106764) (lf 3350935)) (node (lf 14429642887) (lf 7047028807) (lf 108807456308923179341512744) (lf 3309941)) (node (lf 1368103) (lf 53331750412361) (lf 134706483716307) (lf 113260167282716)) (node (lf 1360112928808026126) (lf 12617996333166656897094) (lf 3350935) (lf 15704342595))))) (node (node (node (node (node (lf 548871) (lf 13825163342) (lf 548871) (lf 548871)) (lf 1433769) (lf 119311441748119) (lf 3547567)) (node (lf 43433863536651) (lf 12416639145) (lf 6510338135) (lf 3162439)) (node (lf 31338296188951) (lf 13490512009) (lf 136904835915945) (lf 3424633)) (node (lf 56628540203047) (lf 62128917192781) (lf 16309182643) (lf 15369207836))) (node (node (node (lf 13355786375) (lf 133055269191766) (lf 13355786375) (lf 13355786375)) (lf 92487031301390908245950482) (lf 66526426882073) (lf 3490073)) (node (lf 1187857) (lf 499741) (lf 15101296848) (lf 3473751)) (node (lf 1286173) (lf 129206509461643) (lf 15906726091) (lf 3441023)) (node (lf 3825541159) (lf 123709085524113) (lf 1117027413064843444) (lf 15033172003))) (node (node (node (lf 1812062219) (lf 136354475212896) (lf 1812062219) (lf 1812062219)) (lf 16443154611) (lf 1008925627905638600) (lf 3162411)) (node (lf 14161191059) (lf 1745101) (lf 1908965) (lf 3539297)) (node (lf 18143888220177) (lf 14027432077) (lf 132507057873101) (lf 126453501706256)) (node (lf 58827026554891) (lf 118211795902611) (lf 1982698) (lf 117659421818926))) (node (node (node (lf 24740957921293) (lf 133056611369066) (lf 24740957921293) (lf 24740957921293)) (lf 100617327796375) (lf 53332555816989) (lf 3473719)) (node (lf 47830433718291) (lf 118210990497927) (lf 1044962122311188646) (lf 3441009)) (node (lf 10773348927599370633250) (lf 114912858267791) (lf 1990771) (lf 1875992)) (node (lf 12684992683) (lf 16443449557) (lf 1056889) (lf 15369420854)))) (node (node (node (node (lf 1335431) (lf 126457662455886) (lf 1335431) (lf 1335431)) (lf 1974445) (lf 972895731106496662) (lf 3227913)) (node (lf 9731956871) (lf 1116994424628740264) (lf 6376054863) (lf 3359055)) (node (lf 84628054252196339615170568) (lf 14564270217) (lf 8855486620552901755048) (lf 3539321)) (node (lf 88859811120682653817520134) (lf 62128917192721) (lf 8121131123) (lf 133051376877596))) (node (node (node (lf 11208417415) (lf 1876058) (lf 11208417415) (lf 11208417415)) (lf 819754100241744018) (lf 66526963769417) (lf 3490077)) (node (lf 9731956877) (lf 12684992669) (lf 106993846205060452603936802) (lf 3359067)) (node (lf 121508719730843) (lf 5436448843) (lf 15772246187) (lf 9663873040)) (node (lf 12416524455) (lf 8855446076609772716176) (lf 13872528070710125199448) (lf 15435874339))) (node (node (node (lf 5033385995) (lf 15705350250) (lf 5033385995) (lf 5033385995)) (lf 12685058197) (lf 52233044189211) (lf 3359023)) (node (lf 12013756563) (lf 1630279) (lf 57731273482279) (lf 3342691)) (node (lf 1297089471455658000) (lf 8707854109071898132620) (lf 1080994217999302828) (lf 136349106503696)) (node (lf 129204361715851) (lf 133055269986450) (lf 8657936477) (lf 15369355310))) (node (node (node (lf 112709673787531) (lf 136355683172466) (lf 112709673787531) (lf 112709673787531)) (lf 100617260679318) (lf 6510321749) (lf 3309881)) (node (lf 47832446984211) (lf 127008023044231) (lf 1908841) (lf 3539313)) (node (lf 1417385) (lf 114363102478478) (lf 1666395641519816786) (lf 16241279000)) (node (lf 12684992653) (lf 9003002018649834406036) (lf 8658034785) (lf 133053121708086)))) (node (node (node (node (lf 89070240874630) (lf 136353267253326) (lf 89070240874630) (lf 89070240874630)) (lf 1974417) (lf 1777753) (lf 3375377)) (node (lf 11745222795) (lf 3422904347) (lf 53332287299617) (lf 3490127)) (node (lf 50029725442067) (lf 58829979623499) (lf 59930565173323) (lf 3391869)) (node (lf 100617059360903) (lf 123709085573321) (lf 7852679221) (lf 12214255651))) (node (node (node (lf 40133852209159) (lf 16241279066) (lf 40133852209159) (lf 40133852209159)) (lf 4094074931) (lf 103972048137830297449857048) (lf 3178789)) (node (lf 1204243) (lf 581699) (lf 1053968771944571042) (lf 3490139)) (node (lf 990895282651873420) (lf 7315529805) (lf 62129722712141) (lf 100065222246416)) (node (lf 1908905) (lf 63228026216531) (lf 136905641238745) (lf 16107044899))) (node (node (node (lf 10403029131) (lf 16242221170) (lf 10403029131) (lf 10403029131)) (lf 31339772796967) (lf 12765570287955625001034) (lf 3506479)) (node (lf 29139004497941) (lf 56630687948871) (lf 1612345848116068390) (lf 3309929)) (node (lf 417827) (lf 44535523106831) (lf 13577380161132188991568) (lf 11677319192)) (node (lf 1417261) (lf 7852433491) (lf 7852499005) (lf 133052584837166))) (node (node (lf 774704907479523466) (lf 31339772715033) (lf 6241755165) (lf 3473723)) (node (lf 14429642899) (lf 1646665) (lf 66527500754985) (lf 3506547)) (node (lf 1876141) (lf 53331750412365) (lf 16443662563) (lf 95667980976156)) (node (lf 166029410254886) (lf 52232775720983) (lf 3195139) (lf 737347)))) (node (node (node (node (lf 4764852231) (lf 15369683030) (lf 4764852231) (lf 4764852231)) (lf 7717953587) (lf 53332287348809) (lf 3162391)) (node (lf 13892706439) (lf 172626681348122) (lf 106390194929471083827036192) (lf 3342675)) (node (lf 6107127819) (lf 99740291179273090748661770) (lf 1630362445917470762) (lf 3539325)) (node (lf 6715398561535624495238) (lf 132505178595473) (lf 136905641320661) (lf 14362001443))) (node (node (node (lf 109962438189190) (lf 126458870415456) (lf 109962438189190) (lf 109962438189190)) (lf 7852236853) (lf 136904298930391) (lf 3326245)) (node (lf 5570453523) (lf 11953940565911115726914) (lf 860261) (lf 3440993)) (node (lf 1261718) (lf 15906480331) (lf 7584194637) (lf 9664413712)) (node (lf 58827026571307) (lf 102157552558725185994768402) (lf 136905574121656) (lf 16644333688))) (node (node (node (lf 11476885643) (lf 131956831289446) (lf 11476885643) (lf 11476885643)) (lf 1396146674501730326) (lf 1810525) (lf 3506485)) (node (lf 116558702747794) (lf 118211393167559) (lf 128108608413863) (lf 3309933)) (node (lf 1466531) (lf 12322848423588720590862) (lf 16175177961) (lf 14362001432)) (node (lf 4094009357) (lf 14564368595) (lf 1711438234930348092) (lf 117659958689846))) (node (node (lf 43431850270731) (lf 66524279021593) (lf 123160135106716) (lf 3547567)) (node (lf 14429905047) (lf 5973352521) (lf 108807751456828358694338600) (lf 3342709)) (node (lf 30239724216359) (lf 62127843434569) (lf 134706483716275) (lf 117658213859356)) (node (lf 11745452175) (lf 12617996333166656897046) (lf 3416479) (lf 16107044931))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 123159127523406) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1433745) (lf 119311441649815) (lf 3383707)) (node (lf 43433863536647) (lf 16711622839) (lf 6510338127) (lf 3293511)) (node (lf 48930482233367) (lf 14564335817) (lf 136905372803273) (lf 3449251)) (node (lf 56628003266567) (lf 62127843418129) (lf 133605898215603) (lf 126454307012636))) (node (node (node (lf 10134610055) (lf 136353804124246) (lf 10134610055) (lf 10134610055)) (lf 100617462112403) (lf 66526963769429) (lf 3522841)) (node (lf 44531361898509) (lf 4094074909) (lf 15101264080) (lf 3490135)) (node (lf 33537319477275) (lf 113263389532298) (lf 15772442827) (lf 3473791)) (node (lf 7046766631) (lf 132506252353681) (lf 2039929) (lf 15033720928))) (node (node (node (lf 2885804043) (lf 15435874405) (lf 2885804043) (lf 2885804043)) (lf 12685090997) (lf 1117012018962530504) (lf 3326251)) (node (lf 10403111059) (lf 1876173) (lf 1941733) (lf 3162467)) (node (lf 53328528777241) (lf 15906611405) (lf 132507057873069) (lf 128652524994576)) (node (lf 7181000715) (lf 133605092909203) (lf 8658002029) (lf 11677679662))) (node (node (node (lf 42333143965709) (lf 136355146301546) (lf 42333143965709) (lf 42333143965709)) (lf 101167352135846) (lf 6241869909) (lf 3506487)) (node (lf 30238247673863) (lf 127008023109831) (lf 1044962122311188646) (lf 3457393)) (node (lf 1384611) (lf 113813078204559) (lf 64329148555347) (lf 15435874328)) (node (lf 1548461) (lf 14564368533) (lf 1056881) (lf 126456051843126)))) (node (node (node (node (lf 1204363) (lf 128656685744206) (lf 1204363) (lf 1204363)) (lf 16174653585) (lf 118761685926038) (lf 3490059)) (node (lf 113809185431687) (lf 4094058539) (lf 1843297) (lf 3408207)) (node (lf 84628054252200188107210760) (lf 8560262142083443769480) (lf 9150634525732254580904) (lf 3187075)) (node (lf 100617059377319) (lf 123709085573325) (lf 66528306159701) (lf 136349911810076))) (node (node (node (lf 13355901063) (lf 15435874394) (lf 13355901063) (lf 13355901063)) (lf 1089970077883973778) (lf 53332287234073) (lf 3522845)) (node (lf 114908697059469) (lf 103915929829532) (lf 106994141352965631956762658) (lf 3391835)) (node (lf 846763051944411276) (lf 6241755211) (lf 1062978719843958954) (lf 85771570872336)) (node (lf 15637749927) (lf 1728595) (lf 13872528070710125199416) (lf 15436374118))) (node (node (node (lf 5033517067) (lf 16107044965) (lf 5033517067) (lf 5033517067)) (lf 16443220149) (lf 51133398278219) (lf 3408175)) (node (lf 14161240211) (lf 47834058006599) (lf 57731273252903) (lf 3424615)) (node (lf 1335331) (lf 1695823) (lf 1974385) (lf 10469212184)) (node (lf 783720904639398026) (lf 1744981) (lf 8657936445) (lf 126455514972206))) (node (node (lf 95118293049483) (lf 1515577) (lf 6510321741) (lf 3359035)) (node (lf 47832446984199) (lf 963883583378350214) (lf 66528037642343) (lf 3359091)) (node (lf 1482921) (lf 114363102445710) (lf 1666395641519816754) (lf 16643981336)) (node (lf 1433647) (lf 1761367) (lf 8657969249) (lf 136351656640566)))) (node (node (node (node (lf 1105927) (lf 14362034262) (lf 1105927) (lf 1105927)) (lf 1080959579624636560) (lf 53332287348821) (lf 3178773)) (node (lf 13892706443) (lf 172627352502314) (lf 106390194929471084095537232) (lf 3539279)) (node (lf 50029725442059) (lf 58829979639883) (lf 59930565173291) (lf 3416479)) (node (lf 127005875364007) (lf 132505178595529) (lf 8121131093) (lf 12215148598))) (node (node (node (lf 22541666230281) (lf 16643981402) (lf 22541666230281) (lf 22541666230281)) (lf 7852171315) (lf 123709622509781) (lf 3195173)) (node (lf 5570224147) (lf 614467) (lf 1089997568963535010) (lf 3539291)) (node (lf 990895282651824268) (lf 7315628109) (lf 62129722712109) (lf 9664225296)) (node (lf 15637881001) (lf 50033618214931) (lf 136905641107641) (lf 16107462768))) (node (node (node (lf 10403045515) (lf 16643981413) (lf 10403045515) (lf 10403045515)) (lf 31339772698647) (lf 12765570287955625000986) (lf 3522863)) (node (lf 46731190542357) (lf 47834057990151) (lf 1612345298024710182) (lf 3391851)) (node (lf 811043) (lf 43435743043599) (lf 1657395039200706664) (lf 12214255640)) (node (lf 4094009387) (lf 6241853525) (lf 7315628093) (lf 136351119769646))) (node (node (lf 918828891648401546) (lf 66524279136297) (lf 123709890928797) (lf 3506491)) (node (lf 118209782145171) (lf 5436416071) (lf 66528037642313) (lf 3178869)) (node (lf 1876149) (lf 62127843434573) (lf 16443662547) (lf 100066027552796)) (node (lf 166029410254862) (lf 48934106488855) (lf 3293443) (lf 15033172035)))) (node (node (node (node (lf 4764917767) (lf 126458199326806) (lf 4764917767) (lf 4764917767)) (lf 3691405331) (lf 66526963769431) (lf 3375385)) (node (lf 113811198697607) (lf 1548349) (lf 123709890961617) (lf 3359063)) (node (lf 10537361555) (lf 99740291233316286277107722) (lf 1630362445917274154) (lf 3359103)) (node (lf 8486285992611741450374) (lf 132506252353741) (lf 136905641320629) (lf 14362632278))) (node (node (node (lf 109962438246537) (lf 128657893703776) (lf 109962438246537) (lf 109962438246537)) (lf 93091568025198314593337364) (lf 136903762043081) (lf 3162407)) (node (lf 10134659219) (lf 1679561) (lf 893029) (lf 3473761)) (node (lf 1261710) (lf 13758980237) (lf 7584194605) (lf 123154966773776)) (node (lf 7181017131) (lf 102158438002440724053245970) (lf 136905573990584) (lf 100067235512366))) (node (node (node (lf 13624369291) (lf 133056342933606) (lf 13624369291) (lf 13624369291)) (lf 1396146124410372118) (lf 53332555817045) (lf 3359031)) (node (lf 116560313360530) (lf 127007486189767) (lf 127008828350631) (lf 3285391)) (node (lf 1859747) (lf 12322848423038629232654) (lf 16175177937) (lf 737304)) (node (lf 7315365933) (lf 14832804051) (lf 1711438234393477180) (lf 12214550582))) (node (node (lf 25839664226311) (lf 11511025036863824265240) (lf 123160135041180) (lf 3178821)) (node (lf 118209782145159) (lf 14027399367) (lf 136905372803303) (lf 3252619)) (node (lf 56628003282983) (lf 62128917192783) (lf 134706483585203) (lf 10469720092)) (node (lf 11745419407) (lf 12617996333166656798742) (lf 3449251) (lf 16241279043))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21be0a8815709a5 0xdb2438c3070595 0x102a439c37105fe 0x194243ac4d1059a) (w 0x21e636788778e0e 0x21ee41e84ef1089 0x1daa43ec4310ecd 0x21fe43588410862)) (q (w 0x21f6430887d1079 0x1b92440c7070e09 0x1382441c7050e0e 0x1c8432648858966) (w 0x1af638386bc8c9b 0x178a443c4ef0b59 0x1c02444c6070e3e 0x1c142d8488b8e42))) (q (q (w 0x1c8435d47058bfe 0x223e390871e911b 0x1274448c5e30d76 0x19be390866e9127) (w 0x225642e838d0e89 0x1c0244bc6010da1 0x22662f1888f911e 0x222c32f489b910e)) (q (w 0x2276218875c9117 0xdba44fc1af0a21 0xce443848a1804e 0x1b82452c36f1147) (w 0x156c453c71f0e42 0xc8c16548a98bc6 0x22b60c281f49157 0x1d82457c64d0dc1)))) (q (q (q (w 0x11943c548b1884a 0x1ca42f148b39066 0x22de0708268916b 0x22e61c6814b0939) (w 0x22ee2418485102d 0x22ec40c84891051 0x229645283709177 0x196245ec1c303ed)) (q (w 0x3f40a146598e1e 0xc0c26e850e917f 0x230e12585a49183 0x17942cc82a10bb5) (w 0x231e27c8556918b 0x232617f83070821 0x13bc2d988830aad 0x8b2465c5e50a66))) (q (q (w 0xe642b148cd8482 0x186637f8618919f 0x129a468c3dd1145 0x28409f48d38732) (w 0x235e3cf801491ab 0x1a4a46cc6c30d81 0xe8c25348db8dd2 0x1a56361869491bb)) (q (w 0x17fc33148df8caa 0x1ab639086ac91c3 0x180c33b48e38d76 0x239e38b867091cb) (w 0x52472c8e50d69 0x1ab438947a38f46 0x1e9e3d3801491d3 0x23ae15981e7055d))))) (q (q (q (q (w 0xaf4476c5fb0d05 0xb9c1b448ef8c7a 0x1c9639285e291e3 0x23ce3e380a11009) (w 0x23d6245848d102d 0x23de3d180971009 0x201a47cc6010ca5 0x1c4a47dc7a7012e)) (q (w 0xe3c16548fd8c9a 0x1f7424487de91ff 0x2074244882c9203 0x1eae3d580149207) (w 0x120c41649058596 0x1c8432f49079076 0x180e30186669213 0x1a7a485c7070d45))) (q (q (w 0x2436380869f8e42 0x1bb2487c5b107fe 0x52488c55b0c0a 0x1ba439347978f2e) (w 0x7e4329c5e30ca6 0x245630286569227 0x1a4248bc6a903f2 0x107c3f749199216)) (q (w 0x1c5248dc7e10fba 0x6d42de491d8e2e 0x248604b813e923f 0x5e2491c20302f1) (w 0xaf23cfc81d0f3e 0x17ec31e49258cfe 0x25409f45fb82ca 0x248e10289228c7b)))) (q (q (q (w 0x249e0ac815d04d9 0x1982494c0a10285 0x24b614c892b91ce 0x1c84346492f84be) (w 0x24c61ae86bb0d1b 0x1a84499c7170d5d 0x209a49bc457126b 0x13fc40f49398bca)) (q (w 0x1794422493b9046 0x21dc331493d8bd2 0x24fe13785be90ef 0xe3c1b6833b0949) (w 0x179c3b549418142 0x5640ae82669287 0xda419d82ca928b 0x90c1334947894a))) (q (q (w 0x252e1c789469293 0x25140cb89491245 0x25160cb82009247 0x217c4a4c3b5105d) (w 0x253e27784d4929b 0x524a8c7930029 0x1e6c00a4927924e 0x254e255883e8f37)) (q (w 0x8ba0cfc159033d 0x1ca24aac2450af2 0x13242de47298d86 0xce41d64957898a) (w 0x1b9e30086e6875b 0x25663e2841f0fad 0x256e3c0846b1051 0x257626383430a99)))))) (q (q (q (q (q (w 0x220e2aa88830b65 0xa6a4afc2eb06dd 0xa324b0c2a50386 0x1bca4b1c16d02e6) (w 0xce419446f38e0e 0x259e1b7837112cb 0x20ba390c7210ddd 0x19824b4c7df030a)) (q (w 0x25b6378896b8e2e 0x1c024b7c7010b65 0x3d400a49718cde 0x131c2a5497381f6) (w 0x14cc277888292eb 0x247438148838bc2 0x25e643b825892ef 0x25ee403848b1051))) (q (q (w 0x18d44bec70f0be1 0x7144bfc165000e 0x10c42d841c5837a 0x260e38b86f09303) (w 0x25b62b7896d04b5 0x19842d883f504b5 0x1bc430385fd0e02 0x16c21fac5e10dde)) (q (w 0xfe41f8825b1116 0xfc62f083f50ae2 0x1d821fac1c303f5 0xfe63f0884504f2) (w 0x17c62f985f1000d 0x1c622f9c2ff05e5 0x247437146ef8e0a 0x222e017836e8e0b)))) (q (q (q (w 0x8844c2c58d0ae1 0xdc42f9836c930f 0x26260f181d28be7 0x19c44c5c7170c9d) (w 0x263e0e187d6931b 0x25ec24184871009 0x26460c2825c92f7 0xa724c9c3970595)) (q (w 0x181433c49958442 0x19e62c685dc8c0b 0x26024cbc2a50bb9 0x3840a1498184f2) (w 0x266e0c284d69333 0x12de0af84c3096d 0x5024cec66f0e25 0x16341f8499f813a))) (q (q (w 0x25be277896e87e3 0x16ca4d0c38d0ab5 0x9e43ad49a389de 0x269e13c875c934b) (w 0x4fa4d4c2210ae5 0x1bc202cc05d00b2 0x24ac14b46f19316 0x1b6637486d89357)) (q (w 0x88414c49ad8cea 0x26c60e1851e935f 0x70c28f89ad0535 0x26d638b86d69367) (w 0x26b614d89ad0a39 0xa5a4dbc39706dd 0x14042b149b98c0a 0x22be45781f69377))))) (q (q (q (q (w 0x14840fb898b0dad 0x23ec24188f68daf 0x262e4bd834f013a 0x158a4dec18504b1) (w 0x120c41749bf8a62 0x1c3c34c49c1907a 0x1a224e1c67f0d33 0xe6425046898e1e)) (q (w 0x2740508950938b 0x268e2f089a2938f 0x177a4e4c17b04b9 0x13b42dd49cb8a66) (w 0x273e079813c939b 0x103c16e84370595 0xc0417849d18826 0x10424e9c413081e))) (q (q (w 0x15624eac43b05ba 0x1c1c36749d78a66 0x67c0d682688d9f 0x276e173837093b3) (w 0xb2a4eec4370945 0x232420789df87c6 0x2841b649e18682 0x279616e836893c7)) (q (w 0x155a468c8d10821 0x145e0fa84d30a2e 0x279e2b181b50a1d 0x27a621b843b0595) (w 0xb2a4f5c2e90825 0x1284208833905fe 0x97443b81f493db 0x27be22182ca90ef)))) (q (q (q (w 0x1042357c96b0d5d 0x2741b8496b93d2 0x27ce1ef82ca93e3 0x16ec2e0824b0b45) (w 0x17f438a899693eb 0x27de2d885fd8e06 0x4f24fcc0cf0279 0x27f613689fb819a)) (q (w 0x96a4ffc4250b61 0x1b4428b492b9256 0x17fc30086e10ca2 0x197c33186650c0e) (w 0x178413c84ef04ba 0x6dc2864517830a 0x17022ffc5bb0b7e 0x802300c1b1036a))) (q (q (w 0xfa42514607839a 0x1b6428f465f8b76 0x1b4626685568cc7 0x177a47fc39511fd) (w 0x70c29981f711fa 0x24c1b54a018bc2 0x7ac4ae4a038736 0x2816050837092bb)) (q (w 0x195a503c39906d1 0x122446b46579222 0x276413649118f46 0x4f4504c0cd13b3) (w 0x1d4c00a4a0b81e6 0x202c245882c8ea7 0x2654110892a941b 0x5bc0b982169257))))))) (q (q (q (q (q (q (w 0x84401e80b2941f 0x19fa509c08b1423 0x25f615e800712fa 0x35c06980390066) (w 0xe60a2810b021e 0x233411682430565 0x86c10f897e942b 0x286612785a4942f)) (q (w 0x286e40a848b106d 0x103c50ec3df0945 0x59e0b38014943f 0x28863d1848b0f35) (w 0xacc511c1b10519 0x289e1d182ca944b 0x1f6a514c08b027d 0x1d7a515c7df0916))) (q (q (w 0x128a516c75b0916 0x111c517c4a70682 0x200a518c2bf058a 0x28ce47a88050912) (w 0x4fc51ac0c70281 0x28e614282b2946f 0xaca477c8ef02c9 0x25c44d14a3b83ce)) (q (w 0x129418384a292e3 0x28ec0da82169347 0x1f0c24687c4947b 0x20c428b8836947f) (w 0x1f1c3af882f1066 0x205c08c877c9483 0x207c244882e9487 0x1f1424487c6948b)))) (q (q (q (w 0x1d74244875e948f 0x292e23585de9493 0x20ca526c5e10a66 0x12d2527c8230912) (w 0x121c3e444b58986 0x32c0804a518f86 0x295618082ee94a7 0x11f623e82c508fd)) (q (w 0x50223fc38d0939 0x1b0c3754a57812e 0x296626f84b68dd7 0x129252dc22704d1) (w 0x223c2d84a5d8742 0x297e2c6888f8bc6 0x1c8a530c8910931 0x178c22a8a639266))) (q (q (w 0x120c2f4846314cb 0xdc13e810e94cf 0x115c357825a806f 0x25f2357c3b50442) (w 0x13a2534c3130632 0x103a535c30905fe 0xd1c2a54a6d887a 0x29be299851a8a97)) (q (w 0x9601283050079 0xc161db83b112f9 0x289a4f7c44113dd 0x7ac2a54a27873e) (w 0xd0c2974a718ac6 0x228e18388a30596 0x104a539c5c30795 0x118c22c4a7585ce))))) (q (q (q (q (w 0x29e60d5820094ef 0x29ee02f805706d9 0x238e22b88e30931 0xc742fc867b0d15) (w 0x1bac3604a7d800e 0x13c41c485548d83 0x180e30186a68dd7 0x1af424c4a7f84b6)) (q (w 0xdfc2aa46a38d46 0x51c09087748d7b 0x2a0e0d5819e9503 0x2a16399814b0ea9) (w 0x1ca62f187290d4d 0x2982543c7230bc5 0x118c5304a8988e2 0x2a3621887549517))) (q (q (w 0x1c8e38a87170e45 0x2a462ec8a8f8bc6 0x1d52341c6830579 0xdcc2504a93884a) (w 0x2a5e04b8142952b 0x1d5254cc09706e1 0x125a54dc7bf04f2 0x1d5238fc71f111a)) (q (w 0x1b0c353488d8842 0x178c39185de8d4f 0x2a761b983588e47 0x178c14e86050e55) (w 0x2a864ce85de953f 0x1cac334c67d0cd1 0x9e4551c5e304b6 0xa943ba4aa581d6)))) (q (q (q (w 0x2aa61528722954f 0x2aae205802f081d 0x2ab61b6802b06d1 0xa62557c88d0f89) (w 0x1c9c2f14ab1854a 0x177a559c6e90e4f 0x97a38ac7170e2a 0xbc42054ab58cd2)) (q (w 0x2ab41794ab79556 0x10f42ff4aad86d2 0x2aee20a84a09573 0x99c134802d033d) (w 0xd1c1a184a0957b 0x229e45385e2957f 0xaf4363870f0cfd 0x2b0627784d08cff))) (q (q (w 0x1702561c28504cd 0x2b1628284e3035a 0x2b1e282819309c5 0x2b262aa87050bb1) (w 0x1384271803105dd 0x2b3617584ea9597 0x227e270889f09d5 0x19c63388717150d)) (q (w 0x13fc2dd4acf8536 0x1e4e3c9897295a3 0x14324b9c3211559 0xdcc2524ad3835e) (w 0x1a0634082bc95ab 0x190e15e88ed0c85 0x178a476c43d156d 0x270c15e471f8e3e)))))) (q (q (q (q (q (w 0x1ad636186b4857b 0x270e3e7889b0fa5 0xe644f34a939526 0x28fc21b8ab695af) (w 0x19c414c4a3f94a2 0x2b66448849a94a3 0x115a349cab30d25 0x464531c5e314c6)) (q (w 0x12941f184a69567 0x2b761b9871e95b7 0x102a56fc2d506b1 0x13fc2b14ae185ce) (w 0x4f402b814095c7 0x2b9e14385be95cb 0x8ba25ac15f0969 0x5640ce422f82ba))) (q (q (w 0x168e26485a2833b 0x73a25cc15f0971 0x56c0e841cf82b6 0x74e0ad81d283a3) (w 0x23020d0c1590341 0x57411648c1898a 0x230e26488c2845b 0x142a2d2c4c90b49)) (q (w 0x1314286450b898a 0x144626285108a1b 0x143a2a6c4c70a99 0x574466450f898a) (w 0x25560ae8954919b 0x26224e3c097138d 0xfa450c498982b6 0x7260a981c89433)))) (q (q (q (w 0x13ea443c5eb110d 0xadc18f44fb897a 0xc7615b831c863f 0x166a27ec4bd09f9) (w 0x554112459b8982 0x150e25f8542844b 0xef21e0c2b90781 0xae41df43bd8572)) (q (w 0x6360a8818c877f 0xb6a0c5c1510315 0x55c25742db856a 0x12b60ab84ac895f) (w 0x2602258c1570961 0x25430349818bda 0x29de2418a768c0f 0x231a45cc5ef1171))) (q (q (w 0x57450a48c78bd6 0x11fe2f7847e942b 0x128a491c2b11245 0xadc53e4ae988ee) (w 0x7160a981c494fb 0x2a2a534c2b714d1 0xae41824aeb8906 0x238e24188e2860b)) (q (w 0x1a4a5c2bf1295 0x17e400345f78bee 0x1e2fa80068bf3 0x142010c6090041) (w 0x18d40b240518c1e 0x182631b81648beb 0x592307c63902c9 0x192c0f041658c76))))) (q (q (q (q (w 0x78632481e08c6b 0x178a11fc65d047d 0x1c5c31545e38e56 0x188e38386228c57) (w 0x18d2010c7070041 0x1b0c31246358dd2 0x18b6361862c8c4b 0x189a028c6c300a1)) (q (w 0x19f431746278cfa 0x18de38786c68c5f 0x187231cc70f0d09 0x1c3c31f461d8e1e) (w 0x18fe38786448c77 0x1a322c7110d35 0x1c4430440078e22 0x183637f860c8c13))) (q (q (w 0x1b22307c6ff0c1d 0x1ae430d46498dbe 0x192e35c86868c37 0x1a022fbc6b90bed) (w 0x19ec308465d8d72 0x191e33d86468c23 0x17e232dc67b0cb5 0x56400a45f98cf6)) (q (w 0x5ae0b5801482b3 0x520afc15f0029 0x56c00a414f829e 0x5760ae801482b7) (w 0x520b4c1690029 0x1ebc00a467b8f52 0x1a063dd80148cfb 0x52342c7b70029)))) (q (q (q (w 0x1ef400a46878ee6 0x1ae63d980148d37 0x5e200ac7310029 0x440bc400d801a) (w 0x4e00981788023 0x12b20bcc2bb095d 0xaec25844ad8576 0x5e625d8178895f)) (q (w 0x12ba256c4bb0959 0x130c25c44af8976 0x12e60d788c08963 0x2baa361c4c91431) (w 0xb1c4a546c78bd2 0x1abe24486ae8d93 0x1f0c36fc31715bd 0x1bfe29985548dd3))) (q (q (w 0x1c1e2e187d109de 0x2942387c9330d1d 0x11dc3ba8119054a 0x2b5438347118432) (w 0xdcc1cc86e88e2f 0x1cc60f589748e57 0x1f4c395877393ce 0x1c9c46d86e70e2e)) (q (w 0x1f3416587d70e22 0x291c2e187d10f8e 0x2ac2388c7cf0f8a 0x11dc3ba87178232) (w 0x236c473872b0942 0x11042ff8727150e 0x1f3c3e28a470e22 0x1f443e387cd0596)))))))) (q (q (q (q (q (q (q (w 0x2b5a388c2190b86 0x29342ef87d30a62 0x239c3378a870e26 0x1dd408c82a50532) (w 0x128c3e6845d08ee 0x1ea610c85c30fa2 0x16fc3d7c2611199 0x103c55b80c90f52)) (q (w 0x1f341658711086e 0x170c25a85890f8e 0xa94496825a8e23 0x1f143ba80eb0232) (w 0x3241f6840f08ee 0x1efc46687550186 0x11042df828704de 0x86438885e50fae))) (q (q (w 0x1f3416584b50b12 0x2a4a061c5c30f8e 0x291c39388db0e56 0x17943e787c70f8a) (w 0x3f454d43ed8942 0x155437288810b5e 0x27143e984ef0a66 0xdcc1f6840f156e)) (q (w 0xfa43eb84a10bca 0x30c2c583e50b3a 0x1f443e682cb0f9e 0xf7450e40c38b86) (w 0x1f3416580c307db 0x1c464ce85da8187 0x1cae008800d02b9 0xdcc1cf87070fa5)))) (q (q (q (w 0x1dd423c84a50e0f 0x2a1c37388e70e2e 0x1f1c52387a98e4e 0x4f406689c68f67) (w 0xe3c4a384070282 0x1f343d4848b0f86 0x1ecc5178219058a 0x30c25a85890432)) (q (w 0x1ea63e785c30f8e 0x11e422b81190ee9 0x1ede25287b388ba 0x22d437386b50e0e) (w 0x1c1e1d787d70e4e 0x100c204833b13d9 0xe3c4e3836f06da 0x122c52387c3078e))) (q (q (w 0x1f343eb87a90e0e 0x1f1c06182c50f9e 0xdcc1c786e88e0f 0x1dd423c86e9894a) (w 0x2a1c46d88e70e2e 0x10f43e28a470e4e 0x1f3c2c48219145e 0x1f443e380c3096a)) (q (w 0x2a1a3d4c7070b86 0xc5c53247bb9266 0x230651780c28f7b 0xff407589d90f7d) (w 0x32c06888b50d4e 0x291c1e487550016 0x230420a843d0f8a 0xb1438387a9075e))))) (q (q (q (q (w 0x90c15747078186 0x29c42dc820d0566 0x28bc252839f08f2 0x17943e987d7073e) (w 0x1ea63e685890bce 0x10f41e480cb13f1 0x1ea42f287d71182 0x30c16284b50e0e)) (q (w 0x122c3e147078b86 0x1ea61cf838f1386 0xa945268977110d 0x29c43ba87d31386) (w 0x1ea43e787cd08f2 0x13d4477492d8fa2 0x24b425244f389e6 0x16940b7850f0f52))) (q (q (w 0xb143eb88c1082a 0x162c2e187c70186 0x9c08044f58e0e 0x11e455385dc8f53) (w 0x1c4c46d86e908ba 0x1f1452388890e4e 0x1f3c27a88c1087a 0x170c3e887c70186)) (q (w 0x156227ac7070b16 0xa4c28f46e9914e 0x24b620282689183 0x23aa4a5c5e50fad) (w 0x129423c8a2f0b6e 0x167c2f387d3073e 0x1c1c27a80c31296 0x16c448683fc8187)))) (q (q (q (w 0xe7c2f387d289eb 0x1bb4334825a8e0f 0x252e088813e921b 0x16c194497580f2) (w 0x270e1b7836912ef 0x158a4f6cae10f85 0x1b6439347318e62 0x28663e887d314de)) (q (w 0x116250ec3c3148d 0x299608c8a4d8f76 0xc5c22e84770eea 0x177c47484589527) (w 0x2a6e152846b0232 0x227a553c02f0281 0x1a542548359059a 0x2ac63e688b51432))) (q (q (w 0x1dd456a8ae913de 0xc5c3e985331536 0xb2c3e387c31526 0x170c3e880c30f9a) (w 0x2b7e2ce8ad095af 0x2bae16b82cf12f9 0x48409f80530261 0x116c234830495db)) (q (w 0x1f409f811108b2 0x1ccc16b82cf00f2 0xdcc1d3835906b6 0x1a543c887cb094a) (w 0x1f1454388b51266 0x2a4c56b84a3086e 0x170c3e887c3062e 0x2a4e3e387cd0596)))))) (q (q (q (q (q (w 0x1c8e3e985330e45 0x294256bc7d1054a 0x1cc426c85890432 0xc4456b8399140e) (w 0xa941ef83e908ba 0x2b5e23b87750232 0x2a6c29988d30fa5 0x1f4423b877515ae)) (q (w 0xdcc2ac4ad78946 0x14cc44486e1094a 0x2bbe2e187d10fa6 0xf8c57783990949) (w 0x30c2e18a9315ae 0x2a4e3e387cd0596 0x291c245843713d9 0x30c3e38a93143a))) (q (q (w 0x155250ec7cd0596 0x32c1e44a93914e 0x2fc12680de95af 0x93609e8131026a) (w 0x2972577c5f90d99 0x23c43e14af188f2 0x2542579c311062e 0x2bd60088013001a)) (q (w 0x2bde276817b09d1 0x266257cc2cf0609 0xc1422d83fd0222 0x1e400e807d059e) (w 0x1a54353835b06b2 0x2a1c45a83171266 0xe841c787330f86 0xcac3c887cb06e6)))) (q (q (q (w 0x223a57dc4150fa2 0x2c0914afd84f2 0x1f445798a3095ff 0x2bce1a080c30b86) (w 0x2872391c7230fa1 0x46422e8a4d15e6 0x293650e84790eea 0xe3c3e183171561)) (q (w 0x28740618373073e 0x293425285c30fa2 0x2ac60798268949b 0x2bec3e24af38456) (w 0x28745268a2f087a 0x13fc5384afb8b86 0x1dd415287231603 0x1f34252845d08f2))) (q (q (w 0x30c2e18a4d15f6 0x14cc3744a4d943a 0x2bee1d783fc8dd3 0x104a526ca4d0f8d) (w 0x271c07a8b03878e 0x1f0c1c782e706de 0x29343e38a470916 0x2b7a50ec0c3143a)) (q (w 0x1f4c3eb8a4d8882 0x1f3416585e70bca 0x1f5a582ca1d0186 0x179c3e985e51602) (w 0x1c1c06185c30f9a 0x1c1c2528a1d160a 0xd72383ca1d160a 0x29a250ec08105b2))))) (q (q (q (q (w 0x23a422b4b058776 0x2c2654785dc960f 0x1f1c523848b13d9 0x13d607584f493db) (w 0x2bd2585c26f0565 0x2c363e682890516 0xa9408c8b070bb9 0x11741528b08960f)) (q (w 0x1f543eb8b098b1a 0x9e42d74b0f8e0e 0x3f427787550f7e 0x27b451f89d10f9e) (w 0x1c644408b0f148e 0xf8c22e87d3132e 0x163423b877507be 0xb2c38387d50fae))) (q (q (w 0x5b428747198f9a 0x152e4f387310a96 0x1f5c23b8b090ee9 0x1f3416587070faa) (w 0x271c292836c932f 0xe6407a89e70a96 0x291c4f68a3f13a2 0xf7c1f18719132e)) (q (w 0xdba292c7cd0596 0xca402d800905e6 0x1c5c2b584568a97 0x239c499856b8bba) (w 0xa944448a870e26 0x1c1c3ea87198232 0x1f1c23b845d0eea 0x17124cbc7cd0596)))) (q (q (q (w 0x271c4a8836d064a 0x2aac2ff839901ea 0x291c4f68a3f081e 0xf7c1f48525132e) (w 0x1f34165870707c6 0x17fe56587ce8a4b 0x22da4cbc0eb07f9 0x1efc2b883fd0432)) (q (w 0x2bf44c186a704de 0x163454388b514be 0x13d613c84f4916f 0xb5c4f6c2cf14d1) (w 0x150c32e86dc947f 0x1b4c27d46dd83be 0x2bbc25644fb8c12 0x146c36c86a48da7))) (q (q (w 0xc5c16a84ab07f6 0x16c4a846a5876a 0x2bf6046814095df 0x103c55580c712a1) (w 0x2c3e07c81409613 0x29f2588c5250945 0x11ac5834b138662 0x2c560708140960f)) (q (w 0x14f44774b1780f2 0x16ac2ad4b198a7e 0xacc0f382169637 0x1c0458d85b2963b) (w 0x2c6e38085ad0dc2 0x44458fc0e10279 0x1f5445b87d69643 0x2c8e14f82b2916f))))))) (q (q (q (q (q (q (w 0x1c1c3ea83b5116d 0x1d5421b87c5082a 0x1f1c3e682cb1622 0x128c21b8a46916f) (w 0x22dc29287cd0596 0x22de1d7840e8a4b 0x16fa592c46b0e31 0x4642b54b278b16)) (q (w 0x1104588456b88d6 0x14963e682cb0a4a 0x1702588c4410945 0x28bc2924b29850e) (w 0x4d406080de9657 0xed458340c1826e 0x2cbe3138038965b 0x158a598c02b0825))) (q (q (w 0x2c8c2ee4b3389da 0x2a1c52f891d04de 0x23ba59ac45d0b1a 0x17742ed84670a7e) (w 0x9ec27b82b3053e 0x2c6c48e826f04fa 0x1f4c543888914be 0x2cd42528373073e)) (q (w 0x1f043e5858d0eaa 0x1f5c292832b0f22 0x1f1c20a87070faa 0xb5c4be4b359656) (w 0x2bd63e68af4966f 0x125a15ec2bd077d 0x23641fd845506a2 0x2a1c45a890b1266)))) (q (q (q (w 0x5ec27143518e4a 0xdfc38f4b3989da 0x2cf61da83509677 0x2cfe08880790275) (w 0xff2107c20f15e9 0x17625a0c45b1642 0x2a3459d4b438a66 0xebc2054b458fae)) (q (w 0xf2a5a3c455059a 0x2d26208840b0196 0x1f5a2a1c6db0a85 0x12b42b746db951a) (w 0x2d362e187d49697 0xe045a7c2150e65 0x1b6c45a88d9092e 0xd7a36dcb450fa6))) (q (q (w 0x2d1616b83ff0032 0xd7c29082d502f1 0x2d142f880450096 0xdd432e89250d96) (w 0x236422c849706f6 0x242c49989b50d2a 0xc5c3928a87116a 0xedc1d88b4d0fa2)) (q (w 0x1b6a1a8c7c506a2 0xcbc1ac46db88c6 0x642fc43338666 0x2d461ae83590092) (w 0xef25a9c1470ea9 0xef62b7856d017a 0x425aac6cb0959 0xc042244b578556))))) (q (q (q (q (w 0x2d6e166841096b3 0x2d7619b832f0a35 0x138a36dc6db0f8d 0x13425afc4eb0606) (w 0xbb42084b339666 0xb9617282ca96c3 0x12925b1c0cd04d1 0xa442ee4b65944e)) (q (w 0x24cc48e857108ae 0x11743928a870de6 0x2da6185873096cf 0xed459a8b671345) (w 0x1f5c3ea858d0f8e 0x2d9e3e286db0f92 0x2da42534b6b8b86 0xb043e68a27057e))) (q (q (w 0x1b6c3e48b670e0e 0x230422c4b6996d6 0x1c8c18b85331183 0x24cc3e38b6b0fa2) (w 0x2da43e98a87136a 0x2da422e89a296d3 0x1b6c3e48b670e0e 0x2da616a83fa96cf)) (q (w 0x2dae2e185330fa1 0x14924eec9dd16c9 0x2db625083a3073e 0x2dbe16082ff1691) (w 0xb8e16082e31691 0x2dc615f85010e61 0x2cd636d8b350f91 0x2cd421d8b6f094d)))) (q (q (q (w 0x2cd636d87c916ce 0x29a458d842b0ea9 0x28743c887cb0236 0x24cc34a845708aa) (w 0x13bc54388b51112 0x1f4250ec7c708ba 0x28743e788850f7a 0x1ccc20583af0f8e)) (q (w 0xdcc18483a505fe 0x2374253845d0fa6 0x10ec17a87d70946 0x1f245b38b350e0e) (w 0x3ec20846db8db6 0x22c0a58732943b 0x4f409f87930eaa 0x3d45574b358f8a))) (q (q (w 0x4fc013808b12a2 0xf841264b67827a 0x2dce03c813e87c3 0x138c27080310339) (w 0x9ac120822e96eb 0x3e40cd824184da 0x9bc20a85be96ef 0x103c07a895096f3)) (q (w 0x83c1d44b7b9556 0xb2a5bec5630362 0x125a21fc43f0872 0x2b2a5bfc46d082e) (w 0x27d25c0c4e10602 0x13fc5688b8387d2 0xf8c1a08870970b 0xb0428389f490e3)))))) (q (q (q (q (q (w 0x2e262a28562970f 0x2bd25c5c50313e9 0xc244fa4b8d8362 0x1bcc2b64b8f8582) (w 0x223459e4b918e4a 0x1f1c23187d5167b 0x13b426a4b938f92 0x2e5e14185be972b)) (q (w 0x2bd25ccc24f0b45 0x2df42918547158a 0x27d42e085a1058a 0x2e6e3e684ff15a2) (w 0x48422b83af1611 0x1dd424d8b350222 0x22d438c86bb0d6a 0x2c263e284631112))) (q (q (w 0x1f4c1bf87c70faa 0x2e4c3e282e31736 0x2e4e3e486db069e 0x2cf63ea8b3d0f8d) (w 0x44459a8b670d8d 0x2e1c55b83af08ae 0xdfc1c087d30e66 0x1b6c1a787cd1612)) (q (w 0x1f143ea88b50d6a 0x2e4c3e38463167a 0x1ecc5b64b098f92 0x2e1c29288b50d6a) (w 0xed436d8b090f9a 0x14923d9c7c70faa 0x156a59ec2c1058a 0x2caa5b3c45d152a)))) (q (q (q (w 0x1b6c59e87cd1716 0x10025c5cb0916db 0x2e2c3e782d5163e 0x1ad45b384570222) (w 0x222445a86e10d4e 0x1ecc4fa87d309da 0x2c2459e86db0f9a 0x1ece3e387d5076a)) (q (w 0x1f344fa83031655 0x1ecc3e28b3d1692 0x2b223d9cb090db6 0x28641bf85330ace) (w 0x118c3de83170fa6 0x159e3e887d50f8e 0xb44025853912f9 0x1344290851b05b2))) (q (q (w 0x159c27f87cf0956 0x1ad436789b514ee 0x1c9454383b30776 0x1f043e587bd116a) (w 0xc5c3ea86db0f22 0x13b43e384630fa2 0x14cc5be87d28acf 0x162c2d085d90a62)) (q (w 0x16ec2e082c1058a 0x1f34444871313ea 0x118c3e886db069e 0x1ecc3e485670f8e) (w 0x27d622e8a948acf 0x1f1254acb6d0acd 0x2ccc16682d51692 0x26d4513851b0a62))))) (q (q (q (q (w 0x1c945438a190d9e 0x1f3454a87cf0956 0x1ecc3e883170faa 0x146e2b38b3d0f8e) (w 0x29a22b3c3b31609 0x15b42b985930172 0x52c5a740b98ace 0x2cec3e987550d8e)) (q (w 0x1f1c231851b082a 0x104c26e826a8f67 0x1ece3d987c89433 0x19fa54ac3b516d1) (w 0x15cc2b884ad0b26 0xb3c3df82690432 0xff41fd80e101d6 0x1c9435386f3152a))) (q (q (w 0x1f043e585b9116a 0x1f344f7832b082a 0x10f43e283b50eaa 0x1f5428d86db0f66) (w 0xb3c05c467f8f8e 0xfec22a845701d2 0x1a9c35a86f307fa 0x2e61da88b50e4a)) (q (w 0x4f2564ca271711 0x29a422d8b058222 0x38407280e9059e 0x1ad423383fd07f6) (w 0x12a445a80b90d4e 0xd3c3c887cb1702 0x1f141da8755082a 0x146c36d87b3087a)))) (q (q (q (w 0x144c33f87c70faa 0x19fe3948a948173 0x1f3a394c6f30e49 0x10f43e2867f0172) (w 0x1f1c28d84150f66 0x2d0205cc6db0faa 0xc5c45a86a70d6a 0x1f141da80b90fa2)) (q (w 0x146c20a87b3087a 0x2e636d87d50f8e 0x2dd228dc59f172d 0xc1c5b847b3958a) (w 0x2c262ce8445158b 0x11122a4c54915e9 0x7a409b4b1f87ba 0x29dc0888b349657))) (q (q (w 0xc5c45a86c70d6a 0x2e41f785c30fa2 0x2e2599c4150f92 0x2ccc1a84b418b86) (w 0x1e443e087cb08c6 0x10543e480b90aca 0x2cce1bf86fe86a3 0x26fa1a8c3510f8d)) (q (w 0x1c4c24b85d906e6 0x22244dfc4630d76 0x1f4c27f8ad10b16 0x118c1a886db1676) (w 0x170c3e84b4f8f92 0x1b845b4cb3316cf 0x13b427f88890fa6 0x2db63e480b90db6))))))))) (q (q (q (q (q (q (q (q (w 0xaf41bd82f906b1 0x14e453b83d10176 0x170c3e883170f7a 0x1ad42dd858b0bb2) (w 0x222445a87130d2a 0x2e42b287c10f96 0x1f2423183510db6 0x2ada5a7cb6d169e)) (q (w 0x2df63e887bd075e 0x1b843e48b690fa5 0x2da605c84ed1112 0x2da428385c316f9) (w 0xd4436d80b9069e 0x2d3c3e287c908c6 0x162c5b585d8969f 0x2e41a88b4f0b76))) (q (q (w 0x1c4c3e484630db6 0xbe415e4b699112 0xbe624b835907a2 0xe0439981b1041d) (w 0x14e453b80bb05f2 0x2d043e883170f7a 0x167c2ec8b690fa6 0x2d3c2dd85c10b16)) (q (w 0x1aec38986950d6a 0x1f043e58889116a 0xd4436d80b90aca 0x25f2107c7c908c6) (w 0xdec1ba80450036 0x29dc1af83b1076e 0x118c18b87bd0dbe 0xb5445a86b50d2a)))) (q (q (q (w 0x1b3c16a84d516ce 0x13b45b687250f9e 0x2e43c887c10f96 0x16ec36d42f98f92) (w 0xfcc54e435186a2 0x176429889bf0ac6 0x14cc3e984630e26 0x2d043e883170f7a)) (q (w 0x1a541a8858b0bb2 0x118c44488b50e26 0x1f1c10782f90f92 0x158c2a38b8c841f) (w 0x110c18484a685f3 0x1b6c05c820f0e0e 0x14cc5a087d086a3 0x162c44487130bb2))) (q (q (w 0x1c1c22183510b76 0xd4636d820f0172 0x17042cf82f90e61 0x1f4c51385070b76) (w 0xafc59e87cd06a2 0x83c05c87070886 0x117425142f98db6 0x1c1c22182f906a3)) (q (w 0x2e636d80b9041e 0x15aa107c6370be9 0x24c09f42f9854a 0x115a2b5c11107e7) (w 0x1a9c35a83fd1642 0x26fe17384e08db7 0x2a0404987930281 0x1e4e0a58b350e66))))) (q (q (q (q (w 0x2a061b483011559 0x29843c9c3ef0f25 0x2a7605c87c30eaa 0x2d0620a8b358f92) (w 0xed436dc6db1169 0x1f545a087c5169f 0x1d525a0c7c7082a 0xebc5bd47938f26)) (q (w 0x13425b4c45516cf 0x2dae16687cf0956 0x102a5b6c36911e2 0x299c1d78ae116d6) (w 0x4f25b5cb6d0622 0x2dee07a8b6d823e 0x2e43e1836d138e 0xc945b38a6696fb))) (q (q (w 0x1c643ba8b7d0622 0x1c663e880b90f86 0x13b405c87c316d6 0x2d9e3ea87250d9e) (w 0x10422d0c5a10b7d 0x1c62450c2e91142 0x14c42b187d30a66 0x1f5444487130bb2)) (q (w 0x1c665b385bb0b16 0x1aec5b3c7930935 0x2d0438c83731112 0x1c6605c87c30f92) (w 0x2d0649286890639 0x1f143ea888d169d 0x265a38cc7c90e32 0x1c643e3488d8842)))) (q (q (q (w 0x2284577836e8e33 0x15624cbc2e711e2 0x7c16d46c18d82 0x1042577c3fd07f6) (w 0x2b8417389970196 0x2dae3c987c4932f 0x29d25bec8a112a1 0x2a3454e4b8981ee)) (q (w 0x1c643eb87c91717 0x1f145a787c6971b 0x1c645c689590faa 0x2d3e2e187198f92) (w 0x166a5c6c2870565 0x176437dc65d0df6 0x1b6c15087130762 0x1f043e587231112))) (q (q (w 0x1f4c3e885330aca 0x2e43e18b6b0f8e 0x126424b83850712 0x1c643e48b4f1122) (w 0xcec4ef4b4f8fa6 0x16cc27c85fa93bf 0xe141c4826f0d06 0x1aec38084970566)) (q (w 0xec414f82a10546 0x1f1436d87231112 0x1f4c3c887c10f96 0x2d3c2e187c7153a) (w 0x13a236dc7c90e32 0x38457d479189da 0x265c1b98b6695f7 0x1f0c20a8891155e)))))) (q (q (q (q (q (w 0x1e41b649978172 0xf6418a86fa969f 0x26d437585d91182 0xa8437087130d6a) (w 0x1c8c44488b5150e 0x170c3e387d10a66 0x1f4c2b287c10f96 0x1bea18ac9970f9e)) (q (w 0xdb2375c23d07b2 0x3dc2074723864a 0x1bac2ec48c1878e 0xc5436d46eb8bbe) (w 0x1b6c54687c90e32 0xcf42b143158f92 0xe4427f88f1067b 0xc8c04b836c8db7))) (q (q (w 0x16f42ce84448647 0x13a24cbc4ff050e 0x16f4166826f1392 0x1114075859d07fe) (w 0x19a434f87c50eaa 0x265c36286bb0f7e 0x1a7e27f87c90932 0xb14399839d0e61)) (q (w 0x1f243aa84450296 0x1f0c2e18ac50d3e 0x1f2438c8a9d0172 0x2a1234fc31509fe) (w 0x2a0418884590ad6 0x125c45a83730d6a 0x22243e386bb0932 0xda2362c0b90f86)))) (q (q (q (w 0x2a7436247338642 0x264e1c889928d8b 0x1a7e3e4869f0d89 0x2b44570857b137d) (w 0x9842c4457b89fe 0xf0c2ce840f0b7e 0xe441918b7c8d8b 0xe5c2838730932f)) (q (w 0xe5c4f24a8d8596 0x2a761e3840e93cb 0x15224b9c2bf12e5 0x158c398859f0362) (w 0x152627f8ad10b82 0x4445a9824d0ee9 0xcec19f87c708b2 0xafc1628aad0622))) (q (q (w 0xb042a58aac867f 0x22d435a833f151a 0x170c3e6854914c2 0x2cd456e80b90f86) (w 0xc5438c87c90d3e 0x25441918a8c867f 0x12d43e688c10d8a 0x22843eb85c30af6)) (q (w 0x152605c87c3082a 0x2da41e3851510e9 0x13b43e38323132e 0xbf437585310ac6) (w 0x15943e087cb0936 0x1ad444487130d76 0x1f3c39286cf116a 0x10542e187d10af6))))) (q (q (q (q (w 0xcac05c87c30fae 0xc8e05c87c30f26 0x16fc2c480c91199 0xf0c2ce8515881e) (w 0x1f342a48323151a 0x10542bd85c3096a 0xc8e05c87c30fae 0xf0c2ce86c50a29)) (q (w 0x12d41918391151a 0x1f0c3e6857b0b86 0x2abc20a87d70172 0x1f5c38c87c9067e) (w 0x25dc1b74323862a 0x4fa19fc2e711e2 0x15261b8851580be 0xaca2a5c2430459))) (q (q (w 0x854542457b849e 0x1a7e2d3895914c2 0x1a7a19ec33d0e61 0xc8c18a87c91716) (w 0xc8e19d89f2862b 0x1f1a34fc8990b65 0xc563e4831508c6 0xf2a362c09306dd)) (q (w 0x32c57046eb87ba 0x29d238cc2e70822 0x227a3c9c0cf018e 0x16b23e0c4e10616) (w 0x1a9c37a47cb8e02 0x21d6049836c8deb 0xdba4a8c1ab0339 0xed41fe495985c2)))) (q (q (q (w 0x265e1da83fa92ef 0x2a1616e83c70815 0xc5459e88ff0949 0x2a363e680b90f86) (w 0x13d62c683b509e9 0x2d324b7c88912dd 0x47c4e787bf09ea 0x1f5c20a87c7138e)) (q (w 0x27bc4f487c50eaa 0x129c180836f1386 0x23fc54684790a4a 0x2e43e18315167a) (w 0x2c943e344f58f9a 0xa6a292c4f50eea 0x3ac12e477591ca 0x23fc24084a4938f))) (q (q (w 0x1f3405c87c3167a 0x1f5438382bf09ea 0x270a05cc3150a4a 0x86413343158602) (w 0x149608c845689eb 0xb2a546c3b51565 0x17a43e44aad87d2 0x1a8449987b6955f)) (q (w 0x10f43e283b5152a 0x1f3c3e6841513de 0x141c27f80c30faa 0x179c3e985e50fae) (w 0x1f0c3e384a70172 0x17fa061c0b9155e 0x1f543e884b10d4a 0x11042cf8ac90f8a))))))) (q (q (q (q (q (q (w 0x105422189ef087a 0x2c3457a85c10b7a 0x158c298820d0426 0x1f0c3e387cd0186) (w 0x1f5c2f387d3155e 0x1584061c0b90bca 0x17fe05c85e70fa6 0x17943eb84410cbd)) (q (w 0x30c51385ff0172 0x2abc3e685e70fa6 0xd1c2b140c38172 0x3ac35745ff8596) (w 0x1a862f480b88cbf 0xcec1a38ae31501 0x1f344f7843d094a 0x1f4c1cc85e50fae))) (q (q (w 0x1f2406180b90bce 0x14bc2e246a58d42 0xe6435284a68f6f 0x2e406185e70fa6) (w 0x138205cc6a10f92 0xe3c4f740c389fe 0x1a9614585c08d43 0x16fc15983e91731)) (q (w 0x1f3e1f285a28f9b 0x1b0423f47d18b7a 0x93c2de46c1871a 0x2abe0df851c952b) (w 0x177a559c0930281 0x6d42884af5854a 0x165c58c4b0d8616 0x32c0ac4b258b32)))) (q (q (q (w 0x10843ab4b35805a 0x2d3608f8796967b 0x2d4e3f784250ead 0x1d5a498c931092d) (w 0xe4c1944b67828e 0x13e458c439386e2 0x4845a64b6989ee 0x11e423b82ca969b)) (q (w 0x4c008879696d7 0x7fc4a84b7d8fca 0x119447149518052 0x2df60068b7c91c7) (w 0xf22086c0d90219 0x6841004b8b87ba 0xed449b4b9394f2 0x26241004937932e))) (q (q (w 0x110456489ee9313 0x2e6e050836e972f 0x2df256bc3dd15ad 0xe6c2524b7d8fca) (w 0x2e7e15582b2973b 0x9605981b30049 0x6ce15682ab16f9 0x10422d4c5a90bb1)) (q (w 0x4025d0c1410056 0xd1c4f34ba3801e 0x1cd404987da974b 0x1da5d3c38d06fe) (w 0x2ea6098813303da 0x1e5a5d5c11912c1 0x272a5d6c0c714f6 0x2ebe1528961133a))))) (q (q (q (q (w 0x15ba5c1cb830b75 0x2cd42084bb18442 0x88412d4b358816 0x195e32b81f89767) (w 0x22be4eb81c3115d 0x26525dac0a112f5 0x1bac20849958372 0x2ede07d87a68dd7)) (q (w 0x22ea0aec0c902b9 0x5b40e94bb981f6 0x6864c48b930342 0x6825ddc0c7027d) (w 0xdba0d0cb9300ba 0x26224b2ca0512ca 0xdba5dec20100ba 0xba44f58a0511a2))) (q (q (w 0x27ae5da814091a3 0x2e4a5dfc53b0bb5 0x17c02e8a0505ce 0x3d43d38bc1827e) (w 0x22ec4f58bb901fa 0x9aa5dacbb512f6 0x5641004bb9832e 0x3ec4684bc382b6)) (q (w 0x2f043d148d18142 0x23444f580fd01ea 0x25ec050882d102e 0x23465da84850906) (w 0x1e8a2a4c0970a91 0x262a4f5c0fb01ea 0x27ac0a0813d0f26 0x22ec4bd82e70a92)))) (q (q (q (w 0x13ac0d7819c976b 0x274504419d89c2 0x3f40a0813d1316 0x6be45d897b11a2) (w 0xabc1594a09976a 0x5bc0b681b11783 0x12a42c48834978b 0x1b3c14c84d70442)) (q (w 0x193c328824f11ce 0x83414f81f90026 0x1f1c58e81850566 0x92c2db85a4978f) (w 0x12a441a858907ca 0x1b3c12c84d70442 0x7e22d2c26f11c2 0x2f145e385a50ca2))) (q (q (w 0x33c209840f059a 0x4f4088811f019a 0x25c4c5809313d6 0x22ec4bd890700f2) (w 0x270446887c7030a 0x169650487df176a 0x2572483c8f903f1 0x20c42afc52f0abe)) (q (w 0x135c25481f50386 0x225c53d8549059a 0x9bc12e866511f2 0x50407087c7030a) (w 0x2f1609f805f00ba 0x7d45e3c98d0535 0x170c4188bc98386 0xa7c4978221106a)))))) (q (q (q (q (q (w 0x27ac0888bc50566 0x16940a0813f01c2 0x270450487df030a 0x25ec46887c7176a) (w 0x2f2441f45a59176 0x24bc11088430b86 0x23443e482b3053e 0x4fc08885a50906)) (q (w 0x29ec25b855e9413 0x2ed602f805d0b86 0x20fc5e2c1c303e9 0x97433288f9176a) (w 0x1e9c09f8a0904de 0x22ec07d80f511f6 0x614265897b069e 0x23442d284830f92))) (q (q (w 0x234448387c891f7 0xa6c0e1883e920f 0xacc421829f0b86 0x97412f826f0442) (w 0x44448386650cea 0x23ec0a0813d00f2 0x169424187c9030a 0x170c41f48fb91a2)) (q (w 0x70c5dac8431413 0x1f2414c829b0442 0x241c33a82a511a2 0x262c088811f0f02) (w 0x3840a0813d00f2 0x120c3e4818511f6 0x4f23e4c8d10b4a 0x502468c0f50f26)))) (q (q (q (w 0x262c3d388fb81f6 0x25ec173854911a2 0x22ee2d284831176 0x1f243f041af835e) (w 0x120c45d89c1035e 0x27458741af8b4a 0x1f2604e895e8b4b 0x22ee0fb898d052d)) (q (w 0x1d4a468c30b09d1 0x13aa483c75d01ea 0x5ec535497b85ce 0x2636173819c9317) (w 0x5bc0d6822f04d1 0x2a820d6c241033e 0x17845d5846b054a 0x61c0bf897e9383))) (q (q (w 0x2c3e11085709543 0x7d40fc807f0389 0x2f2e4ab88589793 0x2f362e184b70a5d) (w 0x7d25e7c9830ae1 0x88412c4bd1922a 0x13144df884897a7 0x12ec4bf49bf8986)) (q (w 0x20c0fc4bd58576 0x6b4014824097af 0x90620a8b5a835b 0x2d6e014802b09d5) (w 0x103a5ecc38d10d1 0x235a5edc3c507c6 0x2e8a5eec0f901e6 0x2f740a14ba38012))))) (q (q (q (q (w 0xa5c0bd84f497bf 0x13d648a860503ea 0x9ac13380f902b9 0x2f8e0c2883c97c3) (w 0x138a170c2e1136d 0x3e454149b789fe 0xa5a5f2c26904ce 0x23fa5f3c21b0542)) (q (w 0x24425f4c4a708ee 0xdbc0178beb818e 0x2fb65198141027e 0x28f62de8ae31479) (w 0xc0417982cb1462 0x129c1f181ef1206 0x28cc5f6809d0126 0x17742c585df0a62))) (q (q (w 0x11742f082b3053e 0x20d25f7c1af094a 0x27bc2e188370cf2 0x24745f786c91386) (w 0x2fb403c81f90c9e 0x129c252845d07c6 0xa7c51989030bc2 0x9725f7c1af0566)) (q (w 0x3ac13c8b1b1212 0x1a8441b8a4909de 0x122448185e1082a 0x6bc1cc8a4f06e6) (w 0x11dc1574bf19466 0xacc0f38bf10946 0x28cc0d7890311fe 0x5045f5813e97e7)))) (q (q (q (w 0x2fae274836505d6 0x6ac0da8bf3148a 0xe641cd8b1d02de 0x122451981af17de) (w 0x6d45f54bef83de 0x6bc1cd8399163a 0x149c1944beb9466 0x6145f58a4497e7)) (q (w 0x2fae0f78bef02f6 0x9e441b8441094d 0x138a5fac1af1492 0x28f45cc85b50aea) (w 0xacc04989ef068e 0x20dc5f684a7094a 0x28cc48181af04f2 0x129251ecbf50ebe))) (q (q (w 0xb7c2538b9993be 0x2fd60d7836d06de 0x199c0e086250071 0x20d4110825b1176) (w 0xa9450088310b86 0x2fde3fa87a11056 0x3ac5718bf9949e 0xd1c3bf8a49088e)) (q (w 0x28f4165832b08f2 0x1cf403c81ef02f6 0x6145228bf50126 0x1224519890317de) (w 0x12941f1845d082a 0x234251ecbeb035e 0x5ec51e88d185be 0x28cc5f78185148a)))))))) (q (q (q (q (q (q (q (w 0x28f60d78beb094e 0x9a25f5c2211069 0x5025f7c0f313f6 0x1e8c04e8bf5805a) (w 0x28f43ef8be117de 0x4fa51ec4891466 0x2fee3d18123013a 0x2ff607c80f31221)) (q (w 0x170c5ffc58d1069 0x30044b088309803 0x292441b84250b62 0x19444738881050e) (w 0x9bc2f081f90c9e 0x47c3bf811100f2 0x4f4066826d02f6 0x27424488f511ee))) (q (q (w 0x28f45198bfd0282 0x2fae2e18bea9807 0xcec1a4802506d5 0xe6c5f64c0593de) (w 0x301e51981af0126 0x2fec0c28bf115d1 0xdc45f984eb148a 0x23fc3d1802d005e)) (q (w 0x4fc5f680c7071e 0x122451989030282 0x2fb60d78c031202 0x170c5f583f11069) (w 0x22bc41843f18912 0x1784350883707e2 0x12241b9890104de 0x6bc1cc8a4f1206)))) (q (q (q (w 0xa9c0e24bf19466 0x7dc2ef818302fa 0x1b8c48a891d03f2 0x17844eb85330dda) (w 0x3ac486855a838b 0x20dc2dd8a4909da 0x7144188beb07e2 0x11741f484770efe)) (q (w 0x23fc5278bf10946 0x240c2f083730732 0x240413787f51056 0x23dc05a8079035e) (w 0x28cc04e848911ea 0x3ac5fc877e838b 0x292419584791592 0xfc441b89ef0b72))) (q (q (w 0x9bc2448903035e 0xa9e1f1845d082a 0x122452480eb17ed 0xcac20a890104de) (w 0xf8c22e877f0902 0x1e40e284a7094a 0x6bc603873d17da 0xfc62448a3d1806)) (q (w 0x270c07082df1481 0x11e409e89ef0596 0x240c2a783f1023e 0x27447a88f703de) (w 0x129415383e31466 0x2fb403c81c5094e 0x6bc2448c070e7a 0xb7e51e8c031202))))) (q (q (q (q (w 0x29c42dc830b088d 0xf8c48182df149e 0x71425384a5054e 0x301c39e8bed00f2) (w 0x300c48081af0912 0x1a8425241c5947a 0xb7e0d784a3054f 0x15642f885410be9)) (q (w 0xe1c01980d501a6 0x178401c810f0216 0xdc41ca82f287e3 0xbca2a0c1af06da) (w 0xfa44e648f78606 0x129c1b988ff0ab6 0x1054212883705be 0x122448181af0bc2))) (q (q (w 0x1a842e0490d9466 0x13dc59249cd850e 0x13b44e688370b62 0x29ec1b9855b0ab2) (w 0x1c2c0a0813f1746 0x178448683f10c4a 0x1e844158903035e 0x25c58a80410fea)) (q (w 0x5142448a33038a 0x1c320818c87e3 0x35406980331792 0x3004085810f1062) (w 0x20ac2f084250b62 0x51424487f50f42 0x1a841f485be921b 0x243441b82df050e)))) (q (q (q (w 0x94c2a088ff0996 0x4fc5d1805f14f6 0x245431388810282 0x6bc1f886ed0dca) (w 0x2c5402080091206 0x122451981c5012e 0x79c0b782ae87e3 0x9bc2a0c2b3163a)) (q (w 0x4940f7854f07e2 0xc0445543f1814a 0x129c252836d07c6 0x1b960d7839906de) (w 0x13e4312870b0b65 0xa1c41b8425006e 0x2c7424485e104de 0xfc40d181411746))) (q (q (w 0x293c0f780a5028a 0x25c58a89030dca 0x280a1f8ca33038a 0xfc439e839b004a) (w 0x6bc09f805f00aa 0x28cc0e280970912 0x1b9618082f287e3 0xfc624483f10ebd)) (q (w 0x1dfc385c121027d 0x28cc0e2809707e2 0x251417941c58912 0x242a4805d1746) (w 0xa6a179c13f0282 0x9e414f8a4512e2 0x2c3441b813709ca 0x128c16f841507ce)))))) (q (q (q (q (q (w 0x14ac5fd807708ee 0x28144b281b90396 0x2404016802f0402 0x29241798bfd0f46) (w 0x50409f80c70222 0x23d40e288f3148e 0x122447f838f0736 0xe6452783951206)) (q (w 0x1e8a0e5ca33035e 0x72c1b78a7b005e 0x23cc0a0813f018e 0x28cc0e288f50912) (w 0x18c032897e838b 0x196255856e80c7 0xd720e5c5070ac5 0xe0c2ad43f185aa))) (q (q (w 0x14ae32981fa89cb 0x1f82329c1851225 0x26f405c48ab97c6 0x23d62f3855491e7) (w 0x1af2480c37f06b5 0x26e42f146bd8bde 0x25c6103874a921b 0x2154008800d0d01)) (q (w 0x814101800c9373 0x814101872a937b 0x280e04d8140939b 0x5aa51ec3df0795) (w 0xbba520c0950136 0xf7c1e44a4596be 0xe041c688109793 0x1e3c218874e97c7)))) (q (q (q (w 0x20dc218875e97d7 0x2fc6073803897db 0x2fce2fd86cd02f1 0xd6a5fbc31706b1) (w 0xd1409b4bf9862e 0x525fdc479094a 0x300604d8091012a 0x32601c0fd124d)) (q (w 0x802603c2890516 0xf141654c09832a 0x22c0468926878b 0x11c43bf4c0b81fa) (w 0x16344094c0d88c6 0x30462c6874a981f 0x304e2518a2f0901 0x1f9a351c6a312ed))) (q (q (w 0xb543f34c158956 0x30660a28734982f 0xc1260dc0830e69 0x1da60ec3190626) (w 0x307e09781330692 0x2b2a610c415094d 0x308e26182c3098a 0x309615f82c10901)) (q (w 0x268a4adcc0d12b5 0x10542514c27984a 0x30861b98c209853 0x30ae1d083a50595) (w 0x16f42df830b15a5 0xb0456985c0985b 0x30be61685a307ca 0x126a1d4c2c50751))))) (q (q (q (q (w 0x13bc2ab4c3186fe 0xb045138b709867 0x30d651384a096e3 0x1aa261bc9b50a39) (w 0xc5c22c4c39922a 0x128c1f48c129877 0x2d2400582f0987b 0x14cc5494c3f8796)) (q (w 0xc2c2884a938bce 0x14720dbc5b9036e 0xc044424c418386 0x14041654c438616) (w 0xa1c1334c458a8a 0x31261848510988f 0x312e3a984250d35 0x2f2a626c15917c1))) (q (q (w 0x22c2627c83b083e 0x108442248b1883e 0x2062628c8b10ede 0x3cc4fe489d913a) (w 0x128c1848aac93fb 0x8ba629c4a7145e 0x15fe122857f01a2 0x315618485610a19)) (q (w 0x315e16082c50755 0x3166628889d104d 0x316e3ad84211005 0x2ada62ec24504cd) (w 0x1da2181c40b0606 0x210a62fc83f0842 0x562630c76d0842 0x3241174c638022)))) (q (q (q (w 0x15ca632c26b04ce 0x1bd61da89770dea 0x23de47b8c5506dd 0x21ce15f832910e5) (w 0x301c00880130d71 0x319e1458289109a 0x31a620a85c118b1 0x7da349c5ef0d25)) (q (w 0x1c9c18f88f9009e 0x125c49284630d12 0x1a2a18fc2b716fe 0x224418f46478c8e) (w 0x156c2ac84bd0a7a 0xd7416788a70bde 0x17bc243869306b6 0x8345be431f86fe))) (q (q (w 0xdfc3ed46898426 0x8445be468b8fd6 0x10dc47f46938416 0x27a425348a7894a) (w 0x289c615821696ff 0x7161f781c498d7 0x28f256bc40515ad 0x13145694a3d819e)) (q (w 0x2f7607e8bdc95a7 0x275a44ec8b11139 0x4c39548b18bce 0xe5e1cb81ca8e57) (w 0x272a33cc5e50cf1 0x12244bb49cb8bce 0x1b7e24586de92ef 0x2e1a4ebc30716dd))))))) (q (q (q (q (q (q (w 0x6bc05c4b6f8586 0x2f7e45f8bde970f 0x30c25eac15717a9 0x131c6224c318bde) (w 0x1b2616286c8988b 0x2dda15ec2b90579 0x130437d4b778016 0x2cce2f78b328df7)) (q (w 0x19fa5a0c2b71681 0x179c5d7467f8916 0x314e2628c52975f 0x226a616c9571859) (w 0x24509489b8bd6 0x297e2f28a5e9427 0x2cea5a2c48d1689 0x12fc58c4b3b8bde))) (q (q (w 0x1b062f786c09633 0x2c925b4c4bd16d1 0x5445504b25897e 0x13ce25e84f29543) (w 0x223258dc5eb1635 0x12244cb488d890a 0x24062438900932f 0x2cea618c4871861)) (q (w 0x122c3de4487890e 0x24de24489368f7b 0x22ba4b2c0a112c9 0x29e447b48af8bce) (w 0xe04041835c91ef 0x2cc2242c48505aa 0x47c60f4a79804e 0x36e00782ab01b6)))) (q (q (q (w 0x2cc61448a950565 0x266259dc5c30fd9 0x12ac269499980f2 0x31b60048afe983f) (w 0x1352637c9ef15cd 0x3cc52d4c7185aa 0x31ce121826894b7 0x3194117800b033d)) (q (w 0xbc6178841098eb 0x9aa63bc58316b5 0x47c4e74c79804e 0x31f60cb8c2c98f7) (w 0x9aa030c0610be5 0x14a42584c7f98fa 0x138c5af85109903 0x1824335827e96bf))) (q (q (w 0x19ae52d80128c13 0x1282641c0950e15 0xb0416283df0756 0x2ae04080aa990b) (w 0x284a643c1ab18c9 0x13fc2de4c8980aa 0xb8604e82e09917 0x562646c0f91899)) (q (w 0x2f0a647cbe1032a 0x201a648c0f301f2 0x502649c73f0706 0x27c4454c958122) (w 0x16f41228268813f 0x32661528678992f 0x326e42f84ef10d9 0x327642d84ef10cd))))) (q (q (q (q (w 0x26f400880131785 0x32861018205193f 0x26f400880130cf9 0xa04651c2050406) (w 0x4c34d4ca59092 0x329e42c800d0022 0x6c41018281050e 0x291652284ea9953)) (q (w 0x17ca5b1c0f316c5 0x24a2655c009064a 0x2846478c9116c6 0x323e2e184b496c7) (w 0x292a648cb250bbd 0x16344124a4b964a 0x32be18b8520995b 0xd2e2b1834b0e61))) (q (q (w 0x27a2658c3b50ad9 0xe2c58c4cb388f2 0x21642c688548717 0x1a6c2c689b8996b) (w 0x32d400680110026 0x44009815e996f 0x2d7a65cc4c3001a 0x4c0ac4cbb832e)) (q (w 0x204a65fc011197b 0x21a2660c74b0706 0x11ac41b4cc38b1a 0x11ac41a4cc58f1e) (w 0x18bc38e4cc78f1a 0x332e2c687ee9993 0x16ba5a9cb530fb9 0x3540314ccd89de)))) (q (q (q (w 0x34e095812901a6 0x1c164e587051161 0x31e2667c42512ed 0xc1c2e04c798052) (w 0x3dc1344cd18612 0x33560cb826699a7 0x19e266bc4251135 0x2ca266cc5e5151e)) (q (w 0x336e28487d18fa2 0x33762de87cf0b81 0x1c1266fc28b0a0a 0xa2c2de4ce186e6) (w 0x338c1448cb899c7 0x1a541af4ce38b7a 0x2f1c0fb4ce5916a 0x28043b48bcd0372))) (q (q (w 0x1e43b582a50232 0x23c43b2836d13ce 0x11e43a789e30eaa 0x10ec4f489df068e) (w 0x1d943af8a2d1492 0x28062d3849f08ba 0x21c41ef8ae11491 0x339e0d7876511fe)) (q (w 0x25c4f487190ea5 0xb9c478836f0676 0x339c3e481af0eca 0x129c0d74ce79492) (w 0x33ae2b285c499d3 0x6bc676c43d094d 0x28042534cef9492 0x280667781af0ede)))))) (q (q (q (q (q (w 0x19e43b485c30ed9 0x1b8c48e82a50e0a 0x1dbc27785e10ab6 0x11dc5248ab90e9e) (w 0xe6447f876b07d2 0x1d9c5008373072a 0x6bc22e876519ce 0x3ec4834705945a)) (q (w 0x4c3a9490787de 0x1d9400687650022 0x4400686b89403 0x56a524c84d0026) (w 0x1e6a673c013001a 0x202c0098011001a 0x20340c287da99df 0x33ce1b6880e99e3))) (q (q (w 0x7d267ac4ff16e9 0x22f2378c56f0de2 0xc5c4144cf7922a 0x27cc5554cf9900e) (w 0x33ee041881293e7 0x103a67ec1c30fd1 0x343d34cff81c2 0x1cb2680c0110026)) (q (w 0x1da681c149028e 0x341609b813300aa 0x1f6a683c5ed1125 0x525fcc7e917f2) (w 0x17b424b4d098022 0x20ec6804d0b8862 0x1a4647086909a03 0x44009800d0cf9)))) (q (q (q (w 0x9e43b44d0d9092 0x1d9a688c8671a1f 0x4c4dc4d1384f2 0x345e13c876c9a2b) (w 0x237e0fb88df06b5 0x178a68cc2191579 0x6144304d1b97a2 0x33dc2f14d1d8fde)) (q (w 0x347e2f3872699ef 0x97a690c3e51185 0x8ec0b24d23843e 0x1a92692c4c1034a) (w 0xed45874d278a0a 0x16bc2668bd2961f 0x22242f187010cd2 0x166c32d86fc9a53))) (q (q (w 0x16ea32dc237044a 0x216a37ec4c9098a 0x22f43f48d2b830a 0x14cc6204d2d83f2) (w 0x2cee59d87e89a5f 0x256647f809d12b1 0x34c62f383830dd1 0x2d7a3bac77508b1)) (q (w 0x22642d74d3382f6 0x34d6236865c9133 0x2aea69bcc591135 0x11bc69a4abb88ba) (w 0x16342cc8bf29a6b 0x2b360cc8acc9a73 0x7d40fb801b0319 0x16a62d48496831b))))) (q (q (q (q (w 0x34ee13b82730bf5 0x176a69ecc59111d 0x2ec22d5c5570b56 0x257a69fc825195a) (w 0x175c24d408f811e 0x24409f45d78ab2 0x350e36c851c9a83 0x29126a2c4630935)) (q (w 0x4845144d4796b6 0x352e62c8a609a93 0x347a2a1c60f0a85 0x129a6a6c5331a86) (w 0x11dc6154d4f8736 0x354e2538d518946 0x3556070817b04bd 0x2c560bd8b1504b9))) (q (q (w 0x14662ef851908b1 0x289a6abc0c70201 0xab43cf4a4d949a 0x1b9c46c85d69ab3) (w 0x206468f88b5071a 0x35622ebc5e7035e 0x31646834d598556 0x341e40c81af104e)) (q (w 0x4fc51b82f30245 0xbce6138a330142 0x16fa6adc6e71a3d 0x10546aec59f0512) (w 0x20641c686c11a0e 0xb44c446c1835e 0x50409081011abf 0x358606d8a41027e)))) (q (q (q (w 0x200c4f182a519c1 0x11ac54d8311062e 0x1b046b0877d05e6 0x170c40b88210a66) (w 0x80c3cf82070e76 0x82441185e7040a 0x179c1c68d448d83 0xe342388ad899c3)) (q (w 0x35162f381af1032 0x2e7a6b1c0e1125d 0x1df46838d658512 0x341e40c8d45071a) (w 0x2a8c16589591465 0x3414070810108ee 0x9245208a310282 0x2e7c06d826f0512))) (q (q (w 0x1e7c3ee881d1ab2 0x179c5218a509acf 0x359c179877d054a 0x1b0441282211a0e) (w 0x208c39d879f0bce 0x82410282070406 0x359c40c42f38fba 0x1d740a2814b0efa)) (q (w 0x1b0641282210e76 0x1d740a28d610ef9 0x81c39d82f30b86 0x1b0410282030f3e) (w 0x81c10188230bce 0xbcc3ee8209040a 0x1b0661584a685e7 0x341e39d814b0eb9)))))))))) (w 0x2d926b0c4650a49 0x6bc69e4d679622 0x1a7b 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14499438098204019736582),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(16,127242025229758921382625287),(18,936858133631975564),(27,693282995252667918627511648273),(28,3122240455364105195389349438561857214248787978),(40,129660024460957366941220875),(44,1400971),(48,69521130766643865874161798),(49,16616688715103144019930474951534026758),(50,13651113095330943262770),(71,1040445877024596103),(79,936862533691826311),(85,82209907568648541297508359),(92,11677712430),(96,8117522258919379148940),(97,1121528813870399686),(105,25942769225118331704186684376394212782683042488326),(109,815246101091344528),(134,381162111102365694651421744963710412275720),(167,80273610948643),(172,91819019944070),(173,94018043199622),(174,98416425255046),(175,124804368777350),(178,14905419600110310195234),(179,92918531571846),(180,95117554827398),(181,99515601338502),(188,194621209362531),(197,10847144907794660253702),(198,91284746525816695866867752),(206,8523413684433464967302),(207,1035923583082487942),(208,70730646769481062965952646),(214,73148498413213370851410063),(215,1835103),(217,851280396406726710),(219,131957033476281),(226,778327),(228,10994736874783114616842),(229,1121528814205796553),(231,95669055742090),(232,128654538801323),(233,128654404575370),(240,15200603538484795621388),(263,13097638680886774136866),(274,11289920813158069854226),(278,100067639189650),(279,133052988022930),(287,129359342613637189834522644),(288,118207567044679),(294,990908476791406732),(339,9187505493132221030607),(350,282280555275775397087943393298),(365,12027736546106405347334),(367,1121521666306465887),(368,132505044328583),(369,1089998117913944265),(370,8412683688093364576391),(376,69521204589668203077222534),(377,117659959418966),(380,940939013525417476617075908637),(385,8597218685024632193230),(386,2028466291749516060052333485178886),(394,8634053621978312048841),(398,12175328513094859710474),(399,279806488991780444701251198990),(401,1026942225236975816),(409,12322848430735546228806),(414,1085496168627699915),(415,8634116676221453066444),(421,1085496168627699853),(424,15101263965),(453,2292182181531633852519286414000145),(457,70729872118832601561677962),(459,1121528814205788361),(468,8265100726655300206736),(470,8855446076609705607312),(478,916177787583101432530488442964),(479,12470512451469814947858),(480,12470512453668838203410),(482,8412683687543608770707),(496,8117517738275576651916),(502,15101239507),(504,100949106390486919353589774),(505,13892796561),(506,1360145914492403726),(508,1117015865104793657),(543,1121521666105204940),(574,15034196124),(575,106389641527148872540094481),(578,100949106403997718168330257),(579,508960090381549647),(598,194620672491619),(599,194621209395299),(600,16242262243),(602,15705358563),(603,16242229475),(604,136355079839911),(626,13577380161131920351249),(633,2454431560583041301546289728946210),(634,15975709130773248729130),(637,2271889873848535090615370251567138),(638,13282196222757367775272),(645,1117024664621465768),(646,1080992019110232232),(647,1117020816129196200),(648,1117024664621220008),(650,13624262795),(651,2454451368833296749082463522988054),(652,63145347830451359732031829871780257818),(653,1121529912375042229),(658,12765570287955625000989),(661,4722789847075960176654),(672,1080965077316894864),(673,2271899778577775211286597128749090),(676,13893157003),(677,103916064104594),(678,131957301805228),(687,1058470171273412778),(691,2332724719933924086383570313297926),(693,13892722715),(701,16443179189),(703,16443400371),(717,13724918087124272185396),(720,1121515068766748853),(721,134706416484532),(722,13893034119),(724,63145469524913213398990408917239693392),(725,940945655755205035361619640377),(747,67707741613836822458400785),(753,28992077918),(760,14351864145614343323654),(761,8486466158039661658246),(762,14315123789751604543522),(763,14942159955973048975366),(764,15089733908562725388294),(765,15089887040847405711394),(766,1697927436048236573),(767,72846340947973834312122568),(768,16711876777),(769,2810167),(770,3547451),(771,129204361674891),(772,247605237042488134778759692312),(774,3252489),(775,14647165183078376472610),(776,3350797),(780,3252501),(781,3318037),(782,3186967),(785,3449113),(786,3514649),(787,3547417),(789,3416349),(790,3514653),(791,3547421),(794,15680218884401243963404),(795,3187043),(796,3187015),(797,3186983),(798,11745312907),(799,3186987),(801,10884029409635961733186),(802,3219795),(803,2711851),(804,3285347),(805,3318087),(806,3383599),(809,4722830405312002252814),(811,38689795660247136815333390),(812,3186995),(813,36272091640008663909163026),(814,14942313105852063088706),(815,284754017687187865070553219097),(817,1914089222441615402),(820,3547447),(821,8412544060559849750675),(823,3383611),(824,21140340830),(828,1711434386572542012),(829,80273610948709),(830,1035908187906162790),(831,38689869442725882091987023),(832,1089951383434608754),(833,15052993570294320398402),(834,1080944184179867760),(835,702641815480746012),(836,132503366434870),(837,8855364996965891448886),(838,3383631),(840,2744631),(841,100067638911030),(842,3514703),(844,3187027),(845,1116972981198831736),(847,4722911475605470642232),(848,9187505493132019638479),(849,21269980649851854681295169527417667606),(850,136904768684201),(851,3514711),(854,3383643),(855,284754017687187865070553219094),(858,3514715),(860,1053922586415644778),(862,13577312604388730871887),(864,1026944424595849361),(865,136355885326525),(866,114363102445713),(867,53332421574688),(868,123708951339206),(871,3449191),(872,111225898279994892151971879),(873,262474119589653374185372729350),(875,3948044625222411042830),(876,3481963),(877,9187564043225576104141),(878,2271899778577775247328590166507581),(879,100949254004974105169363023),(882,1035947225669755014),(883,3481969),(884,576522881891811408),(885,8929192521607073153170),(887,14056995511447220584504),(888,35063091961341453690814502),(889,3449203),(890,284755831186615783449415794710),(893,297140974714950986839901093940),(894,16711983320),(895,13577380161132121882704),(898,14831837208),(899,1094498417932353582),(901,10537255051),(903,2842959),(904,1418704259151396924),(906,1878071420606185532),(907,172629432877085),(908,1040450275608486035),(911,4722803383716721393744),(912,3383667),(913,1058460275534053515),(914,28186771550),(915,28455207006),(916,24898437214),(917,1026919683100868776),(920,1085496168627699916),(921,1058460275534569670),(937,80273610948632),(953,614091105900292577526392914120),(954,28413151371721600210911258),(968,127006881923177),(969,1040449725315375251),(971,819735405792378934),(973,927821796849270862),(975,963869287847886934),(977,80273610948698),(979,1008886590141939808),(980,963870385950048399),(981,125903880405126),(983,101716839293074),(985,75264192600716640590938286),(987,1090000867363995818),(989,23287824478),(990,4722848418613416312911),(992,74962256293719262833090758),(996,127007553347719),(997,15200693644017212915800),(998,1121529362955043000),(999,134706416525492),(1000,9187568547372878717108),(1079,196819561537571),(1080,125359158403281),(1081,1053956125748215946),(1082,114363102478481),(1083,2066283060076317294614),(1084,2941231),(1085,9150621011627119288416),(1086,1117019166458298457),(1087,1117024664016519257),(1088,3449209),(1089,299615645609533294567945273400),(1090,1094503917638443206),(1091,13872496542763753201752),(1092,27717009502),(1093,936862532081139847),(1094,12618009843415447429145),(1095,4722911482202540408888),(1096,23690477662),(1097,4722803383716452892704),(1098,8855473062466563088465),(1099,3481959),(1100,4722911482203211546680),(1101,4464634545523806421080),(1102,123159664599129),(1103,74962256293719262832951494),(1104,972895730972352647),(1105,71032804635589902595661994),(1106,8412692695292820635790),(1107,8412728728488557338831),(1108,576522881690484816),(1109,8486511180284925698087),(1110,1360143716006092842),(1111,508965587134046222),(1112,202317723689040),(1113,1080949679992873053),(1114,28723642462),(1115,118761685434451),(1116,106389641527148872540037137),(1117,270243468587384846),(1118,166033436827662),(1119,118209782169742),(1120,1094493471136735379),(1121,136355885252793),(1122,208915330334773),(1123,1657391190910009385),(1124,118211527385238),(1125,4464621031426389377080),(1126,101717040849042),(1127,1085497268139466959),(1128,1040450824827379878),(1129,132506252411087),(1130,13892968602),(1131,963850593868234838),(1132,3514721),(1133,3481935),(1134,132506252411081),(1135,28412708595820634780811278),(1136,3449143),(1137,316941969865886788396133883930),(1138,2842939),(1139,3416379),(1140,3121499),(1141,12349505692),(1142,75264118786712700272099528),(1143,2028448957264014187371642338213922),(1144,1040449725382910154),(1145,93698170950993854387904562),(1146,1657386792527921232),(1147,576949579437753854169768378502),(1148,3481903),(1149,14429569159),(1150,3121455),(1151,1026944424327389391),(1152,12322934001327489499150),(1153,15369683039),(1154,7822338331537795268742),(1155,118207634554904),(1156,3383607),(1157,3449175),(1158,576512433376870442),(1159,2596448045819238029366477877346326),(1160,963850593868234847),(1161,576512432504356878),(1162,3547439),(1163,188569398591502),(1164,2810191),(1165,9150593984536427307062),(1166,3416445),(1167,136905573728425),(1168,13892796555),(1169,1040456870933225647),(1170,14315123807345938333762),(1171,824241204979908742),(1172,113811198787734),(1173,4243003368771718168598),(1174,8006855317920656318642),(1175,2213857014314992615446),(1176,2596388618048186536252679733690382),(1177,3416411),(1178,2842967),(1179,34760011924706101771681818),(1180,136353804197974),(1181,9187528005075795230806),(1182,16644833409),(1183,136905573990457),(1184,123708951339183),(1185,16107184152),(1186,1040432130981970062),(1187,68917073707744516361486534),(1188,1035891143059628115),(1189,1163291),(1190,1089997560506671187),(1191,13208413754460270542886),(1192,12215181455),(1193,8634085096041432768608),(1194,16443138194),(1195,16711983288),(1196,8412728724089839624327),(1197,15033663581),(1198,16108069073),(1199,1040445877024571527),(1200,1414189110020775962),(1201,136351858475181),(1202,1053956125547159690),(1203,1053956125546889354),(1204,1035927975893524519),(1205,8412728725738905714838),(1206,35063091961344752762634262),(1207,38690090848697360352739384),(1208,133052651946000),(1209,8671005660219488985293),(1210,221199),(1211,12618090910408166268950),(1212,1364621477110235174),(1213,1040455773166624934),(1214,2028448957264014187361744988487686),(1215,2028404384168011861222355525255174),(1216,13872496542762679066649),(1217,3416435),(1218,1666398390298755122),(1219,1666398390298755127),(1220,1053938531213361290),(1221,127007620407335),(1222,69823804979453883109982342),(1223,1116988373153439787),(1224,11437445227251558113302),(1225,1085492868750647503),(1226,1414224298956480538),(1227,12618090910408166268998),(1228,10334953487),(1229,13208332681418425950255),(1230,3121467),(1231,13892763783),(1232,13577380161131920498705),(1233,15101296841),(1234,927808048926761015),(1235,963836846482595895),(1236,1666395090623021111),(1237,170978085060650),(1238,3984978658961488429082),(1239,1414193508939915290),(1240,1630362445917274159),(1241,3984978645767348936730),(1242,3416427),(1243,1121528813870399654),(1244,8929034874177625145458),(1245,1085497268072218825),(1246,125356406595719),(1247,125908511481958),(1248,3984978657314301403165),(1249,1053956675907190982),(1250,1085491220020134095),(1251,11437373169657520111641),(1252,1396207697464320022),(1253,1711429987989159996),(1254,1026919683100893330),(1255,12282183827),(1256,68917073721256414755258518),(1257,8486470663288824971398),(1258,1013428127551529110),(1259,133055337078985),(1260,8486326530506415587462),(1261,1040449725315760270),(1262,1085492869623152855),(1263,1026942225639629000),(1264,8412710711340798976150),(1265,114363102478511),(1266,1085485721589465289),(1267,74962293209726508034818248),(1268,1026944424662982860),(1269,118207634554970),(1270,16617195862012337906097615151594356742),(1271,1121521666642092236),(1272,113813011087495),(1273,68916926151810173283926151),(1274,123709554401361),(1275,38690090862202111517982749),(1276,14161199251),(1277,12013715603),(1278,12282282131),(1279,113643749955257344492765209),(1280,98967590600728),(1281,11745280135),(1282,113813011087535),(1283,1085491219147604166),(1284,133605696028768),(1285,1035928531287302278),(1286,15369617503),(1287,131953543463056),(1288,7674746334312771190918),(1289,936858683387773067),(1290,12215279762),(1291,2028404385074964498368057458114566),(1292,70428452356703584194584726),(1293,136353267253343),(1294,118761685827719),(1295,1013428677844312214),(1296,927821796849270879),(1297,136351858475188),(1298,136352059801780),(1299,1085492869623087313),(1300,10335953035),(1301,113261912252470),(1302,13825204248),(1303,15101264077),(1304,136354543091917),(1305,14362984543),(1306,10403078286),(1307,1204366),(1308,12617965737),(1309,1507501),(1310,133055739748507),(1311,2028466291749552967052931537059858),(1312,99517547561103),(1313,117658213859355),(1314,8523413693231168536710),(1315,117659421892654),(1316,1053941280395296874),(1317,4237315832399628675357514140232469485143212061),(1318,75264598474125008059506897),(1319,131955757547615),(1320,576512433376870426),(1321,963886330949066886),(1322,977398780709625990),(1323,13892763787),(1324,133056142303399),(1325,101167352160403),(1326,123709823754385),(1327,544998783139381304),(1328,4722803383716721393696),(1329,4722789871818260496410),(1330,4722789871818260430877),(1331,53332421525578),(1332,2028466290842674116885172300431366),(1333,127007620407462),(1334,1121520016703504534),(1335,1630365194696540234),(1336,8892384613399460028624),(1337,129206845071506),(1338,1040449725517127830),(1339,1558298803491651610),(1340,118211594018951),(1341,114363102093451),(1342,262466865186225991416331452422),(1343,1544765462205054998),(1344,8486479672687237652682),(1345,126455515504774),(1346,8966090515553747280019),(1347,27918336094),(1348,4722803383716452499485),(1349,4722803383716654284832),(1350,38689869402194035402792989),(1351,25569525854),(1352,576524531226361948),(1353,508965588745044048),(1354,1121523863249158325),(1355,113809789468811),(1356,113813011087499),(1357,4722852923312555245597),(1358,1094493471136465043),(1359,576512432705716250),(1360,2089335797133173826439968242941962),(1361,4722789852024635015190),(1362,38690090763120168722120729),(1363,13355827335),(1364,576520132240310301),(1365,118761685926023),(1366,1103507267864068296),(1367,1630362445917470765),(1368,101167352135827),(1369,13892763793),(1370,1950088878576943126),(1371,8486475169637500305608),(1372,616567892894588977933727752392),(1373,123709017530457),(1374,8486331036855090659496),(1375,130307229155533),(1376,13208413754460270772294),(1377,100617260703910),(1378,1085496168560664777),(1379,1121523315976364201),(1380,72846451646456524242059469),(1381,8560329705974331457736),(1382,1040455772629491847),(1383,576512433376804890),(1384,1121530463808970968),(1385,1080992019110232231),(1386,15101296721),(1387,14564352151),(1388,4722803383716721328160),(1389,15101239504),(1390,7711315536895518933080),(1391,9187573055923462799573),(1392,1040450275608510671),(1393,1121528814205984976),(1394,1228939),(1395,136905573990583),(1396,123709555384477),(1397,16617114724944771795730637837180223498),(1398,120956816359563),(1399,6937391252185562137352696987500616),(1400,123708816728209),(1401,133603012305043),(1402,1711438234393477149),(1403,127006881423399),(1404,16617195862012035674647215093927985158),(1405,12618523288958145331287),(1406,10067517575),(1407,85772309971079),(1408,75264524655623515829674192),(1409,1094492920239800467),(1410,1228827),(1411,4722888952109574275101),(1412,5050926655379651698099137940234454),(1413,1540153),(1414,136355549880537),(1415,13651113095329869389879),(1416,136904298954965),(1417,269902967976462551764787347462),(1418,1396207703235690551),(1419,188431),(1420,279807395206457740615961870370),(1421,15200662114420969373776),(1422,1080965077316993168),(1423,1008925627905630408),(1424,221207),(1425,1507389),(1426,299616854756740847033538379810),(1427,136903694680181),(1428,136904768684215),(1429,990895283725639828),(1430,38689906390258874508304413),(1431,4828247463051697865716831886419456869456289802),(1432,16712007861),(1433,13577312603838975057999),(1434,972895730300936330),(1435,136127403826747570550662301185919206703114),(1436,127008760471591),(1437,100063209406518),(1438,819708464468779062),(1439,10066550799),(1440,262473514573395310948597170186),(1441,14020102020550821240924),(1442,103375480398456633684475911),(1443,856719797112265680849350508615),(1444,1089989871509602502),(1445,111838699131638170830815282),(1446,819741454247182390),(1447,114363102478351),(1448,67963555842068352477073370509482319890),(1449,1117010367546597430),(1450,222108463186019),(1451,8412566572510404124811),(1452,1117015867454554311),(1453,127008760782983),(1454,1630361895557636173),(1455,9150666051479267508390),(1456,1040450275608019079),(1457,932346290217803914),(1458,1085492869623152852),(1459,819708462119526429),(1460,299615645683329272013247643682),(1461,1026944424931295389),(1462,10537320595),(1463,1121529364297220297),(1464,8892384612849704247497),(1465,1261583),(1466,8560329705972183711912),(1467,133056410607751),(1468,136905572950073),(1469,14429692051),(1470,819754099772031030),(1471,1026944424528707788),(1472,8560329705974532849870),(1473,9187568547375831818456),(1474,75264561580636860640370904),(1475,15033810990),(1476,8523364151436311453843),(1477,119311374639250),(1478,16711647415),(1479,9187568545176003158217),(1480,4722888963654916227154),(1481,8486322025257252274310),(1482,1612416766616059942),(1483,75264524660127665212891353),(1484,8412728726838685819080),(1485,114363102445743),(1486,123709823770769),(1487,12349513885),(1488,118761685434503),(1489,117659959222411),(1490,614091105752709613889171071176),(1491,6715258919705907961910),(1492,66498447057536491931697290),(1493,1414189112973713437),(1494,62871780391747587306209334),(1495,4169446096399176540186),(1496,1666395641519816759),(1497,1396179110161997846),(1498,123152953589856),(1499,8265109701964690702432),(1500,1040432681274695830),(1501,10134642830),(1502,1053938531213467790),(1503,14020102020550418202669),(1504,101167150760092),(1505,788210208669253766),(1506,166033436827686),(1507,166580038483994),(1508,121510397894802),(1509,15369437304),(1510,1062978720112394410),(1511,1878064824006098994),(1512,238047421874214),(1513,1396179110161997862),(1514,29922832695026112912244742),(1515,1360130521329614865),(1516,8929305058264664907793),(1517,995413729444282515),(1518,100615448510550),(1519,824243403734728790),(1520,101167352037514),(1521,1080977166776803345),(1522,1035929081647349934),(1523,172627016982570),(1524,8412728729038245978269),(1525,1116978476005138460),(1526,136345952141401),(1527,12349530259),(1528,25577393810342749760629556947743772732714110763015),(1529,282281160255261575416230772770),(1530,11208343687),(1531,100949253964441708053258310),(1532,6774904225824438227951665614864398),(1533,1013422628717961364),(1534,963870935705796703),(1535,133049028091994),(1536,96217066496016),(1537,968374534997622918),(1538,5050884559977411860567172511309966),(1539,1121521663957368967),(1540,824254950485901447),(1541,968374534997680271),(1542,10469777501),(1543,1089984367642452046),(1544,1089950282781990928),(1545,123709555376284),(1546,8486321992267675230262),(1547,8486321976872633163830),(1548,6715263390865646919705),(1549,6715263404610951700495),(1550,2028466291749516073564784185065478),(1551,13208386729564038815782),(1552,15100223569),(1553,127008962691278),(1554,14832705692),(1555,15101141148),(1556,15101296729),(1557,1026944424327389329),(1558,9187577558973266985127),(1559,616567288431679170616388649127),(1560,12987016787981905813536),(1561,13577380165530571079783),(1562,8892357587952868196564),(1563,1878060425422848042),(1564,2810159),(1565,104576031423286146071388186),(1566,134705275666588),(1567,599232500218713724553526886600),(1568,1630362445917470767),(1569,1094503917571219657),(1570,8892398125847945208020),(1571,136901480038566),(1572,1117024664621293736),(1573,9150242661980829327447),(1574,828762946549137542),(1575,1031447472318914647),(1576,136354474958935),(1577,134705812611288),(1578,128108541386920),(1579,1080981022584717456),(1580,136354475982937),(1581,963883576465236046),(1582,1103483076057931942),(1583,1053965465221275735),(1584,1089994262777110615),(1585,68915413320611904489668742),(1586,1089972277175812262),(1587,1121524962492252266),(1588,1044958273215070297),(1589,68917073707745063902478504),(1590,10470252679),(1591,9187577552375861838007),(1592,13208337187767973437478),(1593,851281496925184150),(1594,599232499037977971053705937064),(1595,1094501715057696903),(1596,101167351849095),(1597,12282208403),(1598,75264635363083714307678375),(1599,75264635363083714307678358),(1600,16242204843),(1601,11745337483),(1602,72543851184605551442641040),(1603,1089972277175812265),(1604,936858684058902667),(1605,1121530463808970936),(1606,828762946884747402),(1607,16309338339),(1608,517250467822220297284889693809493791801378),(1609,8265069165717538734161),(1610,11745280145),(1611,9187523484988258820246),(1612,1711434386572541981),(1613,9150675058121249792105),(1614,9150639029324163661929),(1615,8412526041763293757582),(1616,125356406595726),(1617,1035953270701809766),(1618,1035929631403139174),(1619,1116991675178483832),(1620,101717107925112),(1621,8671005660219421343883),(1622,1089988765688963158),(1623,13355924648408021327914),(1624,13651113095330339184727),(1625,8412728729038313152669),(1626,136355684065397),(1627,9150675030637351862389),(1628,124806650757288),(1629,74962256293718160435437736),(1630,68915413320611904489603206),(1631,8412526040113757872262),(1632,8929151952371149840465),(1633,1090003059340124272),(1634,136349911810141),(1635,133051376877661),(1636,3121437),(1637,1116992770998689846),(1638,113643749955257346237980728),(1639,103367622207080622914215958),(1640,136903225057464),(1641,968375087236792467),(1642,1040432681274720431),(1643,36574286196931022201479193),(1644,544998783139414076),(1645,75264561580611019096883369),(1646,1121529363692978356),(1647,1121529363625836713),(1648,106389641527148872741421073),(1649,1121530463204958380),(1650,4722789864670293966862),(1651,8412526040113959207050),(1652,14497218655),(1653,1917043),(1654,136904298914000),(1655,927840490828922958),(1656,8486430115490425069607),(1657,8634013086278767951950),(1658,75264524642109965081100456),(1659,576519582484127758),(1660,1008919573410086987),(1661,8929151935873978343439),(1662,1053942371987087403),(1663,118761685925911),(1664,1008905284121591904),(1665,79171347030045),(1666,66498447197157976588845200),(1667,963849491604750369),(1668,564555065922452710034360025104),(1669,106389936675054052161749017),(1670,1035926881885814886),(1671,1053908840372183095),(1672,1117021357562339383),(1673,1035894441594265655),(1674,8929251051358054056050),(1675,1089937637928017975),(1676,8486331036854822174771),(1677,576512432504389670),(1678,9150620988537844391975),(1679,28455084126),(1680,136355885293753),(1681,1396146123604934675),(1682,14905496164052754554914),(1683,136904701575337),(1684,2596448045820012860178166769451063),(1685,8634112112688173015079),(1686,11142887389289425264654),(1687,1630365194696540207),(1688,508965588073832465),(1689,9150666051479267508263),(1690,14942313113000029519938),(1691,614085967227198498465607639134),(1692,299616854350871959857212489762),(1693,123617129618052973334986786),(1694,74961665921292727833493560),(1695,111834567502321721371443255),(1696,11745312913),(1697,1914089222441812010),(1698,67707741613836820512219153),(1699,8523413693231168536719),(1700,10537279627),(1701,614085967227230013216363610144),(1702,508965588342390826),(1703,123709555335313),(1704,8412728726288996737169),(1705,1026944424595398801),(1706,1396207703839662130),(1707,963870386218524806),(1708,963874235381686358),(1709,24764096606),(1710,136905506881717),(1711,8633864439453518479495),(1712,12765583799854018740253),(1713,5571186956477852336154),(1714,16711590045),(1715,1121528813669064924)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2261234,get4 s2261234 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2261234 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29426b4c3e7026d 0x2e8c0914d6b8442 0x33326b6c13f018e 0xa241594d6f8bd6) (w 0x35ce1c68ad89ae3 0x1e7a6bac46515b1 0xdcc5714d779ae2 0x35ee0bc8c409af3)) (q (w 0x162c5d84d7d8a76 0x1ecc2dd88250952 0x207427f8b970b86 0x26ac12c47b38fba) (w 0x7ce4bc81f29357 0x96613b817d04b1 0x70c4bcc5c31041 0x2d2e6928b4a9763))) (q (q (w 0x7040c1817d142d 0x12450b4d258376 0x205c0c1817d14ee 0xa7414d82a303ea) (w 0x206c3f981f712ea 0x239c45a86b50f3a 0x6bc2f18915150e 0x1f126bfc8190bd2)) (q (w 0x1f746bf82f31762 0x3c26bfc2f30f8a 0x18740fa8aa30306 0xa8c15985f504de) (w 0x239c5f38297053e 0x3c62f18915150e 0xa4c66c8463102d 0x1e7440d80bb01e2)))) (q (q (q (w 0x6bc2f1866904b2 0x3c611088190bd2 0x9bc31b8d290959 0xa7c15082b30bea) (w 0x2a7c4d781c30376 0x15c412c898101e2 0x260c33487011a7e 0x2a1c2f1888911ce)) (q (w 0x35fc4128cad0442 0x1f743ce881b104e 0x17a40d782f30f8a 0x35646bb40f19032) (w 0x208c12cc213041a 0x1ec39d45719396 0x60c0be820b142e 0xa2c0fa81f70f3e))) (q (q (w 0xa7c15182b30512 0x206c3f98a9f0536 0x245454388e70f3a 0x118c2ee461d8bc6) (w 0x8346718b749a53 0x162c411893b0426 0x35de40f85dd1396 0x24326c0c6ad14ed)) (q (w 0x266412f490d8386 0x5f44bf499983f2 0x17742ca89990306 0x178c47c891d0cd2) (w 0x9644118d1f150e 0x46c33882970376 0x205c5218463023a 0x17a43ce881b0fe6))))) (q (q (q (q (w 0x206441281110442 0x17a40d78a51035e 0x19c641282211032 0x82c39d814b0bad) (w 0xa24145879f0eba 0x1df412c82b31046 0x35fc338829f054a 0x1f143ee881901e2)) (q (w 0x1b346be40f185e6 0x60c0be85f9142e 0x70c48681fb030a 0x26d448a85c31042) (w 0x206c3f98a870bc6 0x46c08e85650f3a 0xc042e189c28baf 0x11dc47f82cb094e))) (q (q (w 0x235c05f8a311752 0x175c51983f3012e 0x179440e88171486 0x4f40138079104e) (w 0x7e22ebc111027e 0x2ec414d467180f2 0x17942eb8a8711ce 0xbcc3e280f1104e)) (q (w 0x19c40a049998fba 0x26cc22585de9763 0x70c14d866f0e26 0x12944ef8b4e8897) (w 0x2dc41cc88d3117a 0x28cc22585331046 0x19d447c881d102e 0x112e41081c30536)))) (q (q (q (w 0x19d447c88ad103e 0x170c41081c30536 0x3c43ee85d71332 0x209c2f282f30f8a) (w 0x4fc03c81f28baf 0x7ce08882930522 0x47c519899f11ad 0xa4609e814100ae)) (q (w 0x2384393825d01c2 0x14824ccc65111f2 0x96c0bc8a170092 0x5042fa80e10c6e) (w 0x1e40c2818302fa 0x245433488bd03ea 0x70c54385e3136a 0x2d3e4cc81f49367))) (q (q (w 0x1f2427483991891 0x28dc09088d7005e 0x17c26bec141027e 0x1b5c46b831b016a) (w 0x35f403c8097013a 0x18dc40b8a3302f2 0x60c0be881f0bea 0x26cc5a7817b030a)) (q (w 0x6c42e188210386 0xa844d382b30efa 0x175c14f82a50546 0x206c3f988270bca) (w 0x159407887dd0f3a 0x290a2ebc2f30f8a 0x347c14d882304b2 0x1b5e32788f911ce)))))) (q (q (q (q (q (w 0x205c521844d0ae1 0x1b5c473891d0536 0x20840e18bc50c9e 0x7da226c1850b86) (w 0x1b5c088813f00f2 0x15c62e188210386 0x834271857519c5 0x18742f388231276)) (q (w 0x1b5c5e2817b0ae2 0x207c2e188210386 0x27bc2534571889a 0x11dc23c88ff0c3b) (w 0x112c16f8a430daf 0x170c2b885e11466 0x112e40e844d103e 0x206c3f989b312f1))) (q (q (w 0x11362f385650f3a 0x28cc2b8c6d705bd 0x964411844d12f3 0xa84159877d04de) (w 0x112c14f82a50546 0x22c4411444b903a 0x12944f78373073e 0x1c4c6bb845d0946)) (q (w 0x207433a866f0dce 0x129c23c89ee889b 0x112c2eb49b3894a 0x3c417987c50fba) (w 0x5044a58d628897 0x19c60c285d78ce2 0x23844d78b2104bd 0x290e327865111ce)))) (q (q (q (w 0x209411081850ce2 0x8842eb46718fba 0x46c40b4b4f904a 0x9cc256896c978b) (w 0x17c42fb85f50d96 0x22ec0e081bb178a 0x4fc09e807901c2 0x1e7440d87f30222)) (q (w 0x269c2d842738442 0x19e422e84a3082a 0x19cc33788810e26 0x209413989af19c7) (w 0x338c14b42738bca 0x338e2f282210386 0x20941108a43169d 0x60c0be8272969f))) (q (q (w 0x20943388ce3169e 0x9ce4138cad0fba 0x105427788d31045 0x178c2d885af1466) (w 0x2f4c48486690e02 0x289c4114b4f830a 0x129c2fd847709f2 0x12b420a86cd0946)) (q (w 0x34fc2d885af0386 0x239c4c18701053a 0x2f4c0f986611212 0x8843ce881d1036) (w 0x1df45a782a10546 0x179465689a7054a 0x2c8454f41f3904a 0x34fc25681c31546))))) (q (q (q (q (w 0x179441282210e52 0x22f44ba892a8e53 0x199425688f90386 0xa44070825b12da) (w 0x5f42fd86cd0e52 0x269c3be8b4f03e6 0x9cc15282a30542 0x206c41385e5195a)) (q (w 0x1f7441282210f3a 0x9ce1108a4283e7 0xbcc3e2844b0ce1 0x88413985d68ce3) (w 0x6ec5a58aa284e7 0x17dc14b80e10d96 0x47430286f3027a 0x178c3928111178a))) (q (q (w 0x8843ce87f314a2 0x1e445d45d78306 0x4fc51b81228e53 0x1040e087291213) (w 0x12b42b983bb0bee 0x14fc2fd81650d9a 0x177c2ee88230b2a 0x19bc37987130f66)) (q (w 0x1b5c3be87170ce6 0x175c51982df08ba 0x206c3f98821102e 0x60c110879d103a) (w 0x19c440f827302fa 0x3c4225882503e6 0xeee17987c50fba 0xeec0e1844d052d)))) (q (q (q (w 0x19c43ee88250442 0x1f14078844b03e6 0x2e0c25143bb85e6 0x24ec27184b1172e) (w 0x5ec1dd85e71046 0x2074338881f04e6 0x112c0f987dd104a 0x9ce17980f10f8a)) (q (w 0x178c04185711005 0x2f4c4cc866903f2 0x174c2ac43bb903a 0x222437986e10ade) (w 0x12b44bc85e70e4a 0x113640e89b306e6 0x18dc22685130b89 0xeec0c2817d0bea))) (q (q (w 0x208c10585e70e76 0xa2414582590f3e 0xa84159877d04de 0x9cc14f82a50546) (w 0x112c412822103e6 0x1f743ce881b01e2 0x15ba078c2f30f8a 0x1b2c0b284ad0b22)) (q (w 0x9661d384a483e7 0x2082139c20d1045 0x70c14b42f3921a 0x112e2558d4c8777) (w 0x30ba226cd191219 0x15ca2b8cc2d048a 0x13bc45445d38956 0x19be03c81408baf))))))) (q (q (q (q (q (q (w 0x99a338c915117a 0xefa394c243048e 0xc5c4d8469d8d3a 0x1f160c78c648f67) (w 0xe843eec9ef0945 0x289c4d948a9894a 0x2f1c45e492b88ee 0x82c3cf493b8386)) (q (w 0x25b60788281050a 0x25b415982111ab1 0x13fc1048abc92db 0x16343c64979850e) (w 0x269e1da89849333 0x2d024d8c463106d 0xb342744a43809a 0xad415c84009683))) (q (q (w 0x266e16a899a856b 0x2f8c39c837f0e91 0x2d3e16a8cee9697 0x2102282c5051a01) (w 0xe044024bc58bce 0x2f1e24c849d08c6 0x34525f1c01119cd 0x118c39e4ce390aa)) (q (w 0x1fd43de87fa99cf 0x4643bd4d158572 0x64c6324d19900a 0x130425e85ac9a7f) (w 0x35de27f85c09ac7 0x17642ee83350db9 0x24cc1968458866b 0x1b762308a8715b2)))) (q (q (q (w 0x342600680131a11 0x290a6bec98f10cd 0x2da42ad4a43865a 0x360e1da8a629aff) (w 0x159e22c856708ad 0x135a638c18518e1 0x14cc4084d8585aa 0x4c3434d87901e)) (q (w 0x1a126c4c011001a 0x362e008800d0026 0x363611083b50ae5 0x20ac3d087f511dd) (w 0x13ee0be84fa9b1f 0x17da6c8c4631061 0xc126c9c11b023a 0x167c2de4d9586ea))) (q (q (w 0x36660f18be29b2f 0x1d1a60fc185183d 0x20da242c85b090a 0x366e433878f1756) (w 0x367605483550e71 0x22ba6cfc1c310c5 0x201c39f8c930106 0x368e38989ca9b43)) (q (w 0x82c1088281194d 0x343d14da58566 0x362a6d3c0130022 0xb5442e4d8b90a2) (w 0x1d6c21888149b53 0x36b61bf88929b57 0x1cb26d3c82d1b4d 0x36ac1c0874d0862))))) (q (q (q (q (w 0x34226d7c4990936 0x52c3974d098e86 0x3622681cd030e9e 0x36ba6d8ca01028e) (w 0x256c53048919122 0x11c43c74db3891e 0x36de2318dae9b6b 0x36e610582151b15)) (q (w 0x126c6d5837f10fd 0x352a6ddc48f0932 0x20c39e4d4b92b6 0x51c3bd4dbd900a) (w 0x118c3af4dbf8eb6 0x370e673814b1b83 0x123c62c8b4b0e3e 0x371e52f8ce29b8b))) (q (q (w 0x37263b581470f15 0x36c450081470f09 0x372e3948c649b63 0x11644028dbd06b5) (w 0x373e6c385de9b9b 0x37464138cad0bb9 0x4bc09a83eb01bd 0x82c1068b4a826b)) (q (w 0x374e5e5872a87d7 0x220454885510b59 0xaac6d34dd58e4a 0x2fb45e34dd7855a) (w 0x2f1e6d78db719ce 0x15dc2c2892d15cd 0x16f426d8588925b 0x102c2da84e097db)))) (q (q (q (w 0x101c26e8b289b5f 0x311c5f685751b5e 0x13aa2bac92d04d2 0x16f450c8265080e) (w 0x15d42c1857915ce 0xf942c44265925a 0xacc1558c628aeb 0x3fc0af492d8416)) (q (w 0x371c65340f781ee 0x2d5e1568b569433 0x318e1438c970fa1 0x325e40983810e95) (w 0x204a6d7ca5f10d1 0xb8c44f4db794be 0x132c17389bf0f82 0x35f4225886a9b8f))) (q (q (w 0x112e436886110ce 0x34fa6ecc26f14bd 0x36dc40a4d3f82de 0x376e26284e09b6f) (w 0x221a6d7cdaf10d5 0x1d3444a87491822 0x377e1428d3e9bbb 0x336e142816f19b5)) (q (w 0x37866db837f1b5d 0x32f26f1c2e70821 0x104a65ec011001a 0x22925acc40f16b2) (w 0xa1c1324de585ce 0x23646ea849684cb 0x101c52a4dd5916a 0x15e42de4a55805e)))))) (q (q (q (q (q (w 0x37a60f582169bcf 0x353468d84a91a65 0x14cc0f94d338386 0x9fc0b188c5043a) (w 0x13dc27c8d350cda 0x1c0438989830b5a 0x297c4448a871baa 0x1dac3b6876f0b1a)) (q (w 0x58e3b187510eb2 0x2ca213fcd7f0ab1 0x35cc3a6466d89fe 0x31926b9c86b1b6a) (w 0x2af26bfc957185e 0x13bc4d04dd58486 0x31d663a8abc9343 0x30ca6f5c90d0e8d))) (q (q (w 0x212429988890dc2 0x374c3958d8b1492 0x37b60f78abd0452 0x219a6f7c90d10b5) (w 0x13bc5494df1921a 0x218c66180649be7 0x14cc5484cc390d2 0x37de0da84e29beb)) (q (w 0x1e146c44df98326 0x37741c688b28f0b 0x22243808a611126 0x208c6a2877c9b13) (w 0x123c6c4841f0e76 0x13d42f14d458b4e 0xab452481c31bbb 0x84c5cf82b3053e)))) (q (q (q (w 0x9945844dfb8b86 0x9962e1866d1916 0x161439582c916b1 0x2c2607e82690452) (w 0x2c226fec48f1a95 0x340c6fe4b09841a 0x84c5848dfb1bff 0x2922132c48f04ca)) (q (w 0xa7c1568213089a 0x11360f78b9f0566 0x169c6fdc20d1ba5 0x9940f78be50452) (w 0x31e40918bde9c03 0x2c246fe4bdf8012 0x1134681848f1c02 0x99610985c304ca))) (q (q (w 0x313c3a1814b0d45 0x3f46268d590022 0x26e4500846301c2 0x8bc1568dd704d2) (w 0x123c63d8b9f0566 0x26ec29180c2845f 0x3f42228cd10602 0x13fc6458c6307ca)) (q (w 0xbe440b40c38cda 0x352a226c8250efa 0x29ca336c48f0186 0x29d420883dd01a2) (w 0x3f4134889105ce 0x8bc4ad8d030cda 0x9940618b771bbe 0x30e13285c5091e))))) (q (q (q (q (w 0x340c57384151b65 0x2af452d8b9f12aa 0x9940f78cdb18ea 0x84c63a40d18186) (w 0x296c5ef422f973e 0x9ac1f78c75033e 0x340c1098dfd01fa 0x9940f780d1045e)) (q (w 0x160c6fc40c38186 0x2c740c98ac301a3 0x208a117c1ef0186 0x1e2a132c76b0842) (w 0x20ca2c1c72f071a 0x19b65d582a51396 0x224a351cc5f1041 0x2482448cb4b1b8a))) (q (q (w 0x367c27a49218242 0x22242f186e11342 0x379c6f78deb1be2 0x6ac56182190b86) (w 0xacc58e829f036a 0x8be0f780c3045e 0x25564498a890b05 0x26e63a784210ef9)) (q (w 0x340c2478c5912a9 0x29ce47287169377 0x2c7202cc059039d 0x30c0f78b9f190e) (w 0x34fc58e41cf845e 0x7bc061822f1613 0x313e5078d7e97bf 0x1b9c21889a10e59)))) (q (q (q (w 0x1c9c6b9887d10fe 0x7bc5ef8c4f1b12 0x340c11780c3091e 0x31e462640c3839e) (w 0x323409e81410242 0x8be6a481cf95e6 0x2fb41ee85030889 0x146e114851b0b7a)) (q (w 0x2686247895b090d 0x4fc0918add14f5 0x37244d08dbf0126 0x123c4ad8c591bfa) (w 0x9a407e851b15bb 0x8a4394824f17ca 0xacc1058215055e 0x8bc579848f03de))) (q (q (w 0x66c5f0422f8186 0x22c28a451b989a 0x2f7e07c8afc8a2b 0x29846e489a11b7d) (w 0x31325f6c95b1343 0x313e63d8bdf1a92 0x30a62fc58d1135 0x14543db4c4f989e)) (q (w 0x11141628c4d0a9a 0x16f407e850309b6 0x93c6398be50b7e 0xabc02c82430e52) (w 0x2f7c5c6820b042a 0x33643c7444597de 0x58c53081470f1a 0x132c247895b18b2)))))))) (q (q (q (q (q (q (q (w 0x90c6398be501fa 0xa7c1058215055e 0x313c22282530566 0x7bc24780c3045e) (w 0x58e07e81408187 0x2a2c3d1422f9816 0x1a6c00a84310296 0x31ec06182870ea6)) (q (w 0x14c1588134888b 0x31ec1408121027e 0x341c242880e8f6f 0x1aec14e8bc70386) (w 0x178c44488db0c0a 0xa1c2e18c770e4e 0x86409e8111133e 0x3e40a0802904da))) (q (q (w 0x121606187b7088a 0x11ec00682ad1655 0x112406f82bf0586 0x12142088a790786) (w 0xa141438281091e 0x3e40a0802b18f6 0x111606187b7088a 0x15d2242cd0312a9)) (q (w 0x15d62098b5909be 0x9b2273c58709cd 0x2c05145878b0a 0x50402b81230f26) (w 0x7bc6fe80fd027a 0x30c2228d03050e 0x28c3c989268f6f 0x67c4fe495580ae)))) (q (q (q (w 0x15c0914a8b8016 0x3f409e81411657 0x2a2c22282871bfe 0x7bc06182850f6e) (w 0x2d7a3dbc215088b 0x31ec6a4815f02b2 0x2d665ef8285050e 0x2fb62478c5917d9)) (q (w 0x3cc131815f16bd 0x5040498bec989f 0x11145ac8bdf189e 0x30c14382850f6e) (w 0x2fb40078adc97db 0xa1c3db844516b2 0x15d44fe4add8186 0x8bc11583c71182))) (q (q (w 0xa1c2478add01fa 0x1a122bac4450186 0x2b7633e869b12de 0x82c6d886c71b4d) (w 0x31643db8add1a92 0x2f7c2ba8a8b045e 0x9bc24781ef088a 0x30c14282870502)) (q (w 0x1a0452f869a888b 0x21b417c88368aeb 0x83450c47b78f1e 0xa14140848f18b2) (w 0x30c1378287088a 0x4f44aa814096b3 0x2ddc5ac895581fa 0x4d25f6c1ef088a))))) (q (q (q (q (w 0x2d7c0908cb900de 0x2862037c263189e 0x4fc0298135055a 0x318e63d85750242) (w 0x255462c8bed090a 0x9bc24781ef16ee 0x30c14282870502 0x10c44474485888a)) (q (w 0x8345008ca7196e 0x1114142828104de 0x5025f6c0c3050e 0x31de07e8a8b035a) (w 0x318c07c899f1121 0x31dc62c8b591376 0x9bc24781ef090a 0x30c14282870502))) (q (q (w 0x3cc0b44485888a 0x318c1178c589123 0x28624ddcbdf18f6 0x121462c8a198416) (w 0x11142478281050a 0x2d66061826f050e 0x10546db8de11261 0x1e4c209840f059a)) (q (w 0x1e44ad8c77019e 0x3f4117813d0282 0x12145f689bb16b2 0xa041438285088a) (w 0x123c0f780c304de 0x1d3404188148187 0x121667d874a888b 0x2dc23c9c2111b71)))) (q (q (q (w 0x212465149318586 0xfc624683f09377 0x3582246c48b17ed 0xb1c5644b598906) (w 0x36e0b980da9593 0x25e25b8c16f19bd 0x17ac61949798a12 0x120e2418ce097db)) (q (w 0x31ca5c7c2c3171d 0xf746424bf7848e 0x31ce0ab8d389867 0x34922a1c4bf0a85) (w 0x3e44484c8582aa 0x285e0aa8a169123 0x30ba3e8c2870fa1 0xb044ac4c2f92ae))) (q (q (w 0x32362458ce492b3 0x16a22b8c9570ae1 0x179413f45a98bda 0x34e0a280d284ff) (w 0x30ea651c5e91a51 0xc1c5c74c3b8916 0x31ce2608c72971f 0x1ba2244c4890de9)) (q (w 0x122c2b346e98bce 0xea616083a88acf 0x20444068c0f110d 0x21ac661885c8deb) (w 0xe342998746910f 0x1baa661c55b0aae 0x238a375ca790056 0x2dcc45e48e38232)))))) (q (q (q (q (q (w 0xeb41b84b738222 0x1e22668c36f075b 0x24345288cdb8232 0x6b41428bee99bf) (w 0x6b607e814118ee 0x15c5f78c79124d 0x338607e813d0282 0x176a672c533107d)) (q (w 0x247423985ad16d2 0x2a1c66c827b1102 0x16341528a5f0e4a 0x165c13e838a9103) (w 0x16cc2ab855b0b32 0x2cb43af427d8b5a 0x210c2c68d368717 0x146a67dc841108a))) (q (q (w 0x9bc584451b97de 0x2114421858d1a7a 0x30c0f78cfb107a 0x34966a487a699f7) (w 0xed4583878118f6 0x1e02583cbdf1052 0x34045cf8829165a 0x84c2c682b303ce)) (q (w 0x33ec62c8dd90186 0x2064421858d160e 0x111a583c0c3108a 0xeac596c4a715b6) (w 0x59a694ca3119f7 0x268c22383e715da 0x283c6434d378946 0x4fa643c1ef163a)))) (q (q (q (w 0xc941b18a8b0246 0x257410b81e30a5e 0x28c46138b2d0756 0x16940b44d39850a) (w 0x4d4090852f064e 0x85c6f481e903c6 0x329c2128a5e8b4b 0x16941568d591402)) (q (w 0x28c42e28d3918f6 0x9bc0f784b7160e 0x16966438281050a 0x21a42128c9b0d3d) (w 0x16943b6882510da 0x15d22d2cc8704de 0x25c67d45759896 0x4f409a8891184e))) (q (q (w 0x7a41408a31027e 0x10941c5874e9123 0x243e2c6890f0717 0x321e41b8cc51b05) (w 0x98c27482cd121e 0x309c0a0851101c2 0xa14137812100ae 0x9bc5bb85750222)) (q (w 0x181438982f88aeb 0x178c444877d0d6a 0x205c46b8121116a 0x85c5bb88910aea) (w 0x2c1c2d28b09050a 0x16341c5457583de 0x3362448ca5f0717 0x1e4489490f88d6))))) (q (q (q (q (w 0x15d44fe8a3702f6 0x34a41568c268aeb 0x313c5af80971972 0xa1409f813d04c6) (w 0x224464349138502 0x312a627c1111123 0x313e6278c630242 0x3564487c90f0ef9)) (q (w 0x321e14f8827102e 0x321c6278c7b1121 0x2ddc2ba89130222 0x2c24140828504de) (w 0x15d658385a503de 0x13e438982a51495 0x2224447878d09ee 0x21a42128c630d3e))) (q (q (w 0x1ee43b6882510da 0xa042ba88350ffe 0x2ddc584826f050a 0x31d22bac1ef0b4a) (w 0x2f7c0f7819f0e52 0x16962ba82b30422 0x22461578d490a35 0x1ba437387fb04fd)) (q (w 0x9fc41949139a3e 0x54c37382b9076a 0x163456787271722 0x20dc6628a8c9497) (w 0x12a45258a8d8f1e 0x292e14f8c8709c2 0x21a468f86e704fd 0x292c3ff87b910da)))) (q (q (q (w 0xbbc08882cb079e 0xdcc058839b027e 0x2e7c6138511165a 0x169444881770462) (w 0x15d4518821117be 0x144658382b303ce 0x329c3cf8425111d 0x2b722d2ca01196e)) (q (w 0x82c2d248919896 0x844288826f0502 0x8342d245118aea 0x84c159826f0502) (w 0x15c05145758a22 0x50409e8c791497 0x333c25280e10732 0x22d466c86a708ba))) (q (q (w 0x329c6d3879f053e 0x79c10981ef1402 0x20141dc8b3695bb 0x10417d83370f42) (w 0x25dc15a83fd07fe 0x5ac2d68d630bb6 0xf3c38087131216 0x128c22388890e4a)) (q (w 0x3840798cd908ba 0x2fdc613838b0b1a 0x5021c5ca8d053e 0x205a59bc0f918f2) (w 0xe641c58827121e 0x2b745cf8c27165a 0x14442ba8b37053e 0x150c57a438b960e))))))) (q (q (q (q (q (q (w 0x187c3898313006e 0x2b3c4448a650376 0xe6424288131276 0x2cb408c846b028a) (w 0x2fdc613878d01c2 0x20d42128231173e 0x2094436874b19c6 0x79c1c587b90eda)) (q (w 0x2c1c28882130a9e 0x15d2189c575053e 0x854189438b8562 0x128a189c5110716) (w 0x329a1c5c4771ad2 0x150e10585118556 0x15d63c082f91051 0xaac3e885051afd))) (q (q (w 0x1c4c47389330aea 0x30c4218889150e 0xc4c5c6828703ce 0x5bc0da87d08a0b) (w 0x34009892c8aeb 0x284a487c2af18ca 0x1b66378c2b00da 0x25dc1aa855b1065)) (q (w 0x23e422681f907fe 0x1c4c48588e71266 0x1c9454387270dc2 0x1b45ee444d9112) (w 0xa1c2df844112ae 0x184c226808880db 0x7e41dc801d000e 0x70415a83fd07fe)))) (q (q (q (w 0x346c48588f902a6 0x141403687250e4e 0x3840bd82ab014a 0x105428184ed04d2) (w 0x93c2de87290b7e 0x2c744878243157a 0x15d45c6895703ce 0x7618981ef050e)) (q (w 0x1a046158c891451 0x140c2208bef003a 0x2af42de85bf0336 0x243c121824f0e52) (w 0x255c0f78505163a 0xa1c2ba8b8d03ce 0x25e42de401d8626 0x1b61438243049e))) (q (q (w 0x1b43e884ff18e9 0xa1c5c68575003a 0x4f200ec1ef0626 0x2ec215ac1411496) (w 0x21ea131c17b04c6 0x170c34f883f1a66 0xc4e422884118b2 0x63419682bb0c85)) (q (w 0x70c4588d2f0a3e 0x170c524432d8a66 0x13bc27b8597065a 0x23e436c84bd09f2) (w 0x347c34f888f0dce 0x1e7c6c58a01084a 0x9bc00e8253194e 0xc54596444d8502))))) (q (q (q (q (w 0x165c1964315894e 0x358c27c84ef09ee 0x1c04370869f111e 0x23e454389b51112) (w 0xdcc37445038e4e 0x14162818415094e 0x218429986d11a5d 0x1b840e18d1b0a0a)) (q (w 0x141654389b51112 0x1da442d842512dd 0x2fb2282c50510ce 0x207c41086438a66) (w 0x22243708505104e 0x231425d8bf28a0b 0x1b462998d2f118e 0x59413f83870cb9))) (q (q (w 0x16642cb84f909ee 0x212c21289ff0d3e 0x1d1c3d887fb0ed2 0x141469988671042) (w 0x222438086e104a6 0x133c17d82da870f 0x69c0b283ff0c96 0x1664070808300fe)) (q (w 0x19c445e8d1b0d3e 0x218c6cf842513fe 0x1ed4427876b0e92 0x23e41c3886b1046) (w 0x1c9c2f187011216 0xfc216dc8890e4a 0x170c16d42fb8706 0xc4c22681d50416)))) (q (q (q (w 0x7451c82b304de 0x28c418a42db8186 0xc561c188ae8627 0xe1e2c48afb04d9) (w 0x1e41c382610281 0x242c47c817b117a 0x1c943938d1b0b16 0x292421281c3111e)) (q (w 0x28046538cb90f3e 0xacc1378281041a 0x7451c82db0b86 0x1c04212827c84c3) (w 0x1ec43fd87690dc2 0x37bc277890d1112 0x8446f58df105e6 0xa7c0d58ac30432))) (q (q (w 0x6ac56180d104c2 0x243443140d1803a 0x6ac561821901a2 0x33ca068c261053e) (w 0x165c489837306a6 0x46422c85dd0622 0x7e4418807908d6 0xaac394878902f6)) (q (w 0x35f40e18a490462 0x24cc47c84f502a6 0x2a1c39385e30e26 0xac4068829f1112) (w 0x34613081e703de 0xa7c0688d9f1bb9 0x742e182610562 0xb6e23a8af481a3)))))) (q (q (q (q (q (w 0xbce44e887b0d3d 0xe1e0b284750cb9 0x299457a83b71625 0x11ac041807f0a4a) (w 0x1e240bd883103f2 0x29243a382ab0e52 0x54c0e181c11042 0x1c4c49988f909ea)) (q (w 0x222454387270bc6 0x98410a81e7053e 0x7406882130b86 0x20842128768803b) (w 0x984158801c81a3 0x243466f8830803b 0x44009889084c3 0x20ba226c79f001a))) (q (q (w 0x20f223ac7870232 0x1416421884118be 0x326a325c6431375 0x1d9a3e8c69f14be) (w 0x1db240fc81f084a 0x3742448c74f1932 0x2244212877d054a 0x156c1b984a108ba)) (q (w 0x13bc44486e10e26 0x2a344364891882a 0xa943a7489d904e 0xa943be48c7884a) (w 0x11ac4cc48c7918e 0x176c5ff85df0bb6 0x9bc14085a4921b 0x35122d2c203040a)))) (q (q (q (w 0x81c44e85051a06 0xa04159450598b2 0x32ec2618cb91246 0x1414487c203040a) (w 0x32dc44d89ba8a0b 0xacc1558d8b194e 0x8142828c590b4a 0x745c3890f0406)) (q (w 0x129c1808b9a8a0b 0x13941b986f5165a 0x1c0437084ef1636 0x21a422e86788deb) (w 0x224620a88910946 0x222444d86f51821 0x1e2c17c88328deb 0x239c49986f510d2))) (q (q (w 0x81c4448a870e26 0x141400e80b9121e 0x1d9c44087868deb 0x1eb43fc885f10ba) (w 0x7405c890f0dea 0x207c54788908deb 0xacc14f85050dea 0x7405c890f0b4a)) (q (w 0x32dc66b4505913a 0x26ec5008d8b194e 0xacc28282ab1ab2 0x243c10182050b4a) (w 0x32aa282c01d0172 0x1f446d745a58132 0x220610480b88deb 0x9f2282c01d0a0a))))) (q (q (q (q (w 0x1d84370870110f6 0x1fdc3d288410e7e 0x81c4ad8a611112 0x1fde00e8c590172) (w 0xb341878cd11925 0x156c26a8373071a 0x27d44e5430f89de 0x34420a88c71526)) (q (w 0x20ca448c96f09de 0x298244ec8410d8e 0x31643fb88451b6a 0x26ec2778cc28fef) (w 0x81c10182ab1a02 0x592463c2b3040a 0x298469a844d03aa 0x13dc3d687f91092))) (q (q (w 0x25bc179859909f2 0xa041428d3d0b66 0x1b846b188c704de 0xbce62c88890e02) (w 0xbcc42286c7106d 0x7405c85c30fee 0x316444e8c590a0a 0x1fde1038d0285e7)) (q (w 0x21ec44ec5330aad 0x244e44486e1107e 0x231c137896f1949 0x231e62c88890dc2) (w 0x1d346d282110a85 0x1fdc463876f1172 0x1aec00e80b91226 0x14142e18c591112)))) (q (q (q (w 0x81c3a4454385e6 0x150c3b588410296 0xbce00e80b905e6 0x17c1e485f31865) (w 0x29040b58589027e 0x2fbc59b824f0452 0xacc1038203055e 0x7405c85c3096a)) (q (w 0xe1a2a1c2f30a0a 0x2c942268af503aa 0x1eb43fc88490f0e 0x13e427b85990b2e) (w 0xa142d985b112de 0x358c2a1826f0502 0xe1e44487130e02 0x14cc3fbccc515e9))) (q (q (w 0x207a3fcc8670f1e 0x150c1c3826f1122 0x222438985c30ff2 0x29221c3c2f30a0a) (w 0x81410182ab0c96 0xdcc549464b8566 0x25bc20a80d1094e 0x192c1378ca509de)) (q (w 0x2224370801d0172 0x81410185108c97 0x192c65485118566 0x7405c85c3070e) (w 0xb6a179c2f30a0a 0x165c0ea84f30a72 0x27fc22685b30b32 0x150c1378281050a))))))))) (q (q (q (q (q (q (q (q (w 0x222438987010f16 0x217442887fd0f6a 0x109428285c310c6 0xbcc411886b0ed6) (w 0x80c1558d8a85b7 0x11321c3c2b3040a 0x9bc14082850406 0xbcc42882db070e)) (q (w 0x2e4487801d0172 0x7444042db803a 0x21ec44c401d85b6 0x210c42088450b1a) (w 0x29243218d8a85b7 0xbce10182051376 0x32dc2d784ef1a19 0x6ac63a444d9b16))) (q (q (w 0x356c17944f398ca 0xbce10182051b16 0x72282c0fd04d1 0xbcc63b453999c2) (w 0x14e41428281003a 0x150c654844a8a87 0x1654477444b8a72 0x2bd42ed8b5d07b6)) (q (w 0x11e415743db854a 0x129c25281e713d2 0x21342ad83730566 0x37b22a1c0c3107e) (w 0xacc0f3854302de 0x222437084ef0c86 0x141611485048a87 0x150c05c864b85e6)))) (q (q (q (w 0x13d22a1c44b003a 0x1fe60e186d10546 0x1fe405c85051375 0x1b6438987ad0aca) (w 0x347c2f188890dce 0x112c00e854310b6 0x13d60e184f48a0b 0x2c8c27a45438172)) (q (w 0x178c431864b0172 0x13d6225801d0a0a 0x10541b984a719c9 0x13bc4b78bed0ab6) (w 0xcb2282c8890dc2 0x1b44219842b02c2 0x211c42d87670a06 0x1c4c4da85050f5a))) (q (q (w 0x222454389150dc2 0xbcc05c80c30bc6 0x9bc225856504a6 0x1e020b0c4f50502) (w 0x8642c442f397d6 0x22f403c8162865b 0x178c48a82030172 0xa140b088631b16)) (q (w 0x58600e84f50502 0x150a0b1c7f70f1d 0x178c1598511053e 0x34bc2668d1a8897) (w 0x80c2ab80b91afa 0x112c1408285194e 0x1b9c36c871302c6 0x219c2998d1f1112))))) (q (q (q (q (w 0x5860b0886110d6 0x156a0b1c3ab094d 0xa9466c444b89de 0x1174225885f0f0e) (w 0xb6c25384a306e6 0x9bc37a84150186 0x112e29c8d1f0dce 0x113422582030171)) (q (w 0xa1414088890e02 0x3362225c53904de 0x1e2c25182a508ba 0x1054225887f10d2) (w 0x112e29c826f0dea 0x112a27ac2190e2d 0x1f12225c1610b86 0x128c187450382de))) (q (q (w 0x1b9c44b845d007e 0x347c66c82c30e86 0x142c44d8ca1082a 0x7fc6718cb71a1a) (w 0x13cc103820502f6 0xa7c6e582ad0556 0x280201fc44b0566 0x2e43e884310406)) (q (w 0x275c165430f8186 0x128c226847702ea 0x10543808a2f094e 0xc3c3e8888905b6) (w 0xa04137801d0896 0x13ca01fc03f050a 0xacc1c382db8556 0xe1e10181ac861f)))) (q (q (q (w 0xc3c14082851b16 0x170c225801d007e 0x18143db403f82c2 0x24cc44487130bc6) (w 0xaca187c03f150e 0x329a16dc51105b6 0xb6c1408285070e 0x170c01f801d061e)) (q (w 0x27a450f403f82c2 0x28620b0c3a11856 0x302c067840f082a 0x3f409e814112aa) (w 0xa14140826f16ee 0xb6e00e803f0a72 0x1622187c05715fd 0x104c26f83879a42))) (q (q (w 0xf1c4fe88c10456 0x50402b830f124e 0x3384187c0fd027a 0x243c01f801d05b6) (w 0x48449342db807e 0x2ddc07e8c7b027a 0x112e16d803f003a 0xbb40db84e704d9)) (q (w 0x249c53c8b610336 0x31ec09e81210282 0x20fa273c0fd19c2 0x139c22544f39b42) (w 0xfe16d803f003a 0xc3a16dcb7712a9 0x22da225cce109ce 0xa045cf44e7882a)))))) (q (q (q (q (q (w 0x6b60d6801c8a0b 0xb6a288c46b1931 0xfc00e81ad042a 0x5045458b2a835b) (w 0xfc10980fd027a 0x3f433842db803a 0x8342828a490bc6 0x170c05c821305b6)) (q (w 0xb6e01f801d035a 0x8344938cb916b5 0xa04187811f00ae 0x3f4670813d0282) (w 0x6b416d85398426 0x140a00ec03f003a 0xf1c5c441ad850a 0xfc104801c85b7))) (q (q (w 0x208c20f8840803b 0x2904385403f90d6 0x150e1158cd28a07 0x2645e6895d06d9) (w 0x2c62325c1cd064a 0x352434242398472 0x1ede04581428ce3 0x1a6a3e2c41519fd)) (q (w 0xf7417847d19a92 0x15ca178c3cb0582 0x174a3fbc15502ae 0xbc44e945d3876a) (w 0x54c0aa8a9e85e3 0x21ee4c983688ff3 0x17ce02f80570be5 0xc9a448c38719a5)))) (q (q (q (w 0x3164363436386c6 0x28cc5fe899e9133 0xf0c17248b98012 0x6bc4f48aab0822) (w 0xa42c38a7885cb 0x22e407f81408b0f 0x20bc245880c918f 0x1bae00586ea91df)) (q (w 0x122c4084913918e 0x122c39e49239066 0x3fc2c388c692f3 0x122c5ff45879172) (w 0x161c48948c7981e 0x2f0a07fc8b901fe 0x17cc09f45878142 0x3fc5fe85f3812e))) (q (q (w 0x282c09148b99466 0x4f414880970142 0x3fc51988b90282 0x23fc1b448b9838a) (w 0x6bc21b84071227 0x27d602d836e9333 0x6bc1e184091225 0x28662ce8ab89227)) (q (w 0x274250fc0fd1171 0x28e61c788ff0786 0x162421e84371185 0x8ac1e388c10a86) (w 0x295c4934a4b835e 0x3fc2e184b51496 0x502525c8b9143e 0x249c2c289d9012a))))) (q (q (q (q (w 0x287c52589d3078e 0x274245cc0ff1172 0x1bf21e2c9d5078a 0x2e3c1d549d1887a) (w 0x17ce07f85f293ab 0x27660a080a11415 0x2f7407f88d701fe 0x249a2f9c1c50be6)) (q (w 0x17cc07e80ff13b2 0x17ce2f980fd14ae 0x274c17880cf139d 0x22e42f98a3301fa) (w 0x13143b942f181fe 0x131c2b145f38e62 0x11ac57a4773898a 0x6ba45cc8050ef6))) (q (q (w 0x376c3e049d9894a 0x282e18981ae8f83 0x2cb2391c0970e45 0x1c8c4888c7b184a) (w 0x6bc25280ff1416 0x25c143851a9223 0x244422189df06da 0xbc448184a7094a)) (q (w 0x25ea488ca33035e 0xb9c38c8b3502be 0x57c07b8b028e33 0x277444f40f78962) (w 0x27a44ef873301ee 0x16c38c843d0876 0x26fc47882e706de 0xbc426580ff035e)))) (q (q (q (w 0xe0c39e40f79222 0x122c3e34a0b8916 0x25e439c47c38f86 0x22e66c388b88f8f) (w 0x14bc0f1c1e300b1 0x27f40cb8a590b8a 0x277c1a38413124e 0x10ec4f48a3d00ae)) (q (w 0x6bc253813d0282 0x3dc07e8a0d01fe 0x3de4ec82f11222 0x3dc253843d0895) (w 0x112e1788911035e 0x50406780571441 0x122c3bf4927827a 0x1dcc4ee49798ef6))) (q (q (w 0x287e22581af1222 0x10442c284dd04d9 0x11e41874a4b881e 0x2c0452589e919c2) (w 0x287c07b85c314e2 0x6bc3b9891101fa 0x288207bc44b05e2 0x255402b819713fa)) (q (w 0x10dc615813d0282 0x3f407b80ff035e 0x249a187ca0d05e2 0x3f4187840f01fe) (w 0x26fc173896a8897 0x6bc07e844b071e 0x112e07b82f10996 0x28ca488c4a3035d))))))) (q (q (q (q (q (q (w 0x1bbc28849278896 0x2514584826f195a 0x2bb409f877d00ba 0x205c1cd85e1012e) (w 0x128c1f38415104a 0x209c1c783950596 0x6bc1cc82f105be 0x714481892701ee)) (q (w 0x247428846ef8896 0x1e452381f90c9e 0x5043be817b032e 0x2f744e7811f13fa) (w 0xb7c41386ef11ae 0x209440b890301fe 0x249c22582f1038a 0x4a406a827e8ddf))) (q (q (w 0x1c7438d862f0dce 0xa945738dd1104e 0x4fc0888705028a 0x1e741b985e1012e) (w 0xf3c1cd873b0fe6 0x127c22e8399149e 0x1bbc23b877d07d2 0xe3c48183950596)) (q (w 0x112c0d780f7124e 0x23f4131471b838a 0x291c1528ae71ba2 0x146c46b89fd032e) (w 0x11dc1f4877d0e36 0xb2c377845d093e 0xe541c781c51206 0x6bc2f0844b124e)))) (q (q (q (w 0x98e07b82f101fe 0x6bc519830f0945 0x3f44df8a38861f 0x3564282806e8897) (w 0xa445768d37039e 0x291c4e0877d18f6 0x128c16f83e7121e 0x208c41088ff0a66)) (q (w 0xe642258903102e 0x3fc0d785c3061e 0x71413180f70996 0x243c523406f85e2) (w 0xfa43be8ae71382 0x208447f853308ee 0x112c48188171046 0x1bc24f89270732))) (q (q (w 0x3dc13181c50b86 0x1be0d782f10996 0x2eca07bc9610eed 0x27a207fc0e104de) (w 0x15144f442638642 0x10ec13188f113ce 0x149c4ed4291938a 0xc3e13c876485e3)) (q (w 0x10f421d88590595 0x23c419d833e8897 0x1c343348bb2867f 0x1bbe04183148a4f) (w 0x219c3a687d710d6 0x45f8471b902a 0x1e7607d8afc8003 0x9323ebc11f0499))))) (q (q (q (q (w 0x13a23f9c12100e2 0x3ec17681410052 0x23f60378a2a85db 0x14cc481c48b1061) (w 0x249e4918d87121f 0x17f62f085fd0b65 0x25162f08d150fe1 0x5442fe84c10071)) (q (w 0x10415a80e104ba 0x1c3433486270012 0x17f613c85e10b66 0x189e00580f50569) (w 0x28844aac0fb0279 0x1f1c2fe86270246 0x158c104821509da 0x23f4382845d082a))) (q (q (w 0x11e44bc83470656 0x25ae0d78a0d13d2 0xe445c848b0f41 0x199c3308625123a) (w 0x13b4274817b04ba 0xe64bc85e1097a 0x1c3410086691391 0x9e42f085b30bfa)) (q (w 0x13bc01c88ee9383 0x38420389c1139f 0x105402e80570282 0x28344f4832b04f2) (w 0x248c4a28979035e 0x17f24e0c0410f8e 0x18f40708407139e 0x105402089c1027a)))) (q (q (q (w 0x28344f4832b04f2 0x248c4a28979035e 0x243c2ec45fd8f8e 0x16c4381891d1172) (w 0x26aa487c9230bc2 0x26ae0a98155054a 0xaa42ef8cc901a5 0x62c4d58b2502ca)) (q (w 0x166426082790bc2 0x188415487149357 0xc0008b2502ca 0x249432e863b1356) (w 0x9e42f084f909ee 0x18862cc85970982 0x122c50586ff1061 0x1c2448e86e71172))) (q (q (w 0x248c2f085b30e06 0x7bc08886208dff 0x288407a8627027a 0x13b427788ef05da) (w 0xcac3e385fd0dfe 0x25e40d78a0d13d2 0x9e44878923128a 0x2ebc41845fd882a)) (q (w 0x122c5d7880e8c43 0x325408887c30c42 0x1e7451080f5027a 0x25ac49185fd1426) (w 0x286c382845d128a 0x27a423c89790692 0x276447e81af141a 0x170c46389f68c43)))))) (q (q (q (q (q (w 0x117420a85e10c42 0x25e43828a1b04f2 0x6bc50689e908f2 0x1ec2310c9d911fa) (w 0x203a313cb691396 0x188467447039206 0x10943ad46219466 0xe1c36182b28e2b)) (q (w 0x25c09180cd0b12 0xdb420184b5027a 0x277c4a388f11332 0x2b6c3108ce916d6) (w 0x9e44654387835e 0x26fc42687731b16 0x5dc0b881750fca 0x33a420a8705070e))) (q (q (w 0xe1a201c62100de 0x6bc252840310b2 0x3d454e43878b8a 0x5cc4b188ea8807) (w 0x2dac1a3852f00b2 0x23c44f184b7094a 0x1884037826313d2 0x2aca465c1af0b86)) (q (w 0x23f6049836f080e 0x2845cd84070281 0x1dcc14688fd163a 0x33a4465817702e2) (w 0xe1e310838700de 0xf160d780f50789 0x188603781c501e1 0x59c5af4387870e)))) (q (q (q (w 0x57c3e488cb82b2 0x122c41a48fd8f92 0x10ec253448b9026 0xafc07d82e49207) (w 0x240c0d742e58586 0x71403780f1070e 0x1b0c46182b2870f 0x16fc46685888d87)) (q (w 0x2872461c59d0786 0x3dc3f442e985d2 0x233627f8b8081ef 0x33d427f81ab09c5) (w 0x129c21e86209207 0x24ba1c3c387035e 0xa940bd84df065a 0x44402e85c50402))) (q (q (w 0x1bc515863d012a 0x2adc1f48b6b12f2 0x3d451080e10816 0x27cc16583df13c2) (w 0x28340d7849f1466 0x34a196c3870682 0x19dc041862d1012 0x137e15289611276)) (q (w 0x285c031853b03c1 0x22f445d864d0436 0x46408980831056 0x60c0be84df1a32) (w 0x1bc515887702a2 0x1c0c0e18979054a 0x28ac13c845d128a 0xe9c3e38a1b00de))))) (q (q (q (q (w 0x2dac5168387035e 0x3d4510804101c2 0x27cc16583df13c2 0x28340d7849f1466) (w 0xcb43e183870682 0x28a40888bae80c7 0x1c0c03183ab1246 0x28845b5897908ba)) (q (w 0xb2c1ef89e101ea 0x6bc24f8a3313e6 0x1f0c1c38341141a 0x262c43b4063865a) (w 0x248c28b81c311de 0x232407081af0746 0x28ac13c83871466 0x1c2c61341e180de))) (q (q (w 0x28b40f087c3012a 0x275c17284031442 0x127c3818a3300c6 0x18e50d8387035e) (w 0x1b8c302891d0cd9 0x248c49385550dda 0x16ec3e18ad109da 0xf7c1f4832d11da)) (q (w 0x17845b582cb12f2 0x1174506870306e6 0xe1c1a081af093e 0x102a0f0ca3300c6) (w 0xc2417f85bb0aee 0x18c0f089d705cb 0x28cc1c381af093e 0x28cc4ee81ae80c7)))) (q (q (q (w 0x189411f41e1941a 0x42cc80d50436 0x71c0df85f11b1e 0x4f405a8111135a) (w 0x9e451989eb1442 0x1e84152806f1456 0xe206ac7f5124a 0x1bc51580e1080e)) (q (w 0x1f1c4f4832b082a 0x283451984371856 0x10457281af070e 0x249431b817901aa) (w 0x13dc27c87f505da 0x11ac23984bd09da 0x249c09285fd0dfe 0x220c47789e90656))) (q (q (w 0x9e41b98703082a 0x1f1c491806f1456 0x18c25184371856 0x6bc1c38a0d1466) (w 0x288458682ec8073 0x25e43f9824d023e 0x220c1a288ef0072 0x128c20a843713d2)) (q (w 0xe1c1b981af04f2 0x1bc5158a0d1466 0x18c0f089231436 0xe651685650e06) (w 0x1c2406ac6e71161 0x9e448884150b62 0x28ac1c383730bc2 0xe44638a2d00de)))))))) (q (q (q (q (q (q (w 0x18c0f089231436 0x3ec51040398e06 0x23b20f0ca3301ea 0x8fe21e8adf0786) (w 0xe4176c43d0945 0xe60318a33035e 0x26fc52b83231225 0xe542658ae10e32)) (q (w 0xe1c0d7849f05d2 0xf7c1f4858880c7 0x120449089048647 0x18c25a8a150646) (w 0xe541c7806f0806 0xe1c0d7849f05d2 0x2442031c5c50072 0x6bc1c3838f13d2))) (q (q (w 0x220a196c03900c6 0x213442882791852 0xcb442c87e5137e 0xe41cc837300de) (w 0xcb60318387035e 0xcb4251876513d1 0xe40d78387071e 0x71403780f100c6)) (q (w 0xcb65b584a280c7 0xf7c1f48ae11571 0x128c26fc43d0dfa 0xe641ca86fd11fe) (w 0x18c21e8039070e 0x4040a04039835e 0xe40784063946e 0x2e8201cc06f038a)))) (q (q (q (w 0xbfc205451781f6 0x17f642882ca8aab 0x26ba310c5c30071 0x19a43028bb31642) (w 0xa9424586790e3a 0x28ac22e89790c42 0x18844eb464d80de 0x286c13c864d16d6)) (q (w 0x1bc5198a0d1456 0x19363828387035e 0x4fc47381110531 0xeac12d808b0cc2) (w 0x278456880e103c2 0x25e41ef82a511da 0x314c5b582cb127e 0x122c5c189d70442))) (q (q (w 0x28cc5068a2b0c42 0xd040d7849f00de 0x26520f0c64d070e 0x12a409e88a30222) (w 0x1c845d9856f01c2 0x1c3438086690c0a 0x244420a84370b62 0x188424588c70442)) (q (w 0x6bc2f08a1b04f2 0x28b40f08039070e 0x1bc5158a0d1466 0x7840d78a3305da) (w 0x1744ae8bcc83c3 0xd941b0813f0246 0xf141ef8ae10816 0xe3c01c88ff16d6))))) (q (q (q (q (w 0x71407883950732 0x6bc24f81e100de 0x31c4824039870e 0xd9409f81410e16) (w 0xe41648c131692 0xe541c7849f05d2 0x3c43108387035e 0xe60f0806f038a)) (q (w 0x113438486e70ab5 0x1d9413c84ef1b8e 0x5c40ba87e5137e 0x112c2fe81770986) (w 0xe4251843713d2 0xe641c783730bc2 0xe1c0d781e1072a 0x1bc0e280f10c42))) (q (q (w 0x23fc26f82de8073 0x3c401c843d0dfa 0xe541cc806f038a 0xe61c381af03c2) (w 0x2f6a037c2bb0da5 0x6be609812301ea 0xaca0e2c02b1209 0x3ec0b3816b051a)) (q (w 0x10420f0c14101fa 0x78409c88c9038a 0x6bc23b811f025a 0x179456741c58682) (w 0x22220f0c2a50386 0x111449d42df8072 0x212c64242e990ce 0x23840e1825d0ff6)))) (q (q (q (w 0xe43928acf04c2 0x1cd4041893a84c3 0x982176c7db0fd2 0xd8617482ed0bca) (w 0x36f42fc869d08ad 0x37340fb8183056e 0x236c147821f04ba 0x2a8c470893311f2)) (q (w 0x1fe43928a870e4e 0x239c07b428f8072 0xdcc22e8a87051e 0x1e3a07bc039074e) (w 0xd8407b85e5054a 0x82405c80f7874e 0xe409080410222 0x2b3c0e18768851f))) (q (q (w 0xba417685e504f2 0xacc104829f0172 0x4441d3828f04de 0x2ebc3c7428f8072) (w 0x1faa1b0c86710d6 0xe1e3f48777175e 0xa8c3c18779142d 0x2a8c12e817d054a)) (q (w 0xe439288e104c2 0x1dac5d7874e84c3 0x21c13082790ed2 0x1c4c46d88b906ba) (w 0xe1c2f282df0e4e 0xeac10380b906c2 0x3f420582cd051e 0x5041e783df01c2)))))) (q (q (q (w 0x48402b8c251826 0x11741f781c50082 0xdcc08885c30aca 0x71601c84a70682) (w 0x102c26c80fd1185 0x28642dd800f13c2 0x30f40d783df047e 0x1bf41728b6b0596)) (q (w 0x6be2538341038a 0x7160ae815f0645 0x4f460980f501f6 0x37cc34d4261835e) (w 0x29ac6c582e50cfa 0x5a435c8905144e 0x1eac0b3815902d6 0x4f41b980f501f6))) (w 0x98423b8479094e 0x5a601c81af0b86 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3122240455364105195389350213347628507411390471),(3,14499438098204019736582),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(14,136351723815006),(16,127242025229758921382625287),(18,936858133631975564),(27,693282995252667918627511648273),(28,95),(31,9150666047630171045977),(40,129660024460957366941220875),(44,11678351531),(48,69521130766643865874161798),(49,117659959148678),(50,13651113095330943262770),(54,1121528811051475125),(55,32040297801453765893636102),(71,1040445877024596103),(79,936862533691826311),(85,82209907568648541297508359),(92,11677712430),(96,8117522258919379148940),(97,824229107063308335),(104,1053959968669909081),(105,3166841946425577600608726120151796729356886022),(106,233653805080656),(109,99516339609744),(120,14362787926),(123,102033386240644811562535330089410009497460638686051941930347184138),(127,1396217599444803639),(134,381162111102365694651421744963710412275720),(154,6936786505969716838540),(167,80273610948643),(172,91819019944070),(173,94018043199622),(174,98416425255046),(175,124804368777350),(176,8412728725739240865937),(177,72543851184601702682132624),(178,14905419600110310195234),(179,92918531571846),(180,73450545571836170996400266),(181,99515601338502),(188,194621209362531),(197,10847144907794660253702),(198,91284746525816695866867752),(206,8523413684433464967302),(207,1035923583082487942),(208,70730646769481062965952646),(214,133053189316777),(215,73450545571836170996400283),(217,851280396406726710),(219,131957033476281),(226,73450397961819045542051974),(228,10994736874783114616842),(229,1121528814205796553),(231,1094475876802994314),(232,128654538801323),(233,128654404575370),(240,4464594002678040993818),(241,1425579),(249,549957784193497929607120731413282958934050),(263,13097638680886774136866),(274,11289920813158069854226),(278,100067639189650),(279,118209782104209),(284,2292182181531301811130908585295906),(287,616567590700005037278085365960),(288,118207567044679),(294,990908476791406732),(300,132506252443793),(305,71032804631086303169601739),(306,1080981565830078553),(313,117659354923094),(318,511845826933345600091981584227585184964625),(319,911160443089425731870242799650),(328,5030634339837354449519372133859535),(339,9187505493132221030607),(346,927837190817448070),(350,282280555275775397087943393298),(365,8966158069548157690003),(367,3383424),(368,132505044328583),(369,1089998117913944265),(370,9187573042178493653193),(372,614088989246703214846087127066),(374,579418204780531516220878741530),(376,8671010170966411698318),(377,1117015863359905820),(380,940939013525417476617075908637),(381,100949475365900790123339790),(385,8597218685024632193230),(386,2028466291749516060052333485178886),(391,125902202019895),(393,9150639026582163423439),(394,4169446089252350861326),(398,12175328513094859710474),(399,279806488991780444701251198990),(401,1094498969097773234),(406,1026944424595751069),(409,12322848430735546228806),(410,517250467720795867750913541548476402827330),(414,1085496168627699915),(415,8634116679520457720015),(421,1085496168627699853),(424,15101263965),(433,941364485930737802),(451,594281947732747442711605665818),(453,1013427026764472460),(457,70729872118832601561677962),(459,1121528814205788361),(468,1008923428546789520),(470,594278926414552329083272953998),(477,1414189110893363247),(478,916177787583101432530488442964),(479,12470512451469814947858),(480,12470512453668838203410),(493,284382826461049323985725200715683561198271146594943005),(496,8117517738275576651916),(501,113261308289105),(502,15101239507),(504,12322888959833724805134),(505,13892796561),(506,1360145914492403726),(508,1117015865104793657),(513,133605160050835),(543,1121521666105204940),(546,9150512881256066572303),(570,126454307012635),(574,15034196124),(575,106389641527148872540094481),(577,12987016787981838319633),(578,8929151952371149299727),(579,508960090381549647),(580,34760233285634986286137366),(582,12322906976431257542726),(598,194620672491619),(599,194621209395299),(600,16242262243),(602,15705358563),(603,16242229475),(604,136355079839911),(623,616566683415326501548989210824),(626,13577380161131920351249),(627,118207567044691),(633,70730425516621524259045423),(634,172635338792989),(637,152463948567078497995445275019153089290274),(638,13282196222757367775272),(641,815247750358777995),(642,12282405021),(645,1117024664621465768),(646,1080992019110232232),(647,1117020816129196200),(648,1711434386572533789),(650,13624287371),(651,14497276039),(652,63145347830451359732031829871780257818),(653,127005942538378),(658,12765570287955625000989),(659,1697920285195821078),(661,4722789847075960176654),(668,9150679567776043688119),(672,1080965077316894864),(673,1094492919300546707),(676,13893157003),(677,103916064104594),(678,131957301805228),(682,972895731106586825),(687,1058470171273412778),(691,57491443542417847953778846112267059206),(693,13892722715),(696,75264561576132708304052391),(698,136905439502505),(701,16443179189),(703,16443400371),(705,8855139796093801996316),(707,932341339932147846),(717,13724918087124272185396),(720,1121515068766748853),(721,134706416484532),(722,8671005660219421614219),(724,7708187195749282681807231766986832),(725,940945655755205035361619640377),(745,111829881547431942942285874),(747,4722911480553876996176),(753,28992077918),(760,14351864145614343323654),(761,74962293200719307437867208),(762,14315123789751604543522),(763,14942159955973048975366),(764,15089733908562725388294),(765,15089887040847405711394),(766,1080980472493310064),(767,72846340947973834312122568),(768,16711876777),(769,2810167),(770,3547451),(771,129204361674891),(772,247605237042488134778759692312),(774,3252489),(775,14647165183078376472610),(776,3350797),(780,3252501),(781,3318037),(782,1121521666642018508),(785,3449113),(786,3514649),(787,517268080093154542691445272024019141886004),(789,3416349),(790,3514653),(791,3547421),(794,15680218884401243963404),(795,3187043),(796,3187015),(797,3186983),(798,11745312907),(799,3186987),(801,1657391190910001255),(802,3219795),(803,2711851),(804,3285347),(805,8855495627750747005067),(809,4722830405312002252814),(811,38689795660247136815333390),(812,3186995),(813,36272091640008663909163026),(814,14942313105852063088706),(815,284754017687187865070553219097),(817,1914089222441615402),(820,3547447),(821,8412544060559849750675),(823,1228815),(824,8855144300796162654320),(829,80273610948709),(830,1035908187906162790),(831,38689869442725882091987023),(832,1089951383434608754),(833,15052993570294320398402),(834,1080944184179867760),(835,702641815480746012),(836,132503366434870),(837,8855364996965891448886),(838,3383631),(840,2744631),(841,100067638911030),(842,3514703),(844,3187027),(845,1116972981198831736),(847,4722911475605470642232),(848,9187505493132019638479),(849,1053965472469172313),(850,136904768684201),(851,3514711),(854,3383643),(855,284754017687187865070553219094),(858,3514715),(860,1053922586415644778),(862,13577312604388730871887),(864,1026944424595849361),(865,136355885326548),(866,114363102445713),(867,53332421574688),(868,123708951339206),(871,3449191),(872,517290349550164463064450039035319344791586),(875,9187505493132288057501),(876,3481963),(877,9187564043225576104141),(878,38689205319406831163146266),(879,100949254004974105169363023),(882,1035947225669755014),(883,3481969),(884,62129588387920),(885,1089989317391147143),(887,508965587066937361),(888,35063091961341453690814502),(889,3449203),(890,5030636817228663644870905437028408),(893,297140974714950986839901093940),(894,16711983320),(899,1094498417932353582),(901,10537255051),(903,2842959),(904,1418704259151396924),(906,927808049665204302),(907,172629432877085),(908,8523368657784717525126),(909,74962256307217963597037688),(911,4722803383716721393744),(913,129206576603275),(914,28186771550),(915,28455207006),(916,103916131229862),(917,1026919683100868776),(920,1085496168627699916),(921,1058460275534569670),(937,80273610948632),(953,16175112400),(954,28413151371721600210911258),(962,810742502202245148),(968,127006881923177),(969,12080783472),(971,819735405792378934),(973,927821796849270862),(974,14429593735),(975,963869287847886934),(977,80273610948698),(979,1008886590141939808),(980,963870385950048399),(983,101716839293074),(985,13355929156955451023407),(987,84672462856331),(989,23287824478),(990,4722848418613416312911),(992,9150666051479267909830),(994,118211593576471),(996,127007553347719),(997,15200693644017212915800),(998,1121529362955043000),(999,134706416525492),(1000,9150292205975515480184),(1003,990908476791349388),(1006,1121521666642116812),(1019,203417369329699),(1039,1035945570160394329),(1079,196819561537571),(1080,125359158403281),(1081,1053956125748215946),(1082,114363102478481),(1084,2941231),(1085,8892357580805170086086),(1086,1117019166458298457),(1087,1117024664016519257),(1088,16174006318),(1090,1094503917638443206),(1091,916150591401302634678472015922),(1092,27717009502),(1093,936862532081139847),(1094,12618009843415447429145),(1095,4722911482202540408888),(1096,5030639288877022623496438497558675),(1097,4722803383716452892704),(1098,8855473062466563088465),(1099,3481959),(1100,9150593984530723069984),(1101,4464634545523806421080),(1102,1657395039200698472),(1103,74962256293719262832951494),(1104,972895730972352647),(1105,71032804635589902595661994),(1106,8412692695292820635790),(1107,8412728728488557338831),(1108,1121521666642116753),(1109,8486511180284925698087),(1110,1360143716006092842),(1111,508965587134046222),(1112,202317723689040),(1113,1080949679992873053),(1114,28723642462),(1115,118761685434451),(1116,114856808354500725154250830),(1118,166033436827662),(1119,118209782169742),(1120,1094493471136735379),(1122,208915330334773),(1124,118211527385238),(1125,74962256293718157952106630),(1126,75264524642109967430238414),(1127,1085497268139466959),(1128,1040450824827379878),(1129,132506252411087),(1130,13892968602),(1131,963850593868234838),(1132,3514721),(1133,3481935),(1134,132506252411081),(1135,28412708595820634780811278),(1136,3449143),(1137,38689205305894383349137437),(1138,2842939),(1139,3416379),(1140,3121499),(1141,12349505692),(1144,1040449725382910154),(1145,93698170950993854387904562),(1146,1657386792527921232),(1147,576949579437753854169768378502),(1148,3481903),(1149,14429569159),(1150,74962256293708266441162890),(1151,1026944424327389391),(1152,12322934001327489499150),(1153,9187564043226314096814),(1155,118207634554904),(1156,10470146186),(1157,3449175),(1158,114856881790153365755101244),(1162,3547439),(1163,188569398591502),(1164,2810191),(1165,9150593984536427307062),(1166,3416445),(1167,136905573728425),(1168,13892821131),(1170,14315123807345938333762),(1172,113811198787734),(1173,9187564041576979865757),(1174,564556274700693874521679208582),(1175,2213857014314992615446),(1176,1085496168560730313),(1177,3416411),(1178,2842967),(1179,34760011924706101771681818),(1180,136353804197974),(1181,481918148631805966),(1182,16644833409),(1184,123708951339183),(1185,16107184152),(1187,68917073707744516361486534),(1188,1035891143059628115),(1189,1163291),(1190,1089997560506671187),(1191,13208413754460270542886),(1192,12215181455),(1193,8634085096041432768608),(1194,14429667463),(1195,16711983288),(1196,1026944423991779463),(1197,15033663581),(1198,16108069073),(1199,1040445877024571527),(1200,1414189110020775962),(1201,136351858475181),(1202,1053956125547159690),(1203,1053956125546889354),(1204,1035927975893524519),(1206,117658281451606),(1207,38690090848697360352739384),(1208,133052651946000),(1209,8671005660219488985293),(1210,221199),(1211,12618090910408166268950),(1213,1040455773166624934),(1214,2028448957264014187361744988487686),(1215,2028404384168011861222355525255174),(1216,13872496542762679066649),(1217,3416435),(1218,1666398390298755122),(1219,1666398390298755127),(1220,1053938531213361290),(1222,69823804979453883109982342),(1223,1116988373153439787),(1224,11437445227251558113302),(1225,1085492868750647503),(1227,12618090910408166268998),(1229,108202661326189092844003375),(1230,3121467),(1231,13892763783),(1232,594273484292653350436383457368),(1233,15101296841),(1234,927808048926761015),(1235,13651135613328006242354),(1236,1666395090623021111),(1239,1414193508939915290),(1240,136347495702621),(1241,1121521666642018461),(1242,3416427),(1243,1121528813870399654),(1244,963856088674541596),(1245,126455918223462),(1246,125356406595719),(1249,1053956675907190982),(1250,1085491220020134095),(1251,11437373169657520111641),(1252,1396207697464320022),(1253,1711429987989159996),(1254,1026919683100893330),(1256,136904567431383),(1257,8486470663288824971398),(1258,75264561576121164908560528),(1259,133055337078985),(1261,1040449725315760270),(1262,1085492869623152855),(1263,1026942225639629000),(1265,114363102478511),(1266,1085485721589465289),(1267,74962293209726508034818248),(1268,1026944424662982860),(1269,118207634554970),(1270,16617195862012337906097615151594356742),(1271,1121521666642092236),(1272,113813011087495),(1273,68916926151810173283926151),(1274,936862535571259531),(1276,14161199251),(1277,12013715603),(1279,113643749955257344492765209),(1280,98967590600728),(1281,11745280135),(1282,113813011087535),(1283,1085491219147604166),(1284,133605696028768),(1287,131953543463056),(1288,7674746334312771190918),(1289,936858683387773067),(1290,12215279762),(1291,247607957162471252242194317318),(1297,136351858475188),(1298,136352059801780),(1299,1085492869623087313),(1300,10335953035),(1303,15101264077),(1304,136354543091917),(1306,10403078286),(1307,1204366),(1309,1507501),(1310,133055739748507),(1311,2028466291749552967052931537059858),(1312,99517547561103),(1313,262473514573408822846990909467),(1314,8523413693231168536710),(1316,1053941280395296874),(1318,75264598474125008059506897),(1320,576512433376870426),(1321,963886330949066886),(1322,119310837670039),(1324,133056142303399),(1325,101167352160403),(1326,123709823754385),(1327,544998783139381304),(1328,4722803383716721393696),(1329,4722789871818260496410),(1330,4722789871818260430877),(1331,53332421525578),(1332,2028466290842674116885172300431366),(1333,127007620407462),(1334,1121520016703504534),(1335,1630365194696540234),(1336,8892384613399460028624),(1337,190771374735389),(1338,1040449725517127830),(1339,1558298803491651610),(1341,114363102093451),(1342,262466865186225991416331452422),(1343,1544765462205054998),(1344,8486479672687237652682),(1345,126455515504774),(1346,8966090515553747280019),(1347,27918336094),(1348,4722803383716452499485),(1351,25569525854),(1352,576524531226361948),(1353,508965588745044048),(1354,1121523863249158325),(1355,113809789468811),(1356,113813011087499),(1357,4722852923312555245597),(1359,576512432705716250),(1360,2089335797133173826439968242941962),(1361,4722789852024635015190),(1362,38690090763120168722120729),(1363,13355827335),(1364,576520132240310301),(1366,1103507267864068296),(1367,1630362445917470765),(1368,101167352135827),(1369,13892763793),(1370,1950088878576943126),(1371,8486475169637500305608),(1373,123709017530457),(1374,8486331036855090659496),(1375,130307229155533),(1376,13208413754460270772294),(1378,1085496168560664777),(1379,1121523315976364201),(1380,8892389116998885998797),(1381,8560329705974331457736),(1382,1040455772629491847),(1383,576512433376804890),(1384,1121530463808970968),(1385,1080992019110232231),(1386,15101296721),(1387,14564352151),(1388,4722803383716721328160),(1389,15101239504),(1391,9187573055923462799573),(1392,1040450275608510671),(1393,1121528814205984976),(1394,1228939),(1395,136905573990583),(1396,123709555384477),(1397,16617114724944771795730637837180223498),(1398,120956816359563),(1399,6937391252185562137352696987500616),(1400,123708816728209),(1401,133603012305043),(1402,1711438234393477149),(1403,127006881423399),(1404,16617195862012035674647215093927985158),(1408,75264524655623515829674192),(1410,1228827),(1413,1540153),(1415,13651113095329869389879),(1416,136904298954965),(1418,1396207703235690551),(1419,188431),(1420,279807395206457740615961870370),(1421,15200662114420969373776),(1422,1080965077316993168),(1423,1008925627905630408),(1424,221207),(1426,299616854756740847033538379810),(1427,136903694680181),(1428,136904768684215),(1430,1117016417009008840),(1431,4828247463051697865716831886419456869456289802),(1432,16712007861),(1433,13577312603838975057999),(1434,972895730300936330),(1436,127008760471591),(1437,100063209406518),(1438,819708464468779062),(1439,10066550799),(1440,127558852329543),(1441,14020102020550821240924),(1442,103375480398456633684475911),(1443,856719797112265680849350508615),(1444,1089989871509602502),(1445,1080977169931051089),(1446,819741454247182390),(1447,62266321312731439733334087),(1448,67963555842068352477073370509482319890),(1449,1117010367546597430),(1450,222108463186019),(1451,1026924630164873355),(1452,1558298803491717149),(1453,127008760782983),(1455,9150666051479267508390),(1457,932346290217803914),(1458,1085492869623152852),(1459,819708462119526429),(1460,299615645683329272013247643682),(1461,1026944424931295389),(1462,10537320595),(1463,1121529364297220297),(1464,136905439895721),(1465,166033436827675),(1466,8560329705972183711912),(1468,136905572950073),(1469,14429692051),(1470,819754099772031030),(1471,1026944424528707788),(1474,75264561580636860640370904),(1475,15033810990),(1477,119311374639250),(1478,16711647415),(1479,136905439715529),(1480,4722888963654916227154),(1481,8486322025257252274310),(1482,1612416766616059942),(1483,75264524660127665212891353),(1484,8412728726838685819080),(1485,114363102445743),(1486,123709823770769),(1487,12349513885),(1489,117659959222411),(1490,614091105752709613889171071176),(1491,6715258919705907961910),(1492,66498447057536491931697290),(1493,1414189112973713437),(1494,62871780391747587306209334),(1495,4169446096399176540186),(1497,1396179110161997846),(1498,123152953589856),(1499,8265109701964690702432),(1500,1040432681274695830),(1501,10134642830),(1502,1053938531213467790),(1503,14020102020550418202669),(1504,101167150760092),(1506,131956428775520),(1507,871584748658430967627746361376),(1508,121510397894802),(1509,15369437304),(1510,1062978720112394410),(1511,1878064824006098994),(1512,238047421874214),(1513,1396179110161997862),(1514,29922832695026112912244742),(1515,1360130521329614865),(1516,8929305058264664907793),(1518,100615448510550),(1519,12282110087),(1520,101167352037514),(1521,1026919682631098536),(1522,1035929081647349934),(1523,172627016982570),(1524,8412728729038245978269),(1525,1116978476005138460),(1526,1657391190910009447),(1527,12349530259),(1529,282281160255261575416230772770),(1530,11208343687),(1532,6774904225824438227951665614864398),(1533,1013422628717961364),(1536,96217066496016),(1537,968374534997622918),(1538,5050884559977411860567172511309966),(1539,1121521663957368967),(1540,824254950485901447),(1542,10469777501),(1544,1089950282781990928),(1545,123709555376284),(1546,8486321992267675230262),(1547,8486321976872633163830),(1548,6715263390865646919705),(1549,6715263404610951700495),(1550,2028466291749516073564784185065478),(1551,108203104088588605979025455),(1552,15100223569),(1553,127008962691278),(1554,14832705692),(1555,15101141148),(1556,15101296729),(1557,1026944424327389329),(1558,9187577558973266985127),(1559,75264561576132708304060583),(1560,12987016787981905813536),(1562,8892357587952868196564),(1563,1878060425422848042),(1564,2810159),(1565,12765628834750780792858),(1567,599232500218713724553526886600),(1568,1630362445917470767),(1569,1094503917571219657),(1570,8892398125847945208020),(1571,136901480038566),(1572,1117024664621293736),(1574,828762946549137542),(1576,136354474958935),(1578,128108541386920),(1579,1080981022584717456),(1580,136354475982937),(1581,963883576465236046),(1582,1103483076057931942),(1584,1089994262777110615),(1586,1089972277175812262),(1587,1121524962492252266),(1588,1044958273215070297),(1589,68917073707745063902478504),(1590,10470252679),(1591,9187577552375861838007),(1592,108202698242195238399959087),(1593,4464639043075850993704),(1596,101167351849095),(1597,12282208403),(1598,75264635363083714307678375),(1599,75264635363083714307678358),(1600,16242204843),(1601,11745337483),(1602,30225580708309479234822183),(1604,936858684058902667),(1605,1121530463808970936),(1606,4722776353871411855374),(1607,16309338339),(1608,517250467822220297284889693809493791801378),(1609,8265069165717538734161),(1610,11745280145),(1611,8929151952371149709393),(1613,9150675058121249792105),(1614,9150639029324163661929),(1615,8412526041763293757582),(1616,125356406595726),(1617,1711431636585504828),(1619,1116991675178483832),(1623,13355924648408021327914),(1624,13651113095330339184727),(1625,8412728729038313152669),(1626,136355684065397),(1628,124806650757288),(1630,1026919682631073959),(1631,8412526040113757872262),(1632,8929151952371149840465),(1635,133051376877661),(1637,1116992770998689846),(1638,113643749955257346237980728),(1642,1040432681274720431),(1644,544998783139414076),(1645,1053928081825947675),(1646,1121529363692978356),(1648,14429913271),(1649,1089970077414260850),(1650,1053965465691201632),(1651,79171347521552),(1653,1917043),(1654,136904298914000),(1655,927840490828922958),(1656,8486430115490425069607),(1659,576519582484127758),(1660,1008919573410086987),(1662,1053942371987087403),(1664,1008905284121591904),(1665,85771571437601),(1666,66498447197157976588845200),(1667,963849491604750369),(1668,810742502202146832),(1669,106389936675054052161749017),(1670,1035926881885814886),(1671,1053908840372183095),(1672,1117021357562339383),(1673,1035894441594265655),(1675,1089937637928017975),(1676,113260167282715),(1677,576512432504389670),(1678,9150620988537844391975),(1679,28455084126),(1681,1396146123604934675),(1682,8264848490437457002592),(1683,136904701575337),(1684,74962256266689967145156752),(1685,8634112112688173015079),(1686,11142887389289425264654),(1687,1630365194696540207),(1688,508965588073832465),(1690,14942313113000029519938),(1693,123617129618052973334986786),(1696,11745312913),(1697,1914089222441812010),(1699,8523413693231168536719),(1700,10537279627),(1702,508965588342390826),(1703,123709555335313),(1704,8412728726288996737169),(1705,1026944424595398801),(1706,1396207703839662130),(1707,963870386218524806),(1708,963874235381686358),(1710,136905506881717),(1711,8633864439453518479495),(1713,1693423836756484184),(1714,16711590045),(1715,1121528813669064924),(1717,4722884448507866308634),(1718,963870386285633678),(1719,13872496542763753201720),(1720,16711647413),(1722,38689205319406831364472861),(1723,1121528813870317752),(1724,1121528814205984849),(1725,109420847483397865003073583),(1726,1117021362126258219),(1727,75264561576132708304085172),(1728,1860039978525474842),(1730,13208332681419566997542),(1731,1080992567254687822),(1733,1080962878159519856),(1734,13651108582384393183287),(1736,128649974784093),(1737,14942272563556993163270),(1738,136129065503738978077645951747797083570182),(1739,1121529913448792245),(1740,125356406562984),(1741,11585672299650516713519),(1742,7600707121249662541839),(1745,1855545176065015868),(1747,98967590600794),(1748,8855473044873370263623),(1749,1117005963795832910),(1750,38689795628729638756933664),(1751,74962330121164173783793720),(1757,7140022271288023349795986162286624),(1758,927820694115704847),(1759,927827291655487521),(1760,6510321688),(1761,79171347521569),(1764,1080949679992872993),(1765,1089975026022015142),(1767,940906974040069925068044091452),(1769,6789212565475876470904),(1770,69520208325863988654358696),(1771,103915124400218),(1777,1040450275608486038),(1778,69823878775441777262977166),(1786,4722888962556008579164),(1787,127008760996006),(1789,8892159404827500413048)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2261234 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x245445e8cdb1061 0xe468c835d0d2e 0xba449d8d0e84c3 0x9bc159829f05da) (w 0xb341b9826101ee 0xf7c383823f0816 0x38407e8079079e 0x4fc609863d0756)) (q (w 0x30942538a2f027a 0x1042e1856507de 0x1060d781691452 0x213418b81c311bd) (w 0xdcc513882d1016 0x23e469640f78072 0x2e438d85e50e4e 0x160427082e50072))) (q (q (w 0xeac18482ff0816 0x1e407e80b901ee 0x11e4253813d0c7a 0x28a402084770e16) (w 0xe42e181af02d2 0xac01384108083 0x161425c826c81ef 0x21aa0b4c40f0822)) (q (w 0x740d7c5e50bce 0x179c408423f8072 0x6bc54788b904c3 0x3f40b4426d8072) (w 0x36ac0a58a6082d3 0xe440387390eb6 0xc8c3618588851f 0xc0c26c80f5142a)))) (q (q (q (w 0x5a60b4840b081e 0x1da41c0814b15b1 0xb9601c883f0e8e 0xb943de8dbd19ed) (w 0x5a41d78039051e 0x1042e1845d127a 0x369c2f487bc82d3 0xa246338cef1a02)) (q (w 0xc0c1d785770b7e 0x82405c81691602 0x10422e820d0426 0xe42e1877314e2) (w 0x3d40e24169842a 0xea41ef8d49081e 0x145c0b4834108f6 0x12320b4c04108fa))) (q (q (w 0xc5c34686ad168e 0xe445a41c58072 0x22ba172c8d9051f 0x1c2c5a580b900f2) (w 0x1e6c0908d490c7a 0xe4403880f1022 0x2e403c831485d3 0x18f4385873f05db)) (q (w 0x20fc3d381211a92 0x2d2a18ac0391082 0x2b641b0c37f0ce2 0x145c17483150bd2) (w 0x117401c85c30806 0x145c17443a988fa 0x1daa174c5c30806 0x1a146a487490296))))) (q (q (q (q (w 0x14cc3708558878b 0x18f4176873c8823 0x1e8c0908d490e16 0xe428b8411038a) (w 0x1d1c0a58768838b 0x71435c8d4905db 0xc542f48361078a 0xba42e184030a2e)) (q (w 0x5a423e845d0752 0x25d461d40418082 0xc5c34686ad06b6 0x3ec34341698072) (w 0x46409e863d01ea 0xe43dd41c58222 0x7821b0cc3b05d3 0x203c40a877b1a32))) (q (q (w 0xa943ba41e18072 0x1a7a1d4c0390232 0x1d3c3bb83c584f2 0xea2225c0390f1e) (w 0xf143ef444d862e 0x112c22688370ebe 0x11343c7444b8072 0x70c22585e5106e)) (q (w 0x1fa42f283c48897 0x78422588670ed2 0x82428780b90a72 0x29c45b584ed0426) (w 0x127c21e843b0ee6 0x10420a85c308ba 0x16e422441e18072 0x84c68083c5973e)))) (q (q (q (w 0x83415f834114e2 0x78423e847b1076 0x78602083e30b86 0x30ea174c1af05d1) (w 0x14cc55441c5838a 0xe40d788330efe 0x14cc3318d1e8897 0x46405c878b0386)) (q (w 0x112c18b8c3b038a 0x177a0e2c03905d2 0x1c4c10d85970c4e 0x2224528869f111e) (w 0xa9408c87e904f2 0x1da43c481af047e 0x1fec418886310ce 0x71601c826d038a))) (q (q (w 0xacc444829f1b45 0x21342f3823f051a 0x2dac2fe817702e2 0x10f421d81c508f2) (w 0xe41f1841508ba 0x30ec14989ca838b 0x1b6435a87130a3e 0x179c68f88b51112)) (q (w 0x2e2136c0390a66 0x10443d98c93040e 0x201c35986ad0db2 0xa4e01c85330bce) (w 0x4f407a80fb0629 0x21041498c3b0222 0x11f44148807107e 0x170c22e81e1038a)))))) (q (q (q (q (q (w 0xc5c13641c58082 0x9b637c859a83c3 0x237a149c03914c1 0x70c00a83810106) (w 0x340098011062e 0xf146778da71492 0x8340da82090172 0xafc2e1821514e2)) (q (w 0xf8c23d8341058e 0xba601c848f08fa 0xc5601c85e914c1 0x82c6b2821119dd) (w 0x11243ad814b0e72 0xf8c20a845d062a 0x8446c543c5891e 0x2d2c10584491aca))) (q (q (w 0x105438f848f06fe 0xba42f483c50072 0x11ec15f847d08ba 0x1041f181c5091e) (w 0x35606a86be8083 0x11320e2c8dd16d5 0x167c56842e98386 0xe40c2852a878b)) (q (w 0x112e10a87348893 0x340223dc3411749 0x122e109820d1aca 0x1eba25cc08b0d71) (w 0x23a461d452b8192 0xe456c45399396 0x161667288408b03 0x1eca2f0cc7b045d)))) (q (q (q (w 0xdfc41945fd8a66 0x82c6864621900a 0x1d14313cd650422 0x19b618b8a6e8c9b) (w 0x130c0b884c516e9 0x19e601c8dba8ce3 0x19b2346c9810ebd 0x179c2ec469d8952)) (q (w 0x1cd22eccd871022 0x201a356c745030a 0x361c28e46b38bd2 0x283c51146bf901e) (w 0xf8c55b46c38566 0x6143f546d387be 0x17a45e246e390ba 0x1be601c87248ddb))) (q (q (w 0x34a37fc03914c5 0x2b5c13447038c5e 0x2adc3698c3e8e0b 0x267438b46d38082) (w 0x32cc17147078a22 0xe41fd470996d6 0x127601c849c87f7 0x116224cc0390931)) (q (w 0xe422b44598072 0x115601c845488af 0x125a24dc0390935 0xe41ff44978072) (w 0x100601c840087ff 0x116a1fec03907f9 0xe41ad445b8072 0xd7601c835c86b7))))) (q (q (q (q (w 0xd7a1acc03906b1 0xe423f435f8072 0x1c3601c8a5e88ff 0x2a9238dc0391545) (w 0xe4447471d8072 0x178e01c85e28e3f 0x1c9a390c039150d 0xe45a847258072)) (q (w 0x1dd601c8a9e8e4f 0x2a6a17cc03905f1 0xe419947ab8072 0x2e601c80b88667) (w 0x224a3d7c03915dd 0xe447947bb8072 0x1f1e01c8a648f87 0x2a4a292c0390a49))) (q (q (w 0xe45c847f38072 0x1fe601c889a8feb 0x237a43bc03917f1 0xe454848838072) (w 0x223e01c8cd89113 0x342a449c03914a1 0xe4698489b8072 0x22d601c8d1e915f)) (q (w 0x146245cc0391a99 0xe437445198072 0x16a601c85a88dd3 0x346a45dc0391ae9) (w 0xe432948c38072 0x1b7601c86dc8ca7 0x35aa463c039159d 0xe406148df8072)))) (q (q (q (w 0x1bd601c86f48187 0x36ba474c03912dd 0xe46fa48ed8072 0x23ce01c8bc691df) (w 0x1a7a440c0391101 0xe4544469f8072 0x243e01c89a0920b 0x36b200ec0390039)) (q (w 0xe42eb49118072 0x175e0138c088073 0x2b8c2e280591799 0x277c1a38209041a) (w 0x129c25289ef0886 0x3594671491390aa 0x249e109820d1247 0x1682352c5090d49))) (q (q (w 0x83467145a18512 0x289c22086a50b42 0xffa489c8551226 0x1a441ae493f8d4e) (w 0x20c16a80eb04b6 0x20743b2880b0fca 0xe9c51387431092 0x29fc1fe469186e6)) (q (w 0x25ae1148dd2928b 0x25ac382c7050b11 0xa1c2de8509041a 0x2b5c4fc496f8b4e) (w 0x170c25a85891716 0x1a444404975887a 0x10f413784a50732 0x158425246918432))))))) (q (q (q (q (q (q (w 0x25bc4ba86910b7a 0x2332348c5c3096a 0x129410683991972 0x1a4464582130512) (w 0x11ac1d44691887a 0x23360e188ac8753 0x2d924b7c0a10171 0xffa348c6910992)) (q (w 0x245e0758185122e 0x128434886fd144d 0x1a464898b110d22 0x25d628385c314e1) (w 0x25d24bcc62d01a5 0x244c37e86910746 0x285429589fa92eb 0xc8c5b58c128a57))) (q (q (w 0x1bf41068cb90e56 0x1a446ae89750d4a 0x2c15a472b9226 0x90c2c48b8b15ae) (w 0x8245b582b311d6 0x12d42da85b9042a 0x2c0453889df1502 0x10f448985c30ee6)) (q (w 0x1a44395849f0886 0x16e647285248b6b 0x20bc40b8c710fbd 0x1cae2f38d8a8d23) (w 0x1baa40bc28b0512 0x21543844913804e 0x10a4217868292eb 0x2656166835c9317)))) (q (q (q (w 0x50407d80f50d01 0x118c41a49998e16 0x26864ca84e8933b 0x26ae18b81c31105) (w 0x137e1ca84df11fd 0x26b61418c5d0b7d 0x8445c681e719c5 0x31bc1d08a12937f)) (q (w 0x118424d49c1984e 0x2ec4be49cf86ea 0x7ac57143d387a6 0x234045868083d7) (w 0x107c172849693b3 0x52c3b642e58bda 0x1aea2f6cd490e96 0xdc444d83111b02))) (q (q (w 0x23a442f808f06e6 0x121c40985ef04f2 0x84410589229137 0x854434889b10da) (w 0x1fb408888350eda 0x123c4cc882518c2 0x844671489b827e 0x278615682ab1247)) (q (w 0x3e4017899d1135 0x52c3a589d90d02 0x4ba2f6c5ed0eda 0x31c09f89e1015a) (w 0x52c3a585ed017e 0x51c3b645ed8eda 0x5022f6c5ed0f1a 0x226e09e811f13b2))))) (q (q (q (q (w 0x52c0a3874b0f1a 0x248a2f6c5ed0eda 0x4ba491c20b173e 0x276405f80ad0562) (w 0x432056c9230272 0x13dc1fe803b0762 0x1894353821f09f2 0x17ac147871b0d3e)) (q (w 0x289421288690462 0x1fb44f0886d042a 0x1a0400b80f9180e 0x266451b8825106a) (w 0x384491826f015a 0x82c30686191136 0x21540a68d490c66 0x294092876d0bda))) (q (q (w 0x1c7c3898c90815b 0x338c07cc1a305be 0x2e7c159829f055a 0xa32086c7b90ffe) (w 0x1ffc14f82ab01f2 0x1db43f682790f72 0x307422c40f990da 0x5c14786ff0d6a)) (q (w 0x204c09f86810222 0x36c5cd8a410a06 0x214c07c8a25141e 0x9e408688350f72) (w 0x2dac17a801d0fda 0x26cc436854f0bca 0x2b4252845d10aa 0xc042f688430eda)))) (q (q (q (w 0x12946598b6b104a 0x10542f6884310aa 0x34141558ca081f3 0x2841c788ff07ce) (w 0x338a086c20310e2 0x4be1018d65040a 0x436183810d1a51 0x26c1a287d70d01)) (q (w 0x26644f48437012a 0x17b4421812f021a 0x3e4438854f015a 0x1bac340410d90aa) (w 0x140e08f81210272 0x27a421b8345049a 0x21c42f688431332 0x217a306c85501f2))) (q (q (w 0x1a7c016802f0f22 0x47c340899f0072 0x2bb43f68ba904f2 0x111c2f583e7003a) (w 0x210c4368a311a52 0x153c20a876d0bda 0xc1c42a887106e6 0xe630680ad01f2)) (q (w 0x338c4328b711799 0xa7c156893b00b2 0x44408f80df17f6 0xd0c1a28485049a) (w 0x27bc22086a10672 0x21c42f688431aca 0x4343ea885501f2 0x338a01cc039015a)))))) (q (q (q (q (q (w 0xf9c68282ab0426 0x21544ee8b651462 0xe44348927041a 0x3e605685ed1086) (w 0x7e42ef81d709f5 0x1a7c48a871303ee 0x121432985e305be 0x4362f287b910a6)) (q (w 0x43417085490d01 0x8243ea85630a62 0x84c671823101b6 0x179400e87ed04f2) (w 0x2dac17a83010616 0x21b407c845d093e 0xe44348927041a 0x17b44218855082a))) (q (q (w 0x217a01cc76d015a 0xd740bd84cf09d2 0x1d2c24281f909ca 0x27fc41240f99026) (w 0x13e464d8b2512ea 0x1ee43ff855909ca 0x179c42a8b6b05ea 0x743f6827910da)) (q (w 0x3e405c812f10da 0x1a5448a86e10e02 0x1d2c14785e305be 0x204c2f688430bce) (w 0x436594801c81f3 0xbfc18480f910d1 0x2dac0e28373072a 0x2b401c84a3094e)))) (q (q (q (w 0x1db42f6884310aa 0xd416980208073 0xefc0778183010e 0x18fc34c85f10392) (w 0x166c37d83190dee 0x2f411b853d0a7e 0x2bd42ee8459118e 0xa9408c85250e2e)) (q (w 0x1b8438988b10043 0xb7c37c86b50c0a 0x31bc3f6828f0bc6 0x204c3dc87ff0b4e) (w 0x11741e783a106e6 0x30ac251883507d2 0xe43c681450e96 0x17b442188550eda))) (q (q (w 0x24340938458806b 0xb3c16b8b69183a 0xffc58d83fd046e 0x1094075871d13fe) (w 0x1e343dc87ff10a6 0x1ad43538279106a 0xb7c3898701051e 0x96c10d827e815b)) (q (w 0x2b4412816101c2 0x178c16f86690dc2 0x21b400e87ed04f2 0x1ffc251845d006a) (w 0xf3c1b988130f72 0x1e340a2874b1856 0x17b4421876d0072 0x2c642ac403590aa))))) (q (q (q (q (w 0x1b8427c84f70b32 0x1ffc16f869f0e3e 0x743f682790f72 0x1054220886d0eda) (w 0xdcc61583cf006a 0x1d2c2f6884310aa 0x1db401c878d028a 0x19741bb8558806b)) (q (w 0x2c642ef82a902ca 0x13e427b85990b2e 0x1a7c38f86e10e26 0x743f6827905be) (w 0x1ee43ff885310da 0x1774010865a815b 0x181438983b1017a 0x1be444986ff0d6a))) (q (q (w 0x46414785e305be 0xa24159829f03c2 0x862d387b90ffe 0x3074182811708b1) (w 0xffc1fe82cf05ae 0x3ac14786a70d6a 0x20d401089bf0fda 0x10f44f788250656)) (q (w 0x129420a845d015a 0x214c42a8035094e 0x1d2c2f688430f72 0xe43b6878d028a) (w 0x2e8c47e40219026 0x9e4474885f1bca 0x2154436801d0fda 0x301420a854f0eda)))) (q (q (q (w 0x2e7451b814115b6 0x84049839b1a9e 0x17b442188550bce 0xe43c681450e96) (w 0x85443440218eda 0x1e340a2874b0042 0x1c82010c76d0072 0xc3401e4035923a)) (q (w 0xf60e187748073 0xd8a056c9950819 0x1c3c1ad40bd8672 0x45e0bc8cae81f3) (w 0x116a093c3b50dfd 0xd2c09b412f876a 0x8de0e3830482c3 0xaa627f8b9715a1))) (q (q (w 0x74c004809900c1 0x4643c5406183a2 0xb2c57189728133 0x26420e8c3971326) (w 0x88437842d38cd2 0x76c14d42e1830a 0x8844a241db83be 0xd8e16a89168697)) (q (w 0x12221cbcc2b0949 0x97a1dfc4a90442 0xc0c2dd44478442 0x122602285f08607) (w 0x1002267ca7b152d 0xb7c3704531876a 0x13822f6c55b0b37 0x722306cacb05fe)))))))) (q (q (q (q (q (q (q (w 0x10020e4c31d0c8e 0x2f3c390431d8d4e 0x18fe46d87248c33 0x1d72323c1450eb9) (w 0x1bae4b6877d028e 0x93c51480551381 0xa1c5f788eb11ae 0x206400e8bdf171a)) (q (w 0x3c44b685e70dd6 0x1bae10a8823103a 0x2062331c6630e49 0x9ca378c6eb1a0e) (w 0x209c00e879f0bd6 0xacc5c6828504e7 0x5143be80f10a0a 0x1bde375873b0eba))) (q (q (w 0x1bdc6ac828518f1 0x1df40788bdd0282 0x1cec004875d028a 0x315c12646f78dd6) (w 0x26cc2e0849f0e1f 0x15c0298097003a 0x31ec46b85e70e16 0x20743ae81450efa)) (q (w 0x1bdc37886eb0e76 0xa140da82131046 0x3564323877c8de3 0x191e375873b0de2) (w 0x2e34142828104e5 0x9ce07886470566 0x2a52323c4630931 0xa246cb46eb848e)))) (q (q (q (w 0x1bde36c87248de3 0x126a39dc4631861 0x9e438f475d871a 0x1f5e16f87008efb) (w 0x1602331c3170cc5 0xcec1b4481d88c6 0x235e47c8724904f 0x243620b841d0d05)) (q (w 0x366236fc63f0dbd 0x160248bc2b30362 0xa3a491c5e908e2 0x24fe16a8927927e) (w 0x22224a2c09b11f5 0xc044ef48898b1a 0x25b61b6836f0603 0x208c358890b07fd))) (q (q (w 0x6bc419843d08b2 0xd4c4bac41508ba 0x4444b6881106aa 0x4fc25284a701c2) (w 0x1e41b988510282 0x129418084a69323 0x6ba180c36d06de 0x6ba4cac8511366)) (q (w 0x170c4344999887a 0x26664cc84a6937f 0x217454083631021 0x270614588ea86c7) (w 0xd8e20a83631045 0x1abc43184b310d1 0x2dd408c82a51276 0x9bc10187d306c6))))) (q (q (q (q (w 0x208c3f580eb036e 0x27046c58a3b050e 0x26543c5845d1332 0x27bc19d876b1066) (w 0x6de25284a710a2 0x30ec0e38b2f0d6d 0x21a42e18863089a 0x213c3da87fd0d5e)) (q (w 0x1c0a1b1c0eb0232 0x30ec4ba86b705ae 0x213c3da87fd062e 0xffa381c83308ba) (w 0x18bc48580d305ae 0x26fa4bac6b70d62 0x218c4ba8457076a 0x1d241b182750e06))) (q (q (w 0x1ff44f182071022 0x105422e884f0f6a 0x21444f7833b0656 0x1dac07588330232) (w 0x14bc1df886886c7 0x16449d88630b86 0x208c07583630fa6 0xcec3b584151332)) (q (w 0x5cc42889ef068e 0xa241598119053e 0x129c2528833036e 0x2c721b1c9950f16) (w 0xb463e81591426 0x1fac335826704d2 0xacc127824306c6 0x6dc0b781730512)))) (q (q (q (w 0x21444f784430692 0xd2a0dbc4a7094a 0x6dc0d7434b876a 0xd8e420899106e6) (w 0x115a1dfc443094d 0x93c63e466b916e 0x1f4e23587888e07 0x7e237bc6f70a41)) (q (w 0x1c743b048b791ae 0x235e55a85e28e3b 0x1d324bac2210ee9 0x29ea4c8c72d04f2) (w 0x18447b499598aa 0x244ca88bf0b4a 0x5bc050828316c6 0xc2c286406182e6))) (q (q (w 0x7462a281d08507 0x16963f680eb0ed9 0x179443485b510d9 0x16c05e48bf8bce) (w 0x23de1bf86e8817b 0x1cb24a9c9531079 0x2bc43ee49958842 0xb5429847dd96d6)) (q (w 0x24fc4a683fc8a63 0x26fe13288409333 0x27065a58c931081 0x210c41481271031) (w 0x201c174878093b3 0xba64ad8829107e 0x7aa360c6fd0d81 0xd724f0c175149a)))))) (q (q (q (q (q (w 0x23fc4d949f78706 0xffa4fec7db13f3 0x28362108a0b81d6 0x28660508a3511a9) (w 0x16f437283e51149 0x255c0508061021a 0x741438b630012 0x43620386e480c3)) (q (w 0x31fc5dc85790ae1 0x74143826b04d2 0x101e1278b8c87cb 0xa1c0c78c7d19de) (w 0x2e32372c203003a 0x255c4e68a1b8e52 0x7462380c9050e 0x182372c3e50dca))) (q (q (w 0xa1c0cb8d7f01fa 0x372c5c64061803a 0x18600e828700c2 0x31f40ff859f1941) (w 0x80c030896b188e 0x169c1f286e5040a 0x18600e828712ae 0xf961b8833906dd)) (q (w 0x32fc372c1e71719 0x7414389570356 0xa1c58e4a1d805a 0x17b250fc16f003a) (w 0x13b426e836f06e6 0x288600e8b8d0dd6 0xe6c5ce896d1a9d 0x67c50f8a211082)))) (q (q (q (w 0xa1c4ab8a1d02de 0xb405c80c3003a 0x28760168a82833f 0x287414381931639) (w 0x8440f38cbe943b 0x67c0498a1c943f 0x25ac6e5419f803a 0x169c108820b171a)) (q (w 0x282250ecc47050e 0x288614f8dcb0776 0x1c42511ca1d0039 0x8640618a210b0a) (w 0x372c2e1829f188e 0xa9a388c01d050e 0x1c4401a85dd08ba 0xa7c0da85bd0b16))) (q (q (w 0x288c5c68b1d0c02 0x741438957033e 0x79c6e940358172 0x90c2d381ab033f) (w 0xa1c134826b171a 0x2c7201ac035003a 0x2b6c4a347118356 0x90c0cf4a218736)) (q (w 0xa1c2d38b8d0422 0x288e2e18c64833f 0x224c515c1110261 0xabc5b589b3068a) (w 0x110422189ef01be 0x372c0f386010456 0x2e3458e8711053e 0xd4403828712ae))))) (q (q (q (q (w 0x7403080b90186 0x28b60308a0f0432 0xa1c5168711188d 0x49a388c061003a) (w 0x200c22e88051a32 0x1c1421e8a5d1026 0x1bac5738c6f09b6 0x2f946778505049e)) (q (w 0x2874108819f03ce 0xd44038711171a 0x255c03080b90186 0x288201ac01d050e) (w 0x2f9422186eb09ba 0x81c5c68d4f143e 0xa1c134802d12ae 0xd413086ed188e))) (q (q (w 0x18601a81af033e 0x23ac22089f904c1 0x5bc01a86ed0c02 0xd40d7828502e2) (w 0xa160d78034833f 0x2e3458e87030e51 0x18414386e51b16 0x2b4a030c285033e)) (q (w 0x35743788c470616 0x179c030419f8452 0x28ec6e94035806a 0x169c1438c471436) (w 0xa0439482b280c3 0x1b962f28ca6850b 0xd4030820d050a 0x311c1428dfa80c3)))) (q (q (q (w 0x18400e85a7050e 0x83465e4061806a 0x2e32381c28712ae 0x1c0e381871180da) (w 0x251c1a384dd0ac5 0x32fc2828c270902 0x12944b680291506 0xe643b988d315b6)) (q (w 0x1c0c00e893d041a 0x72030c03500c2 0x84c03044dd927a 0x179440a4061806a) (w 0x33ba394c01d0e07 0x84c5c6806d041a 0x82403080350e52 0x107c24c4035806a))) (q (q (w 0x1b60a3876880c3 0xefa394c2c51591 0x17bc3ae43bf872a 0x191e2f486468ebb) (w 0x29c2226c46b0899 0x1dcc4f348038ee6 0xa461cc829092af 0x373a23dc2bf08f5)) (q (w 0x179c47749e784c2 0x24162f4890491df 0x1c121e9c2b907a5 0x1f944fe42298452) (w 0x10462f384108e0b 0x1bd2000c0030001 0x17ac13e40038bca 0x1bd61cd887484fb))))))) (q (q (q (q (q (q (w 0x6ba086c02f0219 0xb0c4ac4817902e 0x23a62f588e890eb 0x222223dc2c708f5) (w 0x17bc48848898bca 0x8a62cf82288bdf 0xa000c0050001 0x379459a40038b4e)) (q (w 0x25ec5ad82e70012 0xa8c5df4005931a 0x256608c87809223 0x1b924fccdd511d5) (w 0x6bc1598281041a 0x286e2f2883693fb 0x6ba50fc5e50e99 0x20c50f4a21842a))) (q (q (w 0x6bc51080351102 0x263c2264a21803a 0x7bc2f2878f10ce 0x3e607c8458931f) (w 0x286c08c85e50f1d 0xd3c30689f8945b 0x3384596856103de 0x1b9426e8c270502)) (q (w 0x220400e821313fa 0x15b2306c035041a 0x24e22b6c44f0b92 0xd6c2b68457076a) (w 0x195449989830d2a 0xa140bd81f90c9e 0x170c45f860d0952 0x309c5968373131e)))) (q (q (q (w 0x286c1408a2d19c2 0x288426e801d0dca 0xd410688810426 0x1414372801c8503) (w 0x7610682130502 0x8fa140c0530269 0x32f4133401d803a 0xa1c2d38bcb1ba6)) (q (w 0xd241cb423f803a 0x31ac0db80790166 0xb42208039163a 0x9a45738c6f18fa) (w 0x5bc1428243049e 0x2e3451d86ed11d6 0x169c5e581250bce 0x1e2a01cc01d050e))) (q (q (w 0x8fc28281b78bce 0x741438a3b0356 0x24641ff42438072 0x217404183f105aa) (w 0x179c3a483631046 0x105421e857d158e 0x81430085bd0172 0x3846238035036a)) (q (w 0x319450e848f04d6 0x1bb401c81b70a0a 0x90e00e82870486 0x14141218a3b047d) (w 0x741438039036e 0x146c6358c888073 0x169c5e58079027e 0x31f458e84410616))))) (q (q (q (q (w 0x2b9c3758285185a 0xa1c0f3823f049e 0x2e445b801d171a 0xa140bd824f18fa) (w 0xa1c5c681e7047e 0x73a121c039003a 0x2dac00e828715da 0x110c47585a71796)) (q (w 0x11040b780c901be 0x6ac1358575188e 0x741218601050e 0x13ac294898881bf) (w 0x2f5c39f41ab8bae 0x30bc2bc8abc839f 0xa1c616817302da 0x25ac2b84243803a))) (q (q (w 0x7414385a7157a 0x30bc57987a684cf 0x90c133816f0322 0x2e1c061801d050e) (w 0xa1c5f0803901be 0xa1c5f04191803a 0x28ec0094243803a 0xa1c2d38bcb044e)) (q (w 0x66c3d38ab1003a 0x30c0c882430326 0xe400e8287170e 0xbc0d5419181be) (w 0x33545dc815d18f2 0x57600e8287032e 0x9144d682830b79 0x5741438d7f035a)))) (q (q (q (w 0x66e00e8c470322 0xa1c2d38bcb1379 0x6440ae819b033e 0x9ac0648c4d003a) (w 0x66e00e8287188e 0x740cf8203047d 0x6440ae819b031e 0x30bc52d8158831f)) (q (w 0x740ae8287031e 0x5760c8819b032a 0x9ac4e9857f1859 0xd41a780fd04d2) (w 0x574004801d050e 0x2064634893e831f 0x38406181b5107a 0x18f409e8b87163a))) (q (q (w 0x7414380350242 0x63c0ae80df0072 0x20a40f08a08831f 0xbea0c8c95b1082) (w 0x93c65041958c7e 0x67e50e801c8337 0x30b454181ff0335 0x66e00485a71796)) (q (w 0x2874142818f055d 0xa1c5c681e70336 0x13ca0c7c15d003a 0xd41a78a0f1446) (w 0x67c420801d050e 0x37c01c8b870186 0x13ac30384b08337 0x27344b589ad14aa)))))) (q (q (q (q (q (w 0x9ac0cd82050406 0x2f2c01a834f188e 0x3c00e82870b4e 0x1f3a0cdc18f02ba) (w 0x2ca41668a0f110a 0x1a54276835d0b7a 0x73c04186550cae 0xd3c39f8c9309e6)) (q (w 0xd40bd801d050e 0x65c5c380c31082 0x37c01c818f0336 0xa1c2e18cdc806b) (w 0xa1c2de8407003a 0x4644ec419f803a 0x8a4117895b1052 0x240c9892d0f02))) (q (q (w 0x169c5e5815d001e 0xe40618035050e 0x66c0c78197170e 0x93c573801d01be) (w 0x67c26d8b8d11d6 0x240c98035125a 0x169c5e5815d001e 0x63c0cd801d050e)) (q (w 0x11cc2b4865a833f 0x34bc4e585db0226 0x26d448e89610776 0x7d2089c2a511ce) (w 0x20fc0e181130c9e 0x24b43c0819f0b0a 0x169c5e58253006a 0x3c004801d050e)))) (q (q (q (w 0x21040c9817b02ba 0x66c0cb8b870186 0xd606f8039031e 0x8341098711047d) (w 0x2f3200ec035003a 0x10846e04035817a 0x198a01cc49d0936 0x20a4403883f0b0a)) (q (w 0xf4415e40bd8dda 0xd6c4808c928187 0x44e231880481bf 0x353a0aec2d507f5) (w 0x309c1cd86f51732 0x10b411c8ca2831f 0x10ec2504193884e 0x52c3dd419792ae))) (q (q (w 0x97c30184008337 0xefc55684a0833f 0xe6439482a9172e 0x3ac3b341ab89fe) (w 0x6d66d48810835b 0x89e1f188710bfd 0x1f9a114c01d01e1 0x5760ae83fd035a)) (q (w 0xb744c989f513c9 0x26cc1d287dc835b 0x2dfc4f48d50845f 0x16dc2c4423995e2) (w 0x2244460822b0a86 0x8ac1e382db096a 0x27d4478422b9182 0xb9c57083df11fe))))) (q (q (q (q (w 0x13fc1138b84847f 0x149447289ae8487 0x99e1108706848b 0x9a621e88d30da5) (w 0x2092135c00912cd 0x24d420042839692 0x231a142c3b50a4a 0x12b43fa42878386)) (q (w 0x218c2e9885c8553 0xabe41188691066 0x1c6216dc9e905c5 0x2284478836f00b6) (w 0x9e400e877680b7 0x25dc49a852485bb 0xb743a742e3876a 0x704042844885bb))) (q (q (w 0xefe0768d228693 0x6960d481a509a5 0x2f520e8c2c503a1 0x30543f443d181ce) (w 0xf8e20f87ba87bf 0x8045c9803104d5 0xc8443d40318142 0x101e5b584a484d7)) (q (w 0x231a24dc2d114d1 0x3432269c893190a 0x72c39885470362 0x21241608a27057e) (w 0x141c2dd859f0b82 0x16020e5c44316de 0x163458744db912a 0x13ce23182e489bb)))) (q (q (q (w 0x234a0cdc3810335 0x1416285850f0616 0x20ac4298cb11035 0x1d32285c4c10976) (w 0x128a287c73d134e 0x222a28dc6d70d42 0x15444444529804e 0x150e16f86bb092e)) (q (w 0x1dda119c23303e5 0x1e0c151801d1a76 0x1c343c745478ee2 0xef437484ac8ad3) (w 0x1c0466686f90de6 0x2494365869905be 0x107c21684911a6a 0x11b423782dd0ad2))) (q (q (w 0x17ac3bc878308c6 0xef63c0878f0b1a 0x13e45b4823503e5 0x16342f585af199a) (w 0x1a0c32e85470a7e 0x223c44486f30a7a 0x1de43b887830df2 0x7ce2c688ef0bd6)) (q (w 0xbcc16f85430f95 0x16342f58781077a 0xb742d842358f1e 0x17ac3eb858d0bd6) (w 0x10cc3a742f38f1e 0x7cc215874e877b 0xbcc16f8701077a 0x1c320f9c78f0bd6))))))))) (q (q (q (q (q (q (q (q (w 0x8d43c782dd1852 0x1a6a0f9c1f308ba 0x1eda11ac0fb01ea 0x52c00a42dd8242) (w 0xbce07a80fb120e 0xef665e8cb9136d 0x16c19f8c4313bd 0x10ce02082e706d2)) (q (w 0x29d2237c555156d 0x20c3a3449181ea 0x3342c44547901e 0x50402b8123078e) (w 0xf1c2484555827a 0x379404e809702be 0x164c15444918986 0xc5c2fb8a690d96))) (q (q (w 0x40c20042a98632 0x1ac4317890b0252 0xed449b84570d6e 0x15a606789d28207) (w 0x28dc0a0801d0201 0x304c1f485ba8adb 0xcc05543e98946 0x15c62f4881c8157)) (q (w 0x20d445f8cc706c1 0x15d62cd827e86c3 0x89c26c8c450a5d 0x1714468894713be) (w 0xe6456d84a511a6 0x2544329885f09b3 0x234c252896d00f2 0x1fb445f88550732)))) (q (q (q (w 0x35245bd86808af3 0xf5415e457d8f3a 0xd843de88ef022a 0xfbc2be878d198e) (w 0x1ef208ac8bf10a6 0x30ea1b0c4670762 0x38408889991576 0xd7c03c8141027e)) (q (w 0x1b2c0bc84cb05aa 0x45441283610cba 0x19b41bb837d1982 0x214c3ff834f062e) (w 0x1ad4353869506e6 0x22fc39286d9051e 0x26c04a8680822b 0xdde63086c686c3))) (q (q (w 0x210a1becd71122d 0x35ea1eac5e9117e 0x285c2fb81db0d96 0x4fc0888775043e) (w 0x60c0be807900f6 0x1ee446188cd03ee 0x743f688530ffe 0x178c30289150386)) (q (w 0xc4a2bfc7250db2 0x2f522c9c39b12f6 0x198c657808503b6 0xacc14485931026) (w 0x1dd4143821f053e 0x217c03c82311296 0x338c0bd818302fa 0x82c46188cd03ee))))) (q (q (q (q (w 0x1fb42bf874b0422 0x12c40e18835003a 0x144c2f18605122a 0x16922bfc7250db2) (w 0xa7c5854593803a 0x134c2d2c71b0b37 0x24540fb81f9190a 0x140c41245b18bc6)) (q (w 0x3842c9813d0282 0x1fb442987ff0b62 0x13dc1824503803a 0x21b422c845b066e) (w 0x27bc18885590ab6 0xe3c1b884a310d2 0x20945b583730732 0x23ec43a8529005e))) (q (q (w 0x28dc0a0870b0d02 0x1e4242807f00f6 0x215442987b90a06 0xa3c35a874b106a) (w 0x59219bc7250dce 0x5f438d8d9304e2 0x7e40dd82950306 0x1db42f1891503ee)) (q (w 0x252c09e807901c2 0x1ffc3dc83370222 0x20d400e87ed10a6 0x15e219bc7d507aa) (w 0x6453e4503803a 0x13c198825d03f2 0x9bc46384d3043e 0xa9438b87c715ea)))) (q (q (q (w 0x1ffc3dc8cc711d6 0x15fc00e87ed10a6 0x245441a878d0232 0x24742f186050cd2) (w 0x1f542818a0f0e42 0x78c1a783d5066e 0x4f463682b48033 0x6424285b101c2)) (q (w 0x1ffc19b878d0232 0x20d400e87ed10a6 0x25fa00cc7d507aa 0x6ec0c1817d0462) (w 0x7dc0fc8ce30382 0x1ffc3dc82110416 0x13e00e87ed10a6 0x15c0918079016a))) (q (q (w 0x2454070813d0282 0x9d43b643318bc6 0x134c0dd8a1704ba 0x178c33488c71126) (w 0x1ffc429801d0fda 0x16c40438085054a 0x1fb442987ff0662 0x20d43c68119003a)) (q (w 0xcde070889a8663 0xedc01d80070c15 0xff408784f709f2 0x1db413788250d3e) (w 0x842be841510da 0x338c6a98d65173e 0x21410a821110d2 0x1ffc3dc85b1010e)))))) (q (q (q (q (q (w 0x743f6885510a6 0x82c3538625014a 0x13a01dc28f066e 0xec08d894b00f2) (w 0x20d42f189150662 0x2e74049896c8077 0xec409839b1a9e 0xf543ea88550032)) (q (w 0x20d41bb88428033 0x19aa01dc0210032 0x2dec07a878d0232 0xdcc39188a10d02) (w 0x8420a84630b02 0x1b1c14786b5104a 0x13e40988650042 0x1b7401e821f0579))) (q (q (w 0x1ad4429811916b2 0x120c434411b851e 0x35943a58ce3041a 0x180408d878d0afa) (w 0x10c4217842910da 0x209400e87ed082a 0x8414788d90eda 0x8402786c7106a)) (q (w 0x27447d404f906a 0x1f5401d804e8237 0xee00c884307aa 0x2d64149837b0185) (w 0x1ad442984651176 0x13e14788d9139e 0xd3c2be8c971039 0x2dc2d840c38042)))) (q (q (q (w 0x22ec5ac804f06a6 0x1e3408c84650f8e 0x214c3ff80210186 0xa3c35a801d0fda) (w 0x4746ca404f904a 0xa3c34a85b106b6 0x118424b40b7983a 0x2dc0428355060a)) (q (w 0x283444682cf05ae 0x1ee43b68c6101d6 0x743f688530ffe 0x13c14788d90d4e) (w 0xf5400c88430076 0x1a0a00cc7d5106a 0xa4c3dd845f06f6 0xa3c46c89cf1316))) (q (q (w 0x13e37488648077 0xdfc42181151069 0x13e4098865009e 0x155c5f684f917e5) (w 0xc4428f8a6f037e 0x1b9c42987b906da 0x14cc46288b50db2 0x6205bc2df0e26)) (q (w 0xdcc45840c38142 0x219402780c3016e 0x13e45a86e710da 0x160205bc27904b9) (w 0xf3c47f884308da 0xdcc2ac855b16d2 0x21b442a87ff0f72 0xc945dd8680822b))))) (q (q (q (q (w 0x8c408a809f06da 0x8442a80c31942 0x6402788b50dce 0x1db4215877c809f) (w 0x13e427b8b69164a 0xe0c27282310ab2 0x1ffc3dc89711942 0x743f6801910aa)) (q (w 0x1fb204fc8b50dce 0x19143204115803a 0x165c0c58c1d0782 0xb5c12e803707fa) (w 0x109417d89ff059e 0x27dc1ad87ed04f2 0x2d4079876d104a 0xd8407a874b1982))) (q (q (w 0x204c04f80790122 0x1c043538669009e 0xa3c2f188db0c3e 0x214c3dc88b505be) (w 0x384010801903de 0x13e43685eb10da 0x72204fc52d06e1 0x11640ec804300ce)) (q (w 0x239c499812b0536 0xdfc49140438c56 0x4ae2128a0a80cf 0x231a0c5c96d094d) (w 0xd840a041c987aa 0x76600c80db009e 0x8144348ce30512 0x81c3c682030412)))) (q (q (q (w 0x72414f82a50566 0xe6418041c98032 0x25c41048bd88527 0x6e40e442bd8032) (w 0x844ce85808663 0x157a15ec2bd0bd2 0xcde50289e314b2 0x1cca1a9c2090031)) (q (w 0x2dac6824361871e 0xacc1248bfb05b6 0x80c1028ce30556 0x210c00c88550472) (w 0x1c6216dc825057a 0x128c1d5823f13e6 0x34a11fc9e916fe 0x188c31484f90002))) (q (q (w 0x330437c82df1636 0x9e442987ff0f72 0x1b22000c01d0fda 0x1db4436800105ce) (w 0xcac5178415087a 0x21541038971047e 0x209400c82bd1086 0xa94613835310d2)) (q (w 0xb6c3c68cc70232 0xf5415e8843106a 0xd6c1b984068003 0x72422c8047198e) (w 0xedc5348305023a 0xff416b82cf0762 0x214c3dc80eb124e 0x20d415e884310aa))))))) (q (q (q (q (q (q (w 0x1c9446d86f91216 0x4541ea87211266 0xc844f140478002 0x1db4023881311fe) (w 0xafc00c8855082a 0xaf4421832b058a 0x11e15e8843145e 0x1f34144820319c5)) (q (w 0x21544f78d270946 0x11c00c82bd1086 0x13a41b283aa8393 0x11c0ff820714d6) (w 0x129c00c81b11892 0x7fe0e482bd1086 0x5020ecc1d9184d 0x72443481ff009e))) (q (q (w 0x13e027813c83ff 0x3ac13c89c90401 0x10c330876d0186 0x46462b8331069e) (w 0x338c155878d1826 0x25c41018205053e 0x11740ff82b3040e 0x840f784a3094e)) (q (w 0x21b428980010032 0x1fb415e88430392 0x10c39041ff803a 0x464694834f05b7) (w 0xaac3c68cc7184e 0x80c102829f19c6 0x7bc159820712e2 0x21b42f580210032)))) (q (q (q (w 0xc1615e884310d2 0x1e3466382a505b5 0xd3c010801903de 0x21c4061818a8043) (w 0x210c42a80211a0a 0x7646944021857a 0x9244b882070042 0x640d88ce3048e)) (q (w 0xc144b1886d0bd6 0x72400083ef0a26 0x210c434804703fe 0x13a000c01d057a) (w 0x72443480010222 0xc02000c353106a 0x1ba440983730142 0x44328855115e))) (q (q (w 0x21a44b882bd1086 0x1bfa000c0190412 0xd6409f8c1d0222 0x65434a80790102) (w 0x20d4141828f05aa 0x442f88530f72 0xc1c1b982f50582 0x204c1d1886905fe)) (q (w 0xf541d2874b072a 0xaf442189a308ba 0x11e13c88e88043 0x21b4253876d082a) (w 0x841a988690c3a 0xaf44218855057e 0x156a010c00110be 0xaf442184a706e6))))) (q (q (q (q (w 0x23a416f84150dc2 0x442f85eb09de 0x13c1a98868809f 0x2cc4671404f9a2e) (w 0x82410282030a1a 0x21b401080010032 0x4fa000c115009e 0x16343fc40198502)) (q (w 0x170c00040218ede 0x1d9c010c021009f 0x27a420a832111e2 0x2063ad843d0eca) (w 0x10ec4ab834713b9 0x1d943ad88ff13d2 0x2272061c43d086e 0x1b84061876b09de))) (q (q (w 0x1d9c3b485e505be 0x2772061c43d0ede 0x23fc06188f10676 0x1d944f4875b086e) (w 0x1f042548a6e822b 0x1c9436c81150ed6 0xc441738769087a 0x10dc47f80c311e2)) (q (w 0x1dba061c7650eb6 0x10f406181158bca 0x6c623d82908187 0x23c40d880810ed5) (w 0x1d6c47f80c30642 0x10dc3b289e9087a 0x1d9c20a80208103 0x15140cb4021887a)))) (q (q (q (w 0x843b58a2708f6 0x10dc3b289e9087a 0x17943eb85ac8043 0x10542e180010b1a) (w 0x1ca4276843d0ede 0x8ca061c76513d2 0x119c29f8b690cba 0x1d442cd85dd0bb6)) (q (w 0x1c4c2c687630eb2 0x17ac37c86f305be 0x16b43af84f70352 0x163438682df0e02) (w 0x27a419584150002 0x8426585130eca 0x1dac21e876f0bd6 0x1232010c5c30186))) (q (q (w 0x227c39282cd11b6 0x30e2a785eb0706 0x223a0cbc76513b9 0x1d3c00081b1854a) (w 0x65c22e8b6b0866 0x10dc21d8765144e 0x1a720cbc43d0ede 0x179439280c30db2)) (q (w 0x1eac3a782390e5a 0x17940cb876b0a66 0x10ec3b2875f062e 0x843b4843d0ede) (w 0x10452e40c38102 0x27a43f983830e5a 0x2043b4834f0eca 0x10f43b784ef0042)))))) (q (q (q (q (q (w 0x65e3b580c30ece 0x1a0c2fd8537155d 0x163c36c8ac105a2 0x1c94367823b034a) (w 0x12ac37c869f0ff2 0x17ac27781970002 0x1d8c3ac87510ed6 0x1d944f4832b082a)) (q (w 0x1d9c04080210ed2 0x65e21e876f0186 0x15bc110821d0c11 0x1b3c3798911034a) (w 0x163416f86f90e26 0x425585e50e1a 0x1dbc3b387630ea2 0x72602089dc834b))) (q (q (w 0x30c0cb81a5069e 0x1d9401087690102 0x1d3a010c415087a 0x11742ee82a5038a) (w 0x1c4c25180210eca 0x1dbc2f2802105be 0x30d41e1846e8103 0x17ca061c9c50942)) (q (w 0xe644ab8abf0b86 0x163400080c30082 0x1d94010876f0102 0x2a140d68752832f) (w 0xe6445081970582 0x163400080c30082 0x1dbc01087650102 0x30e01084a28103)))) (q (q (q (w 0x30c369804116dd 0xc8a040c0810042 0x234c0404197991e 0xb9c02d40818042) (w 0x84253405b8732 0x6b631f848c834b 0x117423b81b10e9d 0x1d94513876f13ba)) (q (w 0x128a0e2c001034a 0x1d940e281d9970a 0x1d7a0e2c0210102 0x17943ad8769035a) (w 0x1dbc20582cd0b86 0x289c0e28adf0786 0x20402d81a506e6 0x128a040c0210eca))) (q (q (w 0x7fe01081c58082 0x237a119c34113a9 0x1d7c2f382a50232 0x30c11982390e9e) (w 0x1d5c3b281ff0002 0x129c040876b003a 0xa9444940c38042 0x137c25141ff8bce)) (q (w 0x843b280c3034a 0xe6c11f40c38102 0x2043b28395071e 0x1d3c133875e834b) (w 0x1d5c0108ae90477 0x8fe061876f003a 0xc244648d5509d1 0x28bc1d5428185fe))))) (q (q (q (q (w 0x19a411f8c2b0502 0x1d9400082210bc6 0x30c3b785eb0042 0x1dac0d2801d0eae) (w 0x840d281c50102 0x65c27a874e834b 0xe5447f875f16d6 0x178c30284a30082)) (q (w 0x1dbc2f580210eca 0x2043b581a50186 0xe545b5823a838b 0x1dbc00e87570eca) (w 0x128c0e280010186 0xebc4c2423b8042 0x1bcc000822108de 0x743ab81c50df2))) (q (q (w 0x694061876f0bd6 0x8ec01080810ed6 0x1862010c021094e 0x88444788df08a2) (w 0x118449240818b1a 0x2dec3a940c388be 0xb720d2c79d1a92 0xdd424b41c59746)) (q (w 0x2da42d4423b88c2 0x16bc24a8493084e 0x1c0435d858d0e1a 0x8fe2f482df0e26) (w 0xa9410382870ea9 0x237a140c5c30ed2 0xa0400082210b4a 0x444070801d0eae)))) (q (q (q (w 0x1d4c045813f0282 0xa063ce87610bd2 0x243c34a84150159 0x8543b5837f051e) (w 0x1e404980cf0eb6 0xa0407a8141027a 0x1d842f4874f08ca 0x17a43b040ad8ebe)) (q (w 0x94614482508503 0x344a141c01d0d85 0x1faa148cd1d030a 0x211215ec76b01d6) (w 0x3ac07842c18e3a 0x4641528269125e 0x359c4958789184e 0x240c3b4885b030a))) (q (q (w 0x159411084b11062 0x743f481ef0b6a 0x218c2f4883f109a 0xb6c2f28d7c85b7) (w 0xb760e185e703de 0x4fc5d180270145 0xad2180c01d027a 0x741808c6d1aae)) (q (w 0x5dc0b886e4860b 0xa9e15382608663 0x1bf436980410485 0xd062f387488487) (w 0xd4e00e85e70fd5 0x213a1acc5e91a01 0x17a441e43658bce 0xdee2f4883886ef)))))))) (q (q (q (q (q (q (w 0x307a1c7c5e9107d 0x1f821d2c8ad10f2 0xa021e0c01d0bd2 0x17943f743d581d6) (w 0xacc00e852a87df 0x10ce00e8a248857 0x742a580c913f5 0x741f740c98856)) (q (w 0x84c0f3835887df 0x15dc58f85be8857 0x19d447c88ac88a3 0x97222fc221052e) (w 0x23e447081fb162e 0x1552230c6750ce6 0x1624283845115ae 0x93c15586eb1aba))) (q (q (w 0x415881e706b2 0x24f406482dd08be 0x132c25a829f0782 0x1bac21544518426) (w 0x24f4228837709fe 0x240c37884b08857 0xb82228c01d09fe 0x425585bd0b16)) (q (w 0x11441bb838f0de2 0xf0449e828903de 0x31406e445f85ba 0x3574128858907ba) (w 0x13b41d280010b3e 0x114425a837708be 0xb740f78289173e 0xf0449e838f0192)))) (q (q (q (w 0x8341ac40c58856 0x1e02062c0c50426 0x179443040dd8bd2 0xdb61cc836c84a3) (w 0xea403c880d0622 0x11d43c3893b089a 0x216c159829f0556 0x8341098d0d0512)) (q (w 0x1594258890305ba 0x7bc00e80c50b6a 0x12c44818969071f 0x7406285b50aca) (w 0x1e41b643a583de 0xea449d87db0622 0xaac3bb8119089a 0xa244b482b3053e))) (q (q (w 0xe940c287e90d12 0x1594258890305ba 0x7bc00e80c50b6a 0xb3450387da86db) (w 0x135c3ef8311062e 0x1fa43f383df0a42 0xb821d2c5b5003a 0x16d4255851d0b8e)) (q (w 0xb860fa864f136a 0xb6c170838f105d 0x19444da86cf074a 0x240c1b681f50c9e) (w 0x742da85650962 0xb74062854f03de 0xb6e2f2886683eb 0xe6428288030949))))) (q (q (q (q (w 0x40e480f085c3 0x32bc1af84ab05aa 0x20c50d801d062e 0x26d434a82e10e06) (w 0x944456864f0caa 0xfbc16e80c50426 0x85450f820d0662 0x30ea0e4c1f505b6)) (q (w 0x11745b58a1b145a 0x286c56a89aa85c3 0x7dc327893305c2 0x83419882dd0106) (w 0x7d416d8215143e 0xb6e06281c91262 0x1294165833f1461 0xb6c381839915b6))) (q (q (w 0x7d419881c91262 0x218a062c0c5041a 0x173c06941c98bce 0x179c41940d38b9a) (w 0xb6e0e4831703eb 0xaf2170c55306c5 0x18a198c01d0bce 0x93c2df843d18da)) (q (w 0x205c39582b31aca 0x220a19fc13f003a 0xa9c1b6c08305b6 0x26cc1b98601093e) (w 0xb740f78b1d02e2 0x3140d780a50dda 0x23fc1b68260854f 0x26cc1b981e90716)))) (q (q (q (w 0xa9c40b8175055a 0x31437681af05ba 0x10f43508304854f 0x1bb40f784a3094a) (w 0x5d40d782a7014a 0x14721b6c0c5102e 0x1b64316818301a6 0x19d433b84610952)) (q (w 0x304c5d581190646 0x32416e85c51066 0x1bb40e4836506a6 0x3143fe87b5036e) (w 0xffc61c81f68193 0xda40c582cd00f2 0x277c0788331060a 0x105421e8443093e))) (q (q (w 0x6bc16e81ef003a 0x1182069c0c50dda 0x20cc5d580c902fa 0x7241a982dd0bce) (w 0x34c4a1826f036e 0xa9c40b817506da 0x2f02064c0c5014a 0x2c740b78a3b054e)) (q (w 0x31405281ef0192 0x5c40ba872a8193 0x16f40d740d382ee 0x12a461b42a7818a) (w 0x220c522864f05c2 0x1e44a8808d03ee 0xb6c153850d067e 0x110c4ef86f504c2)))))) (q (q (q (w 0x17a416e801d087a 0x6bc06988a90392 0x93c06483410dda 0x31439588170566) (w 0x1cac159824f0b7e 0x82c06281af102e 0x84406280c90682 0x31606280c90682)) (q (w 0x3ac16a83b5033d 0x13b420a83e88193 0x1a9c495869107fe 0x19943338d67112e) (w 0xb54064825f105a 0x3142e18001030a 0x32600e80f101d6 0x1e1c23a8a7308ad))) (q (w 0x72c6b38b6b08ba 0x67e424882f129a 0x117449585250ef5 0x199c1da8d670d6a) (w 0x32412f88051016 0x3ac110819f030a 0x3c406285c30002 0xc9803a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1982578),(1,8929305122037949988920),(2,571997215260460432665081200814),(3,14499438098204019736582),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(12,6936786505969716838539),(14,183),(16,15101255704),(18,936858133631975564),(24,8634112168222034092202),(26,8707921675161204768911),(27,693282995252667918627511648273),(28,12987084341975980834848),(29,8275540061166663158907882950623257),(30,576519579531337754),(31,9150666047630171045977),(32,133605495595214),(33,567608602161276519391595737810207894618129),(35,4464621029226359218201),(39,1925234),(40,129660024460957366941220875),(44,11678351531),(45,8892371098751481864399),(48,106390195037559124419862560),(49,117659959148678),(50,13651113095330943262770),(51,508960089508675613),(54,1053900593430798365),(55,32040297801453765893636102),(64,4722911481652583039031),(71,1040445877024596103),(76,1080949679992823835),(79,1058459725174497422),(85,82209907568648541834452999),(86,1008924524501147672),(91,11437526291493953937430),(92,1425454),(94,8855491120852516995114),(96,8117522258919379148940),(97,117269494288334069109948482),(98,15704530991),(100,41377109999040414641465691376577798169),(104,1053959968669909081),(105,16108003457),(106,194071386480720),(109,99516339609744),(110,123155772350492),(111,827011653689239581708784320526),(120,14362787926),(123,118761685377159),(124,27808651518889292021841934),(127,1396217599444803639),(129,19109518646423085496001461745950605337),(134,126458401448087),(137,113256207982670),(138,16644055064),(139,896375582583990803756034416682),(141,14430101639),(147,4722884447410435317786),(149,12618117929805699014681),(151,12765664862997775466522),(154,6936786505969716838540),(167,80273610948643),(172,91819019944070),(173,94018043199622),(174,103371643899028217363316815),(175,124804368777350),(176,596757829656280904789178687636),(177,72543851184601702682132624),(178,14905419600110310195234),(179,92918531571846),(180,15237492540627860717647),(181,99515601338502),(188,194621209362531),(197,8412728729037709107342),(198,91284746525816695866867752),(199,1026944423991410833),(200,8966198606889183084623),(201,4237306303662506252174843914023126830590263330),(202,38689795655747387625971726),(203,1094501168121028786),(205,4722803380417313579025),(206,8523413684433464967302),(208,70730646769481062965952646),(210,118208037265432),(213,75264524660127115457077455),(214,4722848418062922276934),(215,16644964481),(216,66528171753501),(217,851280396406726710),(218,8855473096552094556231),(219,131951865372700),(226,963870386352693387),(231,91282164170820652770910246),(232,75264524660125465249964237),(233,128654404575370),(236,75264561580636860640403672),(237,172630640795674),(240,508965587939713103),(241,1425579),(245,1121528813870252205),(249,1116978477213294620),(250,16107184218),(255,62125762650138),(263,13097638680886774136866),(274,11289920813158069854226),(275,8892375604000712237256),(276,1753174),(277,8966171580347039801491),(278,100067639189650),(279,1121521666641600657),(281,75264561576127762179670160),(282,1117010915222438008),(283,17780452909914999316148471765338963974),(284,1026944424528289937),(285,106390194929469434559586381),(287,2454456322406621128492783264612385),(288,118207567044679),(289,75264524597068473464111304),(290,284754017687165349271439646746),(294,990908476791406732),(296,136354877939814),(300,132506252443793),(304,131955220815950),(305,71032804631086303169601739),(306,1080981565830078553),(307,544998782937784349),(308,75264524637605818315497672),(309,72846451628433328431538374),(310,14757935755252007075892),(313,14362001441),(318,62481180028240835339980204606383923217),(319,911160443089425731870242799650),(320,15033442328),(321,1117024661601108112),(322,34760011924705550874681366),(323,576519580202426394),(327,3506304),(328,74961887138067387179720743),(329,1085492869623046286),(340,11693295530347961756052641484796163098174281629702),(343,916148777938759212642010529842),(346,927837190817448070),(350,1080963973643952151),(352,74961665533965565411385394),(361,15975344269384107810838),(365,1080992562087059531),(367,3383424),(369,34760011924706101771345942),(370,544988887400505424),(372,8634085146072768577583),(374,1053921484756230177),(376,8671010170966411698318),(377,7932780074412939157537),(380,114860719424489438063583261),(381,100949475365900790123339790),(384,963883581633151120),(385,75264635318065312367788238),(391,125902202019895),(393,9150639026582163423439),(394,53332488683552),(398,1932092074401251350),(399,279806488991780444701251198990),(406,1026944424595751069),(408,131950053089303),(409,1504253408134668358),(410,517250467720795867750913541548476402827330),(411,73148682988755893844525223),(414,1085496168627699915),(416,131951060066320),(420,4722830397065665044491),(421,34759975017706603634155542),(424,15101263965),(425,16107184182),(428,1008905284121591937),(429,1504246261309063182),(430,1504246261309030414),(431,1504245711217672206),(432,1058469621383405766),(433,1080934836585889873),(443,126458870636646),(445,15033442405),(446,136904500019371),(451,594281947732747442711605665818),(453,1013427026764472460),(457,70729872118832601561677962),(459,1026944424864284817),(470,594278926414552329083272953998),(477,1414189110893363247),(478,75264524642111064458494120),(479,1396163716931960851),(480,15033442358),(482,9187573055923462799541),(488,2008094739883495912427413026521098),(489,2028471242300489109506482273075206),(490,1008877240869904407),(493,284382826461049323985725200715683561198271146594943005),(495,8634112154473641828406),(496,8117517738275576651916),(497,4722911471756710117408),(498,113813212414094),(501,113261308289105),(502,15101239507),(503,16644055094),(504,12322888959833724805134),(505,13892796561),(506,1360145914492403726),(508,1117015865104793657),(509,1540279456911474758),(510,1540279456911474710),(511,1540279456911376406),(512,1540278906820018198),(513,133605160050835),(515,1026944424058880157),(520,226506979500112),(537,16644538548),(543,1121521666105204940),(546,9150512881256066572303),(547,1396179110094749718),(548,4722830383870988599310),(549,132503365402640),(550,481935193209651229),(552,9187564044875917074606),(554,1558296054712647754),(555,1558296054712647706),(556,1558296054712582170),(557,1558295504352788506),(570,126454307012635),(573,1117025214175879373),(574,15034196124),(575,12987016787981636993041),(577,12987016787981838319633),(579,508960090381549647),(580,117570471080877648846643206),(581,1121528813400072288),(584,73450766959787203031105743),(587,12987084341976316444752),(588,12987084341976316444704),(589,17115838912021634537753400523654053894),(590,12987084341976047943712),(598,194620672491619),(599,194621209395299),(600,16242262243),(602,15705358563),(603,16242229475),(604,8633733831765856927850),(615,114363102052491),(617,316942875637788180050570698778),(620,599235825318178540936756543654),(621,594280737404849183191382851616),(622,13651135613328006242359),(623,616566683526024983688425119951),(626,13577380161131920351249),(627,118207567044691),(633,544988887333396560),(637,152463948567078497995445275019153089290274),(638,13282196222757367775272),(642,9150634525732053311656),(645,203425893236837),(646,1080992019110232232),(647,111834788547995332696752144),(648,1711434386572533789),(650,13624287371),(651,14497276039),(652,7708172342584394489531290641326106),(653,9187505493131482751133),(658,1558296054712647709),(659,1697920285195821078),(660,114363102060679),(664,103367400792108542871592982),(668,34156102421726246828736538),(672,1080965077316894864),(673,316949224306360794348671172696),(675,8634004047191259602959),(676,13893157003),(678,131957301805228),(691,57491443542417847953778846112267059206),(692,69521167655619618109808774),(693,13892722715),(694,14362460294),(696,53332421509152),(698,316949224232443199918663172130),(701,16443179189),(704,576514084792041504),(705,8855139796093801996316),(706,1080992568462647392),(707,932341339932147846),(717,499769),(720,136903694917813),(721,134706416484532),(725,940945655755205035361619640377),(728,316942875637765657652977909774),(730,136905372737650),(732,1418684466264162333),(745,111829881547431942942285874),(748,114856808354500722469601358),(752,118209782194321),(753,3539072),(758,70376328331344),(759,508960090113040416),(760,14351864145614343323654),(762,14315123789751604543522),(763,14942159955973048975366),(764,15089733908562725388294),(766,13355951674953587875887),(768,16711876777),(770,3547451),(771,129204361674891),(775,14647165183078376472610),(776,3350797),(780,576524531696025650),(781,3318037),(782,1121521666642018508),(784,1080977166776877137),(787,1121522761589727334),(794,15680218884401243963404),(795,3187043),(796,3187015),(797,3186983),(798,11745312907),(801,1657391190910001255),(803,1585320401255989280),(804,3285347),(805,8855495627750747005067),(806,1121522761589374992),(809,576517380843626510),(812,3186995),(814,14942313105852063088706),(815,284754017687187865070553219097),(820,3547447),(821,104580053358461655569883162),(822,13355951674954057736271),(823,1228815),(824,127008962429102),(828,871584749913088787816892825632),(829,80273610948709),(830,1035908187906162790),(831,38689869442725882091987023),(834,1080944184179867760),(835,702641815480746012),(836,132503366434870),(837,8855364996965891448886),(838,13872496542762679353399),(841,100067638911030),(842,3514703),(845,1116972981198831736),(847,576527279736946744),(848,9187505493132019638479),(849,1053965472469172313),(850,136905372663977),(851,3514711),(854,8486322008206566809616),(855,284754017687187865070553219094),(857,123159127793742),(858,3514715),(860,1053922586415644778),(862,13577312604388730871887),(863,109416642166234889975349290),(864,1121520016770629777),(866,114363102445713),(867,53332421574688),(871,3449191),(872,517290349550164463064450039035319344791586),(873,8486497688185728516296),(875,9187505493132288057501),(876,3481963),(877,9187564043225576104141),(878,4722803382066446860314),(879,38689574294820702671994959),(881,8855473083357954695207),(882,1116991675178483841),(884,7584178256),(885,136904768463029),(886,16107962497),(887,508965587066937361),(888,136905507012789),(889,3449203),(890,123708951314577),(891,576519582752784426),(892,3440768),(893,297140974714950986839901093940),(894,16711983320),(895,576511335945879578),(897,136353267327054),(898,75263934260707022521090102),(900,73148535509391543813988509),(901,10537255051),(902,66528171720760),(903,594277717488728187212018090124),(906,927808049665204302),(907,172629432877085),(909,576491542320398358),(911,576527280542253112),(912,3408000),(913,129206576603275),(914,3473536),(915,8296332496021207130562548075782162),(917,1080962878159519873),(925,12987016787981838704672),(937,80273610948632),(942,12987016787981905428497),(953,16175112400),(958,4722911482202137485337),(962,810742502202245148),(968,127006881923177),(969,12080783472),(971,819735405792378934),(973,927821796849270862),(974,14429593735),(975,963869287847886934),(977,80273610948698),(979,1008886590141939808),(980,963870385950048399),(981,576520132038836253),(983,846849518089030855946956030024),(985,13355929156955451023407),(989,576514084523606048),(992,9150666051479267909830),(993,11437765008663691845682),(994,118211593576471),(996,127007553347719),(998,1121529362955043000),(1000,9150292205975515480184),(1001,1053928081825964123),(1017,62129588469840),(1019,203417369329699),(1025,1085496168627806416),(1035,131953811882113),(1039,1035945570160394329),(1043,995409880751382726),(1079,196819561537571),(1080,125359158403281),(1081,1053956125748215946),(1082,123708951306375),(1083,827014676003959742973000204302),(1086,1117019166458298457),(1087,1117024664016519257),(1088,1974318),(1090,1094503917638443206),(1091,916150591401302634678472015922),(1092,66528171884636),(1094,12618009843415447429145),(1095,66528171753532),(1097,70372771119130),(1099,3481959),(1100,9150593984530723069984),(1103,74962256293719262832951494),(1105,71032804635589902595661994),(1106,8412692695292820635790),(1107,8412728728488557338831),(1108,1121521666642116753),(1109,8486511180284925698087),(1111,62129588264977),(1112,202317723689040),(1113,1080949679992873053),(1114,3473521),(1116,62129588420650),(1118,166033436827662),(1121,70371898638374),(1123,70372771053594),(1125,74962256293718157952106630),(1126,1360145918250639407),(1127,1085497268139466959),(1129,132506252411087),(1130,13892968602),(1131,576490992228941846),(1132,3514721),(1133,3481935),(1134,132506252411081),(1135,576523978249003034),(1136,3449143),(1137,38689205305894383349137437),(1139,3416379),(1140,544997684231733304),(1141,12349505692),(1142,9150675063618673508408),(1144,1040449725382910154),(1145,106394622638968623977996320),(1146,1657386792527921232),(1147,62129588412495),(1149,14429569159),(1150,74962256293708266441162890),(1151,1026944424327389391),(1153,9187564043226314096814),(1154,53332219789341),(1155,118207634554904),(1156,10470146186),(1157,3449175),(1158,123314123386405015691821122),(1159,72543149938068035941924952),(1161,133055336538247),(1162,3547439),(1165,9150593984536427307062),(1166,3416445),(1167,136905573728425),(1168,13892821131),(1170,14315123807345938333762),(1172,113811198787734),(1173,9187564041576979865757),(1176,1085496168560730313),(1177,3416411),(1179,34760011924706101771681818),(1182,16644833409),(1183,4722830402015615115286),(1184,123708951339183),(1185,16107184152),(1186,14429839495),(1188,1035891143059628115),(1189,1163291),(1191,13208413754460270542886),(1192,12215181455),(1193,8634112177563386011744),(1194,14429667463),(1196,1008892084881154075),(1197,15033663581),(1198,16108069073),(1199,1040445877024571527),(1202,1053956125547159690),(1204,1035927975893524519),(1206,8412710712440176369806),(1207,13892706350),(1209,8671005660219488985293),(1210,576523977913352218),(1211,12618090910408166268950),(1212,4783645973319047778370065694918802938540466182),(1213,1040455773166624934),(1214,2028448957264014187361744988487686),(1216,13872496542762679066649),(1217,3416435),(1218,1666398390298755122),(1219,1666398390298755127),(1222,69823804979453883109982342),(1224,1116971876250738704),(1226,648571678628700176),(1227,12618090910408166268998),(1229,108202661326189092844003375),(1231,13892763783),(1232,100953866267494516076961806),(1233,15101296841),(1234,927808048926761015),(1236,1666395090623021111),(1237,3948013103325701857294),(1239,1414193508939915290),(1240,136347495702621),(1241,1121521666642018461),(1242,3416427),(1243,1121528813870399654),(1244,963856088674541596),(1245,126455918223462),(1246,125356406595719),(1247,1080987070233444441),(1248,1080987069696835665),(1249,1053956675907190982),(1251,11437373169657520111641),(1253,1711429987989159996),(1256,136904567431383),(1257,8486470663288824971398),(1259,133055337078985),(1261,1040449725315760270),(1262,1085492869623152855),(1263,1026942225639629000),(1264,9187573055923462873261),(1267,114856808354500720858873916),(1268,1026944424662982860),(1269,118207634554970),(1270,16617195862012337906097615151594356742),(1271,1121521666642092236),(1272,113813011087495),(1275,12322933991431280402446),(1280,98967590600728),(1281,11745280135),(1286,12618009843414642122777),(1288,7674746334312771190918),(1289,936858683387773067),(1290,12215279762),(1291,247607957162471252242194317318),(1292,13892968595),(1293,16644055130),(1295,136349106577424),(1298,136352059801780),(1299,1085492869623087313),(1300,10335953035),(1301,990878239617548315),(1302,136349911883803),(1303,15101264077),(1304,136354543091917),(1307,1204366),(1309,1507501),(1310,133055739748507),(1311,2028466291749552967052931537059858),(1312,99517547561103),(1313,262473514573408822846990909467),(1314,8523413693231168536710),(1316,1053941280395296874),(1321,963886330949066886),(1326,123709823754385),(1331,53332421525578),(1332,2028466290842674116885172300431366),(1334,1121520016703504534),(1335,1630365194696540234),(1338,1040449725517127830),(1339,1558298803491651610),(1341,114363102093451),(1342,262466865186225991416331452422),(1344,8486479672687237652682),(1354,1121523863249158325),(1356,113813011087499),(1360,2089335797133173826439968242941962),(1363,13355827335),(1369,13892763793),(1378,1085496168560664777),(1382,1040455772629491847),(1389,15101239504),(1392,1040450275608510671),(1394,1228939),(1397,16617114724944771795730637837180223498),(1398,120956816359563),(1400,123708816728209),(1402,1711438234393477149),(1403,127006881423399),(1404,16617195862012035674647215093927985158),(1410,1228827),(1415,13651113095329869389879),(1418,1396207703235690551),(1419,188431),(1421,15200662114420969373776),(1422,1080965077316993168),(1424,221207),(1426,299616854756740847033538379810),(1427,136903694680181),(1430,1117016417009008840),(1432,16712007861),(1433,13577312603838975057999),(1436,127008760471591),(1437,100063209406518),(1438,819708464468779062),(1439,10066550799),(1440,127558852329543),(1441,14020102020550821240924),(1442,103375480398456633684475911),(1445,1080977169931051089),(1446,819741454247182390),(1447,62266321312731439733334087),(1449,1117010367546597430),(1450,222108463186019),(1451,1026924630164873355),(1452,1558298803491717149),(1455,9150666051479267508390),(1458,1085492869623152852),(1459,819708462119526429),(1460,299615645683329272013247643682),(1461,1026944424931295389),(1462,10537320595),(1464,136905439895721),(1465,166033436827675),(1466,8560329705972183711912),(1468,136905572950073),(1469,14429692051),(1470,819754099772031030),(1471,1026944424528707788),(1477,119311374639250),(1479,136905439715529),(1481,8486322025257252274310),(1482,1612416766616059942),(1483,75264524660127665212891353),(1486,123709823770769),(1487,12349513885),(1489,117659959222411),(1491,6715258919705907961910),(1493,1414189112973713437),(1494,62871780391747587306209334),(1495,4169446096399176540186),(1497,1396179110161997846),(1498,123152953589856),(1499,8265109701964690702432),(1502,1053938531213467790),(1508,121510397894802),(1509,15369437304),(1510,1062978720112394410),(1512,238047421874214),(1513,1396179110161997862),(1514,29922832695026112912244742),(1521,1026919682631098536),(1523,172627016982570),(1524,8412728729038245978269),(1525,1116978476005138460),(1526,1657391190910009447),(1529,282281160255261575416230772770),(1530,11208343687),(1533,1013422628717961364),(1536,96217066496016),(1537,968374534997622918),(1542,10469777501),(1544,1089950282781990928),(1547,8486321976872633163830),(1548,6715263390865646919705),(1549,6715263404610951700495),(1550,2028466291749516073564784185065478),(1552,15100223569),(1553,127008962691278),(1554,14832705692),(1555,15101141148),(1560,12987016787981905813536),(1565,12765628834750780792858),(1568,1630362445917470767),(1576,136354474958935),(1580,136354475982937),(1581,963883576465236046),(1589,68917073707745063902478504),(1590,10470252679),(1593,4464639043075850993704),(1597,12282208403),(1600,16242204843),(1601,11745337483),(1602,30225580708309479234822183),(1605,1121530463808970936),(1606,4722776353871411855374),(1610,11745280145),(1614,9150639029324163661929),(1615,8412526041763293757582),(1619,1116991675178483832),(1623,13355924648408021327914),(1625,8412728729038313152669),(1626,136355684065397),(1628,124806650757288),(1630,1026919682631073959),(1637,1116992770998689846),(1651,79171347521552),(1653,1917043),(1654,136904298914000),(1655,927840490828922958),(1656,8486430115490425069607),(1660,1008919573410086987),(1662,1053942371987087403),(1664,1008905284121591904),(1665,85771571437601),(1666,66498447197157976588845200),(1668,810742502202146832),(1670,1035926881885814886),(1672,1117021357562339383),(1676,113260167282715),(1678,9150620988537844391975),(1682,8264848490437457002592),(1684,74962256266689967145156752),(1685,8634112112688173015079),(1686,11142887389289425264654),(1687,1630365194696540207),(1693,123617129618052973334986786),(1696,11745312913),(1697,1914089222441812010),(1699,8523413693231168536719),(1700,10537279627),(1705,1026944424595398801),(1707,963870386218524806),(1710,136905506881717),(1711,8633864439453518479495),(1713,1693423836756484184),(1714,16711590045),(1715,1121528813669064924),(1718,963870386285633678),(1719,13872496542763753201720),(1723,1121528813870317752),(1724,1121528814205984849),(1730,13208332681419566997542),(1731,1080992567254687822),(1733,1080962878159519856),(1734,13651108582384393183287),(1736,128649974784093),(1737,14942272563556993163270),(1740,125356406562984),(1741,11585672299650516713519),(1742,7600707121249662541839),(1747,98967590600794),(1759,927827291655487521),(1761,79171347521569),(1764,1080949679992872993),(1771,103915124400218),(1777,1040450275608486038),(1778,69823878775441777262977166),(1787,127008760996006)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2261234 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa9449b81070205 0x24ac3bb8119050a 0x1f9c6b382d508ba 0x3243f287db0fbe) (w 0x3c406285c30002 0x2e5c0ec40c9803a 0x7bc00e84ff0ce2 0x27ba081c0c50b86)) (q (w 0xe6446989730ee6 0x32608180c50192 0x234c46e86d30945 0x32608180c9087a) (w 0x137c40b820b0465 0x10f425184a70f9a 0x82c40b410381a6 0x129c3e68b8f0756))) (q (q (w 0x6da0cfc4a3145e 0xa7c14c81c98232 0x2c741598605045e 0xd2c4bb826f0d52) (w 0x72e1a9822101a6 0x9bc36b81c90d5d 0x128c3e6819f08ba 0x7d406983530002)) (q (w 0xa2c2d1891e833f 0x105422081cb02de 0x3c419881f5033e 0x170c00080c90206) (w 0x32606281ef003a 0x912081c38306c5 0x24ac3a78119054a 0xed43ab8d6708ba)))) (q (q (q (w 0x8407887650ebe 0x250c06485b5003a 0xa3451d40c98192 0x884027419f8dca) (w 0x3241f780c504be 0x19ac50d41c991c2 0x277422e847b13d2 0x136415a41cb835e)) (q (w 0x72c2e1891300b2 0x504078811112a2 0x72407080eb027a 0x7432786511266) (w 0x5dc0b980c503de 0xfbc08a81af042a 0xa4c38140598192 0x1640fc80790106))) (q (q (w 0x6bc0bb8215143e 0x745ba40598192 0x3140f7855d0a46 0x1641f7818504a2) (w 0x25e433b41c98192 0x1e3c5168717054a 0x286c252840708ba 0xfbc0bb82210ac2)) (q (w 0x32442b8801022a 0x60c0be81510a02 0x61412885c30002 0x31410a8a1f07de) (w 0x2ec14c41158192 0x7042e581650bee 0x7dc2b9856f0376 0x1a3c48a86051306))))) (q (q (q (q (w 0x88425489a10d2e 0x745ba83ef0002 0x5f40a8817b0462 0x170c42b88010306) (w 0x7bc1f7818504a2 0xe64222870306e6 0x85402c81150ac6 0x179406480c50392)) (q (w 0x740cf80c9035e 0x26bc00040598192 0x32410981ae8177 0x17a4414405980b2) (w 0x456144857a8193 0x67e145828906b1 0x834109811506b1 0x67c2de411580b2))) (q (q (w 0x111a0e4c059022a 0x6144bb86a90cd2 0x4540cf8c8b06ee 0x72e20a80590782) (w 0x3220ecc5c30189 0x1640ec80010396 0x256c08c85668397 0xb641688d6501ba)) (q (w 0x199c35a80c906f6 0xf040c2822104be 0x9ac35941d980b2 0x135443782cd03b2) (w 0x88412f8665112e 0xf046458377030a 0x14241ac84c509da 0x45402c819f0392)))) (q (q (q (w 0x10fc21c804f018a 0x31400e81cb01e2 0x126a0e5c1c9098a 0x116426a886f0766) (w 0x194449986cf0a4a 0xdec33781f90c9e 0x46402c83c1030a 0x133c03a834c83b3)) (q (w 0x76435983210722 0x37423e895b042a 0xa0407380e31aca 0x15142e180010192) (w 0x322c1bb83c1018a 0xd642768115033e 0x3840e480590a12 0xf5407840758396))) (q (q (w 0x740e58075087e 0x72426280590782 0x45402c819f0b7e 0x24f402c86ed041a) (w 0x25dc078405980b2 0x220203ac415087a 0x3260d780c580b2 0x376159824f0b7e)) (q (w 0x81c1a085e90205 0x40e02c80b90412 0x2ea07cc46b01f1 0x1aa45e684b30c0a) (w 0x12941fe895d1146 0x34c1a9845d089e 0x10f40788441082a 0xc4400e80c90dda)))))) (q (q (q (q (q (w 0x2ec171804e8177 0x105408c80f905b6 0x1bb421e80f101d6 0x7d41a9801d0192) (w 0x1e405082610206 0xacc14f8b9f036e 0x80c395881701ba 0x16405c8209040a)) (q (w 0x18c01682008177 0x37421e80bb0282 0x1bb44a1872b102e 0x7410482050406) (w 0x18e06480590172 0x205c10280dd1b31 0x18c02c80b903ca 0x62450b40bb81a6))) (q (q (w 0x2ec1be40dd8302 0x31403180c901a6 0x3166b681408177 0x7f4159801d0556) (w 0x205c031820517c6 0x1bb421e80d30406 0x2e410480c90176 0x1a4c60d405980b2)) (q (w 0x1202031c01d0fb6 0x63c5ce82c70592 0x32602c85e28177 0xef2069c25f0cd2) (w 0x1d4a07cc1eb078a 0x10541fe41038296 0x63e02c828e822b 0x3020cfc0590bd9)))) (q (q (q (w 0x3412060c1e903ce 0x9241238137068a 0x6be64e8862826f 0x235a0dbca3f06b5) (w 0x1644ba822103e2 0x285c4a5803c8393 0x72e0e188c302fa 0x21c3a087370e8e)) (q (w 0x75403c8083010a 0x1640b980630416 0x1fc403c81ca810b 0x1ec03f880f1012) (w 0x75404280590e72 0x170c0b980630416 0x44407081c880f7 0x21603c813f0282))) (q (q (w 0x5cc031807b0002 0x10f42d086c080c7 0x7265ca85c080f7 0x20e5c59f0001) (w 0x12cc00041d98b12 0x7ae2b284b083cb 0x12720fac5650795 0x16424c424580b2)) (q (w 0x93e02c85b2848f 0x16ba128c0590b59 0xf0c000426180b2 0xa062b283cc84d7) (w 0x1562142c3c70001 0x1642ef428f80b2 0xa9e02c85568527 0x125a168c0590bb5))))) (q (q (q (q (w 0x1642ee42d980b2 0xb762ce800085b7 0x12da170c0590ab5 0x16438d42e38aca) (w 0xc864428000860b 0x1c7a16fc05905bd 0x16437c432380b2 0xcfe02c87208663)) (q (w 0xbe21a0c0590e49 0x1643d542f980b2 0xd362b28b8e8697 0x19fa1a9c56513ad) (w 0x15943e6435980b2 0xd9602c87ba86c7 0x13921b6c5651479 0x1594608437780b2))) (q (q (w 0xdf602c858086f7 0x32021c7c5651969 0x15945b843918aca 0xea602c8892874b) (w 0x14621d9c0591919 0x16446143c180b2 0xf1602c8d628787 0xcd21e3c0590ca5)) (q (w 0x16436e433580b2 0xf3602c88c68797 0x237a1eac0590cf1 0x159400143e980b2) (w 0xfbe2b288ec8007 0x238a1edc05907b5 0x164479442b80b2 0x111e2b28886888b)))) (q (q (q (w 0x2bd222fc0590d3d 0x164487446180b2 0x11b62b2891288cf 0x1122020c0410001) (w 0x16437f444980b2 0x100e201800088df 0x2093c059024d 0x1644ba447d9aba)) (q (w 0x123602c893e890b 0x1bda249c6f10001 0x16436f449580b2 0x18602c8060892f) (w 0x201cc0590071 0x644000449993c2 0x126e02c86188323 0xaba0cac0590329))) (q (q (w 0x16401e42af8aca 0x127602c8b42807b 0x224fc0590ef9 0x1641a4422b8456) (w 0xa1e02c82868693 0x2258c05909a5 0x16426d44918922 0x12de02c85428967)) (q (w 0x142a267c0590ae9 0x16401d44d38aca 0xaa602c82a88077 0x66a26ac0590b61) (w 0x159419b419b80b2 0x13662b28708866f 0x21f1c05907c5 0x1640d64197832e))))))) (q (q (q (q (q (q (w 0x136e02c85aa835b 0x202119c5650465 0x16411d408180b2 0x16602c82c08477) (w 0x642000c0f90001 0x24cc473812505f2 0x3e6414833f123a 0xa6a0c8cc030f2d)) (q (w 0x46423582a50782 0xb062dc87168537 0x2404a81cd1725 0xf061bf819e812b) (w 0x34e070822101a5 0x350a26fc2210609 0x20da272c3410956 0x32227ac829083e))) (q (q (w 0x24741494501922a 0x141e36c83408a07 0x8741dd823d0935 0x63a11ec0c90c0a) (w 0x1e7469245098d4e 0x1466110803c8a17 0x25b2290cb670629 0x14843f0452b8272)) (q (w 0x11740d887ee8a43 0x10f4290452d8eee 0x1ddc20a845d0a5a 0x14b60a389048a43) (w 0x944239827b16d1 0x332c0d8870d05a2 0x10543ec8795054a 0x1c4c38087ef0eee)))) (q (q (q (w 0x10dc5b287eb05be 0x1f94290843d0042 0x1f8420a852c85a3 0x6c2168c77705a2) (w 0xb443ab447188e2 0x11ce16f86ba85a3 0x1f7a290cc190ead 0x10540c786a712ee)) (q (w 0x2e2296c2d101e2 0x2c1409345378136 0x14b407087df08d6 0xb4616880f10eee) (w 0x14b616583450499 0x7b402980af00ed 0x2be09881330276 0x4bc4f6899f0fb5))) (q (q (w 0x3940578111169a 0xfec1fe801f01c2 0x63c1da86a70d6a 0xf3c21b83e701e2) (w 0x10543ca87e3058a 0xb4425287df0eae 0x2be2848976803f 0x4be07080fb01e2)) (q (w 0xd640cf87910fcd 0xa4015846d01e2 0x2d943f583730282 0x129400f88ff0fb6) (w 0x1f943ef8b4d025e 0x7c296841505a2 0xb443f289a3094a 0x1c342cd888e803f))))) (q (q (q (q (w 0x117443889b30fde 0xb4420a87e5003e 0xa625b8250803f 0x1e745bd8d490f2d) (w 0x4be5b387e08057 0x1fbc3498231099d 0x22a41e787eb06e6 0x1f841cb8259094a)) (q (w 0x1f643ca8757028e 0x1ddc29087770fca 0x4be09787768267 0x1efc08c804f070d) (w 0x1f7c22e8215040e 0x4bc0998a2f003e 0xdcc267413b8eee 0x1e5424083cf15b6))) (q (q (w 0x4ec09781330fb2 0x1a4c11882150fd6 0x2c406241338fde 0x1a4c099861d00f6) (w 0x148409787e50276 0x140c327407b8eee 0x2a425288bd08ba 0x2cec29986e906e6)) (q (w 0xa7c0d982050f7e 0x1fac03d801f144a 0x31634987350d12 0x8143df86ef1675) (w 0x2dac060870516fa 0x1fac06284430882 0x7c34987350d12 0xcb2062c07b0fca)))) (q (q (q (w 0x13c253812f869a 0x4ce03d80c50fca 0x4cc3f488af0e09 0x2df40f481e70716) (w 0x1ec6a987350c02 0x1faa099c0c50fca 0x1f9425181331256 0xc02099c0c500f6)) (q (w 0x4b444782050082 0xe54512829f0366 0x129c3f7845d16d6 0x1f940998d530946) (w 0x1cd2062c0c500f6 0x3143f0814b0d26 0x2d4c38640c58eae 0x128c2538b6b06a6))) (q (q (w 0xa243f7826f0fca 0x31403d82ab0566 0x10c4386412d803e 0xa243f7812d0fc2) (w 0x1ec15582b304de 0x1f7a096c0c50eae 0xac078837309e6 0x31403d8d650fde)) (q (w 0x4ce3ab814b0e6a 0x4fc0a0895f1759 0x23a45d387db0fce 0x3c423184f3090e) (w 0x35943f7802b18b2 0x1ec0628b9f04de 0x52c39a82150fd6 0x1f7c3f081330eae)))))) (q (q (q (q (q (w 0x183c0de87e88267 0x13e448a818d009e 0x23a422f80c90c76 0x1fac5a986310c66) (w 0x854015814d0f7e 0x1e543f180a5040e 0x123c0968231024a 0x2e7c1378d650fde)) (q (w 0xae099807b018a 0x1e5c0a0804f1abd 0x1ec0968c831482 0x13c401413b818a) (w 0xa0c63588dd0616 0x34145b584770276 0x9245fd802b01b6 0x1f941558d65173e))) (q (q (w 0x3140b9816f00f6 0x2c6a015c133025a 0xb7c3f787e709de 0xb34254889e80f7) (w 0x1fa43ef81ad0cda 0x22d436c807b009e 0x1f6c3f5801f0fca 0xdcc18383a70736)) (q (w 0x354c11c822f16a6 0x2cfc22c40c58fca 0x3840748a6906be 0xb5424683b1076e) (w 0x1d5c3ca87e302ba 0x63c35a86a70d2a 0x2b143f540e98fce 0x1bd43ed80e903c2)))) (q (q (q (w 0x3c45a981c50652 0xbd43ef804f0fd2 0x314252845d165a 0x8bc5788d53003e) (w 0xea2062c7e50472 0x19642f88225023a 0x166401980d90c2e 0x1e54191810f0216)) (q (w 0xb7c30f802b0fb2 0x9f42a884da8067 0x2e7c34487eb04fe 0x1e54019826f04f6) (w 0x1c0437081250fb2 0x42a019c2df0e26 0x594137861b01b2 0xa7c15082a30566))) (q (q (w 0xff41d883b70066 0x1e543f180af006e 0xb7c30f81250056 0x2d32019c18f0d4e) (w 0xcc070813d133e 0x2d4c07887570fde 0xde3ef80c50e6a 0x2dfa06cc8a70945)) (q (w 0x3645b58479072a 0xde3f2803701b3 0x3c2074c01f009d 0x1fac6598931182e) (w 0xdcc1c184a5080e 0x63c34a887706be 0x1f7c07487e9062e 0x1f6c06287350fca))))) (q (q (q (q (w 0x357c5a6410b806e 0x50409f870b01d2 0x42c03c80830f7e 0xdc3ed80c50e6a) (w 0x3c45a98032806f 0x4fc0708b4d01f6 0x31439a80790282 0xce3ab87df0fde)) (q (w 0xc841fe80e50551 0xb5c0ca807b183a 0x1e543f180f116a6 0xd6c35387570fb2) (w 0x1ee0c7869506ba 0x21dc03d83530081 0x31439a818f0d2a 0xc2417a82ff06e6))) (q (q (w 0x11dc51387eb0fbe 0x128c5b583950fb6 0xce01984a70fca 0xca03dc04f10ed) (w 0x2be41ff4033806e 0x1f40a080e107fa 0x1a54353807b00f2 0x5c3ca87e3031e)) (q (w 0x1c1412680f1169a 0x21c4350832b068a 0x105421e89ef0882 0x26cc1b980c50e6a) (w 0xde3f287df0066 0x1fa424e81690e25 0x1f7c22e8373009e 0x24ac3f584770e0a)))) (q (q (q (w 0x2dac18485bb0b16 0xdc3f289b30946 0x7c09740378066 0x1f9401989b3006e) (w 0xde5f484a28067 0xf1a03dc51b1365 0x4441f440c58106 0x3a6276845e81cb)) (q (w 0x20f2085c079078d 0xed424d410f919a 0x4be4ac8828825b 0x4ce3c78119106d) (w 0x29f209dc37306f9 0x2a445e407f80fe 0x42608480ae829b 0x2cc012830d0815))) (q (q (w 0x50417987a6804b 0x52c3a1416991f6 0x2eda0b7c83b0eca 0x444093418d81ea) (w 0x1dfc0a2875e8367 0x42418241bd8e7a 0xed43d7410981d6 0x7c36387e0838b)) (q (w 0x7e01584150fbe 0x3e640380f90f01 0x1bac6e484ed0781 0x79e14482b3042a) (w 0x2eca0f6c2790e19 0x1bcc198422581d6 0x9ee215878a84b3 0x80213ec4ed06ed)))))))) (q (q (q (q (q (q (q (w 0x201a0ccc09b0332 0x265439f427f98b6 0xbd64d888448553 0x126a183c31d031d) (w 0xed41f481270baa 0x10c43b241278442 0x131c26288ce8613 0x5dc11681d88617)) (q (w 0x20b2116c4c90986 0x233405c430d88c6 0xb641c68d09040e 0x245416f86bb0fca) (w 0x7441684630192 0x5d40b8804f109a 0xc2442c431d82ee 0xc2618e84150dfa))) (q (q (w 0x81c3a1838d0821 0x130c184884916ea 0x13c42682df098a 0x3432184c171003a) (w 0x82405c8b75119a 0x32448a830910a2 0x5d43f284c50986 0x21340b88177003a)) (q (w 0xc3c5e54309809e 0xc3e00e87e504de 0x121c0b78ab31015 0x123c37e84150d8e) (w 0x2ecc186882d01c2 0x32433487e5061e 0x35ba0b7c01d0612 0x34340b78859071e)))) (q (q (q (w 0xc3c5e9817b09c6 0x1c043f284c50986 0x324334830905be 0x5c40bb801d02ea) (w 0xf1c58b825e82df 0x2e45ba8d0d030a 0x19a40b788510412 0x130c18482210192)) (q (w 0x5c400e87e5098a 0x19c20b7c17702ea 0x166c5d94309803a 0x2141e3430d87d2) (w 0x7bc1848d0d010b 0x1f940bb817102ea 0x271c3b2430f803a 0x19a4186431d84de))) (q (q (w 0x4443f2830d8192 0x2840a080e111aa 0xc3e00e830f0172 0x1024190c54912c9) (w 0x28640a0822d0792 0x13c00e82c90142 0x2fb442c42c9861e 0xb7c370853313a2)) (q (w 0x2144187804f109a 0x34340b7883b0616 0x5c40ba82c90612 0x1b84321432d82ee) (w 0xc3c027884d05be 0x5bc41d830b10a2 0x5d416483091a1a 0x2f2a185c17702e2))))) (q (q (q (q (w 0xcb43cf830b063a 0x2e41848d0d030a 0x5dc06486690592 0x743f2817502e2) (w 0x2744075879e8593 0x5dc137828d04ba 0x20ec3f2817502e2 0xc263b2801d02de)) (q (w 0x253c0cf8355078d 0x1b3c0c28bcb09de 0x202c05c87e50662 0x19a4184801d0592) (w 0x2e43f281850192 0x3143a14309803a 0x131c2628563074e 0x5bc41d801d0fca))) (q (q (w 0xc2442882c91016 0x2dd442440c58172 0x7426184c5018a 0x81c68440c582e2) (w 0x214416688db13ee 0x5dc10484e10682 0x13140ba81710986 0xc2606282c91016)) (q (w 0x129c20a82df1635 0xb0c3a183ab0706 0x20ec4e88859058e 0x153c164880b02de) (w 0x216406284ef040e 0x34340b7883b13a2 0x5dc0b881750612 0xc2e10480c48613)))) (q (q (q (w 0xc26185830910a1 0x44420283e90459 0x129c09f8141146e 0x2894103829f0756) (w 0x1f9416382c302ee 0xc2c4e880c5003a 0x1e4164816f1076 0xb24611422d8612)) (q (w 0x38464a4309845a 0x3424253841507fe 0x314185885105f6 0xdcc16a83311216) (w 0x1e7c1848d0d07e2 0x202c0b8817702ea 0x5bc41d834111b6 0x1232187c2c9045a))) (q (q (w 0x50425380e1082a 0x20ec16382c30756 0x1e7c164880b02de 0x5d41848d0d045a) (w 0x1e4185817702e2 0x3160628207061e 0x3140b7c3ed11fd 0x294c20284a682e3)) (q (w 0x12820b8c1710a52 0x5c407e80cb1792 0x5c407e80cb1716 0xc1a07ec0c502de) (w 0xa04027416f859a 0x27aa0bac0cb02e3 0xb141e4417794ce 0x8b40ba8328845b)))))) (q (q (q (q (q (w 0x5d600e80cb1746 0x102407e85490319 0x15241d78176845b 0x5d42048311045a) (w 0x102420080f082eb 0x5de1d780e1059a 0x74017840914a5 0xda41b98570845b)) (q (w 0x32c07e87a70f46 0x2a6207ec175045a 0x3f2140c175045a 0x8b40ba828113e2) (w 0xac0c280d281fb 0x161c05c801d01fa 0x116c3d140d38196 0x44409c83710622))) (q (q (w 0x1ae20bac0cb075e 0x1e41fa822d809e 0x24540bb8175027e 0x63c06486a70d6a) (w 0x7407e802b030a 0x34c06585870172 0x3840b7819c81a7 0x19f44c680f1075e)) (q (w 0x32c0af858701a6 0x3ec0b840d3803a 0xdc41f283290196 0xa04069809d005e) (w 0x13c25a81d88197 0x3f60628b5681a7 0x8e20b7c1f50081 0x4dc0b04171818a)))) (q (q (q (w 0x31416541378492 0x5d606288fe82c3 0x289a0bbc0c513d1 0x314452419d818a) (w 0x4e062801283eb 0x32008c0c50021 0x31421f400d818a 0x92606289dc8473)) (q (w 0x21c2140c0c516c9 0x3144de42c3818a 0xb2606289de858f 0x3792165c0c51365) (w 0x3141314309818a 0xc2e0628cb284c7 0x327a187c0c516d5 0x3146a94311818a))) (q (q (w 0xcb6062896c863b 0x32f21aac0c516fd 0x3140024371818a 0x89e0628226800b) (w 0x8ba0d5c0c50355 0x3140e8422f818a 0x62e062818a83a3 0x101a1c7c0c50779)) (q (w 0x3146b34395818a 0xe9e06284d8872f 0x21d5c0c50c39 0x3144954001818a) (w 0xef6062852a876f 0x3621e0c0c50a59 0x31401b40d9818a 0x1ee062807a806f))))) (q (q (q (q (w 0xb1415f830f0501 0xa0614d8828818b 0x1f24017856109d1 0x1c2c06d814102d6) (w 0xa043c042bf842a 0x1e40418807057e 0x18140bd88ab03ee 0xf0c35a8713122a)) (q (w 0x70c0c782df0192 0x83405c873f1a02 0x20fc1048213042a 0x3ac05b4281803a) (w 0x24467c80de816f 0x20fc0c7869500f2 0x2c545de40df900e 0x743f0833111c2))) (q (q (w 0x210405080de857f 0x210215fc281057e 0xafc46a828101be 0x136a06fc2bf027e) (w 0xafe13782b3053e 0xb1606f801d07f1 0xa9c68084ed1529 0xb1415982050406)) (q (w 0x21042c282df0dc2 0x37e06f826f0502 0x29ba0dbc1b706b9 0x70c24a42c58a0e) (w 0xf2615d82b70172 0xf3e57080cb1bc5 0xf3a1e4c2090791 0x26a21f2c6db0472)))) (q (q (q (w 0x1fea15cc2b90576 0xae21e4c3c9009e 0xae61e4825984b2 0xf3a12cc259009d) (w 0xd840bb43c9887a 0x96416287fa86c3 0xae43fe82bb056e 0x8ae027822a84b3)) (q (w 0x96612c801d0fb1 0xade1e782c311e1 0x2de2131c26311e1 0x126c18280af0b16) (w 0x7b621881ec815f 0xae60f6801d0055 0x8fc13b81930051 0x222400e82a10056))) (q (q (w 0x1d443b5858d111e 0x1c0438982b90ebe 0x1f42014c25905be 0x8a40c9cb7b0f3a) (w 0x7401582210212 0x20dc3b7814b0e9a 0xe3415440298052 0x1aec3638039137e)) (q (w 0x29740bb410985be 0xd942328620847f 0x13bc12742b9862a 0x114199897c8577) (w 0x29a41d9845508b6 0x9641da84230832 0x116c24486aa808b 0x964534843506be))))))) (q (q (q (q (q (q (w 0x55c6c287ac8587 0x96457542c582a2 0xece17387c086bf 0xfb60da8a0d0ed5) (w 0x66a1fac5011179 0xfe63b58841137e 0x4fa1fdc2070171 0x1a540db44018146)) (q (w 0xed41604405831e 0x22cc6e482468583 0x21044df827a848f 0x5144198823076a) (w 0x9ee3c5876b0e92 0x117435381150945 0xed45d9865f0cce 0x1d41a88456822b))) (q (q (w 0x26bc33b86a70d6a 0x9e4159886b053e 0x1fac08c811504de 0x1c5c3c54075876a) (w 0x324302822116f6 0x45600e88330fd6 0x135c0dd81c107a1 0x9d4138844904be)) (q (w 0x2e43e180790dc6 0x86406689290286 0xb3442e876b016a 0x32433487eb0826) (w 0x29d41158341112e 0x91a066c115050a 0x21ac536884116f6 0x334069858b093e)))) (q (q (q (w 0x1fac20184150ed6 0x29d411582df0d76 0x218a066c115050a 0x9ea08ac04f0536) (w 0xaf4559811500ea 0x1ad406486050e26 0x208c16f878b031e 0x1dac00e8833019a)) (q (w 0x32140fb407596da 0x1fac427825b04ba 0x9640648669122a 0x21040a58108819b) (w 0x33413c886b00f6 0x286409f80b900f2 0x20cc3b583f30e92 0x3cc3f580f51046))) (q (q (w 0x33603a80e1018e 0x45642089bf048d 0x286403c84d50171 0x3343c581191212) (w 0x1fac070884f001e 0x964419807501e6 0x29a408e8a7680eb 0xec416782d706be)) (q (w 0x26fc4468a0d0476 0x1dac42787b51082 0x1a9c16f86bb1022 0x336411818f0d6a) (w 0x2dc1668af70369 0x109413c812b049e 0x2d4066822f10d6 0xb7c38080750ed6))))) (q (q (q (q (w 0x63c35380c90cd2 0x3365bd88231066 0x24940e38637022d 0x1014431837906be) (w 0x123416783b1009e 0x1ed44bb83ff07fa 0x63c3538811109e 0x96441983410db2)) (q (w 0x10141b982ca81e7 0x3cc212841b10d6 0x1d241fc813f00f2 0x2dec41182bd019a) (w 0x1dac42787b5016a 0x47c03a88111066 0x31ec3f540cd84a6 0x139c5ac40cd819a))) (q (q (w 0x20cc4208115048e 0xfbc02041178f16 0xd7413c8373094a 0x29b420a82cd10d6) (w 0x1e4408840f0826 0x1a5409e8909019e 0x1dac00780f5031e 0x743f580cd00ea)) (q (w 0x129c1b98404819f 0x1d2407984150836 0x1e426a80b90122 0x33c41182bd1212) (w 0x213c3da80b5001e 0x46403a88110ed6 0x1fac41980cd0f16 0xae2067c259003a)))) (q (q (q (w 0x45a079c841137e 0xb7c0c786bb0d6a 0x21046e480f301ea 0x1d4066878b019e) (w 0x3360c280b680eb 0x17e2067c2590bed 0x96432e40f384b2 0x47612c85f0822f)) (q (w 0x1c9a003c259000d 0x96437d414384b2 0x8ee12c8b248457 0x285a123c2591541) (w 0x96419a424f84b2 0x96e12c8d9284a7 0x2432138c25907b5 0x964258427584b2))) (q (q (w 0xee12c803a84f7 0x30a142c25909a9 0x96406e40c384b2 0x96600e8a1481bb) (w 0x112a0b7c16f1791 0x5cc06042b9803a 0x5ce1db83968183 0xc7a15ec5291759)) (q (w 0x3c00c42d791ee 0x88e111803c8033 0x1fac3f0875d0e69 0x16142308780863f) (w 0x906120835c866b 0xfdc0a1833304e9 0x45c36a414381da 0xa3c0d4853509fa)))))) (q (q (q (q (q (w 0x133415341a985c2 0x9d616f83c30dc2 0xa3e15181db0525 0xa4e3a2814b0ecd) (w 0x2052081c1030029 0x4742fa4333934a 0xe0410a872c86a3 0x1dac0c788d905b2)) (q (w 0xd7e3af8463090e 0x34221bccbf50b0d 0x4fa1dbc2ad0556 0x6e4242811103fa) (w 0x1dac0da812a8373 0x3a607484e2836b 0xdf20fec2210fd5 0x1a541ba835b065e))) (q (q (w 0x118c444432f831e 0x84c10a83b686b7 0xf4610a8d0286eb 0x85421981370565) (w 0x4de106804f06ea 0x1d344c8843108bd 0x10c413c845e86eb 0x4dc27683750326)) (q (w 0x74015814b07a2 0x256c23341378082 0x1a121bac48f17d6 0x35243ce879b090e) (w 0xf465bd82d91696 0x35243ce84630f45 0x1d321edcb7b19ce 0xf6c1e884310326)))) (q (q (q (w 0x51c0a5813706ea 0x127a09bc2df0d76 0xdd63a6837b0862 0xac1ba81ed0325) (w 0x7b609b814b003a 0x12140eb81c106a1 0x24408880b907d2 0x38c0d38141027a)) (q (w 0x2ecc5e980e101ce 0xc8c22f86690b22 0x1e0c3c782790192 0x7b46818beb0ee2) (w 0x740158147026e 0x3241698786826f 0x81c28a80b913b6 0x9e407080f50d0e))) (q (q (w 0x1e3c049879d1566 0x7401581471a06 0x86406941a7826e 0xc8c182898d0b16) (w 0x32c218827909be 0x64c2c3815f01c2 0x2dec00e879d1566 0xbcc4cf41939242)) (q (w 0x24840c981d7802a 0x74015814b16f6 0x97a09bc137034e 0x4161108bd3020a) (w 0x14cc33e82751171 0x44524898d0386 0x82c00e8cb90f26 0xc22008c2070172))))) (q (q (q (q (w 0x72c23e80d30872 0x844186804f0022 0x32c07a811104b2 0x1e74559813f01c2) (w 0x24840eb40118126 0xac0088d0316f6 0x69e09b814b003a 0x189c5ba84ed033d)) (q (w 0x743c983c706fe 0x2e46b2820b1972 0x84409f8d4100f2 0x41c10a83d08397) (w 0x30ec35c804f061a 0x2dec3ce801d0056 0x1ad416f86bb1a92 0x4443d183db031e))) (q (q (w 0x82c6a48cef0396 0x740158d6516f6 0x8443ce81a70296 0x82c3c24107826e) (w 0x36fc09b821103ce 0x41e0838147034e 0x51e0a0870b05e5 0x75e10682131a11)) (q (w 0x9ac21c8139081d 0x34240f480c1026a 0x3065bd8d65076e 0x180420a8ce7090d) (w 0x1d2439c80410182 0x412060cd6503ae 0x641db83a50d5a 0x324081866900ae)))) (q (q (q (w 0x2e46b280c108da 0x69c0a38b7b1802 0x52c09b81071a06 0x340a060c01d0056) (w 0xa2056c48f015a 0xf1c27d40298a9e 0x98405c842d03f2 0x9bc10482310e1a)) (q (w 0xa43b582b30866 0x223c1ad829f03be 0x1d8c3b78dc30b1a 0xb7c380875f0ea2) (w 0x7401580c9122a 0x180420a82d88053 0x641c080fd1b86 0x40c49080570eb6))) (q (q (w 0x1aec0148d6508da 0x1e43968b7b05be 0x30405681a5028e 0x248404e81028053) (w 0x2bb41f0840a820f 0x40c166805300ae 0x105434a80f706ba 0x1041c0835f031e)) (q (w 0x1e401481070eb6 0x2dec0d2872d028e 0x1d82014c0c1015a 0x2dec28540ad8042) (w 0x6344cf87a68183 0x210207bcb7b1242 0x4d641f82810dde 0x13a09bc46d009d))))))))) (q (q (q (q (q (q (q (q (w 0x22ac0648669020a 0x2e409b81348273 0x4843d381690136 0x201c060873f16f6) (w 0xaa09bc02901ee 0x4e605c801d0272 0x211424583a51639 0x13c26f826f04f2)) (q (w 0x7401581350272 0x384060873f015a 0x4f40c68c830172 0xa407b8807026e) (w 0xfa45d78bb4826b 0x20a43c082a508d6 0x2e410a8841025e 0x1cfc00e802b040e))) (q (q (w 0x2b409a8781028a 0x13042fa412f8052 0x6ec0e0856f023a 0x2f5408ec1530442) (w 0x60c0be81bb0382 0x245437981f703f2 0x32419882310082 0x82c0588013094a)) (q (w 0x1e404980b50422 0xac0b889090246 0x129209ac12f003a 0x2c604980410162) (w 0xc3408c81710d0d 0x1e7407089eb0162 0x4d409e813f01ea 0x2c6097801d0056)))) (q (q (q (w 0x5dc251830d0081 0x309c0708a130742 0x1bd40a0811100aa 0x14540458d491452) (w 0x4bc00e802b0162 0x6140e18bd08163 0x20c14241358192 0xa0c1588540826f)) (q (w 0x128c124843d0273 0xef4253414783de 0x10415b819702ea 0x504070830d028e) (w 0x444090805700be 0x964058801d0056 0x51a007c12f001e 0x4fc04b812f0082))) (q (q (w 0x15e0588125001e 0x15c18681190e79 0x2b400e802b028a 0x4f407080b10052) (w 0x13c3c44057801e 0xf043bf877b1356 0x268c252843706e6 0x15c03c80410946)) (q (w 0x4bc007813f012e 0x1e1c6bb8b1c80bf 0x1e3c0c2843d0c02 0x19a41378279020a) (w 0x7bc11080c9060a 0x93204bc01d0056 0xc3a082c4370616 0x128c253814786a6))))) (q (q (q (q (w 0x15c02f8097020a 0x3840588029015a 0x4fc029812f027a 0x23c4282400f801e) (w 0x10f411382c90426 0xe6446982490876 0x1d240a2878a80a7 0x2644474874480af)) (q (w 0x105421e88f10e9a 0xd5425284a70676 0x2424085874480bf 0x17c0ba8437079e) (w 0x2424085878680bf 0x25e0ba8437079e 0x23c43c780470f0d 0x129c19d8415087a))) (q (q (w 0x51404b8355094a 0xac029805700be 0x4bc01480ad003a 0x2552023c00f0162) (w 0x11c48480a318da 0x11e00780b103de 0x23ec03c827b03f1 0x24540f78b1d02ce)) (q (w 0x704127405f8192 0x181414c83cd0376 0x59c00b80978192 0xf1402f828d0346) (w 0x7bc141829f003a 0x25a02fc2df0e02 0x215c65380170346 0xaac156805f0d36)))) (q (q (q (w 0xf041418111053e 0x5dc1858395018a 0x105421b843b087a 0x8d200bcb7b03de) (w 0xa0c206829f111e 0x6740b782ff0466 0x117423b830f0082 0x36400b84a3094e)) (q (w 0xac007804716f6 0x2c40f7812f003a 0x5e4aa8400801f 0x11e3c781450e99) (w 0x5429788af1491 0x56c3cd816b02ce 0xce44a2868502be 0x5dc1ca80c50686))) (q (q (w 0x320c06c8b7b0876 0x51c02040158406 0x5425184a700bf 0x90c119401581b2) (w 0x6c40f94097869a 0x25c023820900ae 0x3c05c80150082 0x11742538029015a)) (q (w 0x161a04bc12f0946 0x28446a81a10c96 0x14c1e7811b1432 0x2e4097801d012e) (w 0x99c0f94097801e 0x15c02080a3837a 0x10f402384a50412 0x2b400e802b002a)))))) (q (q (q (q (q (w 0x25c0bb89410052 0x2c6097800f0172 0x3163a381450f11 0x1ba406280a3009d) (w 0x2c41b9839f00ae 0x25c21e8177008e 0x2b400e802b002a 0x3c05c812f0052)) (q (w 0x3e00780b9040e 0x1e2a014c23f0945 0x1f145d9404783e6 0xfd441f40578e1a) (w 0x1ad461d822c812f 0x22ac0e740a3831e 0x42e1b6813c8163 0x4be07d846d0281))) (q (q (w 0x128a0a2c415079d 0x17e0bb803700be 0x1c609080710209 0x103a082c2490e1d) (w 0x1d4342410b8216 0x1e41e380b8828f 0x17e02f835482b7 0x1a6c21883db0629)) (q (w 0x3c1f9879b0396 0x2dec2f08797014a 0x59e6a489070f3a 0x2dec3d181110145) (w 0x64a051c79d1a92 0xf6c051879b0022 0x17843cb80a5061a 0x241c070879d16f6)))) (q (q (q (w 0x460b381111a92 0x1441e681dd00d1 0x184407981c10632 0xcbc01d80e701c6) (w 0x3c14281a5031e 0x17843cb80a5024a 0x2dec6a4814f0cf6 0x1e6c3d180b90f3a)) (q (w 0x2acc08880790122 0x3524008813d0282 0x304008c79d16f6 0x960128a108077) (w 0x23d2028c23b054d 0x1441c482e50ba2 0x1b84380827704a2 0x14620f82df08be))) (q (q (w 0xe4a034c06d0f11 0x1b6004808f05d6 0x4f2013c0270971 0x121c22e8131017e) (w 0x3c351821510c6 0x47c1f9880f091e 0x4f4013813e811f 0xdcc6c882d8804f)) (q (w 0x8c0a040918166 0x48435c808d0122 0x23c0c788d9004e 0x8e247800f0d46) (w 0x121c1b9836b101d 0x8546c8886305b2 0xb3446c848f0d46 0x1fa40c786a7141a))))) (q (q (q (q (w 0xca40078273003a 0x1ac35c808d00e6 0x117a011c7690046 0x121a013c17b0f22) (w 0x203c10a88631b22 0x1a8c011811f07e6 0x1a4176800f091e 0x20c4232837d0047)) (q (w 0x1ae01186c680d3 0x1aec10384830e8d 0x8c104886305be 0x7ac24840739062) (w 0x741e78439000a 0xb340e4400580e6 0x32c12e840b04de 0x290c533408f81c2))) (q (q (w 0x23c20783af08de 0x15c420a8429085e 0x19a43678d910d8e 0x212c41880c90662) (w 0x6141a787690046 0x1cc05c800510b6 0x34b2002c01d0fd2 0xe34431833d09fe)) (q (w 0xdbc36280790e8e 0xdcc50682cd06d2 0x3241b286a7122a 0x1da43f48023031e) (w 0x7441080730172 0x1624780050d46 0x1d1c43184510f25 0x12340cd85ef10b6)))) (q (q (q (w 0x123c41086a301d6 0x1da400e87e90046 0x23e0398005101e 0x6607e81210031) (w 0x643c483eb00d1 0x218a048c00502da 0xc5461884150d4a 0xb7c35d880f0046)) (q (w 0x29246c880a3800a 0x2c9c12940918122 0x30c417e84150852 0x1e242328069062a) (w 0x1aec42582891aca 0x1da441882df0e26 0x1a60118005101e 0x28c431820d1491))) (q (q (w 0xb7c35d84651862 0x8c002880f1062 0x3ec12040a380d2 0x1ae404183810336) (w 0x1e2401d8b7b0e8e 0x1a5403480910146 0x14407808f031e 0x1cc05c8769091e)) (q (w 0x219c218806a800b 0x164188769000a 0x12e025804d0929 0x30a026c4211401) (w 0x265c17b81c50c72 0x63c18a83650d4e 0x45c12d83ca80d3 0x260c6c684ad0d96))))))) (q (q (q (q (q (q (w 0xdc46a3406b867e 0xa7c07240739972 0x260c0fe82ae811f 0x5440fd4091867e) (w 0x3452240a382a6 0x13d423f873c8167 0x13bc02840bf9066 0x219c1bf849680a3)) (q (w 0x205441b886b10c2 0x30c403088148183 0x12bc07986cc8187 0x3961e2885681c7) (w 0x16e1cc826300b5 0x25ea073c1450451 0x209c4e140f382b2 0xf3c173836081f7))) (q (q (w 0x45e1d983ce81fb 0x30e03080c310d5 0x48625e84bf0d79 0x21aa092c29504bd) (w 0x1b42098c8671a5e 0x10b412941458546 0x118c2b886c7084e 0x14720a7c2df0e26)) (q (w 0x218a0a9c1bf0a76 0x2e20acc1af05c2 0x1a9400041678402 0x369c0d68cee8003) (w 0xa6c3bd41699492 0x191c310416b901e 0x37c05c416d848a 0x6362c28c4082df)))) (q (q (q (w 0x2052079c15f01e5 0x163441b41938e2a 0x149c4c041978ade 0x20dc3af858d04f2) (w 0x6761cc83128337 0x247449988e702d5 0x22f4011809682d7 0x25e2768b408047)) (q (w 0x38a002c005107d 0x49422440e382ae 0x1441394125830a 0x8346864051801e) (w 0x68643e864682af 0xaea0d1c2a10455 0x203440a83330326 0x56c0c541939022))) (q (q (w 0x56e1cc84a50412 0x6720b5c16b1009 0x2a020d2c17301b2 0x129407d818b06ce) (w 0x69e1cc805311a6 0x1e04480070c25 0x1be077806f1b19 0x13a044c1c10909)) (q (w 0x2acc070856b061a 0x5e40ed820e835b 0x12424a851f0976 0xf0c00d800702fa) (w 0x86c10f88cd117a 0x14640e1803d02aa 0x181448a834f07f6 0x29419f89b50192))))) (q (q (q (q (w 0x1e0d680050ad6 0x236418a806101cd 0xde45de401b831e 0x12646a80a11432) (w 0xa7c09e80ff0565 0x88428c83bb0222 0x324302866900c3 0xc320aac005014b)) (q (w 0x4440d6c14101c2 0x53a0d7c8d50142 0x1634346414f8b1a 0x120c37141bb906e) (w 0x23c09e41bf8d5a 0x97c13780e10566 0x53a047c22117a6 0x6ec68e81bf0a9e))) (q (q (w 0x1c040c788d9003a 0x23c0c2884705be 0x34320e2c0c90cd2 0x84c3c3820d1aca) (w 0x7144b481bf05f2 0x1ad400e808f030a 0x1814334818f11b2 0x2e416f87130192)) (q (w 0x1c040dd41c58a26 0x105c03541bb85be 0xbf442b83cf0452 0xc541be801b082a) (w 0x1ae26581bb08c6 0xe3423f803901cd 0xe2073c73d1066 0x26dc11485231af2)))) (q (q (q (w 0x42411441bb87ca 0x39c3638415079e 0x5440c1806b0376 0x23640e2808f02f6) (w 0x2e40648669031e 0x1ae0038513035e 0x49c6c6825b16a9 0x1e0407b82290377)) (q (w 0x23c17c81850306 0x144c03587a51052 0x1814334818f0d6a 0x1bcc16f87130192) (w 0x1ae0d780b90662 0x2e403580610009 0x3243028669035e 0x107c241874c80d7))) (q (q (w 0x13a01fc6c7007e 0x17402440f780d6 0x20ba018c8d50062 0x63c46c88cd0342) (w 0x2e400280c9122a 0x1202ec01d0062 0x68605c810f821e 0x1054109847d02ad)) (q (w 0x20bc23186470966 0x180408681f482af 0x9bc0698b1d05ba 0x32c063825d04b2) (w 0x1e409f814101c2 0x55a065c0b903f2 0x2e40d0805d119a 0x63c46c801d0062)))))) (q (q (q (q (q (w 0x17600280c9122a 0x248453d8c0d0275 0x3ca069c8d50092 0xf742a4841301ea) (w 0xb9c08d898d0922 0x2fa079c01d079e 0xfe0c788d9007e 0x1f246d380db0f45)) (q (w 0x30341b98921041a 0x226441b801b07c6 0x6e114803f0426 0x6a01fc1c30785) (w 0x3dc02e80d301e6 0x18d200dc00700d6 0x22f415180a7814e 0x21040e188b10da2))) (q (q (w 0x1cfc42285850172 0x6c3d280df0502 0x1b8406489150682 0xcfc4da82df0e26) (w 0x3dc02e84cb000a 0x39a00dc00700d6 0x8a40c788d90212 0x84c106838e817f)) (q (w 0x34c07980bf08a2 0x12a459c82a6817f 0x2e4420818d007e 0x2fc06f82810b0a) (w 0x3dc002805d0036 0x26d416f86e100d6 0x161a003c007067e 0x45a00dca19012a)))) (q (q (q (w 0xe44566405d85e2 0x7402e81010332 0x17605081411432 0x181c19281cd066d) (w 0xe941888d650246 0x28450c820300ba 0xaf41f9405d91aa 0x15c418f83731566)) (q (w 0x23643ef87e108c6 0xa72035c01d031e 0x181410e823d08a6 0x96c11140a18192) (w 0x1a205fc165048e 0x7c1e78229167a 0x743f087e3069e 0x4641c3401f8996))) (q (q (w 0xc8407940698eee 0x84c5be40d385ce 0x1ddc3f7820d1aca 0x1ad430282f9029e) (w 0xb7c0c780c90e26 0x144c2a787df0fc6 0x1f8402780e7803a 0x76a079c01d00d6)) (q (w 0xc6c05080bf16e6 0x5fc0c389150c0a 0x139401f80c9092a 0x1f9c3ca87e307be) (w 0x100c0c840a1803a 0x2cf411440bf8236 0x10543bb8921017e 0x181438986c70536))))) (q (q (q (q (w 0x63c06482df0d6a 0x2e467e80a10fc2 0x1f7c07980050062 0x1f7a050c007003a) (w 0x1c00e80a1003e 0x246c1b98000803f 0x1f8418a837d082a 0x7c02780d308c6)) (q (w 0x1f843ef806b0142 0x1a6a000c01d000e 0x23a003c2351406 0x1ae33e801f830a) (w 0x1ac07a85690279 0x1ae0648669025e 0x7404782911765 0x1e8a050c0c90cd2))) (q (q (w 0xf6c5bd83810ae2 0x270205fc113181a 0x251405f837d040e 0x1ae03580b881e7) (w 0x282079c00101e6 0x189c23a40a181c2 0xc344b48185037e 0x63c46c80a1011e)) (q (w 0x7407080c90cd2 0x3cc04a80b915ca 0x25a404740a1803a 0x3ce0648669003a) (w 0x236410389c10071 0x40508229031e 0x33c439d86e28143 0x63c46c808f01e6)))) (q (q (q (w 0x3de00e80c90cd2 0x407b80a10171 0x2544a287a68143 0x2c405c40f7803a) (w 0x1e0401d8b7b01ee 0x63c35a801d05f2 0x1c4c0648605122a 0x2c6403882905be)) (q (w 0x1e416182fd07e1 0x3ac0768141008a 0xd641ec80e101de 0xed4587853105aa) (w 0x20f440380b10452 0x28441c87a51052 0x1a5435386b50de6 0x116000818f0662))) (q (q (w 0xc34008818508e9 0x63c46c8445011e 0x28605c80c90cd2 0x61423a8d650031) (w 0x284109808f061a 0x2e40358ae501c2 0x28606486690412 0x22ac5bd80f70171)) (q (w 0x181417c808f0f02 0x32438986b50cd2 0x28441482df031e 0x53c68e40a1803a) (w 0x324334801d011e 0x3cc19886f309a6 0x19341c085708163 0x2d640c28cf10f0e)))))))) (q (q (q (q (q (q (w 0x3cc1da80b1011e 0x82435a86690172 0x144c00e818f0192 0x2c605082290a9e) (w 0xb540938b21060d 0x20a441e8807076a 0x11405082290162 0x2fc1ea40458002)) (q (w 0xf52050c18f11b2 0x2c6070819b08c6 0x23640588ae50141 0x286000812f031e) (w 0x30c17a841f02d9 0x28411484730187 0x19c34340a18002 0x19aa033c6850f36))) (q (q (w 0x1d407a8c311a32 0x2704310803b00ce 0x2fc18a837d082a 0xee0c788d90d6a) (w 0x9bc0888a291639 0x181c0708305061a 0x23c0bd803b15ca 0x4bc06482210cd2)) (q (w 0x19e31080388077 0x12a40708d470281 0x19c1da8d8d015e 0x19a4379808f02f6) (w 0x324198822111b2 0xe9401d8229031e 0xee00080450142 0x12b43668d3b00ad)))) (q (q (q (w 0x15bc15183af0452 0x16340408985025a 0x32433482210996 0x27da02bc3310de6) (w 0x1cfc0cf8063012e 0x80c10580b91382 0x35940478d0102f6 0x1e0402b8845074a)) (q (w 0x1a5433486050e2e 0x201c110818f0192 0x20e43d288291082 0x11428980010076) (w 0x236410a84448077 0x36340cb4067831e 0x2a9c27540978442 0x19a050cd47148a))) (q (q (w 0xe3a07ac03b0002 0x84c27f820d1662 0x20a402b884481ef 0x3dc07a88390f4a) (w 0xee02285130076 0x18f407081110619 0x1634032404595ca 0x2cca032c80d102a)) (q (w 0x2514003867d09de 0x1c03080b8800f 0x1b8406486050cd2 0x1bcc110806505be) (w 0x30c405f800b0662 0x2c4223806515ca 0x1406182290442 0xcc4379818f11b2))))) (q (q (q (q (w 0xf4a003c03b0002 0xcac18683890096 0x8e40708365062a 0xebc18189d3082a) (w 0x15bc2b989450b16 0x23c25580b90312 0x1e64408822100c2 0x1814334880d1012)) (q (w 0x2e19886f30192 0x30c46068c83017d 0x12e4a2818f11b2 0x12c03a80450d09) (w 0x2c03080b9128a 0x1c06486050cd2 0x2e000803b000a 0x54c2ca81c706a1))) (q (q (w 0x15bc2b983b90d7e 0x23c25581810312 0x203440487990442 0xcc437980c90cd2) (w 0x116114833f136a 0x4fc03c83f10351 0x50c5d9830d0222 0x48461883d7083a)) (q (w 0x236434a85ef06fe 0x1b840648669031e 0x11416283ed05be 0x1c2d3800b0452) (w 0x1b3c0c786a7000a 0x1e01d80010662 0x37c4a98d2f0171 0xcfc4da80051082)))) (q (q (q (w 0x2042003c03b000e 0x2ef409f400b8fe6 0x2704005835d00f2 0x13ac10384ed059a) (w 0x23c05c817b09c6 0x1a540f5800500c2 0x3243028669031e 0x1e003803b0002)) (q (w 0x19a430280611101 0xec002800b8192 0xee0278007800e 0x5ac2b880111381) (w 0x1112025c33f100a 0x2364618895b0022 0x21fc3634065831e 0x8a402580651066))) (q (q (w 0x1960c788d90186 0x107420b83850345 0x15c44f385d90452 0x2014089804b0d8e) (w 0x12e16f87131022 0x180400c8517017d 0x27041b2837d082a 0x1e2a008cd650022)) (q (w 0xdf461886210536 0x63c46c86b5181a 0xb7c38980c90c0a 0x8441058d8a8033) (w 0x8a401c89c106fe 0x12c00c8d650022 0x169c002818f11b2 0xec003800100ca)))))) (q (q (q (q (w 0x2e40e180bc8023 0x14000801101be 0x4d405c40118076 0x74678803e8033) (w 0x12e03382808073 0x1965d586270f0d 0xfc0c2896902ae 0x32446c80b90c0a)) (q (w 0x12c07b818f0412 0xec00280110502 0x1e0038001003a 0x1f8434585710fbd) (w 0x460008007003a 0x13c00e80e70fc1 0x30c2008c0070022 0x1a2c3ef846301aa))) (q (q (w 0x743ed87e10fd6 0xe0415c403b800a 0x1f6c3f087df0ae2 0x1c00080110076) (w 0x9e41124001803a 0x1d7a003c8370ebe 0x30344dc84210582 0x1d3c17c875e8023)) (q (w 0x1cbc14d873c8077 0x19e0e188808097 0x740f582091205 0x6c63688d48163) (w 0x184695808e817f 0x30e06486050cd2 0x30ec42d40d58172 0xfc2a381f881bf)))) (q (w 0x1da2073c0c9122a 0x37a07ac8670256 0x3ca06fc82f08ea 0x1cb2080c3010366) (w 0x6d427783770256 0x10985aa 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1835040),(1,8855473049823051710520),(2,15705309290),(3,11438098281635468992567),(5,132498869542967),(6,98967590600839),(7,1761313),(8,64683287251500947661840434),(9,98967590600851),(10,1013428125403685008),(11,7933027788886193078410),(12,95664693108791),(13,8671005656369453195398),(14,183),(15,1396179113316114479),(16,15101255704),(17,11142887385981830569998),(18,64987511373625722768818310),(19,8523287541306391724071),(20,123709823836305),(21,12214255649),(24,1053968770534916271),(25,123707273224246),(26,8707921675161204768911),(27,123709555335325),(28,1035941171174162479),(29,14021083914124124905496),(30,58827227914266),(31,7181033510),(32,121510464962674),(33,567608602161276519391595737810207894618129),(34,4868357730335917221825470670684215),(35,1117024659453141020),(36,128656753418378),(37,114860719424504833172660240),(38,6641602578036833329239),(39,1925234),(40,36574175471427282517901345),(41,132506252402895),(43,571964872399117603031317143586),(44,9150593919658865647666),(45,8892389116449130209487),(46,8855495628300502818931),(47,123709488201885),(48,11585951457403182964783),(49,113261307879439),(50,777501608789645177985855873071),(51,16174112811),(52,594281947732747442714088751151),(53,69521167655630062664704055),(54,8634116671819178164359),(55,503637012845616319352831071158308473815050),(56,8302012232499696214155),(57,69823362217048873356296335),(58,16107331696),(61,136904298848413),(63,17613853160288775210911162728781570058),(64,544998782937825335),(66,63228831260719),(68,517944196871700491),(71,170432020275238),(72,72544183289049820806668400),(74,1058472368484507787),(75,13651707570481152057399),(76,1080949679992823835),(79,1058459725174497422),(80,1040455773099507878),(81,166029410197518),(82,63229099696175),(83,1052281677378345609312392585231),(85,82209907568648541834452999),(86,14429192216),(87,616528899539132577154924429334),(88,1121528814071767155),(89,571996610354788217590283305126),(91,11437526309087280939033),(92,1425454),(93,123708950937745),(94,8855491120852516995114),(95,8671005656369453195420),(96,614090803668837661768564875351),(97,1053968764359860271),(98,8633778867209890963481),(100,432),(101,422000318389718847317781913619936265560102),(102,93696215596118192817561625),(103,1823976541990764550),(104,1053959968669909081),(105,1053969320827805810),(106,1053968768319774775),(108,123709488226461),(109,99516339609744),(110,31133529451617463164002314),(111,104580717508805602730278991),(113,4206335084793312657414),(114,206724829847640),(115,1053955572166418470),(116,8523413666837184577592),(120,14362787926),(121,1035891142254059567),(122,103372308216011947134992439),(123,16712081639),(124,1080987069696933984),(125,1053963822799904966),(126,1058472921126330575),(127,1396217599444803639),(128,38219645824555402575365345091246284847),(129,5387097863744826122273),(130,4564086919426385883846061124092044),(131,62567704100300924620906529),(132,500952473472789042931119154004000145793079),(133,995414279334314099),(135,91282533493082064800899119),(138,12987588814961758142576),(141,14430101639),(142,61479127524809651412527141993708666886),(146,93695551297136765048111118),(147,517963990765592602),(149,12618117929805699014681),(151,14429511795),(152,109416937341177061731745839),(153,136349911810075),(154,58830784749615),(155,30226060323653195250450449),(156,1117024660661436560),(162,517290349550164463064450039035320284340258),(163,131950657454192),(166,11142315350214073131025),(169,199018786078765),(170,1053965465824976943),(172,111230326070599012875845712),(173,1085491219146793015),(174,103371643899028217363316815),(175,124804368777350),(176,14228750536),(177,72543851184601702682132624),(179,93469629595694),(180,70729761316756677257199686),(181,1878129701299650638),(183,128657893621806),(184,123709487816849),(185,136905372737693),(186,123709286916303),(187,123709622509772),(188,194621209362531),(197,1013431426153570446),(198,896341132625877288420498997295),(199,428),(201,931005871798895170283389960247),(202,4169428079254035374094),(204,127005338452103),(206,9150670556728095588559),(207,7584153680),(210,1085496168157929629),(211,1085496168493621455),(213,9187564045425673248975),(214,78073043542042),(216,66528171753501),(219,55497297290311987246705503494408912910),(220,96218743988279),(221,7504776311600451459777818190430214),(222,85771571380257),(232,9187564045424532250829),(233,128654404575370),(236,1099002567986659442),(240,508965587939713103),(241,1425579),(242,129208120270962),(245,15705333875),(255,62125762650138),(276,1753174),(279,136904298438801),(281,75264487703576477149823091),(283,17780452909914999316148471765338963974),(285,36574323090422466678685730),(292,132506252443863),(295,30225174861921610354475014),(300,1466514),(301,1824007879146037254),(306,1080981565830078553),(308,75264524637605818315497672),(310,14757935755252007075892),(312,4237634335697963120381636660080629051138785309),(313,14362001441),(317,3689619060959276752922),(318,1657452763560927249),(319,1008923978100318286),(320,132506856456288),(321,1117024661601108112),(322,3689596538561683963918),(323,58827899002906),(327,1711540487900733466),(329,1035907085978312737),(333,14021083914120836374557),(340,1008885487341592592),(346,927837190817448070),(351,14021182887210169237561),(354,1612415116274950179),(355,12081029255),(357,136904298856605),(360,977381185167450166),(363,34155733468828175104860174),(364,1585320401323098192),(365,208914994659388),(367,413),(368,202317723664464),(369,15436898419),(370,544988887400505424),(372,8634085146072768577583),(380,14021083914121373245469),(381,100949475365900790123339790),(384,963883581633151120),(389,1013431426757615773),(390,63225609797654),(391,123709890822301),(392,810744151738220686),(393,9150639026582163423439),(398,123709554925713),(406,995414828620832910),(408,420),(410,114856808354510620758638684),(415,416),(416,424),(420,463914196019830795),(421,59379735412765),(426,123709488234700),(431,53332220174360),(433,1121517817747144819),(438,121510196109427),(443,1657386792259280913),(453,1013427026764472460),(455,9187564043223227007144),(459,136905372737756),(466,136904701190259),(467,8523409193480435769459),(468,4026941466),(469,136904298856652),(470,594278926414552329083272953998),(479,1396163716931960851),(484,1121523315909517519),(486,4026875930),(500,63225945579546),(504,12322888959833724805134),(505,13892796561),(506,7181033486),(509,1187886),(510,1540279456911474710),(511,1540279456911376406),(520,226506979500112),(537,16644538548),(550,481935193209651229),(556,1558296054712582170),(559,66527433523256),(560,208914457788445),(568,66528171794461),(573,1117025214175879373),(578,63225609928730),(579,508960090381549647),(582,463919145969901590),(585,136904768397426),(588,9187564043226246914162),(591,544999332492271641),(598,194620672491619),(599,194621209395299),(617,203424013377637),(622,13651135613328006242359),(623,63225677144086),(633,544988887333396560),(646,1080992019110232232),(647,111834788547995332696752144),(648,1711434386572533789),(650,13624287371),(658,1558296054712647709),(667,9597673518),(668,34156102421726246828736538),(678,131957301805228),(694,14362460294),(705,8855139796093801996316),(706,1080992568462647392),(745,111829881547431942942285874),(766,13355951674953587875887),(770,3547451),(771,129204361674891),(784,1080977166776877137),(804,3285347),(820,3547447),(829,80273610948709),(830,1035908187906162790),(834,1080944184179867760),(842,3514703),(851,3514711),(858,3514715),(871,3449191),(872,517290349550164463064450039035319344791586),(873,8486497688185728516296),(884,7584178256),(887,508965587066937361),(889,3449203),(890,123708951314577),(907,172629432877085),(913,129206576603275),(979,1008886590141939808),(980,963870385950048399),(985,13355929156955451023407),(996,127007553347719),(1001,1053928081825964123),(1019,203417369329699),(1025,1085496168627806416),(1039,1035945570160394329),(1081,1053956125748215946),(1082,123708951306375),(1088,1974318),(1094,12618009843415447429145),(1111,62129588264977),(1112,202317723689040),(1118,166033436827662),(1125,74962256293718157952106630),(1129,132506252411087),(1130,13892968602),(1134,132506252411081),(1141,12349505692),(1150,74962256293708266441162890),(1157,3449175),(1162,3547439),(1168,13892821131),(1176,1085496168560730313),(1177,3416411),(1184,123708951339183),(1186,14429839495),(1188,1035891143059628115),(1197,15033663581),(1198,16108069073),(1204,1035927975893524519),(1207,13892706350),(1209,8671005660219488985293),(1219,1666398390298755127),(1229,108202661326189092844003375),(1242,3416427),(1245,126455918223462),(1248,1080987069696835665),(1253,1711429987989159996),(1286,12618009843414642122777),(1300,10335953035),(1301,990878239617548315),(1303,15101264077),(1304,136354543091917),(1314,8523413693231168536710),(1316,1053941280395296874),(1332,2028466290842674116885172300431366),(1339,1558298803491651610),(1341,114363102093451),(1363,13355827335),(1369,13892763793),(1389,15101239504),(1394,1228939),(1422,1080965077316993168),(1430,1117016417009008840),(1442,103375480398456633684475911),(1447,62266321312731439733334087),(1455,9150666051479267508390),(1469,14429692051),(1486,123709823770769),(1487,12349513885),(1489,117659959222411),(1497,1396179110161997846),(1510,1062978720112394410),(1523,172627016982570),(1529,282281160255261575416230772770),(1552,15100223569),(1554,14832705692),(1555,15101141148),(1565,12765628834750780792858),(1576,136354474958935),(1580,136354475982937),(1590,10470252679),(1593,4464639043075850993704),(1601,11745337483),(1623,13355924648408021327914),(1628,124806650757288),(1653,1917043),(1654,136904298914000),(1664,1008905284121591904),(1665,85771571437601),(1670,1035926881885814886),(1672,1117021357562339383),(1678,9150620988537844391975),(1684,74962256266689967145156752),(1686,11142887389289425264654),(1699,8523413693231168536719),(1700,10537279627),(1707,963870386218524806),(1714,16711590045),(1731,1080992567254687822),(1733,1080962878159519856),(1734,13651108582384393183287),(1741,11585672299650516713519),(1742,7600707121249662541839),(1747,98967590600794),(1761,79171347521569),(1771,103915124400218),(1787,127008760996006)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2261234 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1c4c00f851110c1 0x3cc06482df0cd2 0x36400d80470172 0xe2a086c01d0236) (w 0xb1c03b81610556 0x2544a080bf10ea 0x74103801b0406 0x21426e88608227)) (q (w 0x2e4086822901e6 0x43608983310de6 0xe6c5ce80930315 0x436086804e8227) (w 0x308422f41178002 0x1b84277827905c2 0xbe441b411b85be 0x46c288882e8243))) (q (q (w 0x2b400a80470242 0x2544a28147040e 0x63c35a848f003a 0xb7c38980c90c0a) (w 0x944ae852e8247 0x22c28a836d00aa 0x9600480291452 0xa7c04780811a39)) (q (w 0x78c07980250506 0x7409180b900d6 0x9617180c90cd2 0x1564308949130d) (w 0x6e42a683271799 0x7410180951462 0x7e00f80b880d7 0x94114805500d6)))) (q (q (q (w 0xcc437980c90cd2 0x408b8025809e 0x218c08d876880d7 0x2060c2803f10ce) (w 0x22f204ac0bb0271 0x70c36886e9014e 0x216c3a2829f0a66 0xa0c42e87ad10c2)) (q (w 0x28c419486f50102 0x30c04a80d91242 0x24541a080310172 0xb7c38986e10192) (w 0x20600e833f136a 0x1d32053c18501cd 0x366084886b115e 0x42643384dd1061))) (q (q (w 0x8a408484ab012d 0xa6c641878a8213 0x45e03a88330d0a 0xc20a8a2f02c5) (w 0x309c023812104f2 0x123c0568207002a 0x324302818f0d6a 0x152001c2df0e26)) (q (w 0x2e400182290212 0x20419886f30186 0x56445881168007 0x18140c786b5128a) (w 0xb7c38986e10192 0xc02084a506e6 0x29c05c40158102 0xc0208029002a))))) (q (q (q (q (w 0x1ba442d40158102 0x12941b9801510ba 0xe00180810082 0x3d4370820701b1) (w 0x1c04040819305aa 0x1a9c001822905be 0xb5407a8019031e 0x8a40c9818f0d4e)) (q (w 0xb7c38080810006 0x2d141678236802b 0x4ac0ae84690a3e 0x207c0f083170a66) (w 0x2184417885b0ece 0xb1400a885d108e 0x20400182290326 0x1c040c786a70d2a))) (q (q (w 0x26d419886cf05be 0x1ac001c01d067e 0xbe43c340158002 0x1ad43028713010a) (w 0x3cc0c780c905be 0x1ec02780bf0172 0x44409b4019803a 0xc0405c80eb00d7)) (q (w 0x8cc25140818452 0xd2042c43d19da 0xcec297403592ba 0xd41d584a5068e) (w 0x23c0dc817b0402 0xd617180c90cd2 0x7e0648669003e 0x36621e80410945)))) (q (q (q (w 0x49a00fc01f009d 0x8a418081098222 0xbe43c3822f010a 0x18140c786b5006a) (w 0x6416f87130192 0x66027801f105e 0x32a00fc045101d 0x3243348915011e)) (q (w 0x1e1a01ac01d0062 0x6144b4885b0536 0xc405d80b9006a 0x63c35a801d00f6) (w 0xb7c38980c90c0a 0x82c52440358032 0x614061803f0926 0x309c28682070172))) (q (q (w 0x11600c822f0422 0xb2c101837302d1 0x20c205dc2051aca 0x9c2065c7890e2e) (w 0x13443bf853309e2 0x32c25585d302a6 0x5440c082d50176 0x244269801f0172)) (q (w 0x30c110808f0452 0x1814334801d010a 0x1b3c16f87130192 0xd402283310de6) (w 0x7e00c833f136a 0x8141018b4f0175 0x37412e40919aca 0x65403e80eb03aa)))))) (q (q (q (q (q (w 0x1d1c3b480cb1492 0x15b203ec84b10c6 0x45a05dc13f18da 0x2ec03c809b05f6) (w 0x23ac137807d0096 0x309c0b5850d0926 0x29c05c82050122 0x11400f80d90452)) (q (w 0x19a40c786b50d2a 0xb7c38980c90c0a 0x7e01a8019067e 0x1e1c05c8d651375) (w 0x203442d829b0bfa 0xd400f885d105e 0x324302818f0d6a 0xcfc4da82df0e26))) (q (q (w 0x400a801f8032 0x219c0668768802b 0xd60648669026a 0x27468680db0cf9) (w 0xcb4109815b0902 0x1c8c56d84a512e6 0xe6402988d3041a 0xe8c3694045842a)) (q (w 0x92423d835502ee 0x614047804e80a7 0x32433480b900fb 0x44414240918412) (w 0x1d9c180809b81d6 0x1d1404180530452 0x2e40488847101a 0x410a80450412)))) (q (q (q (w 0x23741874053802a 0x35204ec2490616 0x69c12480410412 0x8a401a8880814f) (w 0x8240404035814e 0x1e1c10a809d0e8a 0x216c417829b0ece 0x1c4c01a8847101a)) (q (w 0x32416f86b50c0a 0x402981a7031e 0x7441d54053802a 0x9a411481010732) (w 0x13c05c845d184a 0x8240b98397042a 0xb6c1d8826c8103 0xa94292821b0c92))) (q (q (w 0x1e2441880cb095e 0x37c09a80c31336 0x181438986cf02d6 0xcfc35a80b90452) (w 0x9a406482df0662 0x1174612818f0412 0x2040b98397034e 0x5402980818b4e)) (q (w 0x96c1f440158002 0x1b2c1418007053e 0x25c0a88183095a 0xcc433486f3011e) (w 0x17405c82290192 0x144c265811301fa 0x57c4654007809e 0x17c251807100a7))))) (q (q (q (q (w 0x29a2053c3a716f6 0x7fc0a340cd89ee 0x38409e8ae50222 0x11c09082791766) (w 0x4bc0568221014e 0x19a40c786b5091e 0xb7c38980c90c0a 0x6e40f14047809e)) (q (w 0x12a40bd80a0814f 0x11c1148097011e 0x32419886690de6 0x2e2023c04f000e) (w 0x7bc10b40a1840a 0x35630380b8815b 0xad206ec1ef1639 0x80c05c40df83de))) (q (q (w 0x46e18880b88203 0x2e2090c8d50171 0x7bc14141239906 0x4de0f78300825b) (w 0x5a09cc1990171 0x251405c401783de 0x12602480b88277 0x2e200dc01b0171)) (q (w 0x17405c40318062 0x2fe05f80b880bb 0x2e204ac1ef0129 0x3c13940b9822e) (w 0x50e05481f8822f 0xb4017809f02cd 0x744b7801b0282 0x23c0c280548037)))) (q (q (q (w 0x19a4379804f005b 0x6c08b80c90662 0x3144246401b8002 0xfc403c814101c2) (w 0x1e64028402f822e 0xa1202ac811102a 0x38c0778087024a 0x1b3c1a4899b0976)) (q (w 0x19a40c283bf0662 0x15440340878192 0x19a4016808680ab 0xb619886f30192) (w 0xb41fd89c1005d 0x63c34a851300aa 0xbe00d8001022e 0x203402ac37f09e5))) (q (q (w 0x20f4430885d105e 0x6c0008117005e 0x324334807c805f 0x50c279407d87f6) (w 0x45c40a8739100a 0x32448a8185005a 0xb44034087822e 0x45c03e8881010e)) (q (w 0x6c01785130002 0x1d141c084f2805b 0x2184406882f042a 0xbc00d802d107a) (w 0x46a00dc001022e 0x40405080bf1aca 0x2ba016c01d12de 0x3594026402f876a))))))) (q (q (q (q (q (q (w 0x1aec6e18d0305b2 0x67a03ec11705be 0x23c6c6883d099a 0x1bcc03e88411052) (w 0x270406483310cd2 0x2841fd802d009e 0x408b81011102 0x96c093401b8036)) (q (w 0x6140c184ad0d96 0xed43fb808f1b1a 0xcc407986690de6 0x144c00081170192) (w 0x20ca00dc04f0036 0x13cc3d0882f00a2 0x5bc06083fb1382 0x220408b801d0062))) (q (q (w 0x2e2016c0010036 0x4046c540519162 0x270468188b11aca 0x220401680a107f6) (w 0xb7c370816f000a 0x400d801d0062 0x6c0028135005b 0x21840a2828680fb)) (q (w 0x30c03e885d0f5a 0x26d416f87130dc2 0x6c002802d067e 0x21e1f98111042a) (w 0x20f44308055105d 0x408b807d10ba 0xb40438039042a 0x34b201cc01b000a)))) (q (q (q (w 0x20bc3a284f30152 0xe4087813510c2 0x45c00e80c9122a 0x6c002802d0002) (w 0x4d4032882e8073 0xb401c80c90c0a 0xa4a01cc01b000a 0x245401c810f026a)) (q (w 0x1401680010192 0x220402e401b8036 0xd7c3ad402d809e 0x143c0a58c590073) (w 0xcc43798221001e 0xfec0278117005a 0x45c02c80010036 0xb602780010442))) (q (q (w 0xb646b281010099 0xb7c35d8dc31a06 0x13605083fb022e 0x3e46b281011a01) (w 0x220402e89c1009a 0x41fd802d0142 0x1042016c01b009e 0x2453d80b906e6)) (q (w 0x1c4c09080491102 0x24cc064860505be 0x1360168005067e 0x14c02ac0db0025) (w 0x4040e980a10272 0xfec681805987f6 0x6c000802d02de 0xe0402840659102))))) (q (q (q (q (w 0x48c0b5804b1102 0x1402680650012 0x181416f87130dc2 0xfec19f89330192) (w 0x502004c02d02de 0x744b780491746 0x46a026c00f0093 0x2846b2810100e6)) (q (w 0x240268d0300a3 0x3c016816f07f6 0x272a004c01b0002 0x2d7a016c6d10546) (w 0x444044404d9bee 0x384076813d019e 0x2e7c1098da680cb 0x13410684df04de))) (q (q (w 0x11c43bf404d809e 0x96c41b8829009a 0x12b43658065061a 0x5ec0a881830952) (w 0x19a4379808f012e 0x132c08b80c90662 0x13c28980010012 0x4243af404d8036)) (q (w 0x2ecc07080eb027a 0x4416b407384de 0xbc41988051bae 0x7c409e83f301c2) (w 0xa7c1d482970222 0x181403982b301ba 0x324334808f0442 0x440dd88288023)))) (q (q (q (w 0x1bcc04781510306 0x3c06483310cd2 0x144c00484cb022e 0x13c1d2800101ee) (w 0x554008c01b009a 0x18c45e402f8012 0x31c0368052809b 0x14e1f98ab30126)) (q (w 0x3c09e87a9027d 0x13b422f813080c7 0x92c0ec84e90952 0xa7c12a82b30866) (w 0x18c0888287007a 0xcfc4da801d04b2 0x8a031c03f02f6 0x8e08f813f00f2))) (q (q (w 0x28341d782cd00c6 0x14c62c8039111a 0x6c017800f1a92 0xcc448580c9122a) (w 0x40088005022e 0x272c03a402f8012 0xa7c16c837311fa 0x3164490812d1b86)) (q (w 0x1c4c35d801b001e 0x24008800505be 0xb62031c02f0002 0x18c4e08c591b86) (w 0xb7c35d800f005e 0x3164074402f8002 0x63442082bf0952 0x3c01788450b0a)))))) (q (q (q (q (q (w 0xb7c38986e10036 0xfc0bd833f136a 0x40048011000a 0x2acc3e48d56805f) (w 0x18e00e839d07e6 0xdcc3e480550205 0x24840318dc305b2 0xb7c35d800f18b2)) (q (w 0x4400d82130502 0x156000802f041a 0xb62031ccb90165 0x22f46e18a0d1b3a) (w 0x15410a8c590072 0x1aec007802f0502 0x242c064891505be 0x4400281170662))) (q (q (w 0x14a017c0010012 0x160a01cc3f314f6 0x30ea029c04b0292 0x5ac31084870132) (w 0xb941b980530072 0x1c4c00d8335083e 0x366c19f893305be 0x4400280c90c0a)) (q (w 0x256c0048001022e 0x8540254039805e 0xe414082e5029a 0x24cc0178d9b12b6) (w 0xcfc38989150c0a 0x1408b82df0192 0xbe00080090022 0x29dc147831b049d)))) (q (q (q (w 0x444231867b007a 0xfcc6d38013001a 0x24846b282110416 0x1f2417583ac801b) (w 0x3dc083810310e6 0x1c4c00680231242 0x324302891505be 0x60c00d833f1266)) (q (w 0x44002803f02fa 0x360048001005e 0xbac06780b50f4d 0x5e418d84eb0d96) (w 0x634414851f0952 0x5440c1800d0b0a 0x33ac01f81c302f6 0x3dc00284cb1242))) (q (q (w 0xbc19f89b50036 0x18a006c0090022 0x992009c2110416 0xb6413f82a90dde) (w 0x2f400989c11b86 0x3401f81c302f6 0x3dc002800f1aca 0xbc16f86bb0036)) (q (w 0x408b80090022 0x2acc0368d56801b 0xcd4681809307e6 0x3dc007801d12b6) (w 0xbc16f87130036 0x4e00680010022 0x5ac174837f1161 0x1b840068013022a))))) (q (q (q (q (w 0x3dc16f833f0d76 0x240088005005e 0x1600d8001001e 0x262548d8d03c9) (w 0x36254809703c9 0x74002802b0001 0x2ecc075803a8003 0x1ec1d280dd04de)) (q (w 0x7407e804701e2 0x63c35a82df0e26 0x44c06486050cd2 0x400a804f00ba) (w 0x33c1dc83fc800b 0x70425686cb00ca 0x7e40fb8183012e 0xcb4008c0790146))) (q (q (w 0x220425280f1082a 0xe6402d80f711a6 0x1a9c48a86f3000a 0x13c0c780c90662) (w 0x132c000801d0a26 0x4e6758005802a 0x14f40e0807f03f1 0x11841e6845904f6)) (q (w 0xa9408c821f0086 0xcfc3c480cb0fa6 0x63c35a82df0e26 0x20c40648605122a) (w 0x218c3a387b11096 0x2dc16680268037 0x344407a80d10047 0x63c35388670ed2)))) (q (q (q (w 0x3c4013c0c90cd2 0x1400e801301a6 0xf9c515402b802a 0xdc23b828700ee) (w 0x25414f82ad1242 0x28c40ba8049025a 0x44c015802f8626 0x54002801301a6)) (q (w 0x95c0fc402b8002 0xb3403c845f07fe 0x62c6cd841509da 0x234c252880301f6) (w 0xac0d283991102 0x181448a818f0d4e 0x4c06980f10192 0x400a8005003a))) (q (q (w 0x2ec03c88bc8057 0x3dc03d801b0092 0x34c06489150056 0x44c002834f0026) (w 0x432002c001002a 0x62009c001008a 0x400980198102 0x62c20a80108027)) (q (w 0xe6444088d3094a 0x63c3538513000e 0xcc437980c9122a 0x13c2658005022e) (w 0x1b2a003c0010026 0x2ecc0c184ad00ca 0x9bc3fb808f1b1a 0x6f402e80dd076a)))))))) (q (q (q (q (q (q (w 0x1c03d81ab074a 0x144c00984cb009e 0x1bcc06486690226 0x1408b80010662) (w 0x69c00f8002800f 0xbc01340118002 0x440898117001e 0x6740008005000e)) (q (w 0x140038001001e 0x4e06287688023 0x2ec0248079117a 0x3c089801100f6) (w 0x400380c9122a 0x40128005800a 0x1d9c04d8136800f 0x211c40687450106))) (q (q (w 0x1c4408091042a 0x1400a800f022e 0x2ecc13c8132800f 0x4bc06f80e1061a) (w 0x4002809d0042 0x4446a381ac801f 0x3c0788137001a 0x1bcc047817b1102)) (q (w 0x85406483310cd2 0x740038047009e 0x2003c001000a 0x3fc1b1400d8032) (w 0x3e21e84a30216 0x1cf4402827d09d1 0x51c613800905de 0x4e406a8051148a)))) (q (q (q (w 0x7407880f707f6 0xa9408e82968023 0x15bc3bf80b50b2a 0x351c254800902be) (w 0x8bc05d808d0116 0x4006804f0442 0x1d7a004c01d01e2 0x3ac07681c100de)) (q (w 0x9bc0888bb3090a 0x5f400480dd026e 0x3c07880110306 0x29c047817b02a2) (w 0x1b8433486050de6 0xe9416f80c90662 0x34265804f01ee 0x14000801d000e))) (q (q (w 0x1e414240078a26 0x1094639849e8013 0x32bc0be87670a76 0x20bc0e1803f0f66) (w 0x2204430885b101a 0x26d40028003006a 0x45c0008007067e 0x2845af4003802a)) (q (w 0x219c02b8830801b 0x54400680611096 0x19a40f5808f02f6 0x1c00180c90c0a) (w 0x3e0918058801b 0xddc22c80d70199 0x46415281290156 0x1f4c3c48013043e))))) (q (q (q (q (w 0x1d1c1c187690196 0x1ec443388631062 0x1854002880f1096 0x1ad416f86e10c52) (w 0xfec0648605031e 0x460038003001e 0x34a409d88af0171 0x309c008804b02d6)) (q (w 0xcfc00283fb001e 0x63c35a82df0e26 0x400380c90c0a 0x8c095400f8006) (w 0x63c35380f101a2 0x463b480c90cd2 0x41414f811104f5 0x5c41a280e7025a))) (q (q (w 0x1294425800f00be 0x219c68880110082 0xc002800d003a 0x1182009c001000e) (w 0x13e43c487d30476 0x117c24f801309ee 0x4402084a3082a 0x218c41887691a22)) (q (w 0x1c4c00287b110ce 0xc000801d05be 0xff2009c00d000e 0x3ac016851f089e) (w 0x201440a88111b0e 0xb7c38986e10eb6 0xcfc4da818f0d4e 0xd5c45e40158386)))) (q (q (q (w 0x1d7c299812b0a3e 0x660e18833106e 0x1ecc657853b17e5 0x39400a8be70032) (w 0x5c418e80f1082a 0x63c35382df0e02 0x26d40648605122a 0x128a00ac1c3067e)) (q (w 0x5c020805f00e2 0xa7c1438111026e 0x54400e8015025a 0xa200ac03f02fa) (w 0x20c05d804b0082 0x540b588bd00f2 0x14006800f0026 0x1ad416f8713067e))) (q (q (w 0x3243028915031e 0xc2658001000e 0x3e0208248801b 0x20c468880570022) (w 0x1442587b110ce 0x1c00e800d0006 0x2a9c17740118002 0x158445e84e900f2)) (q (w 0x2cb4440803f02f6 0x24c4008800b001e 0x32448a8005001a 0xe0018001000e) (w 0x29c0bd81391489 0x19a4302808f00c2 0x140f580850192 0x2e0008003000e)))))) (q (q (q (q (w 0x33aa006c04d0159 0x464004400f800e 0xfec11787890176 0x1da407588311096) (w 0x3c06c80f1000e 0x7400080050006 0x1e41d881b68013 0x32c05d8525043e)) (q (w 0x1440787890fa6 0x3c441887b11096 0x18140c786b50d2a 0x4600e80070192) (w 0x44028806b026d 0x3ac00487470706 0x3c06c876901e2 0x14407884b10c6))) (q (q (w 0xc00f801d000e 0x1e41fa40098002 0xfec05280d90176 0x40018005045e) (w 0xe0c208400f8012 0x5ac02585370172 0x1c4c19f80510176 0x18140c786b505be)) (q (w 0xa2c00640118192 0x4441e6829f0566 0x245400881c3026e 0x3c00580d90192) (w 0x1c002801f0012 0xe3a002c0030002 0x2c427f84990926 0x1c00280810426)))) (q (q (q (w 0x6c2001c0030002 0x1ddc16884a308ba 0x4027801d0066 0x1600e80030fde) (w 0x1ad4302829b0fbd 0xb7c0c780c90e26 0xcc3bb80050fd2 0x1600e80030002)) (q (w 0x1ad430282f90fbd 0xb7c0c780c90e26 0xc00080330eee 0x14e2003c04f003a) (w 0x1f6c3ef811908d6 0x1fac0198777054a 0x7400180070fd2 0x11ac03440098002))) (q (q (w 0x24018800b8fbe 0x7400180330eee 0x1f7a004c0070002 0x69c3ed8067089a) (w 0x1ddc00387e90012 0x400e80030066 0xf2400580488013 0x2407b80330eee)) (q (w 0xc0008007000a 0xc5c1a5400b803a 0x14cc00587db0fbe 0x3dc3f580070fd2) (w 0xcc3bb8009000a 0xe80010006 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h29 h31 h55 h59 h61 h62 h76 h79 h80 h88 h95 h96 h97 h109 h125 h126 h128
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u93 := (R u29 Z1447 29)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2261234 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4099,(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R Z1181 u95 95) u119 119),(R Z2196 u59 59),Z3335⟩,⟨Z307,(R u96 Z1421 96),(R (R Z2380 u109 109) u126 126),Z3639⟩,⟨(R Z562 u76 76),(R u98 Z1827 98),Z2679,Z3858⟩,⟨Z926,Z2020,(R u125 Z2955 125),Z3952⟩⟩,⟨⟨⟨Z113,Z4119,Z113,Z113⟩,(R u29 Z1248 29),Z2230,Z3433⟩,⟨(R u79 Z346 79),(R u62 (R u29 Z1507 29) 62),(R (R Z2482 u111 111) u128 128),Z3718⟩,⟨(R u79 Z646 79),Z1881,(R (R Z2726 u55 55) u61 61),Z3881⟩,⟨Z967,Z2052,Z3007,(R Z3997 u109 109)⟩⟩,⟨⟨⟨Z194,Z4137,Z194,Z194⟩,(R u82 Z1316 82),Z2261,Z3500⟩,⟨(R u65 Z437 65),(R u98 Z1736 98),(R u34 (R u18 Z2561 18) 34),Z3762⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u98 Z1942 98),Z2769,Z3910⟩,⟨(R u29 Z1037 29),Z2089,(R (R Z3122 u123 123) u128 128),Z4020⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4156,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1370,Z2331,Z3574⟩,⟨Z512,Z1779,(R (R Z2641 u119 119) u123 123),Z3826⟩,⟨(R u18 Z890 18),Z1985,(R u88 Z2904 88),(R Z3931 u76 76)⟩,⟨(R Z1100 u24 24),(R u98 Z2152 98),(R u63 Z3235 63),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4106,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u96 (R u88 Z1217 88) 96),Z2211,Z3343⟩,⟨(R Z322 u15 15),(R u96 Z1433 96),(R u63 Z2394 63),Z3661⟩,⟨Z584,(R u98 Z1837 98),Z2691,Z3862⟩,⟨Z937,Z2028,(R Z2962 u123 123),Z3956⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4124 u109 109),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1265,Z2236,Z3451⟩,⟨Z362,(R u62 Z1520 62),Z2488,Z3724⟩,⟨Z694,(R (R Z1903 u97 97) u109 109),(R u125 Z2744 125),Z3885⟩,⟨(R u18 Z985 18),Z2059,Z3085,Z4003⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4142,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1328 82),(R Z2275 u76 76),Z3527⟩,⟨(R u65 Z446 65),(R u98 Z1742 98),(R u98 (R u82 Z2587 82) 98),Z3771⟩,⟨Z792,(R u98 Z1949 98),Z2795,Z3914⟩,⟨Z1046,(R (R Z2112 u97 97) u109 109),(R u62 Z3189 62),Z4025⟩⟩,⟨⟨⟨(R Z273 u2 2),Z4162,(R Z273 u2 2),(R Z273 u2 2)⟩,(R (R Z1390 u95 95) u123 123),(R u62 Z2337 62),Z3579⟩,⟨Z521,Z1790,(R (R Z2645 u119 119) u123 123),Z3830⟩,⟨(R u82 Z902 82),(R (R Z2005 u111 111) u119 119),Z2921,(R Z3935 u76 76)⟩,⟨(R u88 (R u82 Z1114 82) 88),(R u98 Z2160 98),(R u63 (R u62 Z3267 62) 63),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4110,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u96 (R u88 Z1225 88) 96),(R (R Z2221 u111 111) u123 123),Z3380⟩,⟨(R u79 Z334 79),(R u29 Z1453 29),Z2446,Z3683⟩,⟨Z618,Z1852,Z2699,Z3868⟩,⟨Z951,Z2040,Z2969,Z3981⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4128 u109 109),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1288,Z2242,Z3469⟩,⟨(R u88 Z389 88),(R u96 (R u88 Z1643 88) 96),Z2513,Z3737⟩,⟨(R Z719 u80 80),(R u34 Z1911 34),Z2753,Z3899⟩,⟨(R u88 (R u82 Z1007 82) 88),Z2065,(R Z3094 u59 59),Z4007⟩⟩,⟨⟨⟨Z218,Z4146,Z218,Z218⟩,Z1337,Z2283,Z3539⟩,⟨(R u65 Z452 65),Z1752,(R (R Z2615 u55 55) u59 59),Z3789⟩,⟨(R u18 (R u1 Z833 1) 18),Z1959,Z2871,(R Z3920 u76 76)⟩,⟨(R Z1071 u93 93),(R u34 Z2119 34),(R u62 Z3194 62),Z4029⟩⟩,⟨⟨Z282,Z1397,(R u62 Z2345 62),Z3591⟩,⟨(R Z534 u15 15),(R Z1795 u97 97),Z2653,Z3835⟩,⟨(R u82 Z909 82),(R (R Z2010 u111 111) u119 119),(R (R Z2935 u59 59) u61 61),Z3941⟩,⟨Z1141,Z2171,Z3317,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4115,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1235,Z2226,Z3415⟩,⟨Z342,(R (R (R u29 Z1470 29) u31 31) u61 61),Z2458,Z3697⟩,⟨(R u29 Z628 29),Z1867,Z2710,Z3876⟩,⟨Z962,Z2045,(R u62 Z2978 62),Z3993⟩⟩,⟨⟨⟨Z159,Z4133,Z159,Z159⟩,(R u18 Z1299 18),Z2252,Z3491⟩,⟨(R u1 Z423 1),(R u34 (R u1 Z1668 1) 34),(R Z2539 u97 97),Z3756⟩,⟨(R u79 Z761 79),(R u98 Z1932 98),(R u62 Z2761 62),Z3906⟩,⟨Z1023,Z2080,Z3117,Z4011⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4150,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1363 u31 31) u59 59),(R Z2300 u61 61),Z3553⟩,⟨(R Z484 u2 2),Z1765,Z2623,Z3806⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1979 u55 55),(R (R Z2883 u24 24) u55 55),(R Z3926 u76 76)⟩,⟨(R u18 Z1082 18),(R u34 Z2131 34),(R u62 (R Z3198 u61 61) 62),Z4036⟩⟩,⟨⟨Z300,Z1404,Z2370,Z3596⟩,⟨(R u79 Z555 79),(R u34 Z1801 34),Z2665,Z3847⟩,⟨(R u82 (R Z916 u66 66) 82),Z2015,(R u125 Z2945 125),Z3947⟩,⟨(R (R (R Z1154 u24 24) u31 31) u55 55),Z2183,Z3327,Z4091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4103,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u96 (R u88 Z1210 88) 96),Z2198,Z3337⟩,⟨Z310,Z1424,(R u63 Z2385 63),Z3641⟩,⟨Z569,(R u98 Z1828 98),Z2681,Z3859⟩,⟨Z934,Z2021,(R u125 Z2956 125),Z3953⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4120,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u29 Z1254 29),Z2231,Z3434⟩,⟨Z349,(R u62 (R u29 Z1509 29) 62),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3719⟩,⟨(R (R Z669 u93 93) u109 109),Z1882,(R u125 Z2731 125),Z3882⟩,⟨Z970,Z2054,(R Z3016 u126 126),(R Z3998 u109 109)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4138,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z1319 82),Z2266,Z3506⟩,⟨(R u65 Z440 65),(R u98 Z1737 98),(R u98 (R u82 Z2577 82) 98),Z3763⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1943 98),Z2776,Z3911⟩,⟨(R u29 Z1038 29),Z2093,(R u127 (R u125 Z3161 125) 127),Z4022⟩⟩,⟨⟨⟨Z249,Z4158,Z249,Z249⟩,Z1375,(R u62 Z2332 62),Z3575⟩,⟨Z515,Z1780,(R (R Z2642 u119 119) u123 123),Z3827⟩,⟨(R u18 Z894 18),Z1988,(R (R Z2906 u119 119) u128 128),(R Z3932 u76 76)⟩,⟨(R u88 (R u82 Z1103 82) 88),(R u98 Z2154 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4107,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u96 (R u88 Z1222 88) 96),(R (R Z2217 u111 111) u123 123),Z3352⟩,⟨(R u79 Z328 79),(R u96 Z1438 96),(R u63 Z2396 63),Z3670⟩,⟨Z588,(R u98 Z1839 98),Z2695,Z3863⟩,⟨Z940,Z2030,Z2965,Z3957⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4125 u109 109),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1277,Z2239,Z3452⟩,⟨(R Z378 u24 24),(R u96 Z1538 96),Z2499,Z3725⟩,⟨Z695,Z1905,Z2745,Z3886⟩,⟨(R u88 (R u82 Z997 82) 88),Z2060,Z3086,Z4004⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4143,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1329 82),Z2278,Z3531⟩,⟨(R u65 Z447 65),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2594,Z3773⟩,⟨Z795,(R u98 Z1950 98),(R Z2804 u126 126),Z3915⟩,⟨Z1053,(R (R Z2115 u97 97) u109 109),(R u62 Z3190 62),Z4026⟩⟩,⟨⟨⟨Z275,Z4163,Z275,Z275⟩,(R (R Z1392 u95 95) u123 123),(R u62 Z2339 62),Z3582⟩,⟨Z522,Z1791,(R (R Z2646 u119 119) u123 123),Z3831⟩,⟨(R u82 Z903 82),(R Z2006 u111 111),Z2922,(R Z3936 u76 76)⟩,⟨(R u88 (R u82 Z1115 82) 88),(R u98 Z2161 98),(R u63 Z3269 63),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4111,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u96 (R u88 Z1226 88) 96),(R (R Z2222 u111 111) u123 123),Z3384⟩,⟨(R u79 Z335 79),(R u29 Z1455 29),Z2448,Z3684⟩,⟨(R u29 Z624 29),Z1854,Z2700,Z3873⟩,⟨Z952,Z2041,(R u62 Z2971 62),Z3982⟩⟩,⟨⟨⟨Z146,(R Z4129 u109 109),Z146,Z146⟩,(R u18 Z1290 18),Z2243,Z3471⟩,⟨(R Z401 u80 80),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z2525,Z3738⟩,⟨(R Z720 u80 80),(R u34 Z1916 34),(R u62 Z2755 62),Z3900⟩,⟨(R u88 (R u82 Z1008 82) 88),Z2070,(R Z3096 u59 59),Z4008⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4147,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1341,Z2294,Z3540⟩,⟨Z460,Z1753,(R (R Z2616 u55 55) u59 59),Z3794⟩,⟨(R u18 (R u1 Z836 1) 18),Z1962,Z2873,(R Z3921 u76 76)⟩,⟨(R Z1074 u93 93),(R u34 Z2122 34),(R u62 Z3195 62),Z4030⟩⟩,⟨⟨Z288,Z1398,(R u62 Z2348 62),Z3593⟩,⟨(R u79 Z550 79),(R Z1796 u97 97),Z2655,Z3837⟩,⟨(R u82 Z910 82),Z2011,(R (R Z2938 u59 59) u61 61),Z3942⟩,⟨(R (R Z1150 u24 24) u31 31),Z2172,Z3318,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4116,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u29 Z1236 29),Z2227,Z3418⟩,⟨(R u79 Z343 79),(R (R (R u29 Z1471 29) u31 31) u61 61),Z2459,Z3699⟩,⟨(R u29 Z637 29),Z1872,(R (R Z2721 u55 55) u61 61),Z3877⟩,⟨Z963,Z2046,Z2989,Z3994⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4134,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z1303 18),Z2254,Z3495⟩,⟨(R u1 Z424 1),(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2551 18) 34),Z3758⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u98 Z1936 98),(R u62 Z2762 62),Z3907⟩,⟨(R u29 Z1025 29),Z2083,(R (R Z3118 u123 123) u128 128),Z4012⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4153,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1364 u31 31) u59 59),(R Z2302 u61 61),Z3561⟩,⟨Z491,Z1769,Z2624,Z3813⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1982 u55 55),(R (R Z2884 u24 24) u55 55),(R Z3928 u76 76)⟩,⟨(R u18 Z1083 18),(R u34 Z2134 34),(R u62 (R Z3199 u61 61) 62),Z4038⟩⟩,⟨⟨Z303,Z1410,(R (R Z2376 u109 109) u126 126),Z3613⟩,⟨(R u79 Z556 79),(R u34 Z1802 34),Z2670,Z3848⟩,⟨Z917,Z2016,Z2946,Z3949⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2191 u59 59),Z3328,Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4104 u109 109),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u96 (R u88 Z1213 88) 96),Z2200,Z3339⟩,⟨Z316,(R u96 Z1425 96),(R u63 Z2388 63),Z3642⟩,⟨Z571,(R u98 Z1829 98),Z2682,Z3860⟩,⟨Z935,Z2025,(R u125 Z2957 125),Z3954⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4121,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1259,Z2233,Z3437⟩,⟨Z353,(R u62 (R u29 Z1510 29) 62),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3721⟩,⟨Z671,Z1894,(R u125 Z2734 125),Z3883⟩,⟨(R u18 Z972 18),Z2055,(R Z3017 u126 126),Z3999⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4139,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1323 82),(R Z2271 u76 76),Z3517⟩,⟨(R u65 Z441 65),(R u98 Z1739 98),(R u98 (R u82 Z2583 82) 98),Z3764⟩,⟨Z788,(R u98 Z1944 98),Z2782,Z3912⟩,⟨Z1039,Z2094,(R (R u125 (R (R Z3175 u93 93) u109 109) 125) u126 126),Z4023⟩⟩,⟨⟨⟨Z261,Z4159,Z261,Z261⟩,Z1381,Z2333,Z3577⟩,⟨Z516,Z1781,(R Z2643 u119 119),Z3828⟩,⟨(R u18 (R Z900 u2 2) 18),Z1991,Z2912,(R Z3933 u76 76)⟩,⟨(R u82 Z1107 82),(R u98 Z2157 98),(R u63 (R u62 Z3265 62) 63),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4108,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u96 (R u88 Z1223 88) 96),(R Z2218 u111 111),Z3353⟩,⟨(R u79 Z331 79),(R Z1444 u76 76),(R u63 Z2399 63),Z3680⟩,⟨Z589,(R u98 Z1840 98),Z2696,Z3864⟩,⟨Z941,Z2031,(R u62 Z2966 62),Z3958⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4126 u109 109),(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1282 u93 93),Z2240,Z3456⟩,⟨(R u88 Z382 88),(R u96 Z1540 96),Z2511,Z3733⟩,⟨Z707,(R u34 Z1906 34),(R u125 Z2746 125),(R Z3895 u76 76)⟩,⟨(R u82 Z998 82),Z2063,(R Z3092 u59 59),Z4005⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4144,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1331 82),Z2280,Z3536⟩,⟨(R u65 Z449 65),Z1746,Z2598,Z3774⟩,⟨(R (R Z801 u15 15) u32 32),Z1955,(R Z2805 u126 126),Z3916⟩,⟨Z1065,(R (R Z2116 u97 97) u109 109),(R u62 Z3191 62),Z4027⟩⟩,⟨⟨⟨Z277,Z4165,Z277,Z277⟩,(R (R Z1393 u95 95) u123 123),(R u62 Z2341 62),Z3586⟩,⟨Z528,Z1792,Z2647,Z3832⟩,⟨(R u82 Z906 82),(R (R Z2008 u111 111) u119 119),(R (R Z2933 u59 59) u61 61),(R Z3937 u76 76)⟩,⟨(R u82 Z1119 82),Z2166,(R u63 Z3270 63),Z4047⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4112,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u96 (R u88 Z1228 88) 96),Z2223,Z3392⟩,⟨(R u79 Z340 79),(R u29 Z1464 29),Z2453,Z3686⟩,⟨Z625,Z1860,Z2706,Z3874⟩,⟨Z960,Z2042,(R u62 Z2972 62),Z3983⟩⟩,⟨⟨⟨Z150,(R Z4130 u109 109),Z150,Z150⟩,(R u18 Z1293 18),Z2249,Z3488⟩,⟨Z406,(R u34 (R u1 Z1663 1) 34),(R Z2537 u97 97),Z3739⟩,⟨(R Z721 u80 80),(R u34 Z1917 34),Z2756,Z3901⟩,⟨(R u88 (R u82 Z1009 82) 88),Z2076,Z3111,Z4009⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4148,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1343,(R Z2297 u61 61),Z3542⟩,⟨Z471,Z1763,(R (R Z2619 u55 55) u59 59),Z3799⟩,⟨(R u18 (R u1 Z838 1) 18),Z1965,(R Z2880 u55 55),(R Z3922 u76 76)⟩,⟨Z1076,(R u34 Z2125 34),(R u62 Z3196 62),Z4031⟩⟩,⟨⟨(R Z294 u66 66),Z1402,(R u62 Z2349 62),Z3594⟩,⟨(R u79 Z551 79),Z1799,Z2656,Z3840⟩,⟨(R u82 Z912 82),Z2013,(R u125 Z2943 125),Z3943⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),Z2177,Z3319,(R Z4083 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4117,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u29 Z1242 29),Z2228,Z3422⟩,⟨(R u79 Z344 79),(R (R (R u29 Z1473 29) u31 31) u61 61),Z2460,Z3706⟩,⟨(R u29 Z638 29),Z1875,(R (R Z2722 u55 55) u61 61),Z3879⟩,⟨Z964,Z2047,Z2994,Z3995⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4135,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R u18 Z1306 18),Z2255,Z3496⟩,⟨(R u1 Z426 1),(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2557 18) 34),Z3760⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u98 Z1937 98),(R u62 Z2767 62),(R Z3908 u109 109)⟩,⟨Z1027,Z2086,(R (R Z3119 u123 123) u128 128),Z4014⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4154,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1366 u31 31) u59 59),Z2329,Z3569⟩,⟨(R (R Z507 u66 66) u76 76),Z1777,Z2630,Z3816⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1983 u55 55),(R u88 Z2898 88),(R Z3929 u76 76)⟩,⟨(R u18 Z1093 18),(R u98 Z2145 98),(R u62 (R Z3200 u61 61) 62),Z4039⟩⟩,⟨⟨Z304,Z1414,(R (R Z2378 u109 109) u126 126),Z3620⟩,⟨(R u79 Z557 79),(R u34 Z1810 34),Z2671,Z3849⟩,⟨Z922,Z2017,Z2947,Z3950⟩,⟨(R u88 Z1158 88),(R Z2193 u59 59),Z3331,Z4095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4105,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u96 (R u88 Z1216 88) 96),Z2205,Z3341⟩,⟨Z319,(R u96 Z1427 96),(R u63 Z2390 63),Z3649⟩,⟨Z572,(R u98 Z1836 98),Z2690,Z3861⟩,⟨Z936,Z2027,Z2958,Z3955⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4122,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1264,Z2235,Z3439⟩,⟨Z357,(R u62 Z1519 62),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3722⟩,⟨Z674,(R (R Z1900 u97 97) u109 109),(R u125 Z2743 125),Z3884⟩,⟨(R u18 Z974 18),Z2057,Z3071,Z4000⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4141,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1325 82),(R Z2273 u76 76),Z3525⟩,⟨(R u65 Z443 65),(R u98 Z1740 98),(R u98 (R u82 Z2586 82) 98),Z3765⟩,⟨Z790,(R u98 Z1948 98),Z2783,Z3913⟩,⟨(R u29 Z1043 29),Z2106,(R u62 Z3188 62),(R Z4024 u109 109)⟩⟩,⟨⟨⟨Z262,Z4160,Z262,Z262⟩,(R (R Z1389 u95 95) u123 123),(R u62 Z2335 62),Z3578⟩,⟨Z520,Z1789,(R Z2644 u123 123),Z3829⟩,⟨(R u82 Z901 82),Z1997,Z2920,(R Z3934 u76 76)⟩,⟨(R u88 (R u82 Z1113 82) 88),(R u98 Z2158 98),(R u63 (R u62 Z3266 62) 63),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4109,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u88 Z1224 88),(R (R Z2219 u111 111) u123 123),Z3368⟩,⟨Z333,(R u29 Z1452 29),Z2435,Z3682⟩,⟨Z590,Z1850,Z2697,Z3866⟩,⟨Z948,Z2039,Z2968,Z3959⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4127 u109 109),(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1286 u93 93),Z2241,Z3458⟩,⟨Z383,(R (R Z1551 u93 93) u126 126),Z2512,Z3735⟩,⟨(R Z718 u80 80),(R u34 Z1910 34),(R Z2749 u119 119),Z3896⟩,⟨(R u82 Z1000 82),Z2064,(R Z3093 u59 59),Z4006⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4145,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1332 82),Z2281,Z3538⟩,⟨(R u65 Z450 65),Z1751,Z2604,Z3787⟩,⟨Z830,Z1958,Z2859,(R Z3918 u76 76)⟩,⟨(R Z1070 u93 93),Z2117,(R u62 Z3192 62),Z4028⟩⟩,⟨⟨Z281,Z1394,(R u62 Z2343 62),Z3589⟩,⟨Z532,(R Z1794 u97 97),Z2652,Z3833⟩,⟨(R u82 Z907 82),(R (R Z2009 u111 111) u119 119),(R (R Z2934 u59 59) u61 61),(R Z3938 u76 76)⟩,⟨Z1129,Z2170,(R u63 Z3272 63),Z4048⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4114 u109 109),Z88,Z88⟩,(R u88 Z1231 88),Z2224,Z3412⟩,⟨(R u79 Z341 79),(R (R (R u29 Z1469 29) u31 31) u61 61),Z2456,Z3688⟩,⟨Z627,Z1866,Z2707,Z3875⟩,⟨Z961,Z2043,(R u62 Z2977 62),Z3984⟩⟩,⟨⟨⟨Z158,(R Z4131 u109 109),Z158,Z158⟩,(R u18 Z1297 18),Z2250,Z3489⟩,⟨(R u1 Z421 1),(R u34 (R u1 Z1666 1) 34),(R Z2538 u97 97),Z3741⟩,⟨(R Z723 u80 80),(R u34 Z1922 34),Z2757,Z3904⟩,⟨(R u82 Z1011 82),Z2077,Z3113,Z4010⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4149,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1349,(R Z2299 u61 61),Z3543⟩,⟨Z472,Z1764,(R (R Z2620 u55 55) u59 59),Z3803⟩,⟨(R u18 (R u1 Z840 1) 18),Z1971,(R (R Z2881 u24 24) u55 55),(R Z3923 u76 76)⟩,⟨(R u18 Z1081 18),(R u34 Z2128 34),(R u62 Z3197 62),Z4032⟩⟩,⟨⟨(R Z296 u66 66),Z1403,Z2368,Z3595⟩,⟨Z554,(R u34 Z1800 34),Z2664,Z3842⟩,⟨(R u82 Z914 82),Z2014,(R u125 Z2944 125),Z3944⟩,⟨(R (R (R Z1153 u24 24) u31 31) u55 55),Z2179,Z3325,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4118,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u29 Z1247 29),Z2229,Z3432⟩,⟨Z345,Z1500,Z2472,Z3716⟩,⟨(R u79 Z645 79),Z1877,(R (R Z2724 u55 55) u61 61),Z3880⟩,⟨Z966,Z2051,Z2995,Z3996⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),Z4136,(R (R Z193 u66 66) u76 76),(R (R Z193 u66 66) u76 76)⟩,Z1311,Z2257,Z3498⟩,⟨(R u65 Z434 65),(R u98 Z1735 98),(R u34 (R u18 Z2560 18) 34),Z3761⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u98 Z1938 98),(R u62 Z2768 62),Z3909⟩,⟨(R u29 Z1032 29),Z2088,(R (R Z3120 u123 123) u128 128),Z4017⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4155,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1367 u31 31) u59 59),Z2330,Z3572⟩,⟨(R (R Z509 u66 66) u76 76),Z1778,Z2636,Z3823⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1984 u55 55),(R u88 Z2901 88),(R (R Z3930 u76 76) u109 109)⟩,⟨(R u18 Z1094 18),(R u98 Z2148 98),(R u62 (R Z3201 u61 61) 62),(R Z4040 u109 109)⟩⟩,⟨⟨Z306,(R Z1415 u32 32),(R (R Z2379 u109 109) u126 126),Z3632⟩,⟨Z558,(R u98 Z1826 98),Z2678,Z3854⟩,⟨Z924,Z2019,Z2948,(R Z3951 u109 109)⟩,⟨(R u88 Z1161 88),(R Z2195 u59 59),Z3333,Z4097⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
