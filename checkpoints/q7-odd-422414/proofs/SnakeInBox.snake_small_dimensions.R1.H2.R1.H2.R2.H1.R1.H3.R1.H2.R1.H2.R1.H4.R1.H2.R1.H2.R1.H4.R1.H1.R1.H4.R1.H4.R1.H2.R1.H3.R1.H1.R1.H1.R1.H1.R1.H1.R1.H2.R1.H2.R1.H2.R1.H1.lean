import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2443204 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1425509) (lf 90119) (lf 90119)) (lf 1876137) (lf 7315628109) (lf 13724918087123332661300)) (node (node (lf 43432789794827) (lf 16108003440) (lf 43432789794827) (lf 43432789794827)) (lf 11745452175) (lf 6241820755) (lf 3260709)) (node (lf 100615985504407) (lf 101167352135846) (lf 123709890863261) (lf 3211625)) (node (lf 8117414155484147122316) (lf 8657444897) (lf 1630362445917470794) (lf 15369175064))) (node (node (node (lf 9597689991) (lf 131953610063926) (lf 9597689991) (lf 9597689991)) (lf 127005875364007) (lf 52232104534087) (lf 16712114361)) (node (lf 113810124955783) (lf 1466419) (lf 1843413) (lf 3522871)) (node (lf 84122774184073) (lf 136901614297269) (lf 12987084341976450596896) (lf 3539315)) (node (lf 87971601760398) (lf 125358554317000) (lf 16175177963) (lf 126454307012636))) (node (node (node (lf 92919001391241) (lf 16107044931) (lf 92919001391241) (lf 92919001391241)) (lf 12416524425) (lf 62127843434513) (lf 8657969249)) (node (lf 3422773267) (lf 133603213631667) (lf 52233044189259) (lf 3195205)) (node (lf 50031738740763) (lf 1414163272302936090) (lf 958565) (lf 3441023)) (node (lf 2214830097) (lf 7047094345) (lf 1695919) (lf 128653464518686))) (node (node (node (lf 11476885643) (lf 128657491050586) (lf 11476885643) (lf 11476885643)) (lf 8633913990596238000266) (lf 132505178546321) (lf 3244303)) (node (lf 99516339658901) (lf 12148170901) (lf 53332555817045) (lf 3490139)) (node (lf 120409073868939) (lf 33539064438813) (lf 62129454243913) (lf 128652524994576)) (node (lf 725166411895472272) (lf 120410416455883) (lf 1666395641519816754) (lf 15435874339)))) (node (node (node (node (lf 1335431) (lf 16107552880) (lf 1335431) (lf 1335431)) (lf 1026919682631073954) (lf 13758980237) (lf 16443662517)) (node (node (lf 96216999387275) (lf 16644874360) (lf 96216999387275) (lf 96216999387275)) (lf 3288702993) (lf 1745107) (lf 3211559)) (node (lf 12282175639) (lf 1515577) (lf 8265136760400524181660) (lf 3457387)) (node (lf 10551681742394114621454) (lf 1441222253261226016) (lf 15906726115) (lf 133051108442136))) (node (node (node (lf 10134610055) (lf 119859250413626) (lf 10134610055) (lf 10134610055)) (lf 3288670247) (lf 12322848423038629232654) (lf 16443482301)) (node (lf 44533509398543) (lf 63225878454323) (lf 2040033) (lf 3506491)) (node (lf 12416458905) (lf 833265998702641304) (lf 123709823778976) (lf 3252619)) (node (lf 18144022470673) (lf 12027628456416746422278) (lf 16175177933) (lf 136349911810076))) (node (node (node (lf 1138699) (lf 123159127523406) (lf 1138699) (lf 1138699)) (lf 1400875) (lf 62128917192721) (lf 3187075)) (node (lf 14161191059) (lf 8929043885775664726162) (lf 50033349713947) (lf 3342661)) (node (lf 120407194837147) (lf 103916399583387) (lf 2007269) (lf 83572547584016)) (node (lf 6509830169) (lf 1712329) (lf 62129722695729) (lf 1425443))) (node (node (node (lf 15944059559947) (lf 15033213024) (lf 15944059559947) (lf 15944059559947)) (lf 4094042157) (lf 63228026200147) (lf 3522841)) (node (lf 17044108140563) (lf 12685058197) (lf 53332555702301) (lf 3375457)) (node (lf 8043618172539944263818) (lf 103916399665309) (lf 66528037642281) (lf 85772107743256)) (node (lf 352291) (lf 129206375243915) (lf 134706483585203) (lf 16107044899)))) (node (node (node (node (lf 89070240874630) (lf 12214362166) (lf 89070240874630) (lf 89070240874630)) (lf 10846928731713944436742) (lf 15906611405) (lf 9150688575524852891828)) (node (node (lf 113809185431687) (lf 136354877866086) (lf 113809185431687) (lf 113809185431687)) (lf 7583703057) (lf 2007253) (lf 3211569)) (node (lf 100615985488007) (lf 8120639543) (lf 6376087631) (lf 3285391)) (node (lf 88521357615255) (lf 811075) (lf 15772442795) (lf 10940022812))) (node (node (node (lf 13355901063) (lf 126456320278586) (lf 13355901063) (lf 13355901063)) (lf 7046832169) (lf 936862535504150670) (lf 15839494332)) (node (lf 7674638247921714299016) (lf 92487031301390908245950482) (lf 2039961) (lf 3375425)) (node (lf 50029859676187) (lf 1531963) (lf 106994141352965631956762658) (lf 3473785)) (node (lf 2214846489) (lf 13490512007) (lf 1974503) (lf 100066161770526))) (node (node (node (lf 2885902347) (lf 128656685744206) (lf 2885902347) (lf 2885902347)) (lf 10994736873683535806474) (lf 123709085573321) (lf 3293443)) (node (lf 12013756563) (lf 4094074931) (lf 12765570287405265141786) (lf 3457359)) (node (lf 120407060603019) (lf 103366643761306) (lf 1612345848116297766) (lf 11678122000)) (node (lf 123705863954589) (lf 1646729) (lf 13577380161132188991536) (lf 12482723875))) (node (node (node (lf 95118293049483) (lf 131956428636256) (lf 95118293049483) (lf 95118293049483)) (lf 12684992683) (lf 14698586323) (lf 3408159)) (node (lf 30238247673863) (lf 31339772796951) (lf 15101305051) (lf 3514795)) (node (lf 51131384569877) (lf 12685107357) (lf 136904835915945) (lf 11678187544)) (node (lf 1400995) (lf 1053955576194228362) (lf 134156727763122) (lf 16643981347)))) (node (node (node (node (lf 2617368583) (lf 12214640694) (lf 2617368583) (lf 2617368583)) (lf 100616656707719) (lf 1695823) (lf 1693423836756607032)) (node (node (lf 96217938911371) (lf 133057014022256) (lf 96217938911371) (lf 96217938911371)) (lf 132503030849705) (lf 1728711) (lf 3391797)) (node (lf 6715326495144419672198) (lf 8120639541) (lf 53332555735073) (lf 3482023)) (node (lf 720663361889681550) (lf 1876169) (lf 62129722712141) (lf 113260167282716))) (node (node (node (lf 40133852274697) (lf 136351925076026) (lf 40133852274697) (lf 40133852274697)) (lf 11342766217) (lf 53331750412361) (lf 25636634718)) (node (lf 1812111379) (lf 133602945179827) (lf 15101141145) (lf 3506497)) (node (lf 32437673615379) (lf 32439015923739) (lf 1089999767986790562) (lf 3416479)) (node (lf 6509830175) (lf 1035941177416278150) (lf 1925327) (lf 123155906297886))) (node (node (node (lf 13624254603) (lf 123159932829786) (lf 13624254603) (lf 13624254603)) (lf 102816082649227) (lf 123709085556881) (lf 3482023)) (node (lf 46732801122323) (lf 7852236853) (lf 120960977617050) (lf 3293523)) (node (lf 102815008776331) (lf 4094124085) (lf 15504007335) (lf 119856431841296)) (node (lf 88521223381137) (lf 58829174317131) (lf 1990771) (lf 14630469667))) (node (node (node (lf 1171471) (lf 15436914790) (lf 1171471) (lf 1171471)) (lf 15906349229) (lf 16309182611) (lf 3522847)) (node (lf 87421443301523) (lf 1396146674501730326) (lf 14832853149) (lf 3342691)) (node (lf 6936696433977169445004) (lf 4094107697) (lf 9150634525732254580904) (lf 113259898847256)) (node (lf 1384611) (lf 6241755211) (lf 66528306159701) (lf 1425475))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 1876142) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1482925) (lf 14027432139) (lf 16712114419)) (node (node (lf 43432789794823) (lf 16241279077) (lf 43432789794823) (lf 43432789794823)) (lf 11745419407) (lf 7852433491) (lf 3309861)) (node (lf 10671562903) (lf 101167352135830) (lf 15101304989) (lf 3342697)) (node (lf 8117414157133615890572) (lf 1441222253529727024) (lf 1630362445917470762) (lf 126454038577176))) (node (node (node (lf 10134560903) (lf 133053121708086) (lf 10134560903) (lf 10134560903)) (lf 127005875298439) (lf 43435743043599) (lf 16712016057)) (node (lf 113811198697607) (lf 32439284441139) (lf 2040021) (lf 3359035)) (node (lf 10268893333) (lf 101717107875993) (lf 15101305041) (lf 3277173)) (node (lf 87421510402190) (lf 1630279) (lf 132507057873101) (lf 128653330300956))) (node (node (node (lf 110511187435657) (lf 16241279043) (lf 110511187435657) (lf 110511187435657)) (lf 15637881001) (lf 62128917192781) (lf 1056881)) (node (lf 5570453523) (lf 133602945163411) (lf 51133398278219) (lf 3227973)) (node (lf 87421711769747) (lf 1414162721943142426) (lf 1876195) (lf 3473791)) (node (lf 6509830173) (lf 5436416009) (lf 1080992568866095278) (lf 131951999451166))) (node (node (node (lf 13624369291) (lf 131956025983066) (lf 13624369291) (lf 13624369291)) (lf 3288703019) (lf 132506252353681) (lf 3211543)) (node (lf 117108525703317) (lf 16443154611) (lf 53332555817037) (lf 3539291)) (node (lf 6862900449933387776138) (lf 4094074909) (lf 66527500755017) (lf 131951059927056)) (node (lf 1008894837821505688) (lf 113813212455051) (lf 1666395641519685682) (lf 15436374118)))) (node (node (node (node (lf 1204363) (lf 16241770610) (lf 1204363) (lf 1204363)) (lf 1368103) (lf 14832771277) (lf 16712114389)) (node (node (lf 113809185431691) (lf 128658296356966) (lf 113809185431691) (lf 113809185431691)) (lf 7583703085) (lf 14832804051) (lf 3162411)) (node (lf 100615985488019) (lf 3825655861) (lf 6510338139) (lf 3178861)) (node (lf 10551960966121102983190) (lf 581699) (lf 15906726091) (lf 136349643374616))) (node (node (node (lf 11208351879) (lf 123157785346106) (lf 11208351879) (lf 11208351879)) (lf 3825541159) (lf 113813078204559) (lf 16376496348)) (node (lf 44533509398541) (lf 32439284424723) (lf 1843353) (lf 3522875)) (node (lf 6789122479188201341064) (lf 1116994424628740248) (lf 1859683) (lf 3375481)) (node (lf 2214846493) (lf 12027736542807803314182) (lf 15906480301) (lf 10603487262))) (node (node (node (lf 1812062219) (lf 13825253454) (lf 1812062219) (lf 1812062219)) (lf 58827831877675) (lf 101553901283135817486237712) (lf 3195139)) (node (lf 10403111059) (lf 8929061900174174208146) (lf 12765570287955625001034) (lf 3211591)) (node (lf 102814874558611) (lf 102816351084699) (lf 1892455) (lf 85771570872336)) (node (lf 6509830161) (lf 15638077641) (lf 62129722499121) (lf 1425571))) (node (node (node (lf 24740957921293) (lf 15369764960) (lf 24740957921293) (lf 24740957921293)) (lf 7315267629) (lf 63228026183699) (lf 3375389)) (node (lf 30238247673875) (lf 16443220149) (lf 12839352759550854397980) (lf 3440993)) (node (lf 8043618171440365453450) (lf 12685107381) (lf 108807456308923179341512744) (lf 86871619387416)) (node (lf 417827) (lf 129207314800843) (lf 133605898215603) (lf 16107462768)))) (node (node (node (node (lf 1105927) (lf 113261912113206) (lf 1105927) (lf 1105927)) (lf 10847144904496058220550) (lf 14832738445) (lf 2039929)) (node (node (lf 96217938927759) (lf 131957099724906) (lf 96217938927759) (lf 96217938927759)) (lf 11216124826914660876304) (lf 1745045) (lf 3162419)) (node (lf 10671546503) (lf 66524279136297) (lf 6376087583) (lf 3375473)) (node (lf 88521357615247) (lf 11953940565911115726914) (lf 129207851638955) (lf 11678220316))) (node (node (node (lf 13356032135) (lf 128655343566906) (lf 13356032135) (lf 13356032135)) (lf 7046897705) (lf 1712209) (lf 134156258083004)) (node (lf 7674638256168252850316) (lf 92487031319405306755432466) (lf 16711950549) (lf 3408193)) (node (lf 50029725442067) (lf 33539064487979) (lf 133606435250403) (lf 3539321)) (node (lf 53328528793625) (lf 15503843527) (lf 1974479) (lf 102265185058846))) (node (node (node (lf 5033385995) (lf 131955220676686) (lf 5033385995) (lf 5033385995)) (lf 102816082665643) (lf 132506252353743) (lf 3326211)) (node (lf 14161240211) (lf 7852171315) (lf 121510733439131) (lf 3490127)) (node (lf 120409073885339) (lf 846779546229620890) (lf 1612345848116068390) (lf 100065222246416)) (node (lf 88521357598865) (lf 15638012041) (lf 13577380161132188794928) (lf 12483584058))) (node (node (node (lf 112710479093899) (lf 133055940280416) (lf 112710479093899) (lf 112710479093899)) (lf 15906218155) (lf 16309199059) (lf 3440927)) (node (lf 30238650327059) (lf 30239992635415) (lf 123709890977949) (lf 3539297)) (node (lf 85837127663781805736280084) (lf 12685058205) (lf 136905372803241) (lf 100065759117336)) (node (lf 1466531) (lf 1053962173398212746) (lf 1099011914909499570) (lf 16644333688)))) (node (node (node (node (lf 4764852231) (lf 15369420854) (lf 4764852231) (lf 4764852231)) (lf 127005875314855) (lf 44535523139655) (lf 1693423836756508728)) (node (node (lf 113810124955787) (lf 136355548954736) (lf 113810124955787) (lf 113810124955787)) (lf 132503030833297) (lf 1728663) (lf 3359031)) (node (lf 1253401) (lf 8120639529) (lf 12987084341976450695248) (lf 3359091)) (node (lf 720663361889681550) (lf 1745101) (lf 62129722712109) (lf 119857237147676))) (node (node (node (lf 84122371432583) (lf 13825065027) (lf 84122371432583) (lf 84122371432583)) (lf 15637749927) (lf 62127843434569) (lf 8658034801)) (node (lf 1812127763) (lf 102816485367955) (lf 16711950489) (lf 3522881)) (node (lf 50029859659795) (lf 11584825526706189451290) (lf 827491) (lf 3359103)) (node (lf 18143888220177) (lf 1646665) (lf 1925295) (lf 10604027934))) (node (node (node (lf 10403045515) (lf 14630559834) (lf 10403045515) (lf 10403045515)) (lf 129205167055019) (lf 132505178579089) (lf 3514795)) (node (lf 29139004497941) (lf 93091568025198314593337364) (lf 120960977551514) (lf 3342675)) (node (lf 120407194820747) (lf 4094124077) (lf 1044962122311188646) (lf 123154966773776)) (node (lf 123705863938201) (lf 58829979639883) (lf 64329148555347) (lf 14631067738))) (node (node (node (lf 17043571204107) (lf 15704342629) (lf 17043571204107) (lf 17043571204107)) (lf 11879702699) (lf 133605361344659) (lf 3178789)) (node (lf 100615582834835) (lf 101717107957911) (lf 15101305045) (lf 3359079)) (node (lf 8117288054694580748428) (lf 4094107681) (lf 9150666052578913616040) (lf 119856968712216)) (node (lf 1482915) (lf 7315497035) (lf 66528306159669) (lf 13825851470))))) (node (node (node (node (node (lf 1138823) (lf 15436464230) (lf 1138823) (lf 1138823)) (lf 1876141) (lf 14832738507) (lf 136905641320629)) (node (node (lf 9961593089371192508422) (lf 16242221170) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 792729753094504590) (lf 7852499029) (lf 3326245)) (node (lf 100615582834823) (lf 101167352037526) (lf 14832803997) (lf 3359083)) (node (lf 1302559) (lf 1441222253529727008) (lf 1630362445917274154) (lf 128653061865496))) (node (node (node (lf 11208302727) (lf 136351656640566) (lf 11208302727) (lf 11208302727)) (lf 8486285992611741450374) (lf 12322848423588720623686) (lf 136905574121656)) (node (lf 113811198828687) (lf 63225610018867) (lf 1745049) (lf 3391803)) (node (lf 10268893321) (lf 136901614297257) (lf 15101304993) (lf 3309941)) (node (lf 1318945) (lf 56630151028807) (lf 15906726093) (lf 131951865233436))) (node (node (node (lf 900803498022609030) (lf 16643981379) (lf 900803498022609030) (lf 900803498022609030)) (lf 15637749897) (lf 62128917192777) (lf 1056865)) (node (lf 10134659219) (lf 133603213598867) (lf 51133398212635) (lf 3260741)) (node (lf 87421711769739) (lf 103916399648939) (lf 1908965) (lf 3506559)) (node (lf 2214797329) (lf 14027399367) (lf 1974385) (lf 133051511095326))) (node (node (node (lf 13624500363) (lf 133055537627226) (lf 13624500363) (lf 13624500363)) (lf 4094009387) (lf 8855446076609906966728) (lf 3424537)) (node (lf 954862087250813074) (lf 12685090997) (lf 53332555816989) (lf 3244381)) (node (lf 8043492070650799079562) (lf 4094009373) (lf 66527500754985) (lf 133050571571216)) (node (lf 1008894837687255184) (lf 129207314784459) (lf 1666395090623021106) (lf 15704342563)))) (node (node (node (node (lf 1335435) (lf 16644423800) (lf 1335435) (lf 1335435)) (lf 56628540153895) (lf 15906513101) (lf 16712114357)) (node (node (lf 87420906365063) (lf 131956831289446) (lf 87420906365063) (lf 87420906365063)) (lf 3288670225) (lf 16443416787) (lf 3244331)) (node (lf 10671546515) (lf 3825655849) (lf 6510338127) (lf 3244397)) (node (lf 10551960966121102983182) (lf 614467) (lf 130307900334283) (lf 86871887822876))) (node (node (node (lf 13355835527) (lf 12483076154) (lf 13355835527) (lf 13355835527)) (lf 3825606697) (lf 13893197967) (lf 16376496316)) (node (lf 6493974569610265067656) (lf 63225878470707) (lf 2040009) (lf 3277117)) (node (lf 1269787) (lf 1116994424628641944) (lf 63229100089443) (lf 3424633)) (node (lf 53328528793629) (lf 13893181639) (lf 8855504637150434525356) (lf 10940039198))) (node (node (node (lf 2885804043) (lf 15369617486) (lf 2885804043) (lf 2885804043)) (lf 58827831861259) (lf 123709085573325) (lf 3227907)) (node (lf 12013723795) (lf 1482805) (lf 12765570287955625000986) (lf 3293511)) (node (lf 120407060603027) (lf 103366643826858) (lf 57731273482311) (lf 86871082516496)) (node (lf 88521357631641) (lf 14027399305) (lf 62129454063665) (lf 12214255651))) (node (node (node (lf 86321394720907) (lf 126458870415456) (lf 86321394720907) (lf 86321394720907)) (lf 7315365933) (lf 12470404363979179180050) (lf 3391773)) (node (lf 17044108140551) (lf 1499191) (lf 123709890978005) (lf 3473761)) (node (lf 8043618172539877081226) (lf 103916399599773) (lf 108807751488355205353373736) (lf 10200834072)) (node (lf 811043) (lf 120410416439435) (lf 134156727894226) (lf 16241279011)))) (node (node (node (node (lf 1006706695) (lf 119858981978166) (lf 1006706695) (lf 1006706695)) (lf 100617059377319) (lf 15906480269) (lf 1693423836756607080)) (node (node (lf 113810124972175) (lf 133056611369066) (lf 113810124972175) (lf 113810124972175)) (lf 97318524526737) (lf 16443482325) (lf 3277107)) (node (lf 12282224791) (lf 66524279136281) (lf 6375989279) (lf 3441009)) (node (lf 88521357582479) (lf 1679561) (lf 1062978719843958954) (lf 100066027552796))) (node (node (node (lf 7305658333200028598407) (lf 131953878499386) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879653543) (lf 53331750412365) (lf 134156258083004)) (node (lf 7674638256168252833928) (lf 102816619602099) (lf 15101239449) (lf 3440961)) (node (lf 50029725442059) (lf 33539064487963) (lf 1053968771944571042) (lf 3187075)) (node (lf 2214846481) (lf 13893165191) (lf 1974447) (lf 113260301500446))) (node (node (node (lf 9597722763) (lf 133054732320846) (lf 9597722763) (lf 9597722763)) (lf 102815948431499) (lf 123709085573265) (lf 3350935)) (node (lf 14161436819) (lf 7852204085) (lf 120410684874907) (lf 3244369)) (node (lf 102815008776339) (lf 102816283967642) (lf 1612345298024710182) (lf 102264245534736)) (node (lf 123705863954585) (lf 1663051) (lf 13577380161131920359472) (lf 13825064995))) (node (node (node (lf 95118293082253) (lf 136354475212896) (lf 95118293082253) (lf 95118293082253)) (lf 12685025453) (lf 16309248211) (lf 3473695)) (node (lf 30238650327047) (lf 1396146674501828646) (lf 14832853205) (lf 3162467)) (node (lf 85837127663781805736280076) (lf 12684992669) (lf 9150666052579048063176) (lf 102264782405656)) (node (lf 1859747) (lf 1679437) (lf 133605831098546) (lf 12215238710)))) (node (node (node (node (lf 2617434119) (lf 126456051843126) (lf 2617434119) (lf 2617434119)) (lf 127004935774343) (lf 44535523139599) (lf 13872528070710125199416)) (node (node (lf 113811198697611) (lf 136355683172466) (lf 113811198697611) (lf 113811198697611)) (lf 132503030800529) (lf 1630359) (lf 3408183)) (node (lf 10330428900450345598996) (lf 8120639513) (lf 12987084341976450695200) (lf 3391859)) (node (lf 87971601793174) (lf 1876173) (lf 13429720636300764741676) (lf 123155772080156))) (node (node (node (lf 92918464454791) (lf 15435874371) (lf 92918464454791) (lf 92918464454791)) (lf 12416589993) (lf 62128917192783) (lf 8658034785)) (node (lf 3422740499) (lf 133603213615283) (lf 1117015867118911640) (lf 3547567)) (node (lf 32437673615371) (lf 1414163272303001642) (lf 860261) (lf 3383707)) (node (lf 2214830105) (lf 5436416071) (lf 1892559) (lf 15369224222))) (node (node (node (lf 11476787339) (lf 15369715802) (lf 11476787339) (lf 11476787339)) (lf 6862972516324592599178) (lf 132506252353737) (lf 3547567)) (node (lf 46731190542357) (lf 12416622771) (lf 120410617757850) (lf 3359067)) (node (lf 120409073901723) (lf 4094124061) (lf 1908841) (lf 15369109520)) (node (lf 123705863938193) (lf 50033081278475) (lf 64329148424243) (lf 15033172003))) (node (node (node (lf 17043571204103) (lf 15705350250) (lf 17043571204103) (lf 17043571204103)) (lf 11879702695) (lf 1089990970819895442) (lf 3195173)) (node (lf 10268893331) (lf 101717107859607) (lf 123709890928797) (lf 3424615)) (node (lf 8117414157133615939732) (lf 4094042145) (lf 1925227) (lf 123155503644696)) (node (lf 1417385) (lf 6241787981) (lf 66528305913909) (lf 14631157850))))) (node (node (node (node (node (lf 1204359) (lf 15704899690) (lf 1204359) (lf 1204359)) (lf 1876149) (lf 15906480331) (lf 16443662549)) (node (node (lf 87420906365067) (lf 16643981413) (lf 87420906365067) (lf 87420906365067)) (lf 1450033) (lf 6241820693) (lf 3162407)) (node (lf 10268893319) (lf 100617260679318) (lf 14832738461) (lf 3391851)) (node (lf 17044242358287) (lf 1441222253529661472) (lf 1630361895557480490) (lf 131951596797976))) (node (node (node (lf 13355786375) (lf 113262180548666) (lf 13355786375) (lf 13355786375)) (lf 1384489) (lf 12322848423588720623630) (lf 16443613373)) (node (lf 7600842263877932630150) (lf 32439150206995) (lf 1843401) (lf 3440955)) (node (lf 10268876937) (lf 136901614297241) (lf 15101206689) (lf 3342709)) (node (lf 18144022470681) (lf 56630151012359) (lf 15906726061) (lf 133051376877596))) (node (node (node (lf 900812294652502150) (lf 119860592590926) (lf 900812294652502150) (lf 900812294652502150)) (lf 8560118009301034123400) (lf 53331750363153) (lf 3162371)) (node (lf 10403094675) (lf 6863008549520194945170) (lf 52232909840411) (lf 3293509)) (node (lf 102815008792731) (lf 103916399648923) (lf 1941733) (lf 3539327)) (node (lf 53328528744465) (lf 1646791) (lf 62129722695761) (lf 136350046027806))) (node (node (node (lf 7453250302387237781643) (lf 136354072559706) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7315234859) (lf 1728595) (lf 3490073)) (node (lf 1237015) (lf 16443187381) (lf 53332555767837) (lf 3318163)) (node (lf 8043618172539944263826) (lf 11658617006051033448476) (lf 66528037642313) (lf 136349106503696)) (node (lf 319523) (lf 120410282221707) (lf 134706483716307) (lf 15704809578)))) (node (node (node (node (lf 1335443) (lf 102266795671606) (lf 1335443) (lf 1335443)) (lf 56628540137479) (lf 14027432077) (lf 16443416757)) (node (node (lf 96216999387271) (lf 133056342933606) (lf 96216999387271) (lf 96216999387271)) (lf 7583703081) (lf 1810645) (lf 3309867)) (node (lf 12282159251) (lf 3825655833) (lf 6510338079) (lf 3342701)) (node (lf 10551960966121102950414) (lf 680003) (lf 130307900137643) (lf 10469269532))) (node (node (node (lf 11208417415) (lf 15369453626) (lf 11208417415) (lf 11208417415)) (lf 3288670217) (lf 13893165199) (lf 16376365244)) (node (lf 7674566190327676371080) (lf 63225878437907) (lf 1646745) (lf 3350935)) (node (lf 32437673631771) (lf 1116994424494424216) (lf 106993846205060452603936802) (lf 3449251)) (node (lf 18144022437905) (lf 15503794375) (lf 1974507) (lf 11678236702))) (node (node (node (lf 5033287691) (lf 126457662455886) (lf 5033287691) (lf 5033287691)) (lf 10994520700901422022666) (lf 114912858316945) (lf 3285391)) (node (lf 14161207443) (lf 3825639475) (lf 12765570287955624935450) (lf 3359055)) (node (lf 102814874558603) (lf 103366643826842) (lf 1612345848116297798) (lf 10939924496)) (node (lf 88521357631633) (lf 1908937) (lf 13577380161132188991568) (lf 12215148598))) (node (node (node (lf 95117487743115) (lf 128657893703776) (lf 95117487743115) (lf 95117487743115)) (lf 11879686315) (lf 12470512450370236071954) (lf 3359007)) (node (lf 30238650343447) (lf 31339772796967) (lf 123709890977997) (lf 3490145)) (node (lf 1286173) (lf 12685107373) (lf 136905372803303) (lf 10939990040)) (node (lf 1368227) (lf 129207314768011) (lf 134156727894194) (lf 16241680498)))) (node (node (node (node (lf 1543626759) (lf 123157516910646) (lf 1543626759) (lf 1543626759)) (lf 96218610196615) (lf 8707854109071898132620) (lf 13872528070710125199416)) (node (node (lf 113811198713999) (lf 136355146301546) (lf 113811198713999) (lf 113811198713999)) (lf 97318524493969) (lf 16443416725) (lf 3309875)) (node (lf 12282159239) (lf 3825639449) (lf 1843297) (lf 3457393)) (node (lf 87421577519247) (lf 1745097) (lf 1941613) (lf 102265050841116))) (node (node (node (lf 13745036271623) (lf 133053390143546) (lf 13745036271623) (lf 13745036271623)) (lf 12416524455) (lf 62127843434573) (lf 1056863)) (node (lf 1204243) (lf 100617462112403) (lf 16711950537) (lf 3473729)) (node (lf 50031738724379) (lf 33539064422427) (lf 1089997568963535010) (lf 3219847)) (node (lf 53328528793617) (lf 15503777927) (lf 1925351) (lf 119857371365406))) (node (node (node (lf 10403029131) (lf 136353267253326) (lf 10403029131) (lf 10403029131)) (lf 129205167038635) (lf 132506252353741) (lf 3449251)) (node (lf 15944596496403) (lf 4094074901) (lf 120960977617098) (lf 3162451)) (node (lf 120407194820755) (lf 1548349) (lf 15504007367) (lf 113259361976336)) (node (lf 123705863954577) (lf 50033081294923) (lf 1085497268139327664) (lf 13825761358))) (node (node (node (lf 112710479126669) (lf 15435874405) (lf 112710479126669) (lf 112710479126669)) (lf 15906250925) (lf 14698569875) (lf 3490079)) (node (lf 10256632912558071889926) (lf 1396146674501828630) (lf 14832853197) (lf 3309923)) (node (lf 103914654638235) (lf 851282596235411612) (lf 8855486620552901755048) (lf 10201096216)) (node (lf 10773348927599370633250) (lf 5436448843) (lf 2007157) (lf 12483674170)))) (node (node (node (node (lf 4765048839) (lf 128655075131446) (lf 4765048839) (lf 4765048839)) (lf 100617059360903) (lf 44535523106831) (lf 16712114409)) (node (lf 96217938911367) (lf 797232803100295312) (lf 14094483606) (lf 3424567)) (node (lf 10330428900450345598984) (lf 101717107974297) (lf 106390194929471084095471648) (lf 3424627)) (node (lf 87971601793166) (lf 1876181) (lf 13429734148748914294828) (lf 10469810204))) (node (node (node (lf 110510650499207) (lf 15704342595) (lf 110510650499207) (lf 110510650499207)) (lf 15637815465) (lf 53331750412305) (lf 1056889)) (node (lf 5570224147) (lf 102816619585683) (lf 1794139) (lf 3178821)) (node (lf 50029859659787) (lf 1414163272303001626) (lf 893029) (lf 3408255)) (node (lf 53328528777241) (lf 7047028807) (lf 1892527) (lf 126454441230366))) (node (node (node (lf 13624270987) (lf 126458467762266) (lf 13624270987) (lf 13624270987)) (lf 8633859947400709554314) (lf 123709085524113) (lf 3383707)) (node (lf 86321931657363) (lf 12685058227) (lf 1810525) (lf 3391835)) (node (lf 120409073868947) (lf 33539064504349) (lf 66528037642343) (lf 126453501706256)) (node (lf 123705863905425) (lf 58829174300683) (lf 1666395641519816786) (lf 15033720928))) (node (node (node (lf 43432789811215) (lf 16107044965) (lf 43432789811215) (lf 43432789811215)) (lf 11745452199) (lf 1744981) (lf 3227941)) (node (lf 87421443301511) (lf 100617327796375) (lf 15101305037) (lf 3457383)) (node (lf 8117414157133615939724) (lf 3825606689) (lf 59930564976683) (lf 10201374744)) (node (lf 1482921) (lf 7315529805) (lf 13724904574675183108148) (lf 15033811040))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x109244fc2910ea1 0x153a450c43d0a1a 0x1542451c38b0722 0xe82452c1e703da) (w 0xa443b348a78792 0x1bee39e86fa9153 0x1ac4337c73d0cdd 0x21d2456c18b1157)) (q (w 0x1ac2457c86d0abe 0x5040c548b18e7a 0x20e428581b91167 0x1aea45ac8670f8e) (w 0x1cbc39646bb8cba 0x1c5245cc6b5116f 0xe2238ac72d0e5e 0x50441548bb8522))) (q (q (w 0x22fe25783a0917b 0x1baa460c66f0e55 0x1482396c72d0e5e 0x1852461c1b90a1e) (w 0x50441848c58abe 0x19bc37448c790be 0x197c39d86389193 0x232e39e86e88cbf)) (q (w 0x1ba4466c73d0e75 0x234629088cf8c72 0x1a0a351c73d0d45 0xe4c0fb86c70dce) (w 0x1bfe32c86fe91a7 0x8dc18148d58aaa 0x2336466872a91af 0xfac26b48d98c72)))) (q (q (q (w 0x236e184830287d7 0x229a46ec47509ad 0x3442fa48a78806 0x19e632e867891bf) (w 0x167433f87290e19 0x218c27287a48b3b 0x238e3a2863891c3 0x1e92472c6770cb6)) (q (w 0x5040c648e786ba 0x1d6a475c1b911d3 0x42476c1b9036a 0x682477c1f3058a) (w 0x1cd434948f183ae 0xac60fb82b10cf6 0xbd2349c1150345 0x9402348f38622))) (q (q (w 0x6cc077818e804b 0x23de16e82c691eb 0x23e613882730c59 0x17c247dc6a30d61) (w 0xdc41a748fd8c06 0x2406081819c91ff 0x1eba481c1030341 0x75448049059202)) (q (w 0x242637886ee920f 0x1c64368490b8d72 0x1b4a486c7430da3 0x195c34f46d38de2) (w 0x2446464851e921f 0x1ba436ec73d0db9 0x1a9639c86a49227 0x20aa48ac3711055))))) (q (q (q (q (w 0x191442c49178c8a 0x1f6e3ed80109233 0x423efc7df0021 0x1d0431c47d38fa6) (w 0x14a232bc6570e83 0x12d41d084ff089a 0x13ec1d0491b8972 0xf8426d491d89fe)) (q (w 0x129445f491f89ee 0x15241bb862c917f 0x248610282070a8e 0x59e0b4800b02cd) (w 0x1a6a0b4c44d0741 0x22e430c469b8e7a 0x249634d86b09247 0x249e2a385490c55))) (q (q (w 0x13c429484d7114e 0x24ae48786729253 0xc1a496c7cf0021 0x13dc1d0492f8442) (w 0x196e32d86769263 0x205c33bc31110e9 0xacc32786949267 0x1afc1c9464f8d02)) (q (w 0x151c2a4862c8d2b 0x7dc32a8684926b 0x1a1604c819e8cab 0x24de0aa80f90339) (w 0xd5249cc5490bdd 0x7cc183493b80ba 0x5543ed493d83de 0x68a49fc15d02b2)))) (q (q (q (w 0x250e0ac89418132 0x7da4a2c0a50345 0x180c2f7459d8b3a 0x25260ab819c928f) (w 0x1ba4367c73d0d9d 0x253639c86de9297 0x19d20c4c92b0311 0x190443a494f8da2)) (q (w 0x18fc43a49518c76 0x14543d749538c8a 0xfb426b49558ff6 0xe1c458873a92af) (w 0xd743d049598c72 0xd7441b495b9062 0x144c433495d8f4e 0x157c2a9495f8f8e))) (q (q (w 0x1f1c28a88568aa7 0x258e3e5801092c3 0x4249ec93d0021 0x14b43e047d78fae) (w 0x259e296886e92cb 0x25a63ce813110b1 0x25ae2a185490bd9 0x1e82112c1ef0449)) (q (w 0x25b641887bf025e 0x226a4b7c8e5031d 0x25464a888710c7a 0x25c62a285490c49) (w 0x1c124b9c6590e2d 0x7fc19549758e7a 0x1cbc38f432b865a 0x1c6a38fc6a7065b)))))) (q (q (q (q (q (w 0x7340ce471b8e7a 0x1c124bbc1030e7b 0xa7a382c3851162 0x28400848b1847a) (w 0x25ee0a1819c92f3 0x424bec72b0c35 0xd3a4bfc113021a 0xe124c0c2dd05ca)) (q (w 0x23ec19f49838d62 0x21624c3c385130b 0x191a4c4c8490a22 0xc33d898b8e6a) (w 0x17e430c498d83ee 0x1c7639c871c931f 0xa4c8c311112d 0x1f7a323c6490c8e))) (q (q (w 0x9bc130464982ae 0xc3c188878a84df 0x265618887f49327 0x265e439850d10a9) (w 0x266640b850d1025 0x266e43a850d10ad 0x211a4cec15d09b1 0x26264c4850b0a1a)) (q (w 0x1aaa4cfc2ad0685 0xc5430c465d8cba 0x7d42a185368d57 0x268605081a08a6f) (w 0x268e15683551055 0x186a4d2c3110711 0x196435b49a78abe 0x143428787b48cb3)))) (q (q (q (w 0x212428a87b89353 0x17dc31549a99352 0x18dc1ae89869357 0x196632c8716930f) (w 0x18ba38bc5d30712 0x26be2fb89ad86ae 0x1ec24d8c2ad130d 0x24c24d9c8170a1e)) (q (w 0x24c626b84f589ea 0x55c26e80cf0339 0x26de2488610936b 0x26e61c2892505ed) (w 0xc54077818905ed 0x177c2cb89aa8313 0x1ffc28787ae9377 0x1c2638c8708937b))) (q (q (w 0x18c431582eb0c21 0x26fe156833e8e33 0x1f5a383c7390e0d 0x25e24e0c7df0a1a) (w 0x1f3e3e789990136 0x213a4bcc4950c61 0x1b5a4e1c86d0a1a 0x2944b146d78e6a)) (q (w 0x18dc45d49c58142 0x271e44f88089177 0x68a4e4c637134d 0x12841d049cb805e) (w 0x273e24f83ad139b 0x1bf24e8c47509b9 0x235c11246fd8e5e 0x274e27783a091af))))) (q (q (q (q (w 0x27560178033093d 0xf244ebc48f0741 0x55c0d149d98816 0x277624883a093b7) (w 0x277e24883d10741 0x278625084a70741 0x14a24f1c3b5093d 0x12dc1d049e583a2)) (q (w 0x27a60fe832e93cf 0x1602276c4ed13a5 0x1c242c249bb9376 0x5a622881688b0b) (w 0x42228c8d7060d 0x144442e476f8ede 0x262c35f49d3909a 0xdc35fc3930006))) (q (q (w 0x47c06e80d70072 0x14d201bc1bb023a 0x263201cc5bf0b76 0x219a06ec2a30556) (w 0x42151c8570a22 0x14443eb41f983f2 0x11741d042ab8fb6 0x262e043819e88bb)) (q (w 0x27ae40a85111025 0x27b63bc85110ef5 0xc024f7c2c1060d 0xb041aa49f18612) (w 0x27d614385d693e7 0x18c24fbc3c90a51 0x124431549f986ae 0x271c2d987fa93f7)))) (q (q (q (w 0x14d62a1853493fb 0x27fe428850d10dd 0x28063fd850d0ffd 0x280e27b83e509b5) (w 0x18ba4c2c985070d 0xf1c24f4a0589e2 0xbdc4928388940f 0x193e32781f6924b)) (q (w 0x282620584130161 0x137c0c588c90a39 0x11d44e884d7025a 0x137420284d89417) (w 0x3441a38162941b 0x284616085f4941f 0x19c2509c2b70605 0x233430c4a158e72))) (q (q (w 0x233c28e48cd8c72 0x28664a6873e942f 0x1afa50dc6390996 0x18aa1ebc3d707ba) (w 0x18c1f843dd84f2 0x184250ec4d909ae 0xe1250fc2e30bd2 0x18e2491c63f1246)) (q (w 0xce42f24a218c86 0x164c1aa43398b0e 0x1b7a2c9c15d09ba 0x12d41d046df942a) (w 0x12cc4f34a158972 0x117622b845c8967 0x279e1ed8131099d 0x288e17182eb0699))))))) (q (q (q (q (q (q (w 0x634464c8c90a41 0x62a512c07f087e 0x840234a27825e 0x127a010c0b50166) (w 0xc7430d43b38766 0x74c0d04a298ee2 0x28b616085ee9457 0x15862b084450b9d)) (q (w 0x1a7a517c2a10be1 0x66232bc2f70cae 0x10920ccc08703a6 0x28ba34fc5211296) (w 0x23940c5494b8bee 0x2326464818a945f 0x1e4a518c43d0b9d 0x6cc0df87af028a))) (q (q (w 0x28d621c85209467 0x28de290843d1011 0x18e251cc1b30ee1 0xdc43c9473f8e7e) (w 0x18bc51ec4e51477 0x29061918304947f 0x137c51f4a438432 0x1b263648392947f)) (q (w 0x17b2522c1090ee1 0x6722c4c4910b12 0x232c28d4a47834a 0x19743a3473b8e76) (w 0x292631c83431197 0x1a82525c1a5033d 0x72450b46a18d7a 0x293e46c88c4949b)))) (q (q (q (w 0x200c2c485a50741 0x169423983a08b13 0x1dc22c4c5891006 0x186c44f831d03be) (w 0x2946389872b0ba2 0x17fc36386e70e49 0x110c16a8a538726 0x15842e786150c36)) (q (w 0x157c32087130e56 0x29562af854e8ac3 0xe4a52bc0cf0605 0x1d1451046c38d86) (w 0x137c28d86ef0de2 0x142c2c486030c56 0x16e440487fb087a 0x2966301862a9443))) (q (q (w 0x3f451cca390f5d 0x296e3e5801112fe 0x1d1428b8a010c71 0x10f428d86ef0de2) (w 0x137c2dc87fb1402 0x28843fe83e509ae 0x202440183a10a2e 0x1bbc25487fe8ddf)) (q (w 0x1ffc48e8a588ddf 0x135a3a2c8030c82 0x15da510c3e509de 0x5042674a5d8476) (w 0x16243a286ee94bf 0x1b1c1c946ef9012 0x298629585ec8d8f 0x26aa531c4df0c55))))) (q (q (q (q (w 0x1cac28d88c509be 0x10f432f863b0dd2 0x1ffc28585b90ff6 0x1bbc406863b0b12) (w 0x1852532c8051012 0x16e43fd851111b2 0x299448e862b0bee 0x157c31d88030b12)) (q (w 0x201440486ef101a 0x23661f289308ddf 0xe8446c86ef0ff9 0x18e2377c5af1006) (w 0x234008473b8e76 0x5144bf81a10286 0x24143d787930ea2 0x6940dc81c30396))) (q (q (w 0x28ec3fb47cb8f96 0x1b8246cc1410262 0x58426e46e18de2 0x232e465863892ff) (w 0x28ee4028a4f1011 0x18aa532c4910ddd 0x162453286ef091e 0x232e465833e8ddf)) (q (w 0x29164ca831d1489 0x147a532c4fb0c55 0xa8419e48cf919e 0x18e450c84cc94cf) (w 0x24743154a19826e 0x1bbe2db86ee94d3 0x29ae0ce805b0341 0x18e2536c07f12dd)))) (q (q (q (w 0xc74491490d921a 0x29a42fb8a3a94df 0x16bc2c484a9101a 0x16e43fd87fd0a22) (w 0x1fc0c64a719006 0x29d651d880c94e7 0x1bbe377847514e1 0x1bbc3a2863b1019)) (q (w 0x1bbe2c485af1012 0x14d2012c2390049 0x7cc165423983ea 0x14d62a486108597) (w 0xb2229cc1f50a71 0x7c412e42c983e6 0x9860f8826084bb 0xb1a12fc1f104bd))) (q (q (w 0x151c2d642c783e6 0x15d62a285748b5b 0x15ea2bbc5450aed 0x15142bc457b8a8a) (w 0x18460f988f68af3 0x277a3a2c09b1389 0x15244db48f78a92 0x9be0f8826e936f)) (q (w 0x287a01cc1f50071 0x7a412849c58a92 0x231631d88c484a3 0x17fa2b5c53d0ad5) (w 0x191446145ff8a82 0xeae1c583aa9187 0x18022b6c53d0ad9 0x7ac15946018a82)))))) (q (q (q (q (q (w 0x8460f382108567 0x11b22cfc53f0b3d 0xe3c237446d871e 0x93e0f4824e871f) (w 0xea2109c1e70425 0x7b429843a98716 0x14be0f6852e88df 0x1aaa298c50f11e9)) (q (w 0x1f3c4d946ab8c7a 0x22ce28988b28f9f 0x23aa47ac1051485 0x7ac15848eb8a1e) (w 0xf5e1c683d68563 0x289234fc50d0d3d 0x143c46449b38a2a 0x194632880029193))) (q (q (w 0xa329c6530005 0x1934001464b8c96 0x193633d81f68007 0x7da33dc67d03ed) (w 0x1a040fb467d8cfe 0x7de34181f68cff 0xe4a16dc69905b5 0x1b141c946818d82)) (q (w 0x1a0e3a386388727 0x19b231cc7430c71 0x1ce416d466d8e72 0x1996397866485b7) (w 0x19a2333c6f10ccd 0x1cd437a46698d7a 0x1a1e39a86868d33 0x192a345c7350d15)))) (q (q (q (w 0x1cdc33d464b8e6e 0x1a0639b86808cf7 0x19f2001c7290005 0x1ca4361467d8e52) (w 0x19fe388867e8d7b 0x1b321c9c7110725 0x1b9c36c46c18dce 0x194637386508d87)) (q (w 0x194a362c6e70d8d 0x7bc00846538d5e 0x7ee0fd801083df 0x420fac1f50021) (w 0x7cc00841f183e2 0x1abe3d6801083e7 0x42363c7e30021 0x1fac00846cd8fde))) (q (q (w 0x1b9e3c880108db3 0x42378c7f30021 0x1d3c00846f58fce 0x2600482088023) (w 0x822006c00d0411 0xe44237400f801e 0x11be1c8852e8413 0x11ba104c53b0411)) (q (w 0x150c29c446f8a76 0xe62a180388a5f 0x26ca29cc48d1389 0x12ac5144711836e) (w 0x1bbe2db86ee8e53 0x1cbe37782390bd9 0x1cd640183a10c0e 0x1cd239bc3790c2d))))) (q (q (q (q (w 0x1cd640183a108e6 0x1ce6006800903e5 0x13fc534840d0a51 0x26b41c247439006) (w 0x1a0c35d81a5132a 0xf6c21887fa8e8f 0x634268807907aa 0xd741c2474f8282)) (q (w 0x7443c9831d0f23 0xb043fb874f0f5e 0x196c37086bb0e8e 0x1d1e0d288e30d06) (w 0x1d14218840714d1 0x144428987fb0f5e 0x149c29287710e8e 0x3543a184990956))) (q (q (w 0x201c11c88030bde 0x119c3fe87350dde 0x1cfa397c80d0e5e 0xf6c50d4743929a) (w 0x1cbe254872e8e8f 0x18ec40485a914d1 0x12a4406474f9006 0x1cd4397874f0f5b)) (q (w 0x28ec28887fa8e5f 0xe223a7c457089a 0x1dc40eb889f063a 0x1ccc25587af0d76) (w 0x202451d88c50a26 0x1f8e0d287fd100a 0x15742eb8287070d 0x197c35d872b0c2a)))) (q (q (q (w 0x16cc3fd85110d06 0x1f8c2d4863106ae 0x13fc3a78529034a 0x1cbc40685f70e6a) (w 0x1594469474f8ffa 0x180c3a747e38ac6 0x18412f474f8e5e 0x1c06784508fcf)) (q (w 0x1fbe32f86b08fd7 0x20323f9c49b0605 0x1a5a4d6c6030c7e 0x26b43a746978ca2) (w 0x29bc3b8472f8e5e 0xd1c0bb816303aa 0x344406863106ae 0x6942f685f70bea))) (q (q (w 0x101c20185290952 0x8e450684d707ce 0x1cbc377847509de 0x253c0c6472f8e6a) (w 0x1d3e40189cc8e6b 0x16b24a7c2910ba5 0x26ce31789ad84f2 0x119c53049c594ca)) (q (w 0x20224e6c4d10b02 0x110438b49df8b62 0x1dc43a8889f063a 0x1c5e0d281db03ba) (w 0x39250dc52b0be9 0x5ec0bf80c505d2 0x194c37c40c5833a 0x243421342e98412)))))))) (q (q (q (q (q (q (q (w 0x11640ee85288df3 0x1fbc1c4490d8a02 0x28962de87fa943f 0x22e430d4a2987b6) (w 0x3c00489629173 0x16ac3f34a43801a 0x13fc318834f069a 0x1cd639a84268fcf)) (q (w 0x2332532c8d900fe 0x1c0b54a6f862a 0x109c03c81a094e3 0x1ac43d786cf022a) (w 0x227c0e2838714ca 0x149c3b88a6f0fea 0x17dc1ab83db0956 0x29a431888090ff6))) (q (q (w 0x103422b844d0ea2 0x201c401843308b2 0x1d3c40684ff0dde 0x1fc220873494cb) (w 0x12042b386be8e6b 0x1874040801701d2 0x6340c584cf09a2 0x1ad433786dd116e)) (q (w 0xd5c46c83850d62 0x200c53486310bee 0xfd43e487f91002 0x236618e874f09fe) (w 0x1ac436e89751399 0x165c1ab8627070a 0x1f9e16087e68c4f 0x160415084671435)))) (q (q (q (w 0x1b744ba833f09a2 0xd741c286b10d46 0x29bc3fa87e70fee 0x4c4313862f0bee) (w 0x23642cb87170f26 0x69451485bd0ff6 0x201c397831d0a52 0x29942558771101a)) (q (w 0x1bbc404874f09fe 0x75c44f8a1e8c4f 0x69440486270f5e 0x1dc4406831d0a52) (w 0x1d3c27f8a650956 0x189e254872f0b62 0x237238bc2a111b5 0x189c3fe840309de))) (q (q (w 0x45c4b147e78e9e 0x171c21248d9821e 0x14ac24f85810746 0x283c0c585f501ce) (w 0x258a46dc12d0f5e 0x6440ab849f076e 0x273446d89de939b 0x1b3c4ba88b70c3a)) (q (w 0xe1435886b50cde 0x18c42fb835702ee 0xf8420387fb14d2 0x135c18e83d507ce) (w 0x12ac23a8771141a 0x201c4018529034a 0x1ff4277872f0dde 0x1f9c406874f0c4e))))) (q (q (q (q (w 0x189e20184d68c3b 0x127a30ec4a90c39 0x144451246cf88f2 0xedc24f46ef8ffa) (w 0x55c4b181130fcf 0x135c1f383e112aa 0x1bbc2778475141a 0x1876397874f0c3a)) (q (w 0x1cbc3d6863b13bd 0x11ac1eb461d8c3a 0x1bbe3f7838487af 0x2012397c3710c5d) (w 0x2340d047ad8b62 0x236e0ea89028fdf 0x258a481c5970c69 0x18aa4e6c15b02ae))) (q (q (w 0x19642ea49b39366 0x3543f546598712 0x286e20687188fd7 0x14a2514c2eb0a69) (w 0x187440184ff1436 0x127a50dc74f0736 0x28a43184a65805a 0x16244d64a298c56)) (q (w 0x181c26f8a630c5e 0xeaa4d6c8030742 0x159c00d86810d96 0x1b4c30a88a1084e) (w 0x10f43a088e3116e 0x29de2db880694df 0xf6c0598079084d 0x174c4038287138e)))) (q (q (q (w 0x165c20a85a5081a 0x2424389851b14c6 0x10f4471865f0da6 0x1e42144a799012) (w 0x1604133859e94f7 0x290a53fc58714fb 0x16bc4034a439006 0x137c51e86309503)) (q (w 0xeae00d83aa947b 0x228621e84271142 0x1fdc1ab82630681 0x17ec51f862f03ee) (w 0x137c3e488010bee 0x2a0c26185de9507 0x22841ed84c508de 0x1a0436286cb0dee))) (q (q (w 0x174c2af85690ace 0x138c3fc88010b9e 0x1a0c32e843d09c2 0x238c3698741065a) (w 0x1eb2237c65f0e26 0xf6c2cb85810a5a 0x1cee21e873a8f5b 0x233430a82330ad5)) (q (w 0x1d0445b852d0bb6 0x1af4380870d14fe 0xf6c3a384690d02 0x10d4540873f0e0e) (w 0x238c484851b0872 0xe822b5c7f91002 0x1ffa2edc5050a0e 0x1c3a380c8090e76)))))) (q (q (q (q (q (w 0x11bc3ff470d8caa 0x22863fd8809101a 0x165c53184911451 0x228626f85d91142) (w 0x29e42b085f714dd 0x20243fc88010cbe 0x165c2c4880707b6 0x29da2b0c80b101a)) (q (w 0x20045378a7787b6 0x152c27084e30ff2 0x290610d8a4094df 0x298c2fb8a6f1475) (w 0x228440589ad0ac2 0x202438084e309c2 0x15863fd880d0ffe 0x201c39f87070f59))) (q (q (w 0x17142b547018b42 0x1eb624789fa8ad7 0x2286406856b0ffd 0x1cfc3838a610b01) (w 0xe84303848907b6 0x165c2c485a9100e 0xe8c53d49ad9006 0x119c096849f0336)) (q (w 0x201c1ed8747099e 0x6e43d781030b5e 0x238c50b894d0da6 0x26b43d684bd0e7e) (w 0x1fec3ff88a11016 0x28a2450c7fd0ac2 0x176438087ad8f5a 0xc7438285808e03)))) (q (q (q (w 0x17b43b8852b0392 0x18bc1ab8803117e 0xe841ed86070912 0x165c2c485a9100e) (w 0x1ff43fd880d1006 0x92c533452b9016 0x158c36281f70606 0x265418c8a450c2a)) (q (w 0x233432e88b70612 0x201440386830e82 0x290c2d885af044e 0x17dc304835706ea) (w 0x28f453186310fee 0x1e4c380880b0a56 0x137c27184e109ca 0x1fe440085611142))) (q (q (w 0x1fec40687ff0f92 0xce4268452b8ffa 0x158e0e483848ac3 0x7242c4c7cb0ee1) (w 0x145c20c852a8e0b 0x69429047cb897e 0x28a42cb846e9143 0x22843e583970bb2)) (q (w 0x137c21e88e31212 0x2022237c80d0e76 0x15ac40647cb8b5e 0x1c022b5c46f1012) (w 0x11bc404856b09be 0xe3c36186f688df 0xeac212438f8412 0x1c1450b43ab884e))))) (q (q (q (q (w 0x201453b83aa8ad7 0x1a043658809087a 0x17fa361c7f91002 0x2314380c61b05aa) (w 0xe4c39186c30abe 0x2424450852b0776 0x1d0447188b70da6 0x1fe44008809087a)) (q (w 0x12fc28b880d0832 0x11bc2b584e109c6 0x124423985ec8d87 0x22862d886c28e0b) (w 0xe12380c7010c29 0x1aec46685ff05b2 0x12bc3b845ff8d06 0x14642ff8995863a))) (q (q (w 0x1c8c380854d084a 0x1c141d083bb0726 0x201c11c83db0b02 0x200c2cb85a10b52) (w 0x138c40587f91002 0x1c1c3a088b709c2 0x201447186d30e7e 0x6944ca852a8727)) (q (w 0x27d2295c517101a 0x14ac29083870866 0x17dc46686150aba 0xe4c3188a6306ae) (w 0x238c35d88b71212 0x1b0c45086830e82 0x137c25f880d0832 0x17ba1c9c46f0ad6)))) (q (q (q (w 0x16bc50e446f8c12 0x7da295ca290736 0xe2416683650636 0xa1c14e8a43070e) (w 0xfc22a6c7c91002 0x123451445ff880e 0x1532295c52b0c56 0x33c4b1454d8536)) (q (w 0x67402f808d0d87 0x22860cf84d909b6 0x13ae35e86e509d5 0x17842ef80c308d9) (w 0xec401f80348dcb 0x1ebc4e68113011a 0x1d442aa818d0416 0x148421f841b083a))) (q (q (w 0x136c275812d0386 0x16042fc83d507b2 0x16c4402852d0bbe 0x119c23883a10776) (w 0x16842d48807143a 0x2004401852b0b2e 0x137c40684190ff2 0xcb437e86830cf2)) (q (w 0x242439f87070e82 0x17641c987fd11c6 0xfe1bf85d2806b 0x159c0e184eb0802) (w 0x1fe440088cd0c2a 0x18e44b98741116e 0xeee47189090a42 0x7dc2af86c10755))))))) (q (q (q (q (q (q (w 0x70c27583f90516 0x173c2e985690ace 0xeec2fd89ab0b2e 0x137c3e487f91002) (w 0x148431c89730da6 0xeae4718909087a 0x263c5148597007d 0x10f429083ab08fe)) (q (w 0x20342ec80351012 0x24243a088b709be 0xe4c31c897311c6 0x16a42a685d6806b) (w 0x1c042ae85af143a 0x200427586c50e4a 0xfe3fe84df0ff2 0x12f401381d9015d))) (q (q (w 0x39c1ca8409093e 0x6340c58a1d00f2 0x5244b187af0b5e 0x11fc2738793029a) (w 0x14644048751007e 0x10e421e8435087e 0x145c40684190866 0x136426b8063025a)) (q (w 0x1ff4405847509be 0x44c0838a38807f 0xe8c24f83ab94b6 0x18c01f8521084a) (w 0x11d426b84d907aa 0x1b4c48480351016 0x238c35d8679116e 0x1ff426f86830e82)))) (q (q (q (w 0x45c3f340358726 0x10041fc8580807f 0xeee0e187928727 0x147201ac0350ad5) (w 0x109a1ecc3851216 0xd3a200c07907aa 0xd3a20dc62f0bd2 0xd3a28cc5f10c52)) (q (w 0xb7c164452b82a6 0x16861aa83510a9b 0xbda360c3470c61 0x53c1a847e78542) (w 0x265635883889217 0x14a24d6c0d10605 0x1a64104445d88ba 0x27d614581f68d33))) (q (q (w 0x24724fdc9f71435 0x200c4fd8a1b894e 0x27d24fdc0350ffe 0x23341c486c50bf6) (w 0xc742b48567131e 0x1f243fc880114a2 0x1d0445b865f034a 0x1c624c7c6830d76)) (q (w 0xe6c40189f58b52 0x1ca42e483889473 0x1dc40d2898f063a 0x1aec3a088b70956) (w 0x28e440487298d06 0xd43ff874f07ea 0x129c4fd880d1016 0x17524c7c0350ffe))))) (q (q (q (q (w 0x263a51cc4410522 0xd43ff89fb0a4a 0x27ee253861c931f 0xd601a87ff131e) (w 0xe124c7c2c10601 0x1b0a4d7c8cd135e 0x109c03c819b01fe 0x136426d83d507de)) (q (w 0x7243c987710292 0xe12361c1a50386 0x1a341284a458612 0x71c3a8467d8cfa) (w 0x67c1d58771010e 0x6943d7819d120a 0x24242d78a36920b 0x10f43614a5191c6))) (q (q (w 0x18e436885af1012 0x1b0e3fe87af14a2 0x147a3e5c43d0f95 0x24243e58a518386) (w 0x137c27c879311c6 0x1b0e3fe87ff0d86 0x22860a481cf1141 0x18aa52dc079033d)) (q (w 0x17dc50e8a618b52 0x299e2f285e108ce 0x136c23383d51375 0xc243c849bb89b2) (w 0xab43fa81110606 0x26ec0ae89cd0fee 0x299c15088a10f26 0x1a0c19687070d76)))) (q (q (q (w 0x201429687410e7e 0x10fc40487510b62 0x22864038419087a 0xc1c18282dd0595) (w 0x202c45088d094cf 0x10040cf48a18ffa 0x5241dd440189b6 0x202421e84010777)) (q (w 0x1ebc31c86d10b62 0xeec4dd4401834a 0x1d0439f832d0e0e 0x228420088050a5a) (w 0x1ff43d787ff1016 0x29421ddc6c3100e 0x100621e88e31212 0x70c361c4df142d))) (q (q (w 0x1ffc1dd84f90f26 0x128c1d043bb8ffa 0x18412e44a3895a 0x238c48488c284bb) (w 0x16bc450c809087a 0x1b0a461c3bb0ffe 0x1b0e27c8793035a 0x294630683210c49)) (q (w 0x1b22450c5b11141 0x177c21c86530902 0x285c07680e90102 0x28bc0c685f70a42) (w 0x1fe4400862b0372 0x196c32f86e90f92 0x29be3a0832d11c6 0x29bc0d985a9146d)))))) (q (q (q (q (q (w 0x26ec1fa8771025a 0xcb438384a30962 0x197c3a0873f0dd2 0x200c45088050a5a) (w 0x1ffc3fe880b006a 0x1b0c46188070776 0xeee1dd87ff0ffa 0x1b0e306836b0c5d)) (q (w 0x169431883490b29 0xb22450c3e51406 0x230e1a6835101a2 0x93a4ddc5b70a6d) (w 0x28de326868b8d16 0x29be3a0832d0bbd 0xeee01a84a90775 0x18c253bc2bf060d))) (q (q (w 0x1d3a2d3c5a706ea 0xe1253dc3970736 0x290a53fc1a506ae 0x194a521c37306ea) (w 0x1fdc2b0824d08d6 0x138c2708a3d0d92 0x161c3e487f91002 0xf5a2b0c5810b2e)) (q (w 0x72429043d788d2 0x16c4404843d147b 0x197c37484b10ee2 0x1472540c7ff006a) (w 0x1f2c51e4a838392 0x1dc432f86e90ffe 0x1ffa3e5c0350962 0x1dc432f86e91506)))) (q (q (q (w 0x158251ec0350962 0x14b41ed83a7074a 0x10e400c85609507 0x2a0c21284290aaa) (w 0x201c1ed852d147a 0x1bf419687070f96 0x1d0439f86d30dc2 0x1ffc540880511c6)) (q (w 0xd4254880b0776 0x28f623d85f48777 0x13943178a430f25 0x16a42e14a4389be) (w 0x3bc0c54a6394c6 0x104420384d69503 0x2a1627b8a589507 0x2a1e23a8a830945))) (q (q (w 0xd3a544c40b0741 0x290c39d4a8b8582 0x1ffc2b785711012 0x15be1dd80350c06) (w 0x15c63ff873b13bd 0x16c43178a7f14f1 0x1894184857109be 0xd430187ff0ade)) (q (w 0x15be32f86b10776 0x17b42338a630e8d 0x200c251856f0472 0xeec01a86030832) (w 0x2a122b7c7cb100e 0x1ff42b8c4a3150e 0xd41dd88030ade 0x15bc25b861c8adf))))) (q (q (q (q (w 0x67a01ac0350776 0x1ebc3c98095039e 0xeee0968141026e 0x68225bc23f0aed) (w 0x1d4451980950756 0x6cc0e387af120a 0x19ec3484095834a 0x17341c442938526)) (q (w 0x24404589628757 0x179416986008adf 0xd451245cd8bbe 0xe842d28a288d23) (w 0x1e4e29c86328ea3 0x14723e5c10f0765 0x98c2c1472d8e5a 0x8ac0fb859b0ba2))) (q (q (w 0x17ec30d85510d8a 0x157c22284430bf2 0x1fe440088091476 0x1cac389852d0f92) (w 0x1c1c3a086fd0cbe 0x1b2a3e4c8050e7e 0xe5c28446cb8d02 0xa2c1478654920b)) (q (w 0x1594106855093bf 0x15ae2b587fe8acb 0x282a202c40513ad 0x1dc41f687af012a) (w 0x1fec08488d9022a 0x27ba46cc0e7006a 0x162246bc2c111ae 0xb7c1634095812a)))) (q (q (q (w 0x282e16283548b13 0x1c92512c2a10bc9 0xf042a74a338d8a 0x290e12685869477) (w 0xeca531c48908f9 0x153a1d9c0d30196 0x15842e38551003e 0x1f242e684c30b02)) (q (w 0x238c37088050a5a 0x1bf439f871d0e0e 0x111436287250e82 0x13843fc88011012) (w 0x130e2b587ff09c6 0x148426185b9100d 0x1fec3ff865f0dd2 0x202c34885b3006a))) (q (q (w 0x130e01a87fb0ffa 0xe1c26883bb113d 0x197c47186b10dc2 0x28a21ddc0350ff6) (w 0x1b922b0c39b0b52 0x16042cb862b0bee 0x135c34a83d50dae 0x1fe440084670902)) (q (w 0x14b41c984bf09be 0x121451985cc8daf 0x1f2422286d70bbe 0x1c1c38e85210726) (w 0x14b432f873f0dd2 0x16e42d988071012 0x15ac3ff87f91002 0x201401a87fb0986))))))))) (q (q (q (q (q (q (q (q (w 0x29d2261c80b0d22 0xcfa2e6c5f70c06 0x1cfc1dd86a5098a 0xd5c3fb84670542) (w 0x18bc51f85ed0bde 0x1ffc2b584c309be 0x130a1ddc8090472 0xe6c2d645cd8b9a)) (q (w 0x16cc2e683ba8d23 0xd43fd85b90b7a 0xeac30d43bb8ffa 0x242445b86b10a42) (w 0xeae47187410cbe 0x1fd40c588c10d55 0x44c07388d90f5e 0x3441d68963093e))) (q (q (w 0x17b42fa84bd0bee 0x1dc42de82390e0a 0x20341f0812d117e 0x135c4ab84d907d6) (w 0x1ffc40184750ae2 0xeec261856b09be 0x1ffc04a80350ff6 0xd3a04ac0350ff6)) (q (w 0x42c0ce43ad91de 0xfae25480948777 0x2032261c91d0ea1 0x14a43a783f50e52) (w 0x200c53d8169123a 0x202c04a80350ff6 0x25440483eb094e 0x27ec01a87fb0b66)))) (q (q (q (w 0x19143ff4035812a 0x278430e8560812b 0x18ec4048803094e 0x12a450d8035101a) (w 0xd601a80951006 0x18b204ac65d0681 0x4dc26643eb84ee 0x173649986168ad7)) (q (w 0x17d2355c1130345 0xdc43ca45938b26 0x9641a846d789ca 0x1c960a1892c8dcb) (w 0x11dc24f842b09b9 0x1ca618e88248857 0x1c923a7c25b06a9 0xc741ec4725828a))) (q (q (w 0x4e409e865287b3 0x4ec09f86508ea3 0x140427e83a08f93 0xd6418b83849003) (w 0xd4416f8354900f 0x23060a98350913f 0x23660ab80f90345 0x135a51fc0c30561)) (q (w 0x67a53ac4db01a6 0x29ee0a38a7983a2 0x244e28e89130995 0x29fe0ac81551259) (w 0xd3a380ca330e01 0x31c0c14a33858a 0xf4c01040c782fe 0x2312010c0b5048a))))) (q (q (q (q (w 0x23bc51e4245916e 0x18142f743d3925a 0x3441a64a85857a 0x144c0c64a8786a2) (w 0x12c43be4a8d8262 0x10c2547c30f1266 0x1362048c3b50122 0x17044de4a9189ea)) (q (w 0x1bf42a849a99352 0x2a4e17182c8937b 0x2a56066802903e5 0x2a5e1d0848f09b1) (w 0x2a6624f83c71521 0x26e24edc10d13b5 0x2a6e1ae8637061e 0x249254ec2ff06a9))) (q (q (w 0x298c4f14925861e 0x2a8606681f2953f 0x17d42f682e3058d 0x2a9619383029547) (w 0x270246fc47911bd 0x6840cf811302b6 0x2a9e4c489a913b6 0x27044a4c10d1291)) (q (w 0x26a45538099013e 0xf1c1dc4aa79312 0x11dc555c49f1553 0x27c0ca89c1155b) (w 0x26242df89a90132 0x21ca557c5c1154e 0xbdc15085f51346 0x2ac614382849347)))) (q (q (q (w 0x1c7434e830f05ed 0x1a844d1469d8bca 0x266c33b89c90e66 0x137450680650946) (w 0x39c08a89990936 0x21ac4e0815b0346 0x21c42df89c30072 0x262455789db0b6a)) (q (w 0x17d233bc9a90b82 0xab4439899b88ea 0xb8c2fa49a38542 0x13d2559c4750bda) (w 0x17dc24f862f0762 0x14b42f285e108ce 0x2acc16385f4956b 0x18341bb4ab788ea))) (q (q (w 0x1c64315863104ea 0x13d41f8839b1506 0x127c14283b11262 0x524002886b13aa) (w 0x68c0ae82ed156e 0x2abc4ed86770226 0x16ec01c89891352 0xd7419f4ab98b82)) (q (w 0x119c2f287210cba 0x265c2968ab90e43 0xe417689a3156e 0x16ec4ff85bf1386) (w 0x574415812d13b6 0x44c0d181490f3a 0x17044c48aaf0cee 0xc244c34ab99352)))))) (q (q (q (q (q (w 0x87c18383050542 0x2a9c0d28ab91332 0x1e740ae882b025a 0x19dc08981a30292) (w 0x26a42e08989155e 0xec409484bc930f 0x17b424f84910c42 0xc1c18282cb08ea)) (q (w 0x2ad255cc9a90226 0xd0c353c6a7065a 0x266455b89a3132e 0x98410182711572) (w 0x20ac4c3824904fe 0x44c0d1812d02ba 0x2abc4ed8677000a 0x26244e189ff154e))) (q (q (w 0x170401c85bf0b76 0x267a1a1c9a910d6 0x265c13882ad0d4e 0x2adc4e189ff04c2) (w 0x213401c85bf0b76 0x4b4003800505da 0x44c0d1815d104e 0x14344c489a9013e)) (q (w 0x275233bc2490686 0x209a353c2ad0e42 0x5243cc815d06ba 0x262404f81130346) (w 0x26141a1850d1352 0xab43538285050e 0x270c4ff89970a5a 0x16fc2dd8677156e)))) (q (q (q (w 0x52441387990072 0x44c0d1812d02ba 0x26a431b8007013e 0x6944c483430a1a) (w 0x1e6233bc2ed154e 0x69426c84f91536 0x68c07381030ef2 0x2abc4ed87d702b6)) (q (w 0x2a9c4c489a90cee 0x1a72353c3430a1a 0x40c3bc86a708ce 0x1f5c0ad81a301ce) (w 0x26a433b8aaf13b6 0x16ec4ff852d1312 0xd0c28685bf1386 0x1a9e12c85a08d3b))) (q (q (w 0x1a9c41382ad0d39 0x2abc4ed87d702b6 0x26241a1850d1352 0x1a764cb867705da) (w 0x2a5a390c6371249 0x164c1f84925878e 0x164e0ae8a0d11de 0xd4401c86290bd9)) (q (w 0x274426c859304b2 0x2ada2c9c47502ba 0x127a4c2c00b0072 0x26144e0810d124a) (w 0x11d4176884d141a 0x262433b869d0b26 0xd0e4d483430a1a 0x26a40ad81571381))))) (q (q (q (q (w 0x19dc1a185939312 0xc1416e8ab88687 0x5742c9821f060e 0xe455789db0346) (w 0x266408a8aa71312 0xc121a1c9a90686 0x17041a146778442 0x1a760e4877a8687)) (q (w 0x1ffa492c3430ff9 0xd0c492c9250a16 0x261e5478816930b 0x22ea4c4c48913c5) (w 0x56c324499f838a 0xab418389988c93 0x1ac4351833f0542 0xd0c3ff4999932e))) (q (q (w 0x268e086819c8fff 0x10b44da87451351 0x209a216c9851352 0x265c15082ad06aa) (w 0x7244fe89d10e42 0x1de4043805f00ba 0x45408187d70f9e 0xd0c0ce80e70052)) (q (w 0x1ffc286842d1292 0x2662390c9a9130a 0x27f424f838708ea 0xac01681c306ba) (w 0x164c4138799011a 0x4b40ae8149032e 0x26a431b842d0e42 0x1ffc28689850686)))) (q (q (q (w 0x10b6086876e832f 0x164e4d481970341 0x258c390c15b033d 0xd0c4d485930226) (w 0x66a2c9c197130a 0x65c2c98157021a 0xc0a0cbc9851352 0x8940ff82370596)) (q (w 0x142c3fe422594ce 0x26a41a189cd0b27 0x164e1a185928f9f 0x1ffa4cbc8c510e9) (w 0x104428447cf8f9e 0xd1c4ccc62f0c5a 0x14b42ef49b58bde 0xcfc38f85e29383))) (q (q (w 0x207c4198895055a 0x177c38f833e9387 0x202c3fb852d055a 0xb2c18189c30fea) (w 0xd5c17585f70c42 0x1034318862b0e32 0xd0c2dc89270742 0x119c4c48007025a)) (q (w 0xf24269847502ba 0x278c2c984d50862 0x26a40c887cf076a 0x16f41a18805032e) (w 0x1b2c1d445938ffe 0x126c26e43a98716 0x1c742f146cb87da 0x24942c986ca8bc7))))))) (q (q (q (q (q (q (w 0x43408989630686 0xbd2365c9a90686 0x1b2c0d1471f855a 0x21e22c9c5931352) (w 0x14ec4c646cb8b7a 0x16bc11c47cf8722 0xb8c31747ff8b62 0xd0c500492585be)) (q (w 0x8e22c9c5930687 0xb455449638aae 0x12c40f2402d893e 0x8940158a669387) (w 0x276e3148350939b 0xebe24f83af1521 0x1d124fec3cf0ae9 0x6540c989850856))) (q (q (w 0x26a42c98343032e 0x65e27c84da832b 0xc1418081111541 0x164e2d586308687) (w 0x1a6034806b1319 0x1ae09980d702e5 0x28b2099c52d0bc1 0x255401a47458c06)) (q (w 0x26a62548194930b 0x1e624ffc4750bd9 0x280641387b5025e 0x20d43e1812f0f49) (w 0x2a5e21e8426951f 0x1a3a518c6411461 0x1b3254dc24f0ca2 0x2a9e442800d0012)))) (q (q (q (w 0x2aa607f809f0341 0x2abe269848b08f9 0x1ef4004800d0d5d 0x68255ac7bd001e) (w 0x1cb430c41298252 0xc1c06883ba8e5b 0x2aee172834c9573 0x230a55ec1d30fdd)) (q (w 0x25e429a4abf86de 0x10442da85ac92f3 0x23e4317862d04be 0x16b42da825e91f3) (w 0xe6c24a863104e6 0x3441834ac191f2 0x2b1623b84d89587 0x204a55dc2dd1575))) (q (q (w 0x8dc1424ac78b82 0x11244294ac9847a 0x25e43164449887e 0x137c2fb863492f3) (w 0x2b360ea81a09597 0x4a2567c03f0059 0xac0944ad18202 0x5541a581f1060e)) (q (w 0x2b42094c10100c2 0x8840534ad3813e 0xe42f74ad5805a 0x2b6631085ec95af) (w 0x16fc56dc5c11555 0xde078803695bb 0x268a078c3db0849 0x11e455549a38286))))) (q (q (q (q (w 0x24c04c801095bf 0x298c4ea4ae1813e 0x137450683f095c7 0x44c04f81a295cb) (w 0x2ba608a893c95cf 0xd52575c21f060d 0x23449e4aed81aa 0xd42046c115010e)) (q (w 0x29c0d14aef82ba 0x67c02e835095e3 0x2a541a74af382b2 0x14b440e4a95833e) (w 0x2a565798a9495eb 0x16b2579c27b1575 0xdac1a644118822 0x18b4208862e95ef))) (q (q (w 0x2be604782848823 0xe8257dc297042e 0x2a2222cc45908be 0xdbc1a6445f892a) (w 0x18941e78a5c9513 0x2bf621e851e94bb 0x230257fc55f0ba1 0x117c31848c186e2)) (q (w 0xf6c37c445f8c5a 0x139450b46f98a22 0x2c0e03181629603 0x15e62eb85b10af1) (w 0x2c16306836b0c59 0x654526c6451499 0xb943124b078a2e 0x16d43d74b098c1a)))) (q (q (q (w 0x2c361ed87b69617 0xe82587c3db099d 0x54c26c446188c2 0x90c1e7857a9623) (w 0x11e42fa457b8c46 0x2c4e031816c8c47 0x2c562ed83750c69 0x724322830f143d)) (q (w 0x14b446a8638962f 0x2ae60858ab891ab 0x1aba58cc0d50595 0x3341654b1b821e) (w 0x18d258ec3050602 0x2c7e1cd84fb0b5a 0x24f2590c3951429 0x454349815902aa))) (q (q (w 0x2a060d38a809647 0xd3c1a882591541 0x1d340e587b8964b 0x13bc4f048ed91da) (w 0x3e407f892c964f 0x2abe0698aae9653 0x2ca204bc0970add 0x144c52f456f8202)) (q (w 0x1ce6007873894bf 0x2baa55ec0ff1579 0x14444f34aeb822e 0x29ce28a8a7293cf) (w 0x1f3a474c51311d1 0x190457e47cf83da 0x158e322856295fb 0x297254dc1e91535)))))) (q (q (q (q (q (w 0x81458a4a5d92e2 0x2b3e0148ace962b 0x1cea527c63b149d 0x145439a473b8c82) (w 0xf6631e83d88e6b 0x2b523f1c53d0fc5 0x143454b4ad58056 0x2bf62868afc952f)) (q (w 0x1a9a450c4f71141 0x143439d46a78016 0x1d1e28887468e77 0x25621ecc1c907b1) (w 0x9cc2d64b2986ba 0xc33080849657 0x2160148a648007 0x58a330c21f14cd))) (q (q (w 0x1542532c005000e 0x145384b2d8a5a 0x3545554a718346 0x2cc62338aaa965f) (w 0xeea599c0290609 0x88452e4b358286 0x2ce624d85ec966f 0x7c259bcb370609)) (q (w 0x27c36c4b3b821e 0x2cfe0d08a6b167b 0x2d0604c8145033d 0x3925a1c6890421) (w 0x87c0f74497892e 0x11044244b458686 0x24c4784b478eb6 0x2d26070818291e3)))) (q (q (q (w 0x22725a5c1090ed5 0x1bc25a6c88f0abe 0x2224004800d001e 0x2b0e56181a2969f) (w 0x161a4d6c10b1359 0x2643494b5187b6 0x2d56065834e96a7 0x27825abc1090605)) (q (w 0x3c0fa45018a02 0x2d662a18009001a 0x7ba5adc2b50e71 0x2d7e0068b5d801e) (w 0x2782356c67f0d59 0x16fc11c4b6187c2 0x2d962af861696c7 0x5cc06b80db00d1))) (q (q (w 0x3b4329406982ea 0x36e0a984da81af 0xd541a8836d16b5 0x26ee4dd859482e7) (w 0xd325b3c1170609 0x43c1814b698582 0x263c017830296d7 0x2d6c1814b6d8582)) (q (w 0x1b225b7c02f0432 0x2abc3174b7193be 0xf1c4eb4b738a72 0x2bac58d49d7893e) (w 0x25e434885349637 0xac59946918822 0x2dd615f8b6a9667 0x25e6348827712f1))))) (q (q (q (q (w 0x13725bbc67b1685 0xab417b44dd87aa 0xc841928b5896f3 0x2df61b5834e96f7) (w 0x2dfe47186d30851 0x2e06030806513a1 0x10b25c1c4a70329 0xf74317442d8226)) (q (w 0x2e161298a8687bb 0x2e1e007800903e1 0x3c00680090fad 0x4bc3cd4b89909a) (w 0x2e3630186249717 0x21625c7c52d10bd 0x2e2a5c8c84907b6 0x18f44674b8b8282))) (q (q (w 0x20ac31e8a169727 0x243ef4b95832a 0x23425cbc00d001e 0x5043c64b998c7a) (w 0x144c3da4b9b826e 0x4c43cb4b9d8a22 0x2e860068010973f 0x2e5a5d1c1150341)) (q (w 0x243634b9790d6 0x1b1e43c800d001e 0x2a6243cc00f154d 0xf3c2024a9988ea) (w 0x101623a84d913a2 0x2da2553c2bd08dd 0x6c41c2425784ae 0x18fc44d4ba5861e)))) (q (q (q (w 0xc4450f4ba78c86 0x22842dd825c943f 0xb042f8425d8b2a 0xe42c8825e8b2b) (w 0x27a610189e89143 0x158a5d4c4df02fd 0xc742b14bab8d76 0x2a5654a819c975b)) (q (w 0x29ea5d7c05f1279 0xaec1a74a7b8126 0x7600e82129763 0x67a5d9c06d02f1) (w 0x1a1c1094bb58126 0x1c242c142138c9a 0x2ee60a2898a976f 0x25ba09ec13d0c8d))) (q (q (w 0x2543414bbb81ce 0x143c0dc86ee812b 0x2efe4868a14977b 0x28525e0c0f50c8d) (w 0x110c5b84a15889a 0x2f0e272856a96e3 0x19325e2c4830c01 0x124c0c146878d0e)) (q (w 0x14a425a8458978f 0x2f2e301862e9793 0x1a8e35886a3137d 0x29ca5e6c63b16c9) (w 0x139446748e591ca 0x15541df856c979f 0x4e409e43bf8aa2 0x2f0209ec64d0273)))))))) (q (q (q (q (q (q (q (w 0x2f142f2455581e6 0x181c317456d8bc2 0x75c23185289783 0x16dc297855a88c7) (w 0x118622d8460978b 0x12de5c683cf096d 0x2e345e583cf0bb5 0x15de1e7857697a3)) (q (w 0xae42374a5194a2 0x1c36386859e97a7 0x15b22cfc3fb0b3d 0xb941804bd58e4e) (w 0x1cdc57f4bd785be 0x2c7239bc63f0abe 0x77c5e44b1d842a 0x2f26188879483bf))) (q (q (w 0x242a159c6970565 0x304159469784b2 0xa341c440c183d6 0xd9a485c30d0567) (w 0x19321b3c2d10d5a 0x10f43b146ad8616 0x1dca224c4490eae 0x2e1a394c9930e52)) (q (w 0x340b24b87801a 0xa7439c4bd9801e 0x221443c429b8536 0x1d9c1888752853b) (w 0x1942c785fe90f3 0x17fe0f783008b1f 0x2f6e3d2813110c5 0x13a627484e70d91)))) (q (q (q (w 0x1ec43e383110ddd 0x2f7e1848b5697bb 0x18525f0c141145d 0x7da5f1c5410a7a) (w 0x1b1418c831b06b6 0x2f9632d8a8c8d8b 0x233c4a683f7099d 0x5fa1fbc4e30e7e)) (q (w 0x1c0b24be780ea 0x2d6c5be4be9800a 0x3c5d04beb801a 0xb8c39c4ba18012) (w 0x14003816c85c7 0x2f9e1ba8be697db 0x31e20b80c71625 0x2c4e0a8814d0fad))) (q (q (w 0x95a2ffc1f30bfd 0x198c07b425786de 0x198e1ae874a81ef 0x2fbe18f82b916ad) (w 0x232a063c0c702fd 0x39c32b4bf1855a 0xf6c3d14bf38542 0x70c0e5874a97eb)) (q (w 0x2fe607d86ae97ef 0xf5e26783d70999 0x1ea25fdc04d0ca1 0xc4442b4bc99792) (w 0x5140cc4bfd9026 0x2400786d88333 0x70c3cc4bff801a 0x19140e18b289803))))) (q (q (q (q (w 0x21fc42088d29653 0x13944f348d38fd2 0x300e419879713cf 0x30161ed81310e69) (w 0x20c441a8b651071 0x13944888a8c980f 0x30260d68a26951b 0x2a363a58a8d0eb1)) (q (w 0x1daa605c1c90f0d 0x1da2606c1b90392 0x1e320d6c1b3035a 0x6b60d6876b037e) (w 0x23425ffc88117fd 0x1d745d04c0f887a 0x1c0624287009743 0x2aaa608c02913dd))) (q (q (w 0xce182849f0066 0x7d2609c39b0979 0x114260ac10f022e 0x2d7260bc7390012) (w 0x25f25aec00d0012 0xfac208497d8cbe 0x2ce63018b3887d7 0x306624f83c70979)) (q (w 0x25f252ec60314b9 0x123450e4c1b8abe 0x18bc31885350b56 0x110c2228700891b) (w 0x2e6450b8a4f0e56 0x284a380c55f0cbe 0x2c044314a1381f6 0x45c5504c1d8f4a)))) (q (q (q (w 0xfb42ff4c1f8602 0x1c8604387209843 0x308e2ff82230685 0x2e8a612c1110fdd) (w 0x2e5441c408d811a 0x56c4b58a989747 0x17ac2ad4c2788ea 0x29c1d9893c9853)) (q (w 0x11d40424c2b80b6 0x30be0ab83ba985b 0x2b405983cd008d 0xf3602f80a6808f) (w 0x4540ce8c2b0341 0x23659a808c9857 0x1012216c1030859 0x144407844058a8a))) (q (q (w 0x15163218a3881e3 0x302251cc50b1785 0x73c5dc450f8a1e 0x2d560668b549773) (w 0x2c6a286c50d1469 0x18ec57f4a35822a 0x13ee27d89c495ff 0x28da4e2c5b5167d)) (q (w 0x6a46024a3783d2 0x1c3629f870c8353 0x37258dc6451779 0x14445bf40dd83d6) (w 0x239628a88e4967f 0x2c02034c1bb00d1 0x14cc2f641bb8a16 0x2c061cc8b208a17)))))) (q (q (q (q (q (w 0x2c3a286c63d0a19 0x181c27d4b0f8a22 0x287e31f8a1e89f7 0xf5a12ec5a504b9) (w 0x2b8c59143d78a22 0x2120c9c19302ba 0x9cc5c3408594c6 0x2abe55789d695c7)) (q (w 0x29c60168a711555 0x2c661818b190065 0x136426b82c31605 0x2ee43ef4b218bea) (w 0x13f627e8bc696ff 0x2ef63e181a70f49 0x14a222ec4b508b9 0x1c544624bc389e2))) (q (q (w 0xafc0f9471595fe 0x2ef65de8786918b 0x2f1e2a8801f0751 0xa120d3c1a70f39) (w 0x17e41d44c058112 0x302651089e08753 0x7fc58e4c3188ea 0x674535816a963b)) (q (w 0x30d60968a729867 0x30a62bd8c29060d 0x2c823e5c4790f95 0x1c52590c47509e2) (w 0x4dc5874c378b2e 0x17c42488c189873 0x30ee23c82c3021e 0x2b8261ec1550775)))) (q (q (q (w 0x7243b74ae18396 0x694570819f02b2 0x6946068c3d181a 0x30f60e48774833f) (w 0x68261fc1cf0775 0x2b860d2810115c2 0x42449e4937926e 0x24de0d289369883)) (q (w 0x2b82515c0931455 0x3545334c43966a 0xdbc5f54c45860e 0x24c0f24c4786a2) (w 0x312e49b819e9893 0x2f6410a8ac9131d 0xdac1b7816100b6 0xb0412c8b6906aa))) (q (q (w 0x311c12a8bea989b 0x2a560a38a9497d7 0xd441a782bf03e1 0x2fe60808bf8988f) (w 0x313e0aa81470dcd 0x31460a781611839 0x4aa629c5db17cd 0x672095c0df03b2)) (q (w 0x2fe63b786af17f2 0x2382574c15715d1 0x2bfa62ac1570286 0x277c32a895904da) (w 0xc6c18c84850d92 0x228c4528c1b149e 0x1d0437e87130abe 0x228e32f872b17c6))))) (q (q (q (q (w 0x228a62bc11b1831 0x2e6450b8443088a 0x10f42e0884e8887 0x110e01a84431732) (w 0x1dba451c4730be1 0x7c41aa4c419882 0x7ec08d832e98b3 0x310662085ff03f2)) (q (w 0x316e0e181b90f19 0xdc434b81b917f1 0x67c49b811b18b6 0x2ecc62d411b834a) (w 0xb7c17081a51316 0x6e43da42e18596 0x2ece27c84d89317 0xc0c62ec3091835))) (q (q (w 0x314c55a42e185c2 0x85425781b90f7a 0x316c28b88ed034a 0x31741824ab5981a) (w 0x4241708bef156a 0x1a144768c0d0236 0x1efa08dc517034a 0x1a1408d82e18372)) (q (w 0x7245fc411b834a 0x46e0d2811b0372 0xc125fcc371188d 0x303407d8a13156a) (w 0xb8462e81a50776 0x69401a811b0776 0x53c62d411b8886 0x1da20cfc19f126e)))) (q (q (q (w 0x2b840a281c30392 0x232c3d943bb8016 0x2d5c15081b906f6 0xb8460d8c0d0612) (w 0x67e096819f0776 0x34c59a80a514e1 0x4546208ae90342 0x46c0cf81a51896)) (q (w 0x1aba1bdc0350886 0x2f7c60d43bb8372 0xeec06882e1181a 0xd408d819f06f6) (w 0x11245cc411b8886 0x42c0d189450126 0x46c01a8b530db2 0x19ac0558174833f))) (q (q (w 0xd7432f8b29179e 0x1e1c0808a2b0ec6 0x218c470835d07b2 0x5140ad88350f4a) (w 0x285a055c12d02b2 0x67c05586d918aa 0x2eea055c11b006a 0xa1c142830500f2)) (q (w 0x85458d89590612 0x9641a88beb06ae 0x25f41ad87e282eb 0x1ac418e8bad100e) (w 0x1b141c4419f8cbe 0x1ac4054844712b2 0xa5c5ff40a98cbe 0x5ec5f380b301c2))))))) (q (q (q (q (q (q (w 0x2a43b1806d03b2 0x1384219819f0f0e 0x1fa450b8b9909be 0x307403c887f1082) (w 0x218c0a088eb07ee 0x5d441a88e30cb6 0x2f4323437b9102 0x6344658695002e)) (q (w 0x2a3c1ae850f09ce 0x21fc42087e90f4a 0x20d4471865b0f86 0x76402180ae888f) (w 0xe84466831d0f0e 0x5bc275847f090a 0x214c224850d088e 0x17c1f6805907ce))) (q (q (w 0x137c21983fd09b6 0x21fc4208a171732 0x197c37480491102 0x22040ba837b097e) (w 0x2dd20bac7c3111a 0x311c1ab8b1b0612 0xdee08d86d90f86 0x2ffc18480410255)) (q (w 0x5f41ab83731636 0x1d8c06f81d917ce 0x39c0cf80a90f0e 0x23845f088eb09c2) (w 0x21fc42087e910c6 0xff426f88e30cb6 0x137c5628a171732 0xdec41a86d9142e)))) (q (q (q (w 0x223405587c302ea 0x31420bac0350236 0x2d221bdc1750236 0xa544ac800d06ae) (w 0x2bc0598041050e 0x2a43c3876303b2 0x137c2708433033e 0x21043f48a171732)) (q (w 0x196c475888110fe 0x59c41a88e307ee 0x15c09687c310c6 0x98c4c640a980b6) (w 0x25418c831b017a 0xd745948b1b1196 0x5c05481510f4a 0x238c517865b031a))) (q (q (w 0xd4024837b106a 0x223443f88410fd2 0x4b408d80ab0f86 0x34c56e40a982ea) (w 0x5d405486d90196 0x2fea054c11b006a 0x1f0a055c1f7002e 0x70c0dc87a51886)) (q (w 0x46c05481a51816 0x46e40680a9806a 0x215a0bac5c110ad 0x226c08d85c1181e) (w 0x78c023411b8152 0xdee27c87a8833f 0x1bc21fbc2c31479 0x1d9c3e38b351772))))) (q (q (q (q (w 0x70c0e581b90f52 0x2a6054811b034a 0x46e0f581ed0bc9 0x7ae01a85b50151) (w 0xaca223ca631555 0x16d401a42b38636 0x197c35889ae88ff 0x19ae3728c468a1f)) (q (w 0x892362c0d514ad 0xc2458d46e58fd6 0x24de2da84508fc7 0x1d224d7c15b15d1) (w 0x1b9a509c1cb0392 0x11d45d94a3d8386 0x29c62968b5094af 0x2a6255ac1b90f79))) (q (q (w 0x1c5c19f4ac5821e 0x1aa635c86a9070a 0x1ae60ca81d71849 0x5ac5f681d10341) (w 0x5ae0038005032a 0x2e743db8515108d 0x18c42fb8c3695c3 0x27a41bb4ae98c5e)) (q (w 0x24a40bb8a650686 0x13b45728a830c62 0x12ac25084a713c2 0x278c508896b13aa) (w 0x140ca84751566 0x10c2494c1171352 0x5a41d083e1139a 0x129c1da89890b82)))) (q (q (q (w 0x13c44938117000e 0x27840ca4b49832a 0x2dcc57585c2973b 0x14a426d8a6502ee) (w 0x28a4541840d080e 0x249c5a48b9d0736 0x24a44d4819509e2 0x14544264a658472)) (q (w 0x14544274b498f7a 0x2440f04bad8f7e 0x2bac1a38b728123 0x136c0a980910b86) (w 0x103420384ab0a52 0x2e741cd8a291506 0x26a40ca84f1124e 0x24653282391252))) (q (q (w 0x29963e1851510a5 0x1a4c29384d50861 0xed44f180a11342 0x1a4a26ac117032a) (w 0x87c04f8a6702ba 0x170c4d0c117000e 0x8e4494809109aa 0x1dac28a87788123)) (q (w 0x8e4494856089ab 0x2d245ce84ef1352 0x2dce04885b3032a 0x2e725ddc32f1631) (w 0x2eec1038bdf8ac2 0x27543498acd09a6 0x1c53389cd0432 0x8e449481171352)))))) (q (q (q (q (q (w 0x6542da8b730b66 0x101c2eb44d38122 0xcbc26d824307e2 0x22c44c085250a4e) (w 0x68c0ea8b3313d2 0x1ae4269815d033a 0x2442d985b516e6 0x45c4d48005032a)) (q (w 0x16c42bd83048123 0xedc23a852f0ab6 0x45c0488223007e 0x28844b58b9c8123) (w 0x2552269c19508ea 0x2442dd80910b72 0x134c4d088028af7 0x130a2bdc57b0122))) (q (q (w 0x15ec5ce83950736 0x24426989a9032a 0x157c45c88ba8123 0x1efa2bdc31d0c6e) (w 0x1872458c85f0a26 0x22e60ca8b9d072a 0x1c4f1847d0b82 0x45c0488ae11312)) (q (w 0x1ef4289885c9253 0x305a3dec0911252 0x27bc4f4846f0432 0x1a4c0b58b6d0582) (w 0x65405085c10956 0x11be08b80911352 0x2440b5c16b0d25 0x14444274929822e)))) (q (q (q (w 0x27bc0b5498990be 0x11bc2e1821f013e 0x1ef411c81170122 0x11be0038a9e82d7) (w 0x268604881170b86 0x22042c0070109 0x27a415a834b1592 0x24a44d08b4515d6)) (q (w 0x5ac0428693159a 0x26a40038005032a 0x5ae3de81170122 0x2842378a2d1251) (w 0x1ef40b5854913a6 0x28608b80910472 0x5ae1ca85a514d1 0x1ef6431851110a5))) (q (q (w 0x87c04f89ef1251 0x2442dc8ae11172 0x274a4d0c0a1022e 0x28404889a10b72) (w 0x1ad445b89c89343 0xd0c4e383090712 0x24a40c981a50b76 0x1ef434981a10d72)) (q (w 0x2141518ae11312 0x18dc05089a108de 0x2444d48007000a 0x182400440a1822e) (w 0x27bc51689e90432 0x6544948acd16da 0x1d62304c1171352 0x27c45c46b98a22))))) (q (q (q (q (w 0x2442d98ae10c12 0x274a304c2390142 0x16a42eb48b98b66 0x90c11e8b9d08ae) (w 0xc1c4f482b50e72 0x24a40c981d50686 0x21457086930342 0x1445c860908de)) (q (w 0x45c04889a9000e 0x2842d781950142 0x2b846148c228143 0x88c08b80050b7a) (w 0x654250847d076e 0x28401f80070122 0xd52048c0a10b62 0x13c426b40a184b2))) (q (q (w 0x2440ca82fb1842 0x64e23a85f507ee 0x273c0f984ef12ad 0x25ac04881950326) (w 0x64e23a85f507ee 0x90e35785150fad 0x6541a1c4f109b1 0x544590445788ea)) (q (w 0x2aac08a824308ae 0x6541fb8a110326 0x8e20c9c4750122 0x25ac0ca81931812) (w 0x144c3ed445788ea 0x126c2fa446f8d5e 0x144c3e146098472 0xa1c12347db90c6)))) (q (q (q (w 0x165c2d58715001a 0x1540458417008a 0xf8c2f684310bee 0x12744f0849b0aea) (w 0x6544938169094e 0x25aa02acb390e0a 0x1eba045c9e10936 0x22a0b4c7fd0a26)) (q (w 0x2ce44af805509fe 0x18245e982ff05f6 0x22c408485b90472 0x244087846f15c2) (w 0x65422b81150fb6 0x22e30388a280ab 0x18dc2af831d0cb1 0x5a62e0816888df))) (q (q (w 0x188a289c0e50301 0x170430e46078586 0x8e2304c195094e 0x198c3aa461d8b72) (w 0x744311c3851176 0x29ac4788943034a 0x1aec0ca86370b86 0x27b418e89c90e66)) (q (w 0x65425484ab0546 0x11e449e87bd1312 0x2b8404880551556 0xcba02ac4570c12) (w 0x27ec0ca44579592 0x89202ac0550b76 0xcbc2ff46098b82 0x2440fc81fb0212)))))))))) (q (q (w 0x6542548091127a 0x2aac1f089ce8cc7 0x198c087847714ea 0x65404884f1124e) (w 0x5a60b48ae08cc7 0x126c26b46638cc6 0x1cce2e087ea8e2b 0x1c5426d81610c11)) (w 0x13c4005809107da 0x3ed832a 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,193138594659002634868287946758),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(14,1324114368224616471),(16,70427603630808318149271692),(18,109962371203209),(22,1035943376841785487),(25,8486448143090188738710),(26,1425502),(27,3122240453370060352856836095339397995703648263),(28,1859759),(31,127007687368839),(35,435805674616520401644369838214),(42,1094506666282901599),(52,3166841946425577600608726120151796729356886022),(53,703177750965524787600633831443),(66,133055537864839),(69,16309199026),(70,824246703410618513),(72,12282028127),(74,4722789854223926640666),(75,113809252556943),(80,842270998598467723),(84,614090803521052000414520320094),(85,16616688715104353277841031299877453839),(96,282270278373146871828672757766),(98,544757696257681158551681302668),(99,321263112565330333312722423503567937839244),(107,1012654900665982928595003260938),(109,990912328102273181),(110,2028404386284037923462673126735878),(120,12322906976431257542726),(123,14462490561363849658374),(141,203417369329699),(148,56524108186543937176166553),(149,55616380669045303061651592),(153,13651113095330943262770),(156,117570471193471488694116358),(158,16616688732437931716369072554770653190),(179,981886983952629915),(180,14631026783),(181,1099007516997329101),(185,68915671624569631903293594),(186,136351186878542),(196,299598114081900267279946555406),(201,8966153571996649578591),(202,1835103),(203,120410080518298),(204,5866771764703841624203),(207,37221954002063498661132540487446659206),(211,8264843959342521901081),(212,34156102417216046910119953),(214,711654513232846881),(221,576514084724539421),(239,1026944424863801489),(245,74961887142613322904117342),(247,91819019944070),(248,94018043199622),(249,98416089710726),(250,124804368777350),(251,14905419600110310195234),(252,92918531571846),(253,99515601338502),(260,194621209362531),(264,1324087979945549830),(265,252569993078367505851036745734),(274,599232499111764944048062873734),(284,15705358563),(289,7600770207383070752863),(290,1896081971362013287),(295,1342104577746755594),(296,1342130966025822218),(299,1094503914618151085),(302,71032730817081812624703643),(303,1053937981860438154),(304,1053944578930204810),(311,1053944579265749130),(329,277328793864097631546246447120),(333,8892357563211104788625),(334,1089970077414260850),(337,1117012568180719711),(341,8043708237934213775455),(344,282280554095039643588122443794),(345,11806492734449621663761),(355,837769598330101906),(356,1089971177462849682),(357,1089973376486105234),(365,126034796609696959604080660),(368,1035914782559707169),(369,1103507265045233832),(372,282281160218219458583758716934),(405,136351858475160),(406,3449203),(412,7505387856700126030729720984199195),(417,123709756686490),(435,247606446115877198397983440924),(445,1117014218320576540),(455,4206317070399232958482),(457,1630361895557636173),(468,2454461274771351914339831692976134),(469,38690090848694061817593888),(470,8965964399367460831366),(471,8523422703179470684310),(473,127007485812883),(477,5829828728713110102049),(479,891425031574052344718489354278),(486,7600972884759867940998),(489,601707171482019217629267410998),(491,57491443542417847953778846112267059206),(492,4464548966684787441689),(494,16376365229),(501,1099010266178748593),(502,73148498575361101593141343),(507,1094498968963309715),(512,38689795628729639025369117),(514,133606300934298),(520,1099010266178748588),(525,8966108527751958323354),(533,8080606234080112173199),(534,87421308977176),(545,69517957539321731019948064),(547,73148498570856949995421830),(548,1080977169931051089),(552,8486326530506415587462),(555,74960226922158432969752718),(556,1026944424327389329),(558,8892357587952867737753),(559,1062974870412394684),(560,1085492868750647441),(561,1085491220019667089),(566,1522266157712302098),(567,299615645461923304932227940377),(575,1974366),(582,5030636815414906390441789127819437),(587,1103480874954039442),(593,16711975116),(601,136904500322508),(603,9187573055373639614641),(609,74962330098709956113629384),(617,133606435151967),(618,927828394858242072),(622,120410617364555),(628,123314123386407213708361757),(629,247616118703174372530829410332),(630,1026944424931451080),(634,125359158419656),(637,8966198612391372693708),(638,8301994203254759858316),(640,125359426871453),(645,1099011915513651410),(646,12987052816778052313120),(647,8117143919711268306976),(649,4462655056206179551408873255616652),(652,8966113030801762697370),(661,986391685037965469),(663,16242262243),(664,10551974489564368805902),(666,1117027414004367540),(667,16242229475),(668,136355885244595),(674,1657386792259280913),(678,1089975025887764626),(681,13208413754460270542886),(682,117570471175457090184601610),(688,1117025764669882573),(689,1441205211099496473),(690,13208413748962376736809),(693,104575551798932480008347677),(694,112443752355270242096021554),(695,716156463526002742),(696,136905506980059),(698,1117024664621465800),(699,131957033582760),(700,74962293209714411527602344),(701,36574175471426181462695953),(706,1914089222441615402),(708,851282596369686674),(711,130305953980587),(713,120960037912749),(714,1099011913835569335),(718,269902968788123804504984715298),(719,1639371844329496620),(720,8929066404872709161106),(723,129207381631133),(726,1080994218401956012),(742,7626800096939074717809861051875424),(749,125359158263965),(753,1878064824006098994),(767,828762946549137542),(768,1675405039931916340),(771,133605830877331),(772,599232499886541710890548478086),(776,837771247731761298),(782,15436898511),(785,6490831634016568900912030136336416),(787,990912328639324365),(796,28455207006),(803,14351864145614343323654),(804,8265127720761850642528),(805,14499438098204019736582),(806,14315123789751604543522),(807,2312442300355490579888528234397714),(808,14942159955973048975366),(809,15089733908562725388294),(810,15089887040847405711394),(811,4722789852024635015190),(812,38689795660247137419395104),(813,3514655),(814,3547451),(815,27717009502),(816,73146875099735434166681735),(817,1035928530213486687),(818,3449113),(819,3514649),(820,3547417),(821,6936818045462168944774),(822,3416349),(823,3383583),(827,1040432681274695830),(828,3547423),(829,14499591230488700059682),(830,262473513392650549699564290058),(831,14794739135668052885538),(832,14499591248083033849922),(833,28992077918),(834,788217906391629963),(835,10884029392041627942946),(837,1751932143837470730),(840,74962330121231250302075052),(841,100615985512590),(842,14315123807345938333762),(843,846779546028187787),(844,213862662848611),(845,3383607),(846,981868288160776225),(847,38689205256349839109177376),(848,3547447),(849,11843327642267988451354),(850,3416379),(851,8929066404873044705419),(852,1059731987519132600452870570010),(853,87421510336647),(854,117269494108169190139822114),(855,711649014735487006),(860,981863889979957264),(861,3547457),(862,14647165200672710262850),(863,2028448957264014187361744988487686),(864,1062970470889316507),(865,136903963140277),(866,116010826260627),(867,1035926881885814886),(868,15052993570294320398402),(869,15369625702),(870,1089951383434608754),(871,133603951558803),(872,3481935),(873,3514703),(875,57128644878783260614418486),(876,1080944184179867760),(878,3383643),(879,2842911),(880,3514715),(882,599232500034115663481835536518),(883,702641815480746012),(887,576512433376919584),(888,1116972981198831736),(890,1053922586415644778),(892,4722848418062922276878),(893,3383655),(894,3449191),(895,3481959),(896,21270102386405180730532719012604297248),(898,16309305557),(899,3416427),(900,3481963),(902,33853944681719847509622818),(904,4722803375466290036753),(907,100615380738099),(908,9150675061427435962580),(909,3383667),(910,3416435),(911,11437499272096421175334),(912,986376289995858059),(914,6715331001493094449206),(916,136351656902713),(918,316949224343182218854402555936),(919,134155184070813),(921,1035943926664978579),(922,34155069322960886986653713),(923,931042135182645058132356423741),(924,1026919683100868776),(925,62128917282895),(926,716158662750707862),(927,27918336094),(928,28186771550),(929,23287824478),(930,1121529913046163639),(931,4722848418613416312911),(935,1058448728716075162),(936,123615100291544634567647238),(951,684627416971264024),(968,11806492700365767835677),(969,9150648031032437604531),(982,136355684122844),(990,1080983771161690207),(996,122407096840658888262115334),(997,1094501716937072787),(999,29922832695026112912244742),(1001,837749804301860922),(1003,927821796849270862),(1007,1008886590141939808),(1009,101711335620639),(1011,1396214294534086678),(1013,1035943925054292115),(1015,720663361621205127),(1017,116010826260658),(1023,1974499),(1024,1026944424931295389),(1027,11806492700365566509081),(1084,1116992772810154000),(1103,102816485294234),(1104,124806113878154),(1106,196819561537571),(1107,125358554357963),(1108,1116971880479072305),(1109,2629919),(1110,11843233051280771596310),(1111,9150621011627119288416),(1113,10551947470165694996502),(1114,708176663915671796788658708502),(1115,3449209),(1117,11806425166162566578193),(1118,8264979067335235330075),(1119,15302492313),(1120,120409073991837),(1121,8929070911221921120426),(1122,842273747645841542),(1123,8486484160886587252763),(1124,38689205256323997699883030),(1125,4722789854223926706202),(1126,576527280542302264),(1127,4722803383716721328160),(1128,576514084926259232),(1129,594245071879327059109264850984),(1130,38689869460746878073749542),(1131,73450729886136376067539078),(1132,986375739837407374),(1133,123705729687694),(1134,133605428519114),(1135,133605830647955),(1136,8855419025868775497821),(1137,28723642462),(1138,4722722284834474115089),(1139,1080949679992578107),(1140,10551947470165694996494),(1141,10551974509357457203214),(1142,123155906691105),(1143,1094477525801844870),(1144,1013406134097330321),(1145,1396182408629731366),(1146,100616656593031),(1147,16443342985),(1148,1099006964556718218),(1149,2629947),(1150,136905506832562),(1151,102816283861146),(1152,87971601793177),(1153,134155184078957),(1154,8265136760399987286172),(1155,123705729695897),(1156,3514721),(1157,11806492698165737947153),(1158,123708816728209),(1159,3449143),(1160,86745150360733360006496288),(1161,316941969976585272188058812448),(1162,1008910230916694074),(1163,123157785616442),(1164,123159933100122),(1165,1026944423991443609),(1166,125359426871496),(1167,120410416455834),(1168,15369453724),(1169,544999330613231648),(1170,14765433011),(1171,1876188),(1173,2547999),(1174,819735405792378934),(1175,1040432131183337622),(1176,1026941125658230984),(1177,1117015865104793657),(1178,1876156),(1179,8892366572059559641222),(1180,133606032556210),(1181,842270997189091467),(1182,824241204979908742),(1183,842260551895662682),(1184,788217356300238987),(1185,842269348257251467),(1186,932341340804694166),(1187,136905506963634),(1188,120407261962387),(1189,133604756594739),(1190,3416411),(1191,13577380161132188794897),(1192,136355549806721),(1193,16644833409),(1194,113261375897695),(1195,990912328639307915),(1196,576512433376854048),(1197,1035930179346415677),(1198,1089973374874959933),(1200,1117005967889727583),(1201,15705333959),(1202,8633787858466026315806),(1203,8634085096041432768608),(1204,8265123215508995563547),(1205,16309330130),(1206,8486340030308973068315),(1207,4722789838828884639758),(1208,16711983288),(1209,3481969),(1210,3383659),(1211,87421711761561),(1212,74962330121231250302075057),(1213,720663362091008147),(1214,576527279736995896),(1215,986403780672577675),(1216,102816753819802),(1217,1855553419247812640),(1218,13825851550),(1219,123157516910649),(1220,1035947774887903327),(1221,927828391167115297),(1222,2028404384168011861222355525255174),(1223,1094477526137757862),(1224,1117021357562339383),(1225,136349642858551),(1226,1855553418979311648),(1227,113648177637705798149529696),(1228,9003020034147788226716),(1229,133605831172274),(1230,990912328639144095),(1231,11806425166162566520849),(1233,87971601817747),(1234,11806492734450561318944),(1235,13872528070709923864632),(1236,2039903),(1237,15839494261),(1238,828762947421692051),(1239,986388934379659398),(1240,284754923200821343185275166746),(1241,1099010266179010764),(1242,4949509650462674209729580088131739),(1243,136355885498548),(1244,38687840089188797795008534),(1245,1090000867967975594),(1246,1896072624640639014),(1247,11585073225236054728730),(1248,13651113095330943262802),(1249,1121519463323369616),(1250,6457081089159964278896),(1251,131953073455153),(1252,13872496541113814605880),(1253,752188559281209479),(1255,8412728722990328021142),(1256,133605361270938),(1257,125908712800351),(1258,14094229639),(1259,1026942225169875094),(1260,15302631633),(1261,1103503417291391130),(1262,134705476894920),(1263,15089945614031377539106),(1264,15302664396),(1265,115462613680263),(1266,1013430876397363357),(1267,104576031436796394391986205),(1268,136351858401432),(1269,981897980679020598),(1270,981897978665754648),(1271,1094477526070509718),(1272,100617260679225),(1273,1094477526070542490),(1274,74962330125731553542308045),(1275,123709823721632),(1276,15839494205),(1277,16309297326),(1278,136355549880550),(1279,134156727894235),(1280,7600896314770914394139),(1281,129207314784410),(1282,134155519877308),(1283,14094508182),(1284,8154384215269987958920),(1285,1094477525197996179),(1286,120410617782426),(1287,6973675491067398676618),(1288,1094498968359362743),(1289,83572548182049),(1290,1026944424126046361),(1291,576514084926357536),(1292,38689094629935189986861085),(1293,15302664413),(1294,8634067138824709456076),(1295,544987235649716256),(1297,134702725243050),(1298,1666430276136091730),(1299,86441664356061815668711446),(1300,1117025764334338260),(1301,788217356233130129),(1302,1099011914909311159),(1303,4722789838828884672534),(1304,13577312604388730871887),(1305,1094478076094660755),(1306,6752310067928769839134),(1307,30225285546889652440727562),(1308,12765583798204147130397),(1309,13208332681419164295238),(1310,5756041752418271895585),(1311,282280555164959807612756787240),(1312,1040432130579177622),(1313,13355924648406880313355),(1314,1441253594174554144),(1315,87421510402081),(1316,4722789853673566847002),(1317,87421510336545),(1318,53332622934041),(1319,544999334170386526),(1320,9187559539074045223080),(1321,289712427268365160154757873716),(1322,13208413754460270772294),(1323,133605360902298),(1324,136905507045596),(1325,87971601793039),(1326,9187573055373639614631),(1327,12765561280205473407007),(1328,134156593627341),(1329,133055538421906),(1330,1080977170870698079),(1331,8929061901822569136274),(1332,1099008066753142984),(1333,87971601760395),(1334,38689094571355955815170065),(1335,4722888963654916227154),(1336,109412029908202684592807978),(1337,10551893412126692425745),(1338,120960977551507),(1339,842273746773524627),(1340,1013397337870123150),(1341,8301877102517555536017),(1342,901329760518984575619112189995),(1343,6899902026121131114550),(1344,86441664338046867269173273),(1345,130306826453197),(1346,1121529913046163637),(1347,103366643761299),(1348,102816283992234),(1349,1094478076094898330),(1350,296752146821960070895401354163135046615054),(1351,8855274911783164182555),(1352,1026941125658214554),(1353,1103514961828012178),(1354,846779545021571229),(1355,12322934001327489499150),(1356,1094500068474699926),(1357,19949416044135956002979846),(1358,6899906535768877908119),(1360,98416425255046),(1361,8966135548799832473746),(1362,1121496924475826326),(1363,133605830910133),(1364,788217906391621767),(1365,1035943376841785478),(1366,8486488675484553076870),(1367,8929251073900189802646),(1368,788223404419432497),(1369,133605831172277),(1370,125904685375521),(1371,8966135553747634798738),(1372,824250002012627091),(1373,102816753819818),(1374,87421443252359),(1375,8929066404873380405418),(1376,1053959423410921610),(1377,6752256015937081335950),(1378,8966144560946687983763),(1379,100067302817846),(1380,833262149740863630),(1381,129754989502557),(1383,945869183727558791),(1384,833266547049046158),(1385,6826119562222281891975),(1386,519997082931830383448633237642),(1387,134156727500975),(1388,1121529913046352057),(1389,1035943374761410694),(1390,115460466196614),(1391,8966153560996902494342),(1392,119860593147999),(1393,1067478468093370536),(1394,8634062630277010899082),(1395,96217939001479),(1396,8117414135690185990192),(1397,100617260753031),(1398,950362337122140307),(1399,986391685037899935),(1400,510083890325488161882828259462),(1401,842274847292006575),(1402,8486321992267675230262),(1403,102816485359786),(1404,6494042137350181625991),(1405,788223404620783751),(1406,12987016787981905813536),(1407,13577348635934797389872),(1408,15101141145),(1409,7490215850328657715346),(1410,136905036882101),(1411,6510313497),(1412,136904768463029),(1413,16174530590),(1414,8043492043707663343646),(1415,12765628834750780792858),(1416,990912328639144093),(1417,8080601732130087682126),(1418,1099008064873668765),(1419,436900844592824345),(1420,599232499849648223295100059798),(1421,53330340937759),(1422,8929061902373466005673),(1423,73753330487613782400401580),(1425,842273746303697030),(1426,6936818041062713122950),(1427,125359426871515),(1428,436900844861259805),(1429,1080994218401956011),(1430,13208386729564038815782),(1431,8486430113845990285446),(1432,1035941174060302419),(1434,824246703410618515),(1435,75264635363083714307678358),(1436,136905506963607),(1437,824252750187544710),(1438,72542006253456163523870832),(1439,4722776353871411855374),(1440,788217906391654539),(1441,1765440743427858438),(1442,6789226074074862731402),(1443,8265069165717538734161),(1444,125907907100767),(1445,824245603361079320),(1446,9150675058121249792105),(1447,1116991675178483832),(1448,13355924648408021327914),(1449,824254949747802251),(1450,103366643605651),(1451,101167352135833),(1452,124806650757288),(1453,8412557571359201657000),(1454,1026919682631073959),(1455,8412526040113757872262),(1456,1026944424797135051),(1457,15705333935),(1458,113643749955257346237980728),(1459,101167352037511),(1460,1094478076094898346),(1461,101167352135827),(1462,1094477526137757831),(1463,68915671629080378624761991),(1464,18777373921608059924081185396179214370),(1466,102816686727315),(1467,247604330274300416515931127814),(1468,11437499272096421175318),(1469,1121521114201645228),(1470,102816485359770),(1471,67705712670180088998838368),(1472,133605361016971),(1473,1646687),(1474,846779546028318867),(1475,1026919682631098536),(1476,927840490828922958),(1477,981870484633411611),(1478,136905507012792),(1479,8486484121854260568154),(1480,8265123242997524987979),(1481,4464548966684787605536),(1482,8264979081079198007328),(1483,1008905284121591904),(1484,544988887534665760),(1485,711654509138894875),(1487,6862891406993494630427),(1488,810742502202146832),(1489,9150593969137224466464),(1490,11806492700915456532505),(1491,16644964481),(1492,6936696433977169379421),(1493,1950111968992362521),(1494,1035941174596911199),(1495,7490202335131057905798),(1496,846779546430816403),(1497,120410617389210),(1498,788217906391629969),(1499,1914089222441812010),(1500,87421711687819),(1502,8855148809893817745441),(1503,1026944420635943057),(1504,133605428469948),(1505,123709756670112),(1506,1089998668676251814),(1507,59485062437019639940388342522091995207),(1508,1116992773615460380),(1509,136905506914492),(1510,13872496542763753201720),(1511,38689205319406831364472861),(1512,9187573048773751275677),(1513,133605830877365),(1514,123324084731801904668377138),(1515,103916131229862),(1516,564566551012904980684949651611),(1517,8855419025868774957083),(1518,614073271440088721703009779742),(1519,9150675064176215031903),(1520,38689094625413994817773590),(1521,206716776947813),(1522,15827716260403152658446),(1523,8117346603139205382289),(1524,981871590655615111),(1525,8412557571358463312011),(1527,133602945179801),(1528,38689869402176441069002778),(1529,6604614492306805293111),(1530,8633778838071021232156),(1531,85771571437601),(1532,6899906528621179781254),(1534,1117005969499996217),(1535,1080962878159519856),(1536,927827291655487521),(1537,7018293135022669957784852675117087),(1538,6494042137350181625995),(1539,7626800101776549144912080545464376),(1540,1058471271858921682),(1541,1080947480969617441),(1542,86871619936289),(1543,4722875442960160907296),(1544,8965959893569615552647),(1545,1117015866649149592),(1546,124806851911818),(1548,9150593983438795243670),(1549,4722911480553876996152),(1551,828762947891421322),(1555,1094495116645810315),(1557,69822218374790119299350662),(1558,133605360787591),(1559,986388934446801043),(1560,1094503917369958619),(1561,65893320078456071998587026),(1562,10552235711536962986001),(1564,104576031414278396255363101),(1565,9150679558426973110419),(1566,837753100084658209),(1567,6752224489640446550161),(1568,1116993322700849286),(1570,8929174493463661822102),(1572,67706302984011993777897615),(1574,601707774764319385980985639051),(1575,6899798441129537486876),(1579,9150593983438795227161),(1580,6899884008973238616198),(1581,86871888371745)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2443204,get4 s2443204 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2443204 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x126c4f08a830f59 0x1c560ca84f1124e 0x16b410182790919 0x13c450e84711452) (w 0x26a438a448d832a 0x2c40f047af80aa 0x1b94622827d004a 0x65427885290122)) (q (w 0x12ac0b0805b02a2 0xf9c20a840d09b6 0x13c42468a29072a 0x1ebc5558471032a) (w 0x15433183ed0122 0xf9c26b40259352 0x65424d89e104fb 0x1b9628a8854891b))) (q (q (w 0x1ebe3e0851510a1 0xfb2372c6e50f89 0x16944f047db80aa 0x13c426d80611376) (w 0x2d241f78055032a 0x5a433180250fb6 0x1a4c215893c804b 0x24408a89af07da)) (q (w 0x2eba1f6c02500aa 0x2aac0d184db08ee 0xfb4215c115135e 0x94048819509e2) (w 0xc1c080832e87db 0x7e40f781f30bfe 0x344349410183f6 0x170424f8451085e)))) (q (q (q (w 0x24f408a80910e66 0x7ee01281150122 0x2c04d8b230c11 0x154048811503f6) (w 0x18dc311409b804a 0xc1c141869283f7 0x111c06a87eb01a6 0xfb404d81151556)) (q (w 0x960488055004a 0x43c55640558b66 0xf9c0b084da8137 0x12344f082250507) (w 0x26c1218b49032a 0x1ffc0c985b50122 0x13c402a8ae1004a 0x64e02a8ae1032a))) (q (q (w 0x64c0ca84f10855 0x2982112c0550122 0x45455589370a72 0x12a44e989e10122) (w 0x64c0128055044a 0x14945354243832a 0x942da87eb0556 0x64c08a8aab032a)) (q (w 0x90c11280550122 0x7d460a86ce804b 0x16f401240558a5e 0x8962df89548327) (w 0x652121c193004a 0x9f450e43ed89e2 0x16fc1e684da84fb 0x65408a819d03ae))))) (q (q (q (q (w 0x64c12189af0d26 0x6742928091004a 0x6541218115135e 0x16fc4fd43cd8122) (w 0x1d62215c195004a 0x1fec217c5110882 0x10ac3d685970ba6 0x271c1c486b712e6)) (q (w 0x6943de86370b7e 0x27b418e802503ae 0x14a425482a30956 0x6540c983cd15c2) (w 0x1fec28887fc8857 0x123635c875688a3 0x2c8c16081591275 0x274c50d81948c13))) (q (q (w 0x64e2158193079a 0x10ae3cc85110f35 0x64e0c985b10049 0x1eb2288c56113c1) (w 0x16c625489e1081a 0x16c1108ab90555 0x11640ce81a11856 0x2440ca84a10a4e)) (q (w 0x9412181150326 0x2782048c3cd13a6 0x654048844d0d96 0x960c980250a96) (w 0x943d885151025 0x12a45a485108123 0x15041d44193832a 0x173c4e08421077a)))) (q (q (q (w 0x127c2cb84670b02 0xe8c00f87151452 0x1c6c4b98a550aa2 0x1cac39886fb12ea) (w 0x64c532855f1392 0x1b9431b87af0a5a 0x2d244f083f50942 0x258425584d5062a)) (q (w 0x2eb404881950952 0x16ec4aa4193844a 0x189c50e41938326 0x2461888090844b) (w 0xab43df81890f05 0x94574881d111e 0x24340bb89c71012 0x6940ca833102c6))) (q (q (w 0x54c0f04163825a 0x20340b187f7012e 0x10c42e0807900b6 0x29d426b84db0932) (w 0x249c2948b6113c2 0x65425584a90b7a 0x16c204bc1930b66 0x5a40ca8097124e)) (q (w 0x58e22689e0812f 0x5de2fb83571245 0x18ac31881a50122 0x28741128a830a52) (w 0x25c23a819512c2 0x249c23a84d716c2 0x2464d48195012e 0x62623a896b1811)))))) (q (q (q (q (q (w 0x5a404884d3012d 0x22241d0409187da 0x5a204bc4a9094e 0x16d414f40918122) (w 0x80410285470af2 0x14a404881d717be 0x26c441c4169832a 0x2a420c9c89d0f52)) (q (w 0x646048849b0322 0x90e405871f0fed 0x157430d85d11135 0x25cc121820b0ab6) (w 0x1ad435b869b116e 0x1fd44c983890d62 0x9431b85c3138e 0x65404881d7034a))) (q (q (w 0x110423742438a5e 0x20743a987730522 0x944108813104a 0x65404881d7034a) (w 0x1e944d88834853f 0x2440e881a51132 0x26c441842ab832a 0x7440d2888f0f42)) (q (w 0x64a1d4c1950122 0x1ad445b83a91392 0xa7c4c982ab03f6 0x4b40ae82430b7e) (w 0x101c54184db0932 0x12ac4f087190b2e 0x75c0e881a50942 0x5a449381950122)))) (q (q (q (w 0x2a8a0b4c1950a52 0x5740ab849f12c6 0x11d44b58a910322 0x14a4048802502d2) (w 0x16fc2284169832a 0x1ad445b89c91312 0x12844fa87bd1176 0x75c24682a3034a)) (q (w 0x12ac01289eb1326 0x274c4f080910a52 0x18c20c8c19502d2 0x6942d48a6102ee) (w 0x16020c9c1950a52 0x121426086950d32 0x6000803683f7 0x131c09a82e90b01))) (q (q (w 0x7ec035800100d2 0x20ec3ea884710a2 0x165c1ab85d3085e 0x159c2fb8a690c5e) (w 0x186c30c8be30ad2 0x22dc33289731392 0x1ad435b89750cda 0xa4445d86b10d66)) (q (w 0x6442ec81930f7a 0x12344c989e107ea 0x274c151842b13da 0x7440eb816913d6) (w 0x9431b8529034a 0x60ca84ab0122 0x1fba01bc1c10e91 0x30c426140698226))))) (q (q (q (q (w 0x65400084a1124e 0x18642fb816a80d7 0x1ef44cf86b5116e 0x14a40eb848d0b5e) (w 0x278400080910c6e 0x12ac4f6831513a6 0xa8c01289eb032a 0x274c48e400180d6)) (q (w 0x600083ed032a 0x1d2a035c1031455 0x202209ac1bd038a 0x272440241698b82) (w 0x271c1c486b5116e 0x5a42e0880d0c6e 0x75c2de85b30e52 0x247429484ab034a))) (q (q (w 0x40488025032a 0x5a62e088028123 0x1da2000c0010122 0x7143c34037806e) (w 0x2e0c00040918ec6 0x5ae23b8ae48003 0x25c20c8c1c50021 0x64e10382010652)) (q (w 0x60ca84a90001 0x117c53481c502ed 0x278422c840d091a 0x6544e980010942) (w 0xa8c01289eb062a 0x9425589ec804b 0x12ac0ca4025832a 0x654254802482ef)))) (q (q (q (w 0x15ea012c0010792 0x22043ae8781038a 0x12844f080970d96 0x422a8453089a) (w 0x25e0ca8177004a 0x5de0aa81590db1 0x249c11284750b61 0x25c000819509e2)) (q (w 0x40b18194812f 0x25e04b8169012e 0x2064c0c901c9 0x92000c1950b62) (w 0x3960ca80970312 0x9427889270001 0x25a000c0e5032a 0xda000c0010b72))) (q (q (w 0x432f4025826a 0x25e3a18b0e806f 0x1d2a072c00117b9 0x1f0209ac1b50356) (w 0x58e3db87b50e8e 0x5a600081410999 0x21220c4c4670e8d 0x6e443741959316)) (q (w 0x8960dc87b683f7 0x5a20fdc1fb0f81 0x6c43b4424388ce 0x40c4bd86f4853f) (w 0x2e9407788ac8547 0x7143ad42ab8002 0x2162174ca130efa 0x24445394329844a))))))) (q (q (q (q (q (q (w 0x21ba1d4c001087e 0x25e0008849012e 0xd21dec2910ec1 0xc9c5ab43cd8b7e) (w 0x108600088ce87db 0x218a14fc1ab053d 0x1512215c847087a 0x285c42c442f8abe)) (q (w 0x29343bc44518002 0x11be61c879c88a7 0x12363cd81c310b1 0x21244238a390f31) (w 0x114634e84508933 0x1ee2260c087015d 0x131e62d879d0356 0x21bc5c88a5f0f71))) (q (q (w 0x2412266c0010e86 0x28643ce44d3872a 0x2d8c4a344d58002 0xd2288c33f0542) (w 0x423f45158b76 0x149e583877888ff 0x21344b5818910f9 0x21bc23788488313)) (q (w 0x62439f8a1b129a 0x286a237c00109be 0x70c3d2452f9242 0x450b8c010e76) (w 0x2e9c26f846f0acf 0x252c465446f88fe 0x4dc1ae8467149e 0x1e7443884d510da)))) (q (q (q (w 0x159c0008ba710ea 0x2e9c26f846f0b6e 0x11be198852f08fe 0x205408486770885) (w 0x1aec1c283090622 0xd7428e86f3006a 0x21643cd88630386 0x134c25e846f10ce)) (q (w 0x123c19884df0a5e 0x110e000847f174e 0x4541508657102d 0x17dc4eb85f101ce) (w 0x13343a388cd08ce 0x21bc424886b09be 0x21d43be831d0002 0x16dc60d886c88df))) (q (q (w 0x22fc3be831d08de 0x2e9c435887510e2 0x110c283850308fe 0x1cec229446f8002) (w 0x45d38a171816 0x213439d888088a7 0x137c2378453117e 0x114e221850708fe)) (q (w 0x217442c88bf08a1 0x110c281850708a6 0x110e26f847f174e 0x1b8c32e85110069) (w 0x21bc3ce8137161e 0x114600084a91092 0x146c600843d1815 0x114e00086450a3a))))) (q (q (q (q (w 0x15ac2658bf50931 0x16fc11c85ed08ce 0x114c37486dd006a 0xd5c22884b108fe) (w 0x12a4301848f1332 0x114600084df0886 0x16fc11c8b39166d 0xc3c40a847f006a)) (q (w 0x1bcc35d85630612 0xd5c26f89190a3a 0x6fc301848f1332 0x2164258877b0f36) (w 0x422184a908a2 0x132c5d586e2837f 0x119c18483db06ae 0x25c443e8781126a))) (q (q (w 0x21ac42e884d12d6 0x12a426f81bf0bb6 0x422184ad0962 0x110e0008514837f) (w 0x6fe0008515037d 0x1bba228c00112b1 0x1e32237c0010e52 0xa7e14f876b037a)) (q (w 0x1f1c41281311501 0x1266000878b0f52 0x24f2266c30f0ef5 0xeb226ac1150c12) (w 0x149c42443ad8d2e 0x88c08b89ee8a23 0x1840a581f08447 0x25da28dcb691516)))) (q (q (q (w 0x7c41a64527828e 0x1a5c1d688ef0296 0x2dec10d8300875b 0x51c573421b8582) (w 0x15a612c81f08ac7 0x15ae4158c3d1729 0x122e24584950b29 0x286a2bcc1b514e5)) (q (w 0x2e8a2bdc1bf105e 0x22fa2dec82b0386 0x16f43cb85cf8a0e 0x20bc26f88390ad6) (w 0xd5c1878baa8b7b 0x14744cc87750de6 0x70c26f848f0962 0x203c000882b0f2e))) (q (q (w 0x128a247c603122e 0x16f424785d18a0e 0x123e0df857b105e 0x2174444863f0311) (w 0x15ee00087408313 0x62626f81891435 0x17d435080e70fcd 0x1d1c233868313ae)) (q (w 0x287a2dec00109be 0x450b46098002 0xf32313c8490c47 0x2fcc0ce43cd8002) (w 0x2534587812d0a32 0x137c3a384670e7e 0xb40d045198002 0x119c4c986378206)))))) (q (q (q (q (q (w 0x146626f87470a32 0x189a32fc1c30f45 0x189e4a988491802 0x21b44998c1b10e1) (w 0x198e000895310ea 0x198a336c9530c46 0x6944a985190cbe 0x189c336848d098e)) (q (w 0x123c0c483cd08fe 0x1004410448d89be 0x189c2468795102e 0x6244a984df08fe) (w 0x62600085150002 0x10063c681c10e99 0x12363d281c310e1 0x146642c85bd10dd))) (q (q (w 0x1462313c8bf0a21 0x254c26f8993142e 0x189c45f80010472 0x24d4281850709be) (w 0xf340c4848f06e2 0x189c50b88168c4f 0x624281895309be 0x189e00085150002)) (q (w 0x197e43a81b90f8d 0x198e40b81b90f61 0x6e411285bd0f81 0x141c1e682390a32) (w 0xc440ca893512a6 0x69454a865f0cc6 0x140c313848f06e2 0x62600085150312)))) (q (q (q (w 0x1f02112c0370dd1 0x31240d14519961a 0x8f425b45bd833a 0x1d6c0d487b8896f) (w 0x21643ce886f10e2 0xea42a28bda8353 0x15741428079151a 0x43228b8d14ba)) (q (w 0x1bb435d8973148a 0x112422981630de6 0x12dc26381a90c8a 0x9045c641638a22) (w 0x12dc0b180b50042 0x126c39c85bd03c6 0xe7420584130962 0x14241ab836f068a))) (q (q (w 0x17b42338999136a 0x8e456b8705150a 0x123c26f85b50b7e 0xd40c484a90c06) (w 0x8600085150002 0x141c1b889350945 0x8624781890042 0x70c41c863f0c45)) (q (w 0x1e5c297882b09be 0x12bc2b54163837e 0x58c28185db1072 0x58e0df84df105e) (w 0x62651685491435 0x840c485431435 0x4a44f4418982c6 0x310412f816516da))))) (q (q (q (q (w 0x18a45458b6900c2 0x16d43ff8607145a 0x2a2c0308b688483 0x88c26a898480c3) (w 0xea601081630b7e 0x2bac31480611881 0xea411c85c3145a 0x840b182410582)) (q (w 0x1542ab8aaa8483 0x30ec23c80fb0c0e 0x62412080070016 0x22fc4f440558042) (w 0x1845758b6d04be 0xdc428d8b69126a 0x58c16080550a0e 0x2446b40558042))) (q (q (w 0x4245f78b570646 0x14241ce85bb097a 0xb040c484d30b6e 0x58c02a82570916) (w 0x51c4c241898042 0x6241b885bb1516 0x156010805502c6 0x8e42f684671225)) (q (w 0x137c3cb81c3079a 0x20a441983db0c06 0x12a448b882b104e 0x174400081bf00aa) (w 0x14540df882f00aa 0x86c5ac41638002 0x7d4030836b06de 0x165423c87450446)))) (q (q (q (w 0x2dec3f941898c06 0x16540c4823904ae 0x58c30187450582 0x1002010c02100aa) (w 0x43964055826a 0xc1c5758b3a826b 0x626000818a82c7 0x14820c5c001031d)) (q (w 0x428e418f8002 0x636000818c837f 0x132a10dc001099d 0x428f42238002) (w 0x97e00084d08483 0x10921cec001084d 0x421443a98002 0x104e000896e8803))) (q (q (w 0x195a212c001144d 0x446644278002 0x114e00086828853 0x238a245c0010e7d) (w 0x431c448f8002 0x132e0008a48896f 0xf62267c001145d 0x401a43d98002)) (q (w 0x134600088d0806b 0x29ba269c00111a9 0x458b44d58002 0x14460008a4e8a13) (w 0x232a28ac0011501 0x45cc451b8002 0x147e0008b928a3b 0x252290c001179d)))))))) (q (q (q (q (q (q (q (w 0x453640958002 0x150e0008b288a5f 0x1c022b5c00117e1 0x460d45958002) (w 0x1746000897c8b7b 0x2a20f5c00103d5 0x460740a98002 0xeae00083aa8c4f)) (q (w 0x143a31cc00117c1 0x2f9424740018002 0x17ce3f985f28a1f 0x195e0c488b3173d) (w 0x1b32336c07f0315 0x2daa33bc113021a 0x138c12042b7856e 0x2a741424241886a))) (q (q (w 0x1d92341c25902c2 0x4bc0c646998522 0x121c05c86be8d37 0x1a76192829c890f) (w 0x51e0a381cf0339 0x3a408e80b90311 0x6740a186cc8173 0x72c3b28199157a)) (q (w 0x7243c481c30f4e 0x40c0d281b90f8a 0x6e40e487c50f12 0x3fc07c86cc8333) (w 0x1ace4ec817a81ff 0x114a35bc9d90169 0x12e448e46b98cf2 0x66443988850d7f)))) (q (q (q (w 0x5ec09380b48d97 0x22140ef46cf80ee 0x1b2e365819910e6 0x1e9c0da89770f89) (w 0x1b7636587650382 0x5143668aa91015 0x7043d386dd0286 0x1d940da87c5034a)) (q (w 0x92404a46cb8d96 0x4b4366802f050a 0x29ec5da80cb106e 0x21cc0d2809311e2) (w 0x1d940d887c50332 0x1e240de87a7038a 0xdf41c082870d96 0xd5c481437d9016))) (q (q (w 0x1ac438983830ba6 0x190c44e8037063a 0x10cc22c84910966 0x140c23185291132) (w 0x6c43e281a5110a 0x1d940cc8873121a 0x1e240de87a7038a 0x13021bec37d0d96)) (q (w 0x148c1e8837d00da 0x1d940de87a71002 0x1e240d887c5038a 0x6940cc88730d96) (w 0x5140bd4381910a 0x1164249837d00da 0x1d943d383810a52 0x6c40e281bd0f8a))))) (q (q (q (q (w 0x66443986cb0f12 0xd520ccc885034a 0x2b921bec2bf0196 0x7ba1c0c15f019e) (w 0xc14181821f057e 0x130612c81628927 0x225a2e9c20b1561 0x1b7c12f46cb8a5a)) (q (w 0x191432188708dbb 0x1b8e2548ba68dbf 0x14a236fc47f0dbd 0x1b8a372c1d708b2) (w 0x195236fc6df08fe 0x1b7447442898512 0xdc4ca46dd8282 0x1bb627a862e8dc7))) (q (q (w 0x1e72377c6df0dc5 0x1bee36f882b0f22 0x1b7c380c0371305 0x1c6636f83848e2b) (w 0x12da155c1b10555 0x178c245471b92e6 0x7a40f685868bc7 0x16162c284b68e5b)) (q (w 0x1176580880108b9 0x5ea398c8ab0311 0x1c2425b473381be 0xd5c2fb84108e77) (w 0x1d0606a82c88e7f 0x193a35fc6bf03bd 0xbd417c82d1017a 0xa2c35d86a1070a)))) (q (q (q (w 0xb463718453051e 0x1042327c43d031d 0x1cda306c2030c1a 0x18b239bc5f70b2e) (w 0x1172316c36b1446 0xbbc1df445d83b6 0xefe369848e85df 0x97a2c2c3db0b09)) (q (w 0x694228474387b6 0x5c125898c8e8b 0x133c0c68341009a 0x122c352848f0cb6) (w 0x18ec4d3881c8eaf 0x10dc364475d904a 0x11d416444378876 0x1b7c228443b88ee))) (q (q (w 0x7043d6c35d0ec3 0x1ef6392819c8f5f 0x5413482d71319 0xe2405c811d045e) (w 0x136205cc18b023e 0x2a2117c4d71606 0x6ac3c842d78b7e 0x17942338adc89af)) (q (w 0x224c2bd852d065a 0xa8444c85bb0dbe 0x884446834d16d2 0xb9c5ba47db843e) (w 0x2e1c12c84110db2 0x22043ed825b04a6 0x2ffa3edc21f042a 0x1f6c3f3c36b06de)))))) (q (q (q (q (q (w 0x53c36c47db842a 0x1f6c18247eb8296 0xa1404487628fdf 0xe0c1c28287036a) (w 0xc2401b86b10dbe 0x250c3e187f386ae 0x1fbc12c87db0dbe 0x19ac0b084468fef)) (q (w 0x144f785c10b7e 0x1fde3fb87db0016 0x2cf23fdc1b50dc5 0x1fdc3ed8ac914ee) (w 0x1ffe14386e28ffb 0xdc41c287fd1779 0x1a4447a8357068a 0x1b6415a888116b6))) (q (q (w 0x1fbc18487f7057e 0x16ec36f80370d62 0x6323fec7db13de 0x27c3b187c3036a) (w 0x4b41428079011e 0x94c1b7835112f2 0x16ec247865b0ffa 0x1b6415a87db13de)) (q (w 0x1ff636f87f7057e 0xd443b18c350f85 0xa141ab808f013e 0x214c3718287070a) (w 0x1aec247865b0b82 0x27143e1480388a6 0x1b7c40181a50362 0x94c19387870612)))) (q (q (q (w 0x1fbc3fe832517fe 0x1fdc15f86d9056a 0xc8c5ff47ef8fb6 0x1fbc183431f863e) (w 0x2e41c243238fb6 0x1b640bb80a08173 0x5de191810b0222 0x104c03c84c10509)) (q (w 0xbf407387c30362 0x1b7c11e832305f6 0x1e1c19182fb02ee 0x2aea18fc31f17fe) (w 0x58c55d44c184b2 0xbec17e831f0982 0x1cc41c2431f8646 0x1f0c1ab812d0362))) (q (q (w 0x39c0bb834d06aa 0x94c19182fb0612 0xc9c3c386df063e 0x4143f986d88983) (w 0x13043e186df13d2 0x94c0bb834d06fa 0xc8c17e82fb063e 0x133a18fc30105fb)) (q (w 0x13063e186df0356 0x87c3f587318f4a 0x5dc1aa812d063e 0x1a0a0bbc32301ce) (w 0x104c572828700f2 0x13040d58bdb08a2 0x179423383710f4a 0x39c3e1857b065a))))) (q (q (q (q (w 0x14b42e083570646 0x22642dd8893111a 0xa8408a85bf0dbe 0x5dc16083470646) (w 0x1a5c0ac8730863f 0xa12260c351025a 0x1304550802912f2 0x2da415a82ff0b76)) (q (w 0xc8c073831f069a 0xc7e5ba86d88053 0xc8c17e8259183d 0x87c18f47318052) (w 0xa417e82590e62 0x43c08b86d88053 0xc8a398c323063f 0x1b7c24547db822a))) (q (q (w 0x14b42f0871d0917 0x226444685bb1126 0x263c2fb83010542 0x6d420947eb85fa) (w 0x2243b187c30dbe 0x189411f828500f2 0xc8c07385bf0fd6 0xa43ed873104b2)) (q (w 0x1e4209402985fa 0x1e9436f82850356 0xa45ad817304ea 0xc8c0738881068e) (w 0x1f6c3e1873104b2 0x1302014c2fd0602 0xc8c073802904b2 0x9640bb40298e62)))) (q (q (q (w 0xa419182ff0e62 0x5ce39d85868053 0x1ea20bbc3111071 0x50441a42fd8356) (w 0x18a426c432390c6 0x1cc615684ca8983 0xe341c88581107d 0xd6c09e818c8e77)) (q (w 0x19e407a830b061a 0x114c20986e308a2 0xd6432647db8dbe 0x61e0c38555067e) (w 0x133c21381390d59 0x114c32e80dd030e 0x20404180dd8dbe 0xe243ed835b061a))) (q (q (w 0x1b7c01b86b1070e 0xbd41998384830f 0x1ab636f8229045a 0x22fa3edc0ef0c71) (w 0x7444fb47eb872a 0x140c0ed85288fdf 0x1fde0a581788fe7 0x12d625a84b90985)) (q (w 0x130e18182a10a35 0x1ee23fec9bd0af5 0x200e606877d0362 0x12ca402c96710d9) (w 0xdbc2c94809921a 0x45c462459389fe 0x131c25d829e905f 0x4b40a786df099e))))))) (q (q (q (q (q (q (w 0x20de4b881fd17d6 0x175a41fc6df0825 0x23dc02285a908b6 0x11612383d1024a) (w 0x189402282990069 0xad441b87390ae6 0x20bc00282ff01ce 0x11658582fb12e2)) (q (w 0x219414cc13310c1 0x1e9c09987a287a3 0x217a099c3d10262 0x1c7409987a10262) (w 0x4ce36f848b099e 0x123a022c1150089 0x126c4bf43d18dbe 0xa0a22dc82f00be))) (q (q (w 0x8fc31284a30c52 0x116c34182750e72 0x1415a81610cd6 0xa0e17d8971105e) (w 0x114222dc6270351 0xa1c2b9c6df06ae 0xbfc4178259050a 0x4ce09987b48b53)) (q (w 0xa5c31285f708b6 0x6a211fc6df047e 0x17dc26f81330ace 0x9dc14a83eb0c62) (w 0x16a434b823f0e72 0xa842df82850dbe 0x45417f80e7056a 0x96401482fb12e2)))) (q (q (q (w 0x1141608283105e 0x1edc21e85208267 0x104c3da87b90f1a 0x16c36f866b06e2) (w 0x14073813300f2 0x1140148115105e 0x4542dd88030506 0x11608480350952)) (q (w 0x21c2099cab510d5 0x23b20d4c449168e 0x1ee211fc1a5015a 0x103422f4277899e) (w 0xe541f1849d0862 0x20bc02289710946 0x103c218428385f6 0x128c1f1849d00ce))) (q (q (w 0xa0c1a2834712e2 0x19e17d882f008a 0x20bc033809d0069 0x1bc0234045808a) (w 0x1ae44744047800a 0xa0e07384c280cf 0xbee11b8981170d 0xc8415c86050be5)) (q (w 0xa0e14184ce87c7 0x3042218c0450609 0x9c45aa402b8056 0x2d6449c444986fa) (w 0xb044f9827105f6 0x2842172c2e5046e 0xdf406784491142 0xb9454542fb8016))))) (q (q (q (q (w 0xb961608303060e 0x237c01c855911ad 0x1c17d830705ca 0x95c5ac42fb8582) (w 0x156411c85911576 0xb041838303046e 0x15241b7800884af 0xc0c11b85ef05ce)) (q (w 0x2fa21bec2c1060e 0x22fc09486310a0e 0x2b8c23a8621065e 0x8dc172837d16d2) (w 0xb9c2a48a11060e 0x4a616083030bde 0x7bc5af836f00c1 0xc1c11b82fb0252))) (q (q (w 0x95c2f782e70a92 0x454030c2c10606 0x95e01c80348253 0x17bc2a48c4d0069) (w 0xb04094814f04ae 0xb962e080348253 0x4a617d81290fae 0x7c41bec2590069)) (q (w 0xbec09489f30893 0x2afa030c061022e 0x2cac2d681298406 0xe5c30586ec88b7) (w 0x10c6218830088bf 0xe5e1cb84711521 0x127604f81110345 0x10c2261c4f7155d)))) (q (q (q (w 0x86610c8507864a 0x78a2acc5b11785 0x159e05980b10076 0x131a2c8c07f0ecd) (w 0xdc429545a99766 0x16b60ac8c4e8a57 0x13ea2ebc6030bd9 0x13dc2b044fb8736)) (q (w 0x18160a18c3e8be7 0x279204dc0070135 0xe7c22f460b8a06 0x18a6320864e88bf) (w 0x9f20f5c63d03d5 0x2c1c0427d92ae 0xace31f82b28703 0x11a16bc5b505ad))) (q (q (w 0xe7c1cb404783fa 0x9761f2825c83fb 0x19f209ac63d0269 0x12ec25a439783d2) (w 0x12d63218658873f 0xeaa0ecc1d90d9d 0x70c0dd43ab8c8a 0x631f80008377)) (q (w 0x7aa31ec6df070d 0xe643f541eb8c26 0x16f631d85bc8733 0x16c2313c6410c4d) (w 0x19140dd45238a46 0x16c60a4873c8377 0x1ec2050c1610141 0x64060463f8622)))))) (q (q (q (q (q (w 0x249c4f040c18096 0x2214010862a8c83 0x2ea22a3c5490a8e 0x191612f8223025a) (w 0x21b443988050ff9 0x6b40d3877c8c9f 0x6b61878700834f 0x5b40b380570305)) (q (w 0x1dd418e883880af 0x196618a842882cf 0x209a1d6c3710759 0x19ae3da88470282) (w 0x20aa33ec1410e85 0x216440b877d0fb6 0xb142fa46838f72 0x16c0b6469788f2))) (q (q (w 0x1ae61ed86dc82db 0x1082367c05f07e5 0x1ce20dbc1b7087e 0x251c5e58a5904f2) (w 0x6940bf84c68dbb 0x21d445785cc8ddb 0x1f1a2e6c95110e2 0x5dc407471d8c7e)) (q (w 0x2084188889a82ef 0x1efc5b287c68e7b 0x21d4313889a8e87 0x9e452c47eb90ae) (w 0xa443a642799796 0x3f409547fd8f86 0x20de14884508257 0x2176499800110e9)))) (q (q (q (w 0x133a02bc05702f9 0x7043ad487d825a 0x1f1a450cbf70f3a 0x2d2a451c76b063a) (w 0xdc414f48ab822a 0x1fde06f87f6915b 0x22c628189f713b9 0x17d245cc90d13c1)) (q (w 0xb0c23c87cb0472 0x22ee3fe84508f97 0x232e40f89a5112d 0x1e5a466c3db0739) (w 0x2e2c41481311736 0x233e1ae87988f2f 0x234644c85450ec9 0x1e9245dc6df1175))) (q (q (w 0x253a46ac7c30356 0x8144f048d78882 0x2f1c2a748e38b26 0x4dc1ae809491d3) (w 0x240e0038ade91ef 0x8ae119822b0aa1 0x2f02119c53311bd 0x70c3be45338a0a)) (q (w 0x6f43ce45518ed2 0x20c23b4c5510392 0x207a482c8330a5a 0xf0c243491195ea) (w 0x121e40089e48787 0x1f0a276c4b909d9 0x25da489c763036a 0x71c2684917828a))))) (q (q (q (q (w 0x1c6c2ea41c7887e 0x13444cb886c8e37 0x1b8a48cc0370e56 0x6c43e34921938e) (w 0x1c33049238f16 0x24a636f84528cc3 0xdde31783dd06ed 0x24de26384ab053d)) (q (w 0x14a249cc6e10435 0x276c4ff493b942a 0x252e23a84d91546 0x175c2f784790b11) (w 0x3bc45945898c06 0x16262c48bca8bdf 0x1f924a7c1d11669 0x25460f481ed16a2))) (q (q (w 0xa1443a821f05ad 0x1b7c5da809303ae 0x69452d839c92a7 0xa4446b84510afe) (w 0x12dc36889730882 0x74c4c987008aff 0x15fc3b38bb5034a 0x226c2e08857174e)) (q (w 0x9244a988250b6a 0x1d145da457f8f8e 0x225c3b3857f050e 0x1f1c41c8337025a) (w 0x21d22bfc6df101a 0x11443d481cb14f2 0x3e43c549538f5e 0x1bc42288a47038a)))) (q (q (q (w 0x254e4a9809f0132 0xa444aac5b51135 0x1f1c36f857f12a6 0x20e419b812d101a) (w 0x62403e8138866f 0xdc45b4407d8316 0xf6c39a89548aff 0x6d441c88670282)) (q (w 0x215c3b389f313a2 0x27402f808900b6 0x8e444b86070de2 0x274378405b8f8e) (w 0x16c44e409d8f96 0x45448186f080b7 0x227404e805b0132 0x219c0da86b880b7))) (q (q (w 0x1d9c41c885708ce 0x28c5678c2d0f8e 0x16c04f808f0056 0xae44b889d00f2) (w 0x1ce414a87fb0ecd 0x22241428ac9050e 0xc2416e87c70dbe 0x6d414886e280b7)) (q (w 0x28e3e3809d8dbe 0x1d9c01d8a090c61 0xe6425283a10146 0x984138827313d2) (w 0x16d444d805b04de 0x2bac18289ef0612 0x2224002821f022e 0x28e33e886680b7))))))))) (q (q (q (q (q (q (q (q (w 0x17044cd80c310ae 0xa84167822d0562 0xe1c1c2824b101a 0x25343588341067e) (w 0x221c338866f0d4a 0x8e436f82ed113a 0x28a137c8970f8e 0x2aac370846708ea)) (q (w 0x215c01a805b0d52 0x1e444b87c70dbe 0x28c2e0880c8147 0x9bc0c6818901ce) (w 0x1d5a051c7c70bb2 0x1c0415482af045a 0x28c44e851b08a2 0x1b7c44388450fe2))) (q (q (w 0x1642051c8970f8e 0x170443a88571172 0x22241ae87a905ae 0x295c433426f8dbe) (w 0x4b409781410f52 0x9ce5df876684e3 0x18c43b3859711ad 0x226c4b985031172)) (q (w 0x16d433a887510ae 0x9bc0c682d70b82 0xd5c3e386df1112 0xaa137c35d0f52) (w 0x1764137805b0502 0xae3e382710146 0x22c427e8075163d 0x140c294890d08b2)))) (q (q (q (w 0x28e0ee869880b7 0x25da09ec8070279 0x1b7c112426f8292 0x36e27c80da844b) (w 0x1b22138c6df0c45 0x188c26884e10872 0xac624789090482 0x4ec26780bf04bd)) (q (w 0x1342167c48f0dc2 0x16ec40543418332 0xe1e1ff859c870b 0x3bc267833505ed) (w 0x22621ffc4530d42 0x11405444538b6a 0x13f62df85a106aa 0x56400580050dbe))) (q (q (w 0x16d4405867704b2 0x66443e45919016 0x16d427e459d8dbe 0x1400582590b3a) (w 0x1f1436f80e71016 0x45c2a644fd8b22 0xd541a88aa1019a 0x1b7c07384cf025a)) (q (w 0x10e41d280f08b3b 0x1bdc0b986950412 0x138426288550c8e 0x170409d84e30f92) (w 0x220c42187ed10ca 0x123c36988951016 0x100c05842098dbe 0x82426d83f10812))))) (q (q (q (q (w 0x133c025812d0046 0x14bc3b284130106 0x39c0cc86df10aa 0xe04104402389be) (w 0x2bf404180230d9a 0x226442a86e90096 0x170401b84cf0826 0x92413d82810b6a)) (q (w 0x39c0cc880b0b3a 0x13f42c887c50dbe 0x133a011c80b0b76 0x5643e282098dbe) (w 0xe060738199025a 0x1c4c1438c0511a1 0x1b7c5a6803708a2 0x215402282ff06ae))) (q (q (w 0x1a9c1aa83511132 0x9642da85bf0b82 0xbfe0cc83811016 0x42c3c481ad1045) (w 0xdc43d340ff81fe 0xd0c43241ad8262 0x3fc3e28189035a 0x39c0cc848f0cb6)) (q (w 0x1b7c5928357019e 0x21cc17f86cd0196 0x622067c80b0046 0x306421818b0182) (w 0xd4447c882f1525 0x86444e40ff869e 0x2e9414e831d1046 0xd5c1b5836f0e02)))) (q (q (q (w 0x1d9435f878901fe 0x22142e088550a5e 0x1ac400380051016 0x39c267812d006e) (w 0x33c36f81130f8a 0x6641c2802310e6 0x33e2e0880a8047 0x132a04ac6df0129)) (q (w 0x28c02d40ff8dbe 0x141a051c5c5110a 0x288c5ad8691042a 0x202a0d6c411069a) (w 0x1a74348429d8926 0x6b412c829d05ce 0x1714208880b110a 0x3bc06082f6853b))) (q (q (w 0x238c14e882305a2 0xd8c01188f10f8a 0x1e243d3895d06ba 0x196c3b286bf0146) (w 0x15ec2478291121e 0x220c3f683850dc6 0xd5c321880b110a 0x28e2e088548047)) (q (w 0xd02060c2490509 0x10f4051429d8dbe 0xa7440585b51132 0xc1410f81ea8147) (w 0x8840f5429d8b7e 0x16fc40542d1843e 0xd0636f84b685ff 0x109a1c0c0f10da2)))))) (q (q (q (q (q (w 0x1b7c2678701066a 0x6640118700870b 0x8e36f80a310e6 0xc7446886bf0f11) (w 0x28c43988850abe 0x33c42a82ff111e 0x12a443940cf8b8a 0x8c067889d0146)) (q (w 0x114c36f80370e26 0x6bc33640239016 0x136c1ea83388147 0x33e5d984f908ce) (w 0x1dc20ccc2e50ef1 0x22b431742ff8b7e 0x104e21480010bee 0x2f4c3a4890d06ed))) (q (q (w 0x1ca42fb8545145a 0xdc2e885110e26 0x1e044f084a7123a 0x18ec22182390332) (w 0x12a43c587870abe 0x1d121bbc2ff0f06 0x1b241ab852913be 0x24742c984110a46)) (q (w 0x17dc2fc8a55074a 0x174428886fd05aa 0x1dfc3bb876d0af6 0x1e044f083f5094e) (w 0x1e1c2af863b0332 0x8c29684a90f16 0x1e1417f878306ee 0x92c2c144538886)))) (q (q (q (w 0xe9436486550b36 0x8ac2fc870914aa 0x144425b86fd05aa 0x114c3ba857b0ba2) (w 0x157c1bb80230a5a 0x1ddc3b687870c76 0x1e044f083f50efe 0x1e0c0cc84430f0a)) (q (w 0x666254878b05fe 0x6660cc85b50ee1 0x11ba078c3bf01e1 0x1b7c01b42ff8dbe) (w 0x13842718694806f 0x1a44d1876e86ef 0x30342a883bf9772 0x114e0d282e90efa))) (q (q (w 0x1df2237c99b0045 0x1fc40944c58332 0x1fc42b44cb8ea6 0x3bc0cc44cf8ece) (w 0x141e01681a289fb 0x8a171c54905c5 0x23f401145238bea 0x97612e8a028a93)) (q (w 0x11422a8c109065d 0x219a2c8c767036a 0x167636f88970df2 0x10ee4ff843b0981) (w 0x4642fb84ab1231 0x1b7c01c8add0bda 0x21d445c87a88983 0x1d1c12f83770262))))) (q (q (q (q (w 0xe9432384c108ce 0x167407884cf0106 0x22243f88887108a 0x6142da889b1122) (w 0x215c44b83db059e 0x16ec24786e110ce 0x22e424c44c18dbe 0x110443a876703be)) (q (w 0x123c32d84c1087a 0x222421d88670042 0x16d444d803910ae 0x282c2e086df030a) (w 0xd444f9889f06aa 0x109a21dc049000a 0x27cc41281030e52 0x250c07383550542))) (q (q (w 0x10ee36f843b0f8e 0xbf432f81b504e5 0x1a1449187c71112 0x26e2139c43b034a) (w 0x1e2c07787290362 0x1b7c41287c706ae 0x123e454889a8877 0xa1c14285b5011e)) (q (w 0x12ac2da87ea8933 0xd54150843b0b82 0x2d3a21dc9f306a2 0x6d41b6876715f6) (w 0xd4444f843b05fa 0x1264228443b8f8e 0xa12260c6df042e 0x133e04f82751396)))) (q (q (q (w 0x133c5a78a4b0981 0x9cc477843b013e 0xd5444f835106ae 0x114447a892284e7) (w 0xd5c1428275169e 0x9d636f821f0932 0x1f1c13a808f0b21 0xb7c10f8499093a)) (q (w 0x1c13983570a9a 0x2b6a13ac3510dbe 0x9d437880d51542 0xbf4041850e8877) (w 0x11ac5a98a9b0f8e 0x2d442f2858104ce 0x16ec44b852d07b6 0xcb438483710f52))) (q (q (w 0x2114433857b096e 0xd4402488570662 0x170401182a10d4e 0x1b7c21d82731122) (w 0xd0c16b88748093 0xcb42f284670dbe 0x16ec44b852d0af6 0x9d421d86a70092)) (q (w 0x9cc01188910542 0x28ec07840498dbe 0x2a6c34683a70d7a 0x1bf41ed8173049e) (w 0xd52078c6df0af6 0x240c01140498092 0x9ce3fe86ee849f 0x235422842758e3a))))))) (q (q (q (q (q (q (w 0xb5e36f883511ce 0x1d2217ec6df0e35 0x1daa21dc74d0362 0x6d621d81c5036a) (w 0x10ee41a8a551061 0xb2a228c4750045 0xae401142cb8bb2 0xaf615e80228573)) (q (w 0x8a23ac5ed0045 0x176429a44998be2 0x12de4778022893b 0x8a260c5eb0045) (w 0x1b7c1c444cf8bce 0xe0e36f83828713 0x11f2164c5d90591 0x1b7c0c7447d8bb2))) (q (q (w 0x6fe36f81be831f 0x1862287c6030045 0x1b7c30d45358dbe 0x167636f86148b23) (w 0x8a2f3c6df0c2d 0x11ec011447388e6 0x11e623c802288f7 0x8a2f4c5e90045)) (q (w 0xb1401142c18582 0xb0e1618022858b 0x14da2eac6df0ba9 0x17644db45378bb2) (w 0x17b636f869e8bd7 0x109a2f8c6df0e21 0x296401144278dbe 0x180e4f780228beb)))) (q (q (q (w 0x8a303c6df1191 0x176451444fb89f6 0x185e38280228c2b 0x15ea214c6df0851) (w 0x1b7c3a3457b8dbe 0x15c62b880228c33 0x158220dc41b0045 0x1b7c40345618bb2)) (q (w 0x188e55b80228c37 0x299a31dcab30045 0x1b7c26846438bb2 0x19b62ec86a689a3) (w 0x8a33bc9b50045 0x2b6401143d387a6 0x1a6636f86f88d1b 0x8a269c6df09a5))) (q (q (w 0x1b7c26a469d9466 0x1a7e4a3802289ab 0x1082353c9ff0045 0x2da401144218dbe) (w 0x1ae64c780228d53 0x8a348c5d90d21 0x1b7c28d46c99702 0x1b3636f8ba48a37)) (q (w 0x8a202c4050045 0x2a9c01146e39532 0x1be636f8b3e8def 0x8a380cbcb0045) (w 0x1b7c290470597a2 0x1c4636f88e48a43 0x242a072c6df01c9 0x1b7c297471b8dbe))))) (q (q (q (q (w 0x1cd636f8c068a5f 0x16522b5c6df0ad5 0x176458c45958dbe 0x142e28580228e73) (w 0x8a3a2cc310045 0x1b7c2e847479672 0x1d2661380228ba3 0x2a23b2c5d91639)) (q (w 0xfdc01140a98dbe 0x22e045802287ef 0x17ca31cc6df0c71 0x176404245f38bb2) (w 0x1dbe2ec8c44810b 0x8a223c5d9088d 0x2b140114771989a 0x1e2646f80228eef))) (q (q (w 0x8a155c6df0555 0x237401140218042 0x15362ec854c8f4f 0x2f12120c6df0481) (w 0x27cc01147c58bb2 0x1fb62ec88c28f93 0x2a4a2ebc5d70045 0x1b7c26b47fb8bb2)) (q (w 0x1cc636f873089af 0x1f6a3abc6df0ead 0x1b7c3c847db8dbe 0x2e636f80b88f23) (w 0x16120b9c6df02e5 0x176422d45858dbe 0x9de36f827688b7 0x298a030c0610045)))) (q (q (q (w 0x1b7c14148078bb2 0x16862ec85a08507 0x193a2acc5d90ab1 0xe7a327c6df0bb2) (w 0xbec011439f8bb2 0x178e36f85e285f7 0x130a1f1c3e30045 0x176409444c38bb2)) (q (w 0x9e613c80228253 0x8a1d6c3ad0045 0x1b7c47b46dd8dba 0x203636f88369017) (w 0x19623a1c6df0e85 0x1b7c03346598dbe 0x1a0e36f868280cf 0x8a3e5c7cb0045))) (q (q (w 0x1b7c46546978d2e 0x1ffe36f87fe9047 0x8a2c4c5890045 0x15fc01145338a66) (w 0x8ce11980228aff 0x248204bc6df012d 0x1b7c0db482f8dbe 0xae0158022836f)) (q (w 0x1982158c6df0561 0x1b7c09e46618bb2 0x1d062ec8740827b 0x8a0e3c6df038d) (w 0x1b7c1ff48379296 0x8e616802287ff 0x6b2167c6df059d 0x1b7c20941ad8bb2)))))) (q (q (q (q (q (w 0x13b627681de8827 0xd6c19d82630c79 0xc3418582f10c9a 0x20d219dc65d0d76) (w 0x22bc2a245d991ce 0xc143628ad48dbf 0x2643ef810b014a 0x42c5614099813e)) (q (w 0x6840d286ee814b 0xdc35848438216 0x18140d281550df6 0x1d6c08581a10346) (w 0x21c2421c8430522 0xc2442188458b6a 0x1b144d685069087 0x29411088430b82))) (q (q (w 0xa4442240a58216 0xba4184875b0dde 0x2940498099064e 0x17a45448b5c8133) (w 0xe437b86770a8e 0x158c239827f0b82 0x1c4ea8807042e 0x2782052cae702ba)) (q (w 0x1bdc2a38b5d0b26 0x85c4ea8807014a 0x5742e08039000e 0x424740a595ce) (w 0x12a429287290dde 0x75c46d85b5034a 0xc9e04f81130342 0xd1c1a589350359)))) (q (q (q (w 0xc9c3018aeb11c6 0x16ec2da811315ce 0x158c4e141ad814a 0x6b404f81130342) (w 0x2ff45e68856864f 0x134442e4473909e 0x17042da81a909be 0x25e04b8858891f)) (q (w 0x16ec096848f0842 0x123e2e085b50352 0x7942478ad10609 0x6840d28563064e) (w 0x2b9c0ae809f0226 0x115a0f2c1ad014a 0xc1457582dd0696 0x115e3ff8284864f))) (q (q (w 0x2460c847d0ded 0x1c00289351582 0x141e01e8246891f 0x9ec1298349091e) (w 0xc9c195872908ae 0x16d401c81a513fa 0x2b9c0ae85bb0b7e 0x79451581ad014a)) (q (w 0x6b604f81130342 0x104430f8621048d 0xd243068009007a 0x16ec2da827b04a6) (w 0x15dc5848008807b 0xa141a68afb052a 0x16fc2da8ae7007a 0x6b404f8193014a))))) (q (q (q (q (w 0xf608981e51456 0xb8c0048af30c49 0xa1457d82950aee 0x2b9c0c9803d0696) (w 0x28ac05285bf0b6a 0x6b404f811303ca 0xc241a58456807b 0x29401e830515d6)) (q (w 0x44c0d081a515ce 0x15a41a8403d813e 0x253424540a58d3a 0x4b4291846704be) (w 0x1bd449f87d707b6 0x7cc0fa85c10b76 0x64e0aa8159007a 0xc3c0d6c1bd0e29))) (q (q (w 0x111c51a842d14fe 0x5742e085ad030a 0x5641ab819303e6 0xd342df803d02aa) (w 0xf40aa856903e6 0x1144572415582b2 0x5540f98c5882b3 0xc3c38a4193807a)) (q (w 0xa045768adc83cb 0x5540c9810d0346 0x1d1c17f403d807a 0x1a140d281030072) (w 0x2d4c4a183570cda 0x55401e825906a2 0xa5c14a800c8073 0x2b9c4a081ee807b)))) (q (q (q (w 0xd042968bb682ab 0x68e42788510327 0x1c242c28b8f0b05 0x157c59641f38682) (w 0x91e4ef8bd483eb 0x2dc20ffc1ff14a1 0xb8e2708281888a 0x2c5217fc4df04e1)) (q (w 0x72422943278b56 0x9c41ac82e288af 0xb8e377871509a2 0x2dfa247c457172d) (w 0x189c413452580d2 0x158e41a882b0a8f 0x2ee455e856f0f79 0x286c17f88168ad3))) (q (q (w 0x286c40b81c31036 0x2b1a2b7c7951036 0x205c41085778c4e 0x206c45f84ab0ac2) (w 0xe43d881ab0ade 0x1ca400045618f2a 0x20940d585610b27 0xe43d8856f0f2a)) (q (w 0x12c40d385768ac3 0x12a440b80390f62 0x16d441041a78ac2 0x69e01a81a70ac3) (w 0x205414085f31041 0x134418c84e509ce 0x209438a854304e2 0xd7440887cd1032)))))))) (q (q (q (q (q (q (q (w 0x15be3ca81c3101e 0x134418b82810ac1 0x1f3440c87150a86 0x139c0e1835d1022) (w 0x12c43b98795101e 0x70c13881a70ade 0x1ca40d642818f2a 0x205c25484ab0332)) (q (w 0x1e541ae80350502 0x1c520d6c1a7101e 0x22fc40b87290386 0xd7440d89e10946) (w 0x6b40d3880f0f2a 0x6b61ca8c12834f 0x1d4a140c6271041 0x140c2c944e78d7e))) (q (q (w 0x1d4c0d784a9104a 0x1ec40d3881b1172 0x3122a1c4ab0ee6 0x12842b7c3a1081e) (w 0x52427987ef0a52 0x2140d0457783a2 0x12ac2bb87250226 0x150c0d381d11036)) (q (w 0x1fbc29484a10ade 0x69c2a181d11036 0x150e0d385030956 0x1192093c127015d) (w 0x28741d084a10b5e 0x1e9c1e484510806 0x72450d88168807 0x205a232c81b0ee6)))) (q (q (q (w 0x206c0e181c109ce 0x173a0e1c4650383 0x16f440e44e79036 0x70c27387948aef) (w 0x1afc33141c388ca 0x11960d285691036 0x70623281c10f29 0x7043b981bd0f29)) (q (w 0x2084285857688cb 0x2094394848909f6 0x1b9423188b10a86 0x72440b890d1012) (w 0x1dcc0e181a51036 0x1ec20e1c4650382 0x7043b981c30362 0x205c25587728383))) (q (q (w 0x7043a981cb038a 0x70e0a289008383 0x20e2c2a10931 0x1ca441285030382) (w 0x82231c4a90956 0x16bc410446589e6 0x139e20686308913 0x1a8a19bc3370679)) (q (w 0x20cc09b879106ba 0x15aa19ec8610f46 0xbbc2b644fb86ba 0x19fc32a87230e06) (w 0x1e0a177c30b061a 0x24cc37d450b8962 0xbdc00e82f48ad3 0xbd61a185a8803b))))) (q (q (q (q (w 0x16dc45f87290eb9 0x206c27b85af1042 0x137c0df86eb116e 0x33437145778382) (w 0x164e311846f0f12 0x209440b87290269 0x70445f84a313c2 0x8e440d86a70bee)) (q (w 0x114426c84df141a 0x1d4c14d80b08b53 0x206c21e843f1042 0x2a0c3608a0c8163) (w 0x11bc22889e109de 0x19cc12288208537 0x162c50e81890b66 0xf3c2ad881d0c62))) (q (q (w 0x175c41281ad097a 0x185c07385f70382 0x4b435387a70536 0x26743d8846f068e) (w 0x5841e98107005e 0x127c40d859309b2 0x2834251402f88a2 0x6220d6c81b08a2)) (q (w 0x1bcc4eb867901ce 0xa6c40b81bf09ee 0x11440e0815d0f62 0x91626f881b0b26) (w 0xc42ad85770b51 0x206c371840513aa 0x11440d684f1102e 0x24b436488368063)))) (q (q (q (w 0x164c23782c50062 0x4b412240319036 0x2c42f640318062 0xe8440988170812) (w 0x9c30b829b114e 0xf4c01183b1076a 0xbc1ea81610746 0x164c01887a709b2)) (q (w 0x206c0e0846f0c76 0x10f4244402788a2 0x8e43a288170bda 0x278c1d183b71026) (w 0x114440d81c1093e 0xbe3d383d5004e 0x70408982090f61 0x1364096802f01ce))) (q (q (w 0x155c1dc402f88a2 0xf1c24883a107c2 0x32c068849f0932 0x1364031802f125a) (w 0x9c228881b0f4e 0xbe2fb81c4804f 0x205c26f81c104e1 0x9e40d8027164e)) (q (w 0x170440986270ac1 0x1fd42a188170382 0x2c631085ea8063 0x7044098281102d) (w 0x440e587de835b 0x71618887188023 0x91649486bb0705 0xa060ab815b0fa5)))))) (q (q (q (q (q (w 0x2202162c0390069 0xc743c0438388fe 0x22242af84ab0b22 0x1b1c2bd88b70952) (w 0xe0c1038201040a 0xc241414383879a 0xec62798b108507 0x2a41dac1170cc1)) (q (w 0x123c0358ba0878f 0x81c10081cb0266 0x10841c1886b040a 0xd42e0884d087a) (w 0xe0c435892709be 0x602099c47f1102 0x4cc35f41cb8192 0x8161dd87de8403))) (q (q (w 0x16602c806302f5 0x81e3e3863f0e85 0x1660d28059098d 0x128a1c1c1331171) (w 0x4cc1d043bb8266 0xf3e099891a8743 0x22fa1e9c1331239 0x4cc4e743e18266)) (q (w 0x122609984f4880b 0x12ca247c13313c1 0x4cc00744a38266 0x36099800c801f) (w 0x15c2004c1330011 0x4cc4ec44b38266 0x13be09985da897b 0xeba27ac1331261)))) (q (q (q (w 0x4cc22c43af8266 0x150e0998b5a88b3 0x1b8a2abc13316dd 0x4cc38245618266) (w 0x77e09981de8ae3 0x2f622bbc133177d 0x4cc5c3458b8266 0x16ae09987448b53)) (q (w 0x286a2d6c1330eed 0x4cc28045b38266 0x173e09988008a03 0x1ada230c13308c1) (w 0x4cc35945db8266 0x1176099845c8bdb 0x1562301c13316b9 0x4cc1cf45598266))) (q (q (w 0x130e09984c2873f 0x121a30fc1330db9 0x4cc49d44878266 0x16e099805a8c43) (w 0x1dc2276c13309d9 0x4cc01e46238266 0x15be099856e807b 0x164a201c1330805)) (q (w 0x4cc14d45938266 0x4ce0998b268537 0xff408e83c3023d 0xc842ab84308787) (w 0x1bfc1a042038406 0x155e2da87f887fb 0xea42e385bb0e75 0x1bf436887090a9e))))) (q (q (q (q (w 0xe341c5857b0682 0xb9441d80350722 0x16fc2ab8841107a 0x8642d4438b806a) (w 0x76c24b438d8406 0x6320bfc17f0302 0x35a1c8c081027e 0x2ec206bc38b01d2)) (q (w 0x141431943a986d2 0x3bc10444918922 0x2224bc77d0f72 0xa5457c42198432) (w 0x213c2bc875e8a0b 0x16d601488348aaf 0xb220aec15d0d55 0xe0c0da42c9924a))) (q (q (w 0x18ce401829f0b8f 0x294a046c1cf0119 0x18fe1c584e309c2 0x2c003860515e1) (w 0x1e42302c10b0286 0x13942154663837a 0x1ca2272c27109a2 0x12c43c346778402)) (q (w 0x1a8e11c85928d0b 0x1852101c2030431 0xdbc1a842198b1e 0x1ace14187148d57) (w 0x10e41c8855506ed 0xf4426882710cb6 0x24ac0c446b78716 0x150c57b42f785ee)))) (q (q (q (w 0x15dc43846bf8012 0x1b063e189130372 0x1b1e0af81610db1 0x135c116861b0ead) (w 0x24a435d85d905ae 0x1f0c41a887f0fd2 0x1c5236ec38b0f4a 0x95c1fb46e38bb2)) (q (w 0x8b4055869a87ef 0xb5c32d82a904c6 0x82428d80950dc6 0x1f0c43f87e907a2) (w 0x23542ec87a5106a 0x2dc1fb80958716 0x5340af8157025a 0xc4c258889a8157))) (q (q (w 0x191c326820d0e3e 0x82434d80f5009a 0xd7c28a878711aa 0x1cc432d890f06c2) (w 0xab41e8857b0a36 0x4b443f87e9016e 0x57c41a81570f86 0x2084446814d0f4a)) (q (w 0x93a055c38b0156 0x344065846f0c3a 0xd42df80ab0197 0x4d20abc5ad0157) (w 0x226c43883150366 0xe8426f84ad0266 0x1e1c24c85f7092a 0x43407e80cd0f86))))))) (q (q (q (q (q (w 0x2ac26c8a0d0ac2 0x3360ab882108f6 0x2c55083af0135 0x43605580d5000e) (w 0x1e1a09ac3af1555 0x2a3c04a41578362 0x2a443843139766 0xd7e36e8892862b)) (q (w 0x4d20abc6c102ad 0x354003800b1542 0xd43a78ae481ab 0x11dc05582e50016) (w 0x35617280ab01aa 0x2a209ac52d1125 0xc4a1b0c92f154a 0x33423b80ab016e))) (q (q (w 0x13e40be40cd81aa 0x1b8c1ab80df039a 0x2ac06680d50e2a 0x5f4258873c82fb) (w 0x33407c82ed148e 0x4341b0417d8156 0x74c46c8871014e 0x5f44108c2f120e)) (q (w 0x2ac005800701f2 0x1b8a053c0cd05ca 0x2dac49783090c0a 0x354172810d0136) (w 0x33461781a50216 0x1d8c0e388708157 0x1e1c42981cf03a2 0xc3c33187a51292)))) (q (q (q (w 0x29c3c380ab1042 0x20d417280370d62 0x173a053c0cd01aa 0x233444940ab8972) (w 0x6a429040cd90a6 0x6940ea87a510e2 0x2514515819d12ee 0xd407c80a710c6)) (q (w 0x2384255887081ab 0x9c406a8143014e 0x50c255848d10e2 0x16e43e540d581aa) (w 0x4360d289a281f3 0x198c0a1c7170a35 0xcc43d285d9026e 0x198a0bec0370d62))) (q (q (w 0xa2415841c7861e 0x21c4284871b0c36 0x6940e781d10ec6 0x1fa401b86b11346) (w 0x218c06a878710fe 0xe2c1728853014e 0xa260d28b3483a7 0x7440d484d110e1)) (q (w 0x208414489a3011a 0x5f20e9c2e503a6 0x74c06a87870216 0x71a0bec0a710c6) (w 0x3543c380370d62 0x5f441081d30f4a 0x354162883481ab 0x6c41ab81e481ab))))) (q (q (w 0x3543e1814b0d3a 0x6bc1c1876282fb 0x218c0be88350fb6 0x5f606a87c3014e) (w 0x5f60be84ab0f0d 0x123a055c0ab0c41 0x74e2808529089a 0x14a42db84330199)) (q (w 0x1b4418f8465049e 0x1d8c03f85790cea 0x214c17d83230706 0x29c431800b03a6) (w 0x5f441080d50f86 0x19b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,120954399686688),(1,193138594659002634868287946758),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,8264798949741574537249),(14,93702598165047054264844328),(16,121510666289266),(17,120406120915058),(18,85772108693537),(19,120408737988662),(20,1080966727188471920),(21,41210814522687379435491578781647724576),(22,1035943376841785487),(23,115456573587507),(24,12214755382),(25,8486448143090188738710),(26,174),(27,413),(28,12550791327),(30,810745251450986635),(31,127007687368839),(34,1121499123834839191),(35,53199119357152700186869899),(36,74961887160650264221007992),(42,86871888756769),(43,4462669911486872350414054800654482),(44,67707963380129261694312481),(45,72544183266517527542603921),(48,102816619053134),(51,409860003831472142),(52,87971601719431),(53,96217938993297),(62,7890565457472423925014783756255249),(66,119856365101171),(69,14295646322),(70,100615985537169),(72,1080947483117223969),(74,594267439737468364271726575634),(75,70730425570698803507068954),(76,75263897236610637752328288),(77,1035948324644380819),(78,62126165319697),(80,986391134678147211),(81,10551893411576533925905),(82,6936818041062712983666),(83,131956093378672),(84,9150666050926625734753),(85,1013423726350540953),(88,134702591017075),(92,3568508561317665513105349144517811958295216138),(96,792729752825872427),(98,544757696257681158551681302668),(99,321263112565330333312722423503567937839244),(100,954879131560116373),(101,1035948321221533810),(102,72543850932373181688594544),(103,61484137579594074254026127533993844763),(106,131952066846832),(107,15089589791725851959306),(109,120410080764061),(110,1115127104275570395223909618900013957127421958),(114,9150404802557564420126),(120,9774940824157369249809953751065190916739494461450),(123,14462490561363849658374),(124,113811735601266),(127,32438948806682),(128,9150409306712719835270),(134,87421711704097),(141,203417369329699),(147,62870046267196970477142156),(148,842273197487636595),(149,6789108968389117878408),(153,15101305051),(154,8855491060922825105507),(156,117570471193471488694116358),(158,3568255355678995814374085643310471410817900550),(161,6752183903911110189082),(163,842260552030011537),(170,6457112614357624340626),(171,8855148810440888557599),(172,8634062628074497851506),(174,986391133402808455),(177,6752310067930112245898),(179,1116994972370288697),(180,12765561280206010277919),(181,8634062628074497925258),(182,8043618172539877081231),(185,58830449360938),(186,136351186878542),(187,1116994974383554617),(191,4969747492410194540301355496652940),(195,2028436574840827119644608366379039),(196,1288047087694594070),(197,1288047087694561294),(198,1288047087694594062),(199,193520556703776),(200,5387097863744825597977),(201,517973337956999210),(202,1008919576832491553),(203,120410080518298),(204,15100739608),(207,37221954002063498661132540487446659206),(209,70730646877534465519370282),(211,100066028052534),(212,1080987069696835665),(214,1080987069697146934),(218,86871620321313),(219,436899746691670033),(221,6510305309),(223,193520556802080),(224,12214255649),(225,720663362091032715),(226,1441218405239021600),(227,1441184320042803225),(229,4462655063157798265682611194232972),(236,544756488992145071750031548561),(239,123709823328401),(242,32989040082969),(245,1035928528602734689),(247,91819019944070),(248,94018043199622),(249,69521277926230652866912298),(250,108203325485551235583762470),(251,14905419600110310195234),(252,92918531571846),(253,1053965468711075873),(254,14698586266),(255,1121528264047124661),(256,15100747921),(257,1121499123834781831),(258,8264852994036614610977),(259,931005871429744089640752521246),(260,17594266632214),(264,1324087979945549830),(265,252569993078367505851036745734),(268,74961518338375825359200371),(269,1558296054712582170),(273,1558296054712647754),(274,353),(277,1612345298024603689),(279,66499000698567076326113426),(281,1058472916428152946),(284,15705358563),(287,67706339863979995392180257),(288,12986944727088460570656),(289,12766097209112027160607),(290,4026990640),(291,61479228978965162202083722805155078178),(295,1035941174060408946),(296,1342130966025822218),(299,227),(302,1058470171944525996),(303,1558295504352788506),(304,1053944578930204810),(311,120407194837145),(312,6510313504),(313,8855148803290304872478),(314,74962256073004392680521758),(315,8264852966541709492246),(316,136903963025522),(318,1053963273782313099),(320,8080511661237051899962),(321,55310570122401846132989978),(329,277328793864097631546246447120),(332,916146359274931756155043266610),(333,1017937225542230130),(334,6789226074074258546785),(335,86871888822305),(337,579404301285114318522814611562),(341,270246216292581401),(344,123314123386406114666496032),(345,1441218403963764753),(347,101167352160403),(348,100617462112370),(350,102816485367922),(352,102816619585650),(353,100617327632498),(354,1532063),(355,837769598330101906),(356,990891985593319539),(357,837768498751094899),(359,409868250168680467),(360,824254950284402785),(363,8855274911783164182576),(365,126034796609696959604080660),(368,1035914782559707169),(369,2292159902540304564307206603030560),(370,207),(372,123155504037921),(375,4126125166018348756271647798104106132606124066),(378,986403777719517217),(379,16926990841650492131721238),(381,102816619323506),(382,62129386946608),(383,14831853600),(394,74962256289213461296103536),(399,1080964526017429616),(401,8855419042361449373723),(403,1098991022443438237),(404,1008926173902356513),(405,136351858475160),(406,3449203),(411,52177229451551811489398441050619756571),(412,7505387856700126030729720984199195),(413,71952335094390630085134960507564015639),(414,4746623645332425819207001845456928),(416,424),(417,123709756686490),(431,39881586417956183617918227329663049746),(432,594266533781059005534419599457),(435,247606446115877198397983440924),(443,117269494288334069109948482),(445,1117014218320576540),(446,12550758539),(448,481935193277063238),(449,15100780689),(450,2176968032515577339926),(451,269902968788146322503121567778),(452,175925618933792),(453,67),(454,9187320822454533054599),(455,4206317070399232958482),(456,10551947481160811274251),(457,1630361895557636173),(459,32040223802813787805122570),(460,1646745),(462,1504246261309063182),(463,129207717011571),(464,14228750536),(468,842272646657949843),(469,544997683828817952),(470,842269348122902642),(472,1013430326775996573),(473,127007485812883),(474,837770147750010995),(477,2040012),(478,1053921485226065969),(479,5903674262249672941592),(481,25577393817149227866545685442497480800465225596934),(483,614090803521065538154591576161),(486,231),(487,123708950970521),(488,428),(489,15101305032),(491,57491443542417847953778846112267059206),(492,544988887400284185),(494,16376365229),(496,1671321),(497,1121520564311597170),(501,1099010266178748593),(502,136901480038553),(510,359),(511,18438295717155610491609113),(512,1504245711217672206),(513,990912328572190834),(514,1013425378772484246),(520,1099010266178748588),(521,8117409652434141126712),(525,8117517755320221515890),(528,53332488618016),(530,10551803340134145040406),(531,30790016974870),(532,8121122872),(533,8855419053355559501905),(534,87421308977176),(535,13577348635934461648913),(536,1121499123901980838),(539,123314603015258981840576578),(541,886437612163849164542370693178),(545,235),(547,69521278336081311319507059),(548,102815814008966),(552,14698569842),(553,123155503128600),(555,123155503652897),(556,123709286916241),(557,72544293987523164351414387),(558,132506251927705),(559,136903896244412),(560,132505379938449),(561,123707273224246),(566,1522266157712302098),(567,124259512238194),(569,931005871429852189225948946510),(570,134155586912370),(572,14161174642),(574,981901281160478835),(575,241),(579,1013424278790725789),(580,14832853192),(581,416),(582,1080987066341130273),(583,1843404),(584,129756667805853),(585,6899911046515867697290),(587,67705675754146449611554842),(588,134154512908402),(590,1117027411990839411),(593,16711950540),(601,16711901298),(602,4169432579003828797472),(603,842271545871089778),(606,1810641),(608,124808731189362),(609,995415924575223923),(610,10201333784),(611,123155906789409),(613,7600878292668978028559),(614,981868287690743863),(615,134705409843314),(616,6510215200),(617,517972787932479526),(618,63779392733266),(619,1441184320109928477),(622,120410617364555),(626,8855419053355559026717),(627,120960306487484),(628,123314123386407213708361757),(629,247616118703174372530829410332),(630,123709756219537),(631,14832697501),(634,120410617757896),(637,517946396431851546),(638,1013393482733314071),(640,15101304989),(642,6457139642003507781767),(643,70124486732194071538966663),(644,53330005327897),(645,136904633532440),(646,12987052816778052313120),(647,16712114290),(648,66528239034471),(649,4462655056206179551408873255616652),(650,10551785325185745502233),(652,8634058098081557733406),(653,32989308665882),(654,66526963695648),(655,544988887400448032),(657,124258908258418),(658,67705749572681483053834336),(659,102815008792729),(661,120409074057373),(663,355801964828868625),(664,10551974489564368805902),(665,117110606110834),(666,206716307144760),(667,15436898419),(668,136355885244595),(673,842273747646120104),(674,1657386792259280913),(675,7600896290027943182368),(676,136903291977842),(678,851280397144834163),(680,9150418327108396056727),(681,13208413754460270542886),(682,117570471175457090184601610),(683,86446682532540587306115098),(684,1013430877135569011),(688,120406859235442),(689,8855446074959296151584),(690,13208413748962376736809),(691,4543774787472882829970784222544007),(692,792356586808438597562869219360),(693,517946946456313882),(694,112443752355270242096021554),(695,4462655062553777987662172801679512),(696,1121499673657581682),(697,12683968544),(698,1117024664621465800),(699,123705595469969),(700,1288072926217846801),(701,420),(703,842273747042017394),(706,486447589735653418),(708,9187496483181905231986),(709,65893098771575330949005467),(711,130305953980587),(712,206716307046456),(713,1017933924792713330),(714,299615948062349129859136503840),(718,206716307144808),(719,1639371844329496620),(720,6899902032168378056819),(723,129207381631133),(724,98967590625448),(725,129207717552242),(728,986375740105891990),(729,1843421),(730,1080964527627829306),(734,66528037625912),(739,1013396788114292769),(742,931005871798895180185370263648),(744,8121024568),(745,788223402808057895),(746,1657386792259289136),(747,136904365981810),(748,1080966175620202557),(749,8154253602084701175944),(753,63779392602162),(755,1693419988130267192),(756,134704335839346),(757,136355884990579),(758,7711459685072970612876),(759,86441553675610017862246425),(760,436892596644823057),(761,1117025213437550707),(762,136905037152370),(767,828762946549137542),(768,1675405039931916340),(769,98967590600871),(771,3579028655864109285398),(772,66524144861216),(773,123709018071197),(774,1121528264315601077),(776,837771247731761298),(778,1117022464725647475),(779,15168348274),(780,481935743771099215),(781,1441184319908610073),(783,9187496483181502464114),(785,56524034363531698291957874),(787,62128917176352),(788,1585329197751590944),(790,129754922918058),(793,10604445729),(795,8486448143088577929369),(796,409860003831472150),(797,124259512262770),(798,175925887369248),(799,289712427268423716297037643828),(800,15101296844),(801,6863013045421294633075),(802,856711332602670283501880361034),(803,14351864145614343323654),(804,8265127720761850642528),(805,14499438098204019736582),(806,14315123789751604543522),(807,70730646958599258543751206),(808,14942159955973048975366),(809,15089733908562725388294),(810,15089887040847405711394),(811,86445058993852977741291542),(812,66528238559257),(813,3514655),(814,3547451),(815,1117015863494377505),(816,6863013050369096867955),(817,1441184320109912089),(818,3449113),(819,3514649),(820,3547417),(821,8043708259925788049435),(822,6899902034917157068915),(823,3383583),(827,1117016414861008953),(828,3547423),(829,14499591230488700059682),(830,104576031409769848825667615),(831,14794739135668052885538),(832,14499591248083033849922),(833,554663030920027897868583698464),(834,136905304703000),(835,10884029392041627942946),(837,1751932143837470730),(838,1121520566123569266),(840,74962256307208068395270259),(841,100615985512590),(842,14315123807345938333762),(843,124257364500594),(844,481935193277063182),(845,10551803340134145040398),(847,136904365719666),(848,3547447),(849,8634112174819372351602),(850,3416379),(851,134155586986098),(852,846779546565165170),(853,102815948423322),(854,792375319070627035314632597536),(855,711649014735487006),(857,6751778579393078878234),(859,2028481148238765635681188743208983),(860,842274297670320242),(861,3547457),(862,14647165200672710262850),(863,6899906536868590977159),(865,136903963140277),(866,116010826260627),(867,8855423546513719083120),(868,120407999996018),(869,9150638968851158327395),(870,1441184869798633497),(871,1053962173398212751),(872,3481935),(873,3514703),(875,57128644878783260614418486),(876,1080944184179867760),(879,911198830801367131686362013713),(880,3514715),(881,8855274910680699306016),(883,702641815480746012),(886,67707963312575267686416417),(887,3758489632),(888,1116972981198831736),(892,409871001766641678),(893,96722330548270654896406560),(894,3449191),(895,3481959),(896,136903963148402),(899,3416427),(900,3481963),(902,33853944681719847509622818),(904,355801964828901393),(906,4026990624),(908,175925887434784),(910,1116992773749678110),(911,11437499272096421175334),(912,986376289995858059),(916,136351656902713),(918,199018785882147),(919,134155184070813),(920,517946396431958042),(921,66496823744058005826723980),(922,931005871798895159290219675704),(923,931042139757982528365619109949),(924,569514684614002638224878649459),(926,1117024661197946937),(927,1080992564973051965),(928,950359589014364275),(932,986375739636015218),(936,123615100291544634567647238),(939,1193225992035504769351963476334033625973735442),(944,4026925088),(946,6863017558368448749683),(948,123155772538913),(951,7785363769252576936051),(964,124255217016946),(968,1441184320109936669),(969,9150648031032437604531),(971,8043618172539943247899),(979,120960977551474),(982,32438814507037),(983,32438814482449),(994,1044962120431878259),(996,842273747041992818),(999,29922832695026112912244742),(1003,927821796849270862),(1007,1008886590141939808),(1009,101711335620639),(1011,1080967826968477808),(1013,9150666047629634240544),(1014,6936818044912748806259),(1015,1013430875927601309),(1017,123709018054809),(1019,56826413324833400894414988),(1021,1103481976277581939),(1022,1080950781651591198),(1025,123155906756641),(1026,8634112177563386011744),(1027,119860928594035),(1029,50031738830877),(1030,62126433763345),(1041,96723216208173269390852128),(1047,1080959577744670752),(1055,17594266599438),(1084,1116992772810154000),(1103,102816485294234),(1104,123155772473377),(1105,1116979579207491614),(1106,196819561537571),(1109,100615447625752),(1111,9150621011627119288416),(1113,10551947470165694996502),(1114,708176663915671796788658708502),(1115,3449209),(1117,8855148803290573307934),(1118,8264979067335235330075),(1120,120409073991837),(1122,842273747645841542),(1123,8486484160886587252763),(1127,927827290380279867),(1129,594245071879327059109264850984),(1130,1080950782457413665),(1136,8855419025868775497821),(1137,15101026477),(1140,7261360160768999016160686343028808),(1141,10551974509357457203214),(1142,123155906691105),(1144,1013406134097330321),(1145,1396182408629731366),(1148,1099006964556718218),(1149,2629947),(1151,102816283861146),(1152,87971601793177),(1154,8634112156672665083962),(1155,123705729695897),(1156,3514721),(1158,123708816728209),(1159,3449143),(1160,8634112154473641828406),(1161,1080950781652107297),(1162,1008910230916694074),(1163,87421711753355),(1167,120410416455834),(1170,14765433011),(1172,432),(1174,819735405792378934),(1175,1040432131183337622),(1177,1117015865104793657),(1179,10604478497),(1180,1932094823784333338),(1182,824241204979908742),(1188,120407261962387),(1190,3416411),(1191,1013410532143898771),(1192,1630431714076123171),(1197,1035930179346415677),(1202,8633787858466026315806),(1204,8265123215508995563547),(1206,8486340030308973068315),(1209,3481969),(1211,87421711761561),(1219,123157516910649),(1224,1117021357562339383),(1225,136349642858551),(1230,990912328639144095),(1233,87971601817747),(1237,15839494261),(1239,986388934379659398),(1241,1099010266179010764),(1247,11585073225236054728730),(1258,14094229639),(1263,15089945614031377539106),(1265,115462613680263),(1267,104576031436796394391986205),(1268,136351858401432),(1272,100617260679225),(1276,15839494205),(1280,7600896314770914394139),(1282,134155519877308),(1283,14094508182),(1286,120410617782426),(1287,6973675491067398676618),(1294,8634067138824709456076),(1298,1666430276136091730),(1301,788217356233130129),(1304,13577312604388730871887),(1307,30225285546889652440727562),(1310,5756041752418271895585),(1311,282280555164959807612756787240),(1312,1040432130579177622),(1313,13355924648406880313355),(1322,13208413754460270772294),(1336,109412029908202684592807978),(1337,10551893412126692425745),(1342,901329760518984575619112189995),(1345,130306826453197),(1347,103366643761299),(1355,12322934001327489499150),(1357,19949416044135956002979846),(1364,788217906391621767),(1365,1035943376841785478),(1380,833262149740863630),(1381,129754989502557),(1385,6826119562222281891975),(1390,115460466196614),(1394,8634062630277010899082),(1397,100617260753031),(1399,986391685037899935),(1403,102816485359786),(1405,788223404620783751),(1406,12987016787981905813536),(1407,13577348635934797389872),(1410,136905036882101),(1415,12765628834750780792858),(1417,8080601732130087682126),(1421,53330340937759),(1426,6936818041062713122950),(1429,1080994218401956011),(1430,13208386729564038815782),(1431,8486430113845990285446),(1432,1035941174060302419),(1440,788217906391654539),(1441,1765440743427858438),(1442,6789226074074862731402),(1447,1116991675178483832),(1448,13355924648408021327914),(1451,101167352135833),(1459,101167352037511),(1461,101167352135827),(1467,247604330274300416515931127814),(1468,11437499272096421175318),(1470,102816485359770),(1474,846779546028318867),(1476,927840490828922958),(1480,8265123242997524987979),(1483,1008905284121591904),(1497,120410617389210),(1500,87421711687819),(1502,8855148809893817745441),(1508,1116992773615460380),(1515,103916131229862),(1517,8855419025868774957083),(1523,8117346603139205382289),(1524,981871590655615111),(1532,6899906528621179781254),(1534,1117005969499996217),(1535,1080962878159519856),(1537,7018293135022669957784852675117087),(1541,1080947480969617441),(1548,9150593983438795243670),(1561,65893320078456071998587026),(1579,9150593983438795227161)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2443204 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11e45ff82e70931 0xc0c183823713d2 0x9e20bec2c301ce 0xc841928bff0a06) (w 0x8de1ab82aa83a7 0x143c397862f0646 0x20840ed87870a06 0x3543e180a703a6)) (q (w 0xa401a41d3819a 0x1f0c0be82088053 0xcac014832301aa 0x3543e180a703a6) (w 0x2dac06681db034a 0x1704429417d8586 0x1b34358866f0146 0x1c0a580a506ae))) (q (q (w 0x7743b18787006a 0x76c0be882109fa 0x28e06a87c3019a 0x20d419183ff0555) (w 0x5f4410830f0146 0x3340d281db0f0e 0x28e06a87c3014e 0x2fe2052c1db0155)) (q (w 0x2ae00580070296 0x10145ff85eb064d 0xadc2548033140e 0x2ac05187650d8a) (w 0x1932066c00b063e 0xe24323835b051a 0x1ec184861b0e32 0x19c06686b1002e)))) (q (q (q (w 0xf3401a80370c72 0x218c43f87e9016e 0x20d405380d50f86 0xe2c3b187870156) (w 0x1a6444940ab8706 0x1d8c429839f00fe 0x1fcc10083cf0866 0x29c43180ab03b6)) (q (w 0x2ae05180d50f86 0x6c43c385771225 0x2ae06a87c30156 0x14a4226852f10a5) (w 0x13f40d7848f0a02 0x1e1c3b180ab1042 0xe0c06a87c30956 0xc8c15682f6819b))) (q (q (w 0xea42f5417d906a 0x52c281872f0952 0x6943c3830f02fa 0x208425584fd019a) (w 0x3543e180a30156 0x12ac27e40a3814e 0x123c27f85288157 0xc742098094819b)) (q (w 0x2dc25485b31136 0x3543e180a317b6 0x2562558787014e 0x6be41084fd0411) (w 0x74e1ed8a7d16a1 0xbec01a85bb06bd 0x12ac5de8787016e 0x25405387c317b6))))) (q (q (q (q (w 0x2ef40d780d50146 0x29c3e18bdb0956 0xd204ac0d50146 0x254438800706c2) (w 0x1522051c0fb0586 0x306207dc4790586 0x11e408780fb0116 0x22e05180950586)) (q (w 0x6fc16983c10c7d 0x22dc37485350b22 0x181c17b86730cde 0xcfc41a40a38312) (w 0x18fc15084b705b2 0x63c2fb83c10932 0x22dc37485350b22 0x19c4339866f0d4a))) (q (q (w 0x11e443f800b000e 0x218c04a88711136 0x1ec22540fb814e 0x1af42aa86d50722) (w 0x6be1c584e106ee 0x63c0d783c10ba1 0xfd4431887f0fd2 0xf8407d818d044a)) (q (w 0x226c05180ef0f0e 0x29c431809510e2 0x208406a87c310fe 0x9c443840a38116) (w 0x1cf405140fb812a 0x1f0c0dc808b01f6 0x28e04a887101aa 0x6fc26f82370e01)))) (q (q (q (w 0x3bc0c4866f0dd2 0x208405186850366 0x21c406a87c30116 0xe2c328408b812a) (w 0x3ee1c586528147 0x1a52112c38b09d5 0xe2c34042378716 0xa261c5864684f3)) (q (w 0x1d42161c38b0c95 0xe2c54d42d38716 0xbee1c5855485ef 0x13a209cc38b0271) (w 0xe2c2ca43138716 0xc9e1c58756863f 0x2e206ec38b01b9 0xe2c0c340b98716))) (q (q (w 0xcfe1c58436830f 0xac2001c38b0005 0xe2c09e42b18716 0x1f61c5807c827b) (w 0xdda078c38b01e1 0xe2c171435f8716 0xd861c583c285c7 0x1ae4410830f0d09)) (q (w 0x1c6418486250476 0x23840df86f30d76 0x143c1ab83710fce 0x8ec17f87008477) (w 0x1cbc470423b897e 0x175c233822309be 0xf4437084bf0a1e 0x214c449823907b6)))))) (q (q (q (q (q (w 0x1582111c5bb0b7e 0x12c0c443778d8e 0x19e433480b90a62 0x6fc4c986f30d76) (w 0x137c1dd88210f0e 0x28340738117020e 0x1fa443f856109b2 0x6fa1c5c1b908a2)) (q (w 0x1994374811d02e2 0xaac28a86730cde 0x4760dc830f01de 0x5c61608117060d) (w 0xa5414b863b17fd 0xf942b38239006a 0x100c27a87630812 0x214c1db85f109ee))) (q (q (w 0x41c1f089e3093e 0x1e9408e87870732 0x6141c5812d02a6 0x5c4410802310e2) (w 0x1f0a08ec45113aa 0x8e011811d02ba 0xd5c1ec83bb1135 0x21c40818aef0f0e)) (q (w 0x136426f8377141a 0x29c36c86c908a2 0x46208ec0230d8e 0x1b243e4811d07c2) (w 0x1b1c1bb86d9141a 0x8e05384510046 0x82208cc4510686 0x1e940d58119025a)))) (q (q (q (w 0x39c22880230762 0x1f0c099899c8233 0x46601184510232 0xa6c1db85ab0471) (w 0x8c08c8377093e 0x51c3d2402388a2 0x6c40de80910f86 0x116406640918f0e)) (q (w 0x128401c882f03ae 0x2443c3889b063a 0xc7420984a90956 0x12ac3c384a91136) (w 0x1f0a01cc48f09fe 0x123460581b90a4e 0x10740c6409190e2 0xe44144813b059e))) (q (q (w 0x196c1af81470f86 0x9c40d484390f4a 0x4c28e84e507a2 0x8ec44d87e910fe) (w 0x244438802310c6 0xd208cc8530072 0x8c27287a5075a 0x46401c809110e2)) (q (w 0xbc213403985ca 0x1cf4073849b0852 0xbe41080391136 0xbc254822310e1) (w 0xd4172802310c6 0xb9c05840238052 0xe60c28796805f 0xc52048c51708ad))))) (q (q (q (q (w 0x21e2058c4b10956 0x4663b087190522 0x136208ec9290d76 0x99c17b413388a2) (w 0x51e1ed8b510b02 0xfe11c84c1007d 0x1c520aec3fd1659 0x3e412741718612)) (q (w 0xf7c52140f98216 0x36415382da8217 0x19ec1ac83190bfa 0x84434482c304f2) (w 0x51455486d881b3 0x3ac3c38977039a 0xbec14487c3016e 0x20d42ec83590c9a))) (q (q (w 0x2352075c7e910fe 0x8220abc7c302ae 0xbba0d5c51b05e2 0x14b41ad86ff065a) (w 0x1d841a0857b0dde 0x1fa443f88930c12 0xc3c077817c8363 0xd6c026839682fb)) (q (w 0xab428d873100ce 0x372111c30b061a 0x1ac4350824d0d5a 0xdc494873100ce) (w 0x1fa443f888d0362 0x15ac41a423b9126 0x90c24c42798646 0x143c4a6861109be)))) (q (q (q (w 0x19c404585710e02 0x12c43c385ef02fa 0xc8c17688350bb2 0xd82045c35710c6) (w 0x6fc0c78015027e 0x242408f81890a62 0x3bc0d986670cb6 0x47e144864c802b)) (q (w 0x1eca0bec06b0069 0x1324512418f8372 0x6e637486288367 0x712121c04d0005) (w 0x214ac9bf11f6 0x4ec07d429789be 0x35c41f82090106 0xe443e688190562))) (q (q (w 0x108206bc3d10cb6 0x1b4c21a839d07f2 0x20c1eb429b87a2 0xb6438c42a7831a) (w 0x1002155c601062e 0xa9a16dc083074e 0x6be104818d035e 0x6ba07bc2c301ed)) (q (w 0x196c21a8439087a 0xa4a0d7c3d10dc2 0x23cc1ac835b0452 0x19a153c1c50c12) (w 0xb7424c42c380fe 0x268c29242dd85ce 0x128428080c485cf 0xbc65548034818b))))))) (q (q (q (q (q (q (w 0xd218ac807093d 0xc5e0d0809f813e 0x171a089c113034a 0x44c1afc9370956) (w 0xb86170886c86c3 0xd20c7c18f1055 0xec057808f811e 0x131c1f08077034a)) (q (w 0x18cc08984ab11da 0x12ac476403b8226 0xe2e250845886ef 0x18aa1cbc37f05f9) (w 0x200c1f0840d097a 0xe6608983610076 0x157401b872b0b39 0x12c432f821d0ab6))) (q (q (w 0x133c08983611006 0x144417083b7093e 0xbac24e83750012 0x41c26383990bee) (w 0x11840ab84b10cbe 0xd844768803094a 0x12f427381130076 0xd84401803b07c2)) (q (w 0x53417a403b8226 0x65a083c4c708ee 0xec083820502a2 0x1f142e14113898e) (w 0xf2c1e2803d046a 0x10c05780ad08c2 0x38c5f383a1001a 0x17c1f3813301c2)))) (q (q (q (w 0x164172815107de 0x41c10284f900da 0x131c401803b034a 0x12ac021c11311da) (w 0x15202cc0430b8e 0x10c02c829f09da 0x16625581988087 0x56c0a486e7037a)) (q (w 0x6944a4803b0686 0x1b9c27d81c080bf 0x56c0a489af0502 0x6944a4803b025a) (w 0x672056c05f08a2 0xec37381bd085a 0x92083c1a51292 0x69408389010e42))) (q (q (w 0x1fbc2b78486820f 0x2b4083890109e6 0x17e0d2805f08e2 0x724229842d0b61) (w 0x6944a4803b0fbe 0xba2056c04300be 0x2b413781a50e42 0x1f7a056c04300be)) (q (w 0x40c0cd8087147a 0xec05687691142 0x10c02f81a51292 0x52451e8648810f) (w 0x252402f808702b6 0x10e01d81a50086 0x228402fca2b0069 0x242043c7690206))))) (q (q (q (q (w 0x17c04840ad8206 0x281c1d0405f815a 0x69402f82e68123 0x434008405f810e) (w 0xba40d281c30076 0x312008c08700be 0x644255814500e6 0x6944d184ab0332)) (q (w 0x12ac012405f8076 0x9402f848e804b 0x69406640258022 0x4601280110716) (w 0x1ccc23e402586be 0x17e1cd840b081e 0x1ce1ba83730019 0x17e02f80d308f9))) (q (q (w 0xe8c1c085b703f5 0xee419481950866 0x4401283c50076 0x26ac21440878086) (w 0x22bc1cb40ad8622 0xb8405480b10b7a 0x200c258865f0076 0x18c452080728163)) (q (w 0x81405681c10162 0x69424f805f08f2 0x197c26384330076 0x23b423084bd0962) (w 0x200c1f0840d094a 0x914143823e80bf 0x5ec188835702da 0x3f409181c100ae)))) (q (q (q (w 0x69402f81250212 0x197c04384c70086 0xf8420784bd0962 0x15e00880251006) (w 0xf8202fc2850069 0x4440188ed089e 0x29402a408780ae 0x15c0438455036a)) (q (w 0x4431940558022 0xfcc01e80b280af 0x31c20b83730d9e 0xf6c2c08597006a) (w 0xca40d281fb0a5a 0x131c4768077032a 0x21c2d28614810f 0x129425783e109de))) (q (q (w 0x131c170848b0e0e 0x1540088043004a 0x93a012c05705ca 0xdfc57f408781fa) (w 0x165c2d181570b7a 0xdc38983e9082e 0xa1c12240a58cbe 0x4b40f581d90e3a)) (q (w 0x191412f87b906ae 0x2940fd83db0cfa 0x1b8401d81a507c2 0x1b432f82e107a2) (w 0x154555846711da 0x10c194818f0042 0x15c0438205032a 0x9449b803b05ca)))))) (q (q (q (q (q (w 0xf401a40a58022 0x1b40708121016a 0x2bc0208072815b 0x5ec0c1816d0163) (w 0x81403680a5015a 0x15401d81a511da 0x10c0108011126e 0xb9402b8025010e)) (q (w 0x200a012c0570956 0x9400884a90962 0x1604240838e804b 0x1b84383821b04be) (w 0x105c2cb83d10916 0x8cc0fd83f307b6 0x4b405b800b0a96 0x702005c1950652))) (q (q (w 0x2c01a892f0ad6 0x3441d98357031e 0x5ec0c184ab025a 0x12bc1d084ef00ee) (w 0x1540088043034a 0x37c01284a501fa 0x4449b801106ee 0x60c0b681268017)) (q (w 0x23b426381a50dda 0x10c257805509de 0xec005820500da 0x4425588ed098e) (w 0x8140448034804b 0x12ac476803b0016 0x1b401280b10022 0x12ac26388ed040a)))) (q (q (q (w 0x4401d81a50016 0x2e008863300aa 0x5e2008c3710dd9 0x1aaa012c0e106d2) (w 0x1fdc102814f04aa 0xec0d2807506da 0x23b426388030016 0xdc41a8800a8087)) (q (w 0x15600584c7029e 0xf241d0840b0021 0x17405785ed01c6 0x94006804100aa) (w 0x200c00581a5029e 0x4602188ed098e 0x104095823d0bb5 0x37c012817b001e))) (q (q (w 0x69400882050296 0x131c401800b0076 0xf82008c04311da 0x131c476801100ee) (w 0x2c162835f1006 0x1a842e982f88017 0x24a4187850901ce 0x1ac04983bf0342)) (q (w 0x2ee449681f1006a 0x73c03489a305ce 0x189c3c34011811a 0x2c25889870ef2) (w 0xee2d285f4804b 0xb4a020c6b70c71 0x6c26940438106 0x14c0b940198032))))) (q (q (q (q (w 0x94c01a405180a2 0x12e02580b880ab 0xe2202bc29704e1 0x13e43ce405d850e) (w 0x196c358804a80d3 0x82441f84cd0cce 0x216c40a83d1006e 0x22f442c404b8fb2)) (q (w 0x1d605386d880d7 0x1f1c38e83ab0f85 0x9640b0804880ef 0x189c44640898de2) (w 0x111426840a5909e 0x1f0c1618762814f 0x72056c8630b6a 0x107410d401d8d0e))) (q (q (w 0xc7433140af8842 0x20b435b880e8163 0x221c35b88248167 0x14ec0e9887a816b) (w 0x2cc41540b98e16 0xf6c16782888167 0xe4440c881f046e 0x2e2062c3d10cb6)) (q (w 0x1434062804105f6 0x90405780b509c2 0x8241c889511212 0xf4432d818d0106) (w 0x2d60558824815f 0x1e54100872909ad 0x8043aa40b98996 0x8a412680dc818b)))) (q (q (q (w 0x1cc438f80f506b6 0x18e403382950c12 0x215c428881317fa 0x212c3ea88270cd6) (w 0x31e49486a1030a 0x1932068cbfd0e29 0xe0c32b40df85f6 0x20aa070c20109fa)) (q (w 0x38e41c81770756 0x1a3a07ec51d10cd 0x1342083c2510146 0xa3c00e410d887e) (w 0x372089c35b06b2 0xa2c14780810106 0x1ca2090c187107e 0xd7408e871503be))) (q (q (w 0x277a08ec7951042 0x28c2091c31306c6 0x712092c53d0a7e 0x20417d41138226) (w 0x89411b869b084a 0xd740d584d6824f 0x4ae01b86b1025e 0x8220a2c0f50315)) (q (w 0x3ea021c83f0086 0x10e02180f501e6 0x20aa0a4c4f10ab1 0x52e41488271806) (w 0x53601a83b503d5 0x1020a7c1f30345 0x233c0f4879b0f3e 0x15a44df87310256)))))))) (q (q (q (q (q (q (q (w 0x1ac417680390296 0x19741e886e1006e 0x98c1b3414b9252 0x7145388565084e) (w 0x20c448280b30c12 0x209c41c883302ee 0xbb4414882d0fa2 0x15ec37e80370d62)) (q (w 0x5bc1e6848b0e0e 0x50405740b38296 0x49a057c3d10dc2 0x17e403f81b70536) (w 0x217c14c82a70a1a 0x2bc3ec885b10ce 0xdc37486b105da 0xcb448783d10cb6))) (q (q (w 0x211a057c2ad0af6 0x29cc15340c7818e 0x1ac3ee886910ea 0x2cc15680c7015e) (w 0x196c01b86b105da 0x1c1c2bd890f07a2 0x136a057c3cd0916 0x2ce096812f06f6)) (q (w 0x4b409780cf0f39 0x39c33080a8819f 0x61445a8825006a 0x16f2093c3d10cb6) (w 0x111c362814b8612 0x20d20abc3b51556 0xd64109415b8a8e 0x23cc145828f01ea)))) (q (q (q (w 0xab43048121038a 0x213c43b87e1103a 0x15ec48780370d62 0x26c1da87de82db) (w 0xbb40a6812682df 0x2082093c47f079a 0x189c221847f015e 0xb942218127018e)) (q (w 0x31e18883aa815f 0xb3c1448469046d 0x42c33e83a50726 0x1b8442480971722) (w 0x1f74437885907a2 0x7d400f82e510d2 0x21d4436887114aa 0x2014035886f1056))) (q (q (w 0x1c1c2bd86fd015e 0xf3423f84430916 0xf341e38034812f 0xd6c07540af88fe) (w 0x1c542b2810b01ea 0x1cf4410852d070a 0x1bf4429888d1126 0xd424587070af6)) (q (w 0x7c06c4127879a 0x42c1c9828b051e 0x10f457e82fd14aa 0x206448881f50a1a) (w 0xdc374881f1026 0x1bf42af88a50e0e 0x49c0b680c70af6 0x122c05785630fd6))))) (q (q (q (q (w 0x2be1e6847f0886 0xab430483110225 0x223443b87e1103a 0x15ec48780370d62) (w 0x2be17280ae81b3 0x161c060c2870181 0x107c21180350baa 0x1e401b87131092)) (q (w 0x63410582e50227 0x33c52a81f5115e 0x20ac43a886d10e2 0x25c057880510de) (w 0x196c37e832d0e0e 0x110c1e8857b0916 0x5ca04bc3cd08fe 0x15b419985830b3e))) (q (q (w 0xd6c32a870f0e4e 0x2be2bd832d06b2 0x4b40a0834310cd 0x119c15782a9064e) (w 0x1fc444384d50bc2 0x160a093c57b065a 0x5720a6c24b04d6 0x1bbc05782310452)) (q (w 0x28a0b6c52d0e2a 0x6340b98017009e 0xabc19a83330412 0x19540fb87270ada) (w 0xf4432d835906b6 0x219a0bcc57b065a 0xce40b483d50166 0xabc2ee8485064e)))) (q (q (q (w 0x1c9c3c5856d0556 0xb543b389df0402 0x5e43b081270522 0x1ac43f888870456) (w 0x1bf41e886e1006e 0x2ce296857b065a 0x1c54377828f02f1 0x110c44b852d0166)) (q (w 0x11fc44d848b0e0e 0x221c3f888911072 0x632059c097079a 0x3a409e80a300f6) (w 0x1934149807d01da 0x13f45bc407d83ee 0x17cc27886408147 0x1754136838681d3))) (q (q (w 0xc6418d837915fe 0xdc38985bd0abe 0x11fc41a87d1105a 0x15f41e688310166) (w 0x59c14880c481db 0x2dda062c7150ec2 0xc6c1bc8aff0b36 0xdc38983110632)) (q (w 0x49e06287d1105a 0x1a2441480e10421 0x17ec3aa867b140a 0x274145828f0bee) (w 0x7c09386ef0e6a 0x20cc48281f50876 0x20d4062835701da 0x25c41687d11062)))))) (q (q (q (q (q (w 0xdc395847f0166 0x15ec37e83d10cb6 0x140c00040e1879a 0x16618e805881db) (w 0x153c093c01f1685 0xa3c0fa852d0cf6 0x1e8c3c7879f0abe 0x16a09ec5d912b6)) (q (w 0xa3403e405b83ba 0x21fc3c3805b0ec6 0x16c3af407d8fd2 0x4f403e809d0b7a) (w 0x196c01b86b10146 0x15ec37e890f07a2 0xd6c1ac835d06ae 0x16625580590dde))) (q (q (w 0x53433d812714a9 0x1db43c1852d03ea 0x12ac3c287870efe 0x71418c831d0636) (w 0x110c02c87150ec2 0x11fc059809701c2 0x15ec37e80370d62 0x1661e6848b0e0e)) (q (w 0x1c6435a88b70b21 0xaa4193407d8abe 0x25e104851b017a 0x20b423f831f0645) (w 0xf3402c88311072 0x11740b380008147 0x18ba059c5031072 0x3861ab86310e6e)))) (q (q (q (w 0x140c0598323018a 0x1c4c39580a31056 0xf3441c8831006e 0xc7c43140a38072) (w 0x219c42f885b08fe 0x170433540b38282 0xe0c3ac80350a8a 0x1ac23f88630abe)) (q (w 0x217c01b87130166 0xe4051814110ce 0xe602c83cd030a 0x28e0df84df0265) (w 0x1a8a059c0370dd2 0x16405941278b5e 0x4ce22883428167 0x2ce02c80b31056))) (q (q (w 0xdc374812d0145 0xd0c5d9879c8147 0x1a62788068827b 0x16405184510279) (w 0x4b4059812f025a 0x45c0f540398072 0x129c1e980e08147 0x20b418f882b018a)) (q (w 0xdc39587131062 0x16441c847f106a 0x16ec01540b3879a 0x372015c185006a) (w 0x61c040828f0516 0x1ec17d833a818b 0x1ee1048929013a 0x226c06281750069))))) (q (q (q (q (w 0x82403380f508fe 0x1fc4433802b104a 0xe402c83cd110e 0x8043af402b8166) (w 0x3da04ec86d0f06 0x376167846718ae 0xa8437780c101fd 0xa741688aeb0612)) (q (w 0xc7437140c183d6 0x2b410083830f0e 0xa0c03e40ad90e2 0x1c4c2ab80ff81c2) (w 0xf4432d80370e56 0xf6c06e867c822f 0x1b8443788590fba 0x206ec0e707a2))) (q (q (w 0x37410084c5063a 0x61404080ad022e 0x8e430b80170042 0x196c0c680790182) (w 0x11fc10480e707a2 0xf3402c82ed006a 0x214c07f884e8003 0xdc389872b0002)) (q (w 0x11fc1e680210886 0x16401c80b30056 0x218c02088208003 0x10631387e910fe) (w 0x214c427884b063d 0x2ac43840418082 0x118c05c40ad9042 0x38404e40b9902e)))) (q (q (q (w 0x1cac3898a73015a 0x82407783d10cb6 0x2b601b86b1038a 0x2b442980e1109d) (w 0x1ac401080b9038a 0x63401b872b0e26 0x402083d10cb6 0xac23f8059079a)) (q (w 0x617280390166 0x2074077807b0139 0x63410488770fc2 0xca015c3d10cb6) (w 0x20e4020c4510296 0xb9441a80e71062 0xe41e6820908fe 0x146a04ec0590002))) (q (q (w 0x11bc54182a113f2 0x1224221823907e2 0x114450384f500c6 0xb9410480e70ac2) (w 0xe402c83cd013a 0x16f441a40638002 0x20e44188177024e 0x8e204ec059079a)) (q (w 0x164c3d3809107ca 0x1e2c27c84a508a2 0x209409580ef0f52 0x124404840ad81ce) (w 0xd5c11783e50b1a 0x71411c848909ea 0x164c2b08a070196 0x2740568451004e))))))) (q (q (q (q (q (q (w 0x1ac402c8001030a 0x18c10480e7006e 0x60058039079a 0xe609280370e25) (w 0x166186828f0711 0x1c2a031c0830289 0x16040e982670d16 0x5cc38382410722)) (q (w 0xf6c24586e90cb6 0x2414419803707a2 0x19845984091904e 0x8ac0578096813b) (w 0x14b437e870702da 0x1f54428857b0916 0x4309884f1096 0x2be19082b6815b))) (q (q (w 0xac2059c10f049d 0x119c07d867d10f6 0x25442238aab016e 0x1c1c07380170102) (w 0x122c31c80670dc2 0x1bba05bc15b07a2 0x1bf40bc828f0456 0x21442bd86b30a5a)) (q (w 0x213c42588530faa 0x50430983b5016e 0x5e205bc00102b6 0x2dc01a40b98a5a) (w 0x2de23f83cd0886 0x2dc060c42b09a1 0xec1dd40b788fe 0x2dc000803b8042)))) (q (q (q (w 0x85424d83048197 0x37630f85d7064a 0xf8c070c0350042 0xd207fc23901f7) (w 0x32c07f40dd81ba 0x2de05b8001079a 0x39c01a809d0cf9 0x6141e882770dc2)) (q (w 0x1ac42c88491056 0x110c11c80fb10de 0x1ae1e68001016e 0x4410808b04f1) (w 0x47a045c5af0c4e 0x3cc1ac835b009a 0x204c02c89bf0e62 0x22c42588530faa))) (q (q (w 0x18e40338141002e 0x24a432e80370d62 0x16bc2b180c10b5e 0xee000803b00d6) (w 0x22e2e280911051 0x1c9c2b6853b0d6d 0xab44df804306b2 0x2b4018839112a2)) (q (w 0x196c30981410c72 0x19742bd832d07a2 0x424587071252 0x1dea048c08b0b8a) (w 0x11b425880f30096 0x10c24186db102a 0x14b408582990bca 0x211c40a8861055a))))) (q (q (q (q (w 0x22c048885f0fb2 0x122c383857b065a 0xe406240438002 0x25444df835b0476) (w 0x504494865d0062 0xe60338639002e 0x214402c80b9137d 0x212c42987d51026)) (q (w 0x184c0a08039109e 0x24a432e80370d62 0x1c1c02185630182 0x1ac1e680010916) (w 0x842c440398076 0x401d80390472 0x1a0a01cc06b079a 0x61403580390962))) (q (q (w 0x12cc00040398002 0x10e25684888077 0x19403982150509 0x54403684db0302) (w 0x19619287648097 0x11c4064804b03c5 0xf7427c87a280cf 0x178c2f285f70a5a)) (q (w 0x119c1848715066a 0x24f45558739001a 0x20fc0c6869b01ce 0xcb41e8865b0136) (w 0x16ec03283b50af6 0x2ffc1438046801b 0xb5c0f1876300ea 0x1ba426f84f915fa)))) (q (q (q (w 0x324025406b806e 0x11c033827c8097 0x1d8c03a8bff007a 0x3403c806b0c4e) (w 0x7fc2dd82cb07da 0x294086809b030a 0xe41e6847f02b6 0xd40008065076a)) (q (w 0xcd40b88302801b 0x2aac23385e50542 0x196c41f818d01ce 0x11e2bd832d07a2) (w 0x13e403980710395 0x4b45008bb303fa 0x1c428940679712 0x233c22f8b1309f2))) (q (q (w 0xfb403386b306ae 0x6140ff82cb1712 0x1f5c0008065104e 0xe401a809b076a) (w 0xec1e6800d08fe 0x1a4025400d8072 0xd740cf8aab08be 0x1bc1f680e706ae)) (q (w 0xb2c01e82770d66 0xcb40ff80cf172e 0x21bc032809b0af6 0x11c03f875b00f2) (w 0xed40b785bb100a 0x122c383847f006a 0xf344158039030a 0x12cc00688490002)))))) (q (q (q (q (q (w 0xbba006c0390002 0xee296816d029a 0x9201ec47f0ac5 0x243c0f3871f061e) (w 0xec0d840258af6 0x223443f88930077 0x184c01a85bb0c4e 0x1c1c2bd832d0dfa)) (q (w 0xeea023c0010916 0x1e6427c85a704ba 0x2a0c315404b8256 0x17942fb84671366) (w 0x214429680658bc2 0x213c3cc84f90096 0x4ac1568025008e 0xcb423f8031007a))) (q (q (w 0x14dc00680390af6 0xb1a012c001079a 0xf62eb869f08f2 0x83c41f801b0aa5) (w 0x6e2bd86fd01ea 0x7a40268265020d 0x5c2b5873101e6 0x14c54b4047831a)) (q (w 0x23a2025c081031a 0x157c27184e1014e 0x211c42988570a5a 0x15ec37e884f1096) (w 0x1ed431387c280a7 0x1ae228863680cf 0x179423384dd02e5 0x192036c57b065a)))) (q (q (q (w 0x85401a406f855a 0x1ce12d803480e3 0xd203ac21f0069 0x88401a407f842e) (w 0x22e04980348103 0xd2048c27f0069 0x19b401a409384f6 0x2b656e8034813b)) (q (w 0xd205bcafb0069 0x2b2401a40b995a6 0x3265758034818b 0xd2065cb250069) (w 0x23c401a40cf968a 0x3fe5c2803481f7 0xd2083c1630069 0x28401a410d8926))) (q (q (w 0x43e5a080348143 0xd2024c0490069 0x55401a41178c46 0x26604c8034824f) (w 0xd2097c5050069 0x22401a40eb81d6 0x4f60ab80348113 0x20c201ac3b50069)) (q (w 0x16f43e141458b7a 0x1ff422084b48297 0xd743c683830e9a 0x1f63e1855f00fa) (w 0x182c29984590ecd 0x1bbc3d483570522 0xdc35887910e2a 0x1ecc012882a82a3))))) (q (q (q (q (w 0x150429d85e082ab 0x6d4486829e82af 0x11a0adc4bb0946 0xd6407a864d0272) (w 0x2c6c377838504d2 0xcb40ab89290cf2 0x1952023c2ad0af6 0x186c38f835b041a)) (q (w 0x1ac4158830f03ca 0x55c49486a1006e 0x4e6156857b065a 0x1bba03bc0770f71) (w 0x79c00e41638522 0x1c7c1ad83590452 0x24a435087150dde 0xab42bd832d02ae))) (q (q (w 0x5560c78154803b 0x1de176800100ed 0x1920b4c0670f71 0x940958069100a) (w 0xab42bd832d02d2 0x556172844302aa 0x12c43ba830f0029 0x20a41e8882d0fa2)) (q (w 0x55403b882b0f66 0x21840a08222802b 0xab40ab87e5008e 0x1332023c57b065a) (w 0x25c38a81410962 0x55c309852d02f2 0x1642bd832d055a 0x90a04bc0370d62)))) (q (q (q (w 0x1cc403d80f301ea 0x217c46388b311d6 0x55c4948679012e 0x11c2bd832d055a) (w 0x110c01b86b100b2 0x1f64264873080f7 0x1ec0f4811b0e5a 0xdc3588059008e)) (q (w 0x122c383857b065a 0xde42b540478886 0x224c0d8832302da 0x122c38387e9111a) (w 0x15ec19682ad02ae 0x25c437407b8886 0x106402387dd10da 0x11e309844300f6))) (q (q (w 0x12c4171830f0ed5 0x1ee43e187b70f56 0x55c0aa8077008e 0x15ec1968015055a) (w 0x5401c8168802b 0x158a00ac00b02aa 0x189c428404785ca 0x1ee437889300ef)) (q (w 0x1be2bd832d00dd 0x15a204bc0d91121 0x1bc26f84f904e2 0xbb403d80970a5a) (w 0x11c17280370d62 0xbfc03740d98886 0x22340dc884e8283 0x50601b81410a5a))))))))) (q (q (q (q (q (q (q (q (w 0x1bec3d6830b048d 0x201403784f900d2 0x1ec0a087dd10e2 0xdc35880d90c26) (w 0x15ec19682ad02ae 0x1a602382e50886 0x2fc1458359023d 0x1bbc38a81e7041e)) (q (w 0x24a4350871f16f2 0x15ec19682ad02ae 0x1be01b86b100b2 0xdc374862900a5) (w 0x14340a688d280a7 0x6c442985650bf6 0x9c41c980531136 0x1c1c37e80370dd2))) (q (q (w 0x17842f284830916 0xcb417680970a5a 0x1ba029c2ad0af6 0x24cc43888490216) (w 0x25c29685e500a6 0x15ec19682ed00f6 0x14e156848b0e0e 0x245c0e682f10545)) (q (w 0x4e40dd87850f46 0x1f94428888b10c2 0x440d440d990de 0x211c0dd879909a2) (w 0x47e01b86e90c52 0x1bf43f4803b1119 0xab40ab848b0e0e 0x1ba01dc57b065a)))) (q (q (q (w 0x20142f2810b130e 0xec08f886d1092 0x1a4029861301b2 0x15ec19682ed05ca) (w 0x54221848b0e0e 0x560058047055a 0x1ecc023c4a90001 0x1d54187816280a7)) (q (w 0x14c0ea81d70eea 0x14e41a80150292 0x1e8c1de857709f9 0x214409581870242) (w 0x76c3c140698f82 0x1efc015896d061e 0xbb4034852d003a 0xcb415681570a2e))) (q (q (w 0xae22181ed0af6 0x1e8a034c1351119 0x1e0a037c785038e 0x1bc296801d061e) (w 0x1a401581d503a2 0x524278806505ca 0x15ec19680370d62 0x14c15680150886)) (q (w 0x172c2b98634803b 0x134587839d09be 0x11ac2fb80f100a2 0x1b4c2f285e10906) (w 0x15ec19683d10dc2 0x16642cd859714e2 0x122c38383db0b02 0xe74240833e8057))))) (q (q (q (q (w 0x1440268b0f04be 0xac1528a370caa 0x29c41ed85810b36 0x1b8436982e5104e) (w 0x1f44245870707a2 0x20cc4828831105a 0x20d402c801d1052 0x14e22180370d62)) (q (w 0x43e3871d0295 0x12a4176809705da 0x16a037c01500a6 0x1c5419e83bd06ae) (w 0x1ac417689911046 0x16e2548443006e 0x15b406cc3110b79 0x1640ab867f0e46))) (q (q (w 0xcb429680370d62 0xd6c1ac82ad0af6 0x1f6453887d481e3 0xcdc2b5411f83d2) (w 0x197401b86b1038a 0x3c415684431252 0x1c1c1768097023e 0xb9402d84a90916)) (q (w 0x61400a801d00a6 0x83c075401580de 0x714479810b16f2 0x1a40a685650622) (w 0x224c0d888530076 0xdc3588015111a 0x15ec37e89290d42 0xab4221848b0e0e)))) (q (q (q (w 0xf3400582e500a6 0xf416f860c802b 0x5422182ed0d3e 0x20d4071801d84ae) (w 0xf340a2403b85da 0x12a4176883902ee 0xee005803b106a 0xf63df80d90f8d)) (q (w 0x182414880d90ebd 0x1e743cf831e80a7 0x1e4402980110f42 0x1fac01b86b10622) (w 0xec000803d05ca 0xacc469403d802a 0x138c27087630a1a 0x9c4008886310a6))) (q (q (w 0x8e400a859305ca 0x1b8c3e188710dd2 0x182413482ed0e7a 0x1ac444d81c506b2) (w 0xec0008443006e 0x741e6800b007a 0x40c0438c328023 0x1e3200ec1d500d6)) (q (w 0x9d4072838306ba 0x14e2558010807b 0x256a02dc1511135 0x16c07686e301b2) (w 0xf3402987290e2a 0x5401d8001007a 0x44254801105da 0x58a008c47f0016)))))) (q (q (q (q (q (w 0x5641a875502ce 0xe63d880270071 0x443d88025102d 0x4401c402585ca) (w 0x189c3da403985ca 0xb9400681688077 0xb9401d4025804a 0x3201ec7b90f86)) (q (w 0xf4012803905ca 0xb9400881ac801b 0x26c4d78126804b 0x6a42684039822a) (w 0x111c06986930116 0xb94555876f0072 0x940068115006a 0xe4223403d879a))) (q (q (w 0xd408a86430102 0x14e06a803985ca 0xb94436809b0279 0x21d41e68011102e) (w 0x205c08a80390132 0x3401e88710022 0x16e0088030807b 0x27a419782610189)) (q (w 0x33c15c80b900d7 0x1404f84430192 0x1be1e680f90152 0x3401e80250966) (w 0x7fc11c80dc8103 0x204043c0210886 0xf401282e500de 0xfc0644025801a)))) (q (q (q (w 0xcc555868d0886 0xf34012403f88a2 0x45401f8086804b 0x1e74058877c807f) (w 0x1b7c3ad808d02fa 0xd0449489730d76 0x20ac008881710ea 0x21c401f82e51092)) (q (w 0x9440b800d05ca 0x361e6803d0022 0x574105809b0c85 0x1f1c2af84430f82) (w 0x16c00087c30f7e 0x1f1c02d813d05ca 0x43e182e50f7e 0x2c41c1878c804b))) (q (q (w 0x15143a680251156 0xdc2af86b10e26 0x1f1c3d987b50f86 0x4172800d0f7e) (w 0x26c01c402580b6 0xe6012805b05ca 0x1bbc33182910e95 0xc244838199002a)) (q (w 0x111c36280d3129e 0xd408a8aab01f6 0x1aec012805b001a 0x5617280391252) (w 0x209c418842f0ea9 0x14a01ac2e51072 0x12a402d8025002a 0x45407d4015801a))))) (q (q (q (q (w 0x1e4201cc00d004b 0x1d2c1ae81370286 0x44013403d8eb2 0x424451807c807f) (w 0x1ecc3da87c70082 0x34172803f0002 0xfe00684a9002a 0x3401f80470f7d)) (q (w 0xfc02387c2807f 0x11c3d8403f801a 0x662020c00d0022 0xe0c0ef878d0162) (w 0x1aec3d982e50042 0x25cc2a2874d1252 0x1ed43e183410abe 0xb9400680010f8e))) (q (q (w 0x382023c03f002a 0x110c11c83e305ca 0xfe020803f002a 0xfc0004041808e) (w 0x1aa000c0410f7e 0xb42d5874905ba 0x114408a84ab0066 0x341728011004e)) (q (w 0x342548001002a 0x4dc26f8938804f 0x1e5408e83d107b6 0x204c2218815103e) (w 0x34008880f08c6 0xc5a016c02705ca 0x253c08781010222 0x9401a403383a2)))) (q (q (q (w 0x1ebc18e87a8804b 0xf40cc82910dde 0x24a435d8115003a 0x341a08973004a) (w 0x541728001004e 0xb40198039005a 0x28fa00ec00d0002 0xc6412f851b0496)) (q (w 0x8b41ed81371016 0x218c44d88930c7a 0x1b8c43f883510a6 0xcc00e85d90f4a) (w 0x1b8449486bb0022 0xb4172844307a2 0x3400a8001004e 0x61e6800d0952))) (q (q (w 0x3608280750609 0x623f800b0001 0x2008c1eb0fbd 0x8c00040158662) (w 0x13e44928690803b 0x8e00083710a56 0x5cc1fd83630e19 0x15940c981c506ca)) (q (w 0x226c3d2889300d2 0x1ac441087e9111a 0x961a086ff006e 0x247c29c845b0c69) (w 0xdc429584f91766 0x342013c00102a6 0xd3c26f835715fa 0x1b42cb82a10c2a))))))) (q (q (q (q (q (q (w 0xdc374852d0326 0x48c57e402d8002 0x18240e2850d0067 0x224443b87a1109e) (w 0x119c08d802d103a 0x1ba43588ae503fa 0xb62bd832d006e 0x64c2cb82ff0c29)) (q (w 0xa2c06f40358492 0x182402c82090096 0x22443f08877109e 0xb3401a881d0f7e) (w 0xd2420886910c1e 0xdc358802d025a 0xd0436889290cf2 0x41248023004a))) (q (q (w 0x173439f81c48047 0x1cac358881710ea 0x1ec01b8023005b 0x2ecc2c787928047) (w 0xdc406d852b09f2 0x182201ac00102a6 0xb9401140338066 0x41be80550886)) (q (w 0x131c01380348047 0x2dda011c4430046 0x1c540e2828f0632 0x18b43f683570ec2) (w 0x1ac42cb853f0b36 0x1742013c001006e 0x7c0138a3117fa 0x157c0fa8a55114a)))) (q (q (q (w 0xd0437f80370e26 0x2bdc5a740278a5a 0x1d9c26f80b70592 0x57c2bc8afd0112) (w 0x12442b87c7025a 0x71201ac0010252 0x21dc3d0884f0066 0x29c013881d0fc2)) (q (w 0xdc37486b1006a 0x446089290cf2 0x226c39e8056804f 0x4a401b802d004e) (w 0x446084c700f6 0x8e221802305ca 0xd5404e874115c9 0x2013c001113e))) (q (q (w 0xaec000402d856a 0xd615e80008067 0x201cc36b0001 0x584000403d80e6) (w 0x1060af8000807f 0x2023c1530001 0xd1c00040538696 0x16e1a6800080af)) (q (w 0x2035c3510001 0xd3c000406f86a6 0x1f61b8800080e7 0x2040c3550001) (w 0x15400040878582 0x2261be800080ab 0x2045c2bf0001 0xdbc000408d868a))))) (q (q (q (q (w 0x2661a48000812f 0x204dc0151229 0x106c000409f8d86 0x2c636b8000814f) (w 0x205cca870001 0x5417b409d813a 0x33e5828000818b 0x2068c8c10001)) (q (w 0x150c00040cb8196 0x35600a8a3681a7 0x206cc6a90001 0x3fc00040db96fa) (w 0x37e3e4800081bb 0x2070c10d0001 0xa400040e38fda 0x3ae22d80008053))) (q (q (w 0x2030c0610001 0x10c400040a18142 0x116022800081db 0x2078c5a10001) (w 0x238c00040f98252 0x3fe34b800081f7 0x2080c72f0001 0x227c00040498092)) (q (w 0x41608b80008207 0x2085c4490001 0x2314000410d858a 0x4461c68000821f) (w 0x208ac2030001 0x1aac00041178afe 0x47635f80008237 0x208fc015028d)))) (q (q (q (w 0x54015400191fe 0xb94221807a802b 0x10e02184da8057 0x82431880e70985) (w 0xf54021812d0132 0x10e0c981730b2e 0xac05282490a5a 0x136a090c2e50046)) (q (w 0x165c1ea86310132 0x14b40c984df02e6 0x4843da87bf15fa 0xb9412480370dd2) (w 0x1a402141218056 0x48e124888d0f86 0x1ee443688050085 0x8c22181230242))) (q (q (w 0xae005802b0492 0x21bc44982e500ed 0x1f5440680028087 0x134c17980648007) (w 0xc57e842309be 0x13c06780e306ae 0x14b40c981730b2e 0x15ec19680370dd2)) (q (w 0x24a433c818d002e 0x9c096820901e6 0x4b410480ef0a16 0xe06881a7004e) (w 0x13e13182650ec1 0x2f405f89110bc9 0x13c062406581e6 0x5c0218003009a)))))) (q (q (q (q (q (w 0x1944948679031a 0xb94013812d0412 0x15ec19680d1098e 0x205c25884968007) (w 0x208407786848087 0x4b410480430006 0x34426382e5004e 0xd5c05b88ba8007)) (q (w 0x137c04f80e30012 0x1ed43dc86af15fa 0xfc02080030f86 0x3e426382e5004e) (w 0xe01b86e901a2 0xa004c04d0189 0xe22180230056 0x8e237805302b1))) (q (q (w 0x1cac23986270b99 0x1a9c25985f7006e 0xc2218239003a 0x18a4239400385ca) (w 0xa013c6e90e56 0x14b405240038016 0x32423382a10bca 0xcb4054808915ca)) (q (w 0x14c064402b8af6 0x10c015807a8087 0x22411c80230152 0xa84029806c8057) (w 0x2014327820b020e 0x8c43780890492 0x8e4172802b115e 0x22400180290886)))) (q (q (q (w 0xae04b811c8047 0xd5c05181710609 0x9ca021c04900d6 0x19e403c808f031a) (w 0x17402f404d9252 0xdc358804d809a 0x13c1848b66809f 0x2a403a8043025a)) (q (w 0x3dc18e85bc8087 0x63441f80bb00a2 0x2954105801f0226 0x21bc457880503ea) (w 0x1ee443a886d0fba 0x19e437f87090086 0xa417689290682 0x7c043846e803f))) (q (q (w 0xc11c802305ca 0x1c4076401f8886 0x2bc2d44023864a 0x8c02a81110216) (w 0x13e001801f0087 0x32435787e30bfd 0x204050804106ae 0x146001804f00b6)) (q (w 0x176011811b01a5 0x38403a83090099 0x174096803f021e 0x11402780370d62) (w 0x136001801f00a2 0x454028c075025d 0x10438887df0eb6 0x17604080a1025a))))) (q (q (q (q (w 0x1c4408780510eb5 0x34c08d812d007e 0x1343dc884900ba 0x7c02782e50046) (w 0xe23f800b0006 0x224200fc9330e29 0x44378404d8d96 0x23401986908023)) (q (w 0x279c21e80fc8067 0x1c640128bc917fa 0xd5c03e801f01ca 0xf4437089290d76) (w 0x32c597404f80f6 0x92402780730216 0x14600182e50886 0x14400387fb11f1))) (q (q (w 0x110c124804f00e6 0x2c00182e5013a 0xc6402580d480a3 0x1c64131873d17fa) (w 0x13c00f80e50c7a 0xa8411384c702ae 0x3e4007835700fa 0x40c035808101e2)) (q (w 0x1b4c19680510092 0xf442bd86bb0cf2 0xc17284431252 0x20540588270809f) (w 0x24a435d8357038a 0x23e42fb802680a3 0xdc01e808900a2 0xb940278003003a)))) (q (q (q (w 0x9e00582e50fd6 0xb3c02c82d90f9d 0x205c00f801b0722 0x19e435d886d10ea) (w 0x1f447c404f9252 0x17342fb804f098e 0x5cc01b859b0e56 0x21bc42c8b910b0a)) (q (w 0x9c43887b91092 0xc124803d0112 0x144024402785ca 0x1ac001807d098e) (w 0x1f4263801f004e 0x7e013806b06ae 0x212a013c0ff0215 0x29c44094059824a))) (q (q (w 0x147a02ec81d102a 0x17242e585e71596 0x1b62cb80370e56 0x22344318a7110a5) (w 0x1824188806c80ef 0x215c538886680db 0x17403b806d1122 0xf404c807b029e)) (q (w 0xd04384801f0492 0x1042036c2e50006 0x2e402d80778ff6 0x14607c805100f3) (w 0x3d40258065023d 0x215c02688670412 0x14444d87c7104a 0x24a433c812d00f6)))))))) (q (q (q (q (q (w 0xd0438483d10da6 0x110c036857b065a 0x7e001801f05ca 0x1fac00e80c70359) (w 0x7e005801f05ca 0x1734145804f023d 0x1cac38483890722 0x24cc16786bb0cf2)) (q (w 0x24a401b83410036 0x21c440b886f1722 0x212442c886d10ea 0x1ee4172800b0886) (w 0x5ca00dc003003e 0x1e6429680010366 0x9242bd832d10a2 0x1e6403e806b109e))) (q (q (w 0x47c0318820803f 0x7c31380691126 0x30409d813f0262 0x1c2449486790886) (w 0x12c43bc401f8682 0x204a028c627009f 0x224a036c0ef01ae 0x1441c88069023e)) (q (w 0x5c060806d009e 0x7c0c4818d00ca 0x1c2449486790886 0xb942bd832d0682) (w 0x13943138798802f 0x143c00e80210202 0xb9403382e5002e 0x1de200bc0030036)))) (q (q (q (w 0x13443b6877f035e 0x30403680310962 0x24a433c812d0312 0x30c2cd8008803f) (w 0x16040b980150032 0x1edc4b28a9704be 0x1ed428c87bf0f82 0x1c2400f87c30f76)) (q (w 0xf441a086d30dc2 0x2609682e50886 0x1a7c02b80210e01 0x110c11c80170012) (w 0x2600d800305ca 0x2200bc2cf023d 0x26c05340098016 0x1864096896909be))) (q (q (w 0x21642eb846704be 0x18c167811f100a 0xb944248b910722 0xd0433c86e10e12) (w 0x8e4437892907a2 0x1ee440b801b0886 0x2c001800910b2 0x189c423400988fe)) (q (w 0x28c18a40198052 0x1bfc2968a550746 0x2a400380290682 0x12c00b401b814a) (w 0x6c42b804d07b6 0xf4436989290cf2 0x4c01483410e12 0x322009c0190152))))) (q (q (q (q (w 0x1ed44b280150542 0x1ec00c80130f7e 0x1c4c01480590152 0xc23f800b006e) (w 0x4e17284430012 0x47c04183a70df1 0x212400582cf0722 0x216443788051722)) (q (w 0x1c2400987b910da 0xb9449483410cf2 0x412009c0030886 0x2cc008810b022e) (w 0x18404384190192 0x42a008c0090026 0x202009c0550222 0x39c0228209025a))) (q (q (w 0x17c01783ea802b 0x1d4042802b01c2 0x4c00a8447000a 0x372002c4430046) (w 0xea007c00f012e 0x7fc0078029000a 0x4417280030046 0xb6c08f40058012)) (q (w 0x12007c3db0a5a 0xe44007400588fe 0xd0432d86d30e12 0x2e4442483d1059e) (w 0x1ee4436885910de 0x110c172800b000a 0x8e434f40038006 0x4400180870886)))) (q (q (w 0x42a001c10d0012 0xd0a002c03d02d6 0x27400280f108ee 0x136a002c2e50006) (w 0x11c4004c4f10432 0x1c078803d15ca 0xc04e82e5000a 0x3e0998002800b)) (w 0x2343484005800a 0x23 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,11946664090),(1,1884384),(2,1117019166123409562),(4,614086269643530719908003528819),(5,33),(6,101167351931015),(7,126458535297138),(8,614090803668612466947279642739),(14,16107061360),(16,121510666289266),(17,16711606441),(18,41210936227062726796423043640916787232),(19,124256290652274),(22,12282405043),(24,12214755382),(25,614090803668607959499294269555),(26,12148170866),(27,413),(28,1548469),(30,1925291),(31,14698111115),(32,14698111123),(33,16711606443),(35,14698127515),(36,1117019162834845816),(38,9150639029324633497699),(41,12013887643),(42,1417387),(43,12685041819),(45,12617924778),(46,7342801794834034015669378200551466),(53,12617859226),(55,103366039781530),(56,12282306727),(57,12617924762),(59,594281947954225513023107383411),(60,72544183099881043600425075),(62,1548445),(63,11342766215),(64,11946770586),(67,12282388594),(68,1400971),(69,12282388627),(72,1400999),(73,1450155),(74,131956496031856),(76,12684976283),(85,123698749366295),(86,14094090374),(90,9150598470539707408407),(100,12282380423),(102,15101198496),(105,100617327837352),(108,103366375325810),(109,12148162714),(111,100616723710066),(114,9150404802557564420126),(116,1117025213840318579),(117,8855504637148823732339),(120,819748601005752435),(125,1843373),(127,15167807602),(130,824245603697516658),(131,824256599820648586),(133,11476811910),(134,159),(139,100616723734642),(140,96723215973965198516518944),(173,136904298446881),(191,4969747492410194540301355496652940),(204,15100739608),(226,1441218405239021600),(247,91819019944070),(252,92918531571846),(254,14698586266),(259,931005871429744089640752521246),(260,17594266632214),(284,15705358563),(303,1558295504352788506),(370,207),(405,136351858475160),(406,3449203),(416,424),(486,231),(488,428),(520,1099010266178748588),(545,235),(547,69521278336081311319507059),(552,14698569842),(561,123707273224246),(567,124259512238194),(570,134155586912370),(575,241),(610,10201333784),(643,70124486732194071538966663),(652,8634058098081557733406),(657,124258908258418),(678,851280397144834163),(680,9150418327108396056727),(698,1117024664621465800),(701,420),(709,65893098771575330949005467),(724,98967590625448),(756,134704335839346),(769,98967590600871),(812,66528238559257),(827,1117016414861008953),(840,74962256307208068395270259),(880,3514715),(900,3481963),(906,4026990624),(908,175925887434784),(964,124255217016946),(979,120960977551474),(1148,1099006964556718218),(1272,100617260679225),(1287,6973675491067398676618),(1294,8634067138824709456076),(1336,109412029908202684592807978),(1345,130306826453197),(1429,1080994218401956011),(1451,101167352135833),(1515,103916131229862),(1524,981871590655615111)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2443204 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x4e08c86770e31 0xdc358807306ae 0x11fc04a8033002b 0x15400184430216) (w 0x400a8024802f 0x42a680768003 0x110c00b800708fe 0x602a82490006)) (q (w 0x1f043da8a710f6d 0x1ac400940158f7e 0x5e1ab8013806e 0x4078806b012a) (w 0x36a000c47f0006 0x141c0f04019806a 0x15d4066817f0656 0xe5420684150956))) (q (q (w 0x5c47c86311656 0x2240038021003a 0x8e4013807f05ca 0x16a40018005007a) (w 0x24c02a80010032 0x4c00e400588fe 0x14035800306ae 0x132000c47f0002)) (q (w 0x12ac2ef81990cb2 0x3ac54184670062 0x13c420886310bee 0xc074857b065a) (w 0xf4000809900aa 0x2ac02e881e800b 0x1c2400a812d0412 0xf417280050682)))) (q (q (q (w 0x1600080030492 0xd5c0e280131041 0x2d401b86b10006 0xd5c07280030412) (w 0x4b400180fb00f2 0x11fc22180050002 0x1e9c2038a1c800b 0x11bc50784f10c62)) (q (w 0x8e401f804708a2 0x400282e50886 0x2ac10440078006 0x1edc28c825e8027) (w 0x119c23180130f6a 0x1b8407f852302ca 0x14c044812d07a2 0x1c11c80050006))) (q (q (w 0x4e17284430002 0x66200ac01700b5 0x2fa425584630cb2 0x18bc2fb85e9015a) (w 0x8405a801500ae 0x824073847f003a 0x4c0008003025a 0x4e00282e5000e)) (q (w 0x119c23a85f7040d 0x1ed43db851904be 0x1423f801d0026 0x1cac1e886e10472) (w 0x40968007006e 0x12a400582e50886 0x1312000c10d0006 0x1c54184831d16ae))))) (q (q (q (q (w 0xa002c06f06ae 0x1e00781fd0012 0x1c5418e84ab0989 0x1c024806b06ae) (w 0xb9400185170016 0xb40088086800f 0x3e4f887148013 0x36c2d48071020d)) (q (w 0x15422180010012 0x42422340098112 0xc2418e84c5001a 0x1c541ab806a801b) (w 0x2c002808b001a 0x1c00480df0092 0x417280030a2e 0x1e0218000800b))) (q (q (w 0x204004c0fb01a5 0xc0028023000e 0x1542002c47f0002 0x36180830717ae) (w 0x2240008091020d 0x32008c00500a6 0x3606481ef03f2 0x104000801100b6)) (q (w 0x1a42009c005007e 0x4c00ac02d00ae 0x110c002800301f6 0x2c00740138002) (w 0x1f4009858b00e2 0x5402d83570072 0x3ec2218011000a 0x32005c0030002)))) (q (q (w 0x36408b8789020a 0x1411c800b010e 0x1622180010022 0xd5c01c8603001d) (w 0x12005c0fb00b6 0x1e003800588fe 0x1c011815b0015 0x240018001000a)) (w 0x400280230006 0x3cd021a 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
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
  intro h23 h31 h32 h55 h59 h61 h95 h96 h97 h107 h108 h111 h123 h125 h126 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2443204 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4026 u23 23),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z909 82),(R u34 Z1922 34),(R Z2991 u62 62)⟩,⟨⟨Z315,Z4146,Z315,Z315⟩,(R u119 Z1171 119),(R u34 Z2122 34),Z3493⟩,⟨Z544,(R (R Z1389 u95 95) u123 123),Z2370,Z3794⟩,⟨Z722,(R u32 Z1626 32),(R (R Z2721 u55 55) u61 61),Z3933⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4046,(R u65 Z115 65),(R u65 Z115 65)⟩,Z961,Z1969,(R u108 Z3113 108)⟩,⟨Z344,Z1235,(R u108 (R u107 Z2250 107) 108),Z3579⟩,⟨Z593,Z1424,(R Z2460 u44 44),Z3841⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u126 Z2781 126),Z3955⟩⟩,⟨⟨⟨Z184,Z4095,Z184,Z184⟩,(R u82 Z1010 82),Z2021,(R u63 Z3272 63)⟩,⟨(R u1 Z423 1),Z1274,Z2278,Z3633⟩,⟨Z634,(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3883⟩,⟨(R u32 Z791 32),(R u34 Z1811 34),(R u127 (R u119 Z2852 119) 127),Z3976⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4128,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1074,Z2056,Z3385⟩,⟨Z497,(R u82 Z1322 82),Z2330,Z3739⟩,⟨Z664,Z1508,Z2653,Z3913⟩,⟨(R Z824 u96 96),Z1880,(R (R Z2934 u59 59) u61 61),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4030 u23 23),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1938 98),(R u126 Z2998 126)⟩,⟨⟨Z329,Z4150,Z329,Z329⟩,(R u32 Z1196 32),(R u108 (R u98 Z2145 98) 108),Z3500⟩,⟨(R u107 Z548 107),Z1394,Z2377,Z3806⟩,⟨(R Z745 u31 31),(R u32 (R Z1631 u31 31) 32),(R u119 Z2727 119),Z3937⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4055,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z971 18),(R Z1984 u55 55),(R u126 Z3222 126)⟩,⟨Z363,Z1242,(R u108 (R u107 Z2255 107) 108),Z3595⟩,⟨(R u108 Z610 108),(R Z1441 u96 96),(R (R Z2485 u111 111) u128 128),Z3854⟩,⟨Z779,(R Z1768 u43 43),(R u126 Z2793 126),Z3959⟩⟩,⟨⟨⟨Z194,Z4105,Z194,Z194⟩,Z1023,Z2031,Z3318⟩,⟨(R u65 Z441 65),Z1285,Z2294,Z3641⟩,⟨Z648,Z1481,(R u98 (R u82 Z2587 82) 98),Z3895⟩,⟨(R u32 Z796 32),(R u108 (R u98 Z1836 98) 108),Z2872,(R Z3981 u23 23)⟩⟩,⟨⟨⟨Z249,Z4133,Z249,Z249⟩,(R u18 Z1087 18),Z2070,Z3439⟩,⟨Z513,(R u82 Z1331 82),Z2344,Z3758⟩,⟨Z668,Z1532,Z2665,Z3918⟩,⟨(R u18 (R u1 Z836 1) 18),Z1888,Z2948,Z4009⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4036,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R Z938 u23 23),(R u98 Z1948 98),Z3015⟩,⟨⟨Z333,Z4156,Z333,Z333⟩,(R u32 Z1202 32),(R u108 (R u98 Z2157 98) 108),Z3546⟩,⟨Z555,(R u32 Z1401 32),(R u63 Z2396 63),Z3823⟩,⟨Z751,(R u34 (R u1 Z1669 1) 34),(R u119 Z2739 119),Z3942⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4059,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z983 18),(R Z2006 u111 111),(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨Z402,Z1259,(R u108 (R u107 Z2259 107) 108),Z3614⟩,⟨Z622,Z1447,Z2512,Z3862⟩,⟨(R u32 Z783 32),(R u107 Z1781 107),(R u127 (R u119 Z2837 119) 127),Z3964⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4109,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1046 u23 23),Z2042,Z3325⟩,⟨(R u65 Z449 65),(R u18 Z1293 18),(R Z2302 u61 61),Z3684⟩,⟨Z653,(R (R Z1497 u95 95) u125 125),(R (R Z2616 u55 55) u59 59),(R Z3900 u23 23)⟩,⟨Z807,(R u108 (R u98 Z1840 98) 108),(R Z2881 u55 55),Z3985⟩⟩,⟨⟨⟨Z281,Z4137,Z281,Z281⟩,(R u82 Z1107 82),(R u107 Z2091 107),Z3462⟩,⟨Z520,Z1344,(R u126 Z2358 126),Z3763⟩,⟨Z690,(R u126 Z1536 126),Z2682,(R Z3922 u23 23)⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1901 u97 97),(R (R Z2961 u123 123) u125 125),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4042,(R u1 Z100 1),(R u1 Z100 1)⟩,Z951,Z1958,(R (R Z3094 u44 44) u59 59)⟩,⟨⟨Z340,Z4162,Z340,Z340⟩,Z1215,(R u108 (R u107 Z2198 107) 108),Z3564⟩,⟨Z559,(R u32 Z1407 32),Z2450,Z3830⟩,⟨(R Z771 u95 95),(R u98 Z1737 98),Z2756,Z3949⟩⟩,⟨⟨⟨Z159,Z4063,Z159,Z159⟩,(R u82 Z999 82),Z2016,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R u1 Z411 1),Z1265,(R u108 Z2267 108),Z3618⟩,⟨Z630,Z1464,(R Z2539 u97 97),Z3875⟩,⟨(R u32 Z787 32),(R Z1795 u97 97),(R u127 (R u119 Z2846 119) 127),Z3972⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4124,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1063,Z2052,Z3335⟩,⟨Z469,(R u18 Z1306 18),(R (R Z2325 u111 111) u125 125),Z3704⟩,⟨Z658,(R u32 Z1501 32),(R u119 Z2633 119),Z3908⟩,⟨Z814,Z1855,Z2912,Z3997⟩⟩,⟨⟨⟨Z300,Z4142,Z300,Z300⟩,(R u82 Z1120 82),(R u107 Z2106 107),Z3467⟩,⟨Z539,(R (R Z1366 u31 31) u59 59),(R u126 Z2365 126),Z3774⟩,⟨Z718,(R u32 Z1617 32),Z2697,Z3928⟩,⟨(R u82 Z901 82),(R u34 Z1910 34),Z2968,(R Z4020 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4027 u23 23),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z910 82),(R u98 Z1932 98),(R u126 Z2992 126)⟩,⟨⟨Z318,Z4147,Z318,Z318⟩,(R u119 Z1174 119),(R u34 Z2125 34),Z3495⟩,⟨(R u107 Z545 107),(R (R Z1390 u95 95) u123 123),(R u126 Z2371 126),Z3800⟩,⟨Z723,(R u32 (R Z1628 u31 31) 32),(R (R Z2722 u55 55) u61 61),Z3934⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4047,(R u65 Z116 65),(R u65 Z116 65)⟩,Z963,Z1971,(R u108 Z3117 108)⟩,⟨Z345,Z1236,(R u108 (R u107 Z2252 107) 108),Z3589⟩,⟨(R u108 Z595 108),Z1428,(R u108 Z2472 108),Z3847⟩,⟨(R (R Z776 u95 95) u111 111),Z1746,Z2782,Z3956⟩⟩,⟨⟨⟨Z185,Z4097,Z185,Z185⟩,(R u82 Z1011 82),Z2025,(R u63 (R u32 Z3273 32) 63)⟩,⟨(R u1 Z426 1),Z1277,Z2281,Z3635⟩,⟨Z645,(R (R Z1473 u31 31) u61 61),(R u98 (R u82 Z2577 82) 98),Z3884⟩,⟨(R u32 Z793 32),(R u34 Z1812 34),(R u119 Z2855 119),Z3977⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4129,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1077 18),Z2057,Z3424⟩,⟨Z498,(R u82 Z1323 82),Z2331,Z3741⟩,⟨Z665,(R u32 Z1512 32),Z2655,Z3914⟩,⟨(R Z826 u96 96),Z1882,(R (R Z2935 u59 59) u61 61),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4031 u23 23),(R u65 Z28 65),(R u65 Z28 65)⟩,Z917,(R u98 Z1942 98),(R u126 Z3003 126)⟩,⟨⟨Z330,Z4153,Z330,Z330⟩,(R u32 Z1197 32),(R u98 Z2148 98),Z3517⟩,⟨Z550,(R u32 Z1395 32),(R u63 Z2385 63),Z3810⟩,⟨(R Z747 u31 31),(R u34 (R u1 Z1663 1) 34),(R u119 Z2729 119),Z3938⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4056,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z972 18),Z1997,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨Z369,Z1247,(R u108 (R u107 Z2256 107) 108),Z3596⟩,⟨Z612,(R Z1443 u96 96),Z2488,Z3858⟩,⟨(R u32 Z780 32),(R Z1770 u43 43),(R u126 Z2799 126),Z3961⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4106,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1032,Z2034,Z3319⟩,⟨(R u65 Z443 65),Z1286,(R Z2297 u61 61),Z3644⟩,⟨Z650,Z1490,Z2594,Z3896⟩,⟨(R u32 Z797 32),(R u98 Z1837 98),Z2875,(R Z3982 u23 23)⟩⟩,⟨⟨⟨Z261,Z4134,Z261,Z261⟩,(R u18 Z1089 18),Z2083,Z3451⟩,⟨Z515,(R u82 Z1332 82),(R Z2354 u62 62),Z3760⟩,⟨Z669,(R u126 Z1533 126),Z2670,Z3919⟩,⟨(R u18 (R u1 Z838 1) 18),Z1892,Z2958,Z4010⟩⟩⟩,⟨⟨⟨⟨Z88,Z4038,Z88,Z88⟩,(R Z940 u23 23),(R u98 Z1949 98),Z3071⟩,⟨⟨Z334,Z4158,Z334,Z334⟩,(R Z1205 u23 23),(R u108 (R u98 Z2158 98) 108),Z3553⟩,⟨(R u107 Z556 107),Z1403,(R u63 Z2398 63),Z3826⟩,⟨Z752,(R u34 (R Z1729 u2 2) 34),Z2745,(R Z3943 u23 23)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4060,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z985 18),Z2011,(R u126 (R Z3228 u125 125) 126)⟩,⟨Z403,Z1260,(R u108 Z2261 108),Z3615⟩,⟨Z625,Z1452,Z2525,Z3864⟩,⟨Z784,(R u107 Z1789 107),(R u127 (R u119 Z2840 119) 127),Z3965⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4110,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1051,Z2045,Z3327⟩,⟨(R u65 Z450 65),(R u18 Z1297 18),Z2309,Z3686⟩,⟨Z654,(R Z1498 u125 125),(R (R Z2619 u55 55) u59 59),Z3901⟩,⟨Z808,(R u98 Z1841 98),(R Z2883 u55 55),Z3986⟩⟩,⟨⟨⟨Z282,Z4138,Z282,Z282⟩,(R u82 Z1109 82),(R u107 Z2093 107),Z3463⟩,⟨Z524,Z1355,Z2359,Z3764⟩,⟨Z694,(R u126 Z1545 126),Z2691,Z3923⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1904 u97 97),(R Z2962 u123 123),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4043,(R u1 Z101 1),(R u1 Z101 1)⟩,Z952,Z1959,(R (R Z3096 u44 44) u59 59)⟩,⟨⟨Z341,Z4163,Z341,Z341⟩,Z1224,(R u108 (R u107 Z2200 107) 108),Z3572⟩,⟨Z565,(R u32 Z1412 32),(R Z2456 u44 44),Z3833⟩,⟨(R Z772 u111 111),(R u98 Z1739 98),Z2757,Z3951⟩⟩,⟨⟨⟨Z172,Z4079,Z172,Z172⟩,(R u82 Z1000 82),Z2017,(R u63 Z3269 63)⟩,⟨(R u1 Z417 1),Z1267,(R u108 Z2268 108),Z3619⟩,⟨Z631,(R Z1468 u31 31),(R u34 (R u18 Z2551 18) 34),Z3880⟩,⟨Z788,Z1799,(R u127 (R u119 Z2847 119) 127),Z3973⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4125,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1064,Z2053,Z3337⟩,⟨Z471,Z1311,(R (R Z2326 u111 111) u125 125),Z3706⟩,⟨Z659,(R u32 Z1502 32),(R Z2644 u123 123),Z3909⟩,⟨Z816,Z1866,Z2920,Z3998⟩⟩,⟨⟨⟨Z302,Z4143,Z302,Z302⟩,(R u119 Z1159 119),Z2109,Z3488⟩,⟨Z541,Z1370,(R u126 Z2367 126),Z3784⟩,⟨Z719,(R u32 Z1618 32),Z2699,Z3930⟩,⟨(R u82 Z903 82),(R u34 Z1911 34),Z2969,(R Z4022 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4028 u23 23),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z912 82),(R u98 Z1936 98),Z2995⟩,⟨⟨(R Z323 u23 23),Z4148,(R Z323 u23 23),(R Z323 u23 23)⟩,(R Z1176 u95 95),(R u34 Z2134 34),Z3496⟩,⟨Z546,(R (R Z1392 u95 95) u123 123),(R u126 Z2374 126),Z3801⟩,⟨Z724,(R u32 (R Z1629 u31 31) 32),(R (R Z2724 u55 55) u61 61),Z3935⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4048,(R u65 Z117 65),(R u65 Z117 65)⟩,Z966,(R Z1979 u55 55),(R (R Z3119 u123 123) u128 128)⟩,⟨Z346,Z1239,(R u108 (R u107 Z2253 107) 108),Z3591⟩,⟨(R u108 Z600 108),Z1429,(R u108 Z2474 108),Z3848⟩,⟨Z777,Z1752,(R u126 Z2787 126),Z3957⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4099,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u82 Z1012 82),Z2028,(R u63 (R u32 Z3274 32) 63)⟩,⟨(R u65 Z434 65),Z1280,Z2285,Z3637⟩,⟨Z646,Z1478,(R u98 (R u82 Z2583 82) 98),Z3885⟩,⟨(R u32 Z794 32),(R u98 Z1826 98),Z2859,Z3978⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4130,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1081 18),Z2058,Z3434⟩,⟨(R Z509 u66 66),(R u82 Z1325 82),Z2333,Z3745⟩,⟨Z666,(R u32 Z1514 32),Z2656,Z3915⟩,⟨(R Z829 u96 96),Z1886,(R (R Z2938 u59 59) u61 61),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4032 u23 23),(R u65 Z29 65),(R u65 Z29 65)⟩,Z926,(R u98 Z1943 98),(R u126 Z3004 126)⟩,⟨⟨Z331,Z4154,Z331,Z331⟩,(R u32 Z1199 32),(R u98 Z2151 98),Z3521⟩,⟨(R u107 Z551 107),(R u32 Z1399 32),(R u63 Z2390 63),Z3813⟩,⟨(R Z748 u31 31),(R u34 (R u1 Z1666 1) 34),Z2732,Z3940⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4057,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z981 18),(R u119 Z2000 119),(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨Z400,Z1248,(R u108 (R u107 Z2257 107) 108),Z3602⟩,⟨Z618,(R Z1445 u96 96),Z2499,Z3860⟩,⟨Z781,(R u107 Z1777 107),Z2802,Z3962⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4107,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1043,Z2039,Z3321⟩,⟨(R u65 Z446 65),Z1288,(R Z2299 u61 61),Z3649⟩,⟨Z651,(R (R Z1495 u95 95) u125 125),Z2597,Z3897⟩,⟨Z804,(R u98 Z1838 98),Z2878,Z3983⟩⟩,⟨⟨⟨Z275,Z4135,Z275,Z275⟩,(R u18 Z1094 18),(R Z2086 u43 43),Z3452⟩,⟨Z517,Z1341,Z2356,Z3761⟩,⟨Z670,Z1534,Z2673,Z3920⟩,⟨(R u18 (R u1 Z840 1) 18),Z1893,(R (R Z2959 u123 123) u125 125),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4040,(R u1 Z89 1),(R u1 Z89 1)⟩,Z948,(R u98 Z1950 98),(R (R Z3092 u44 44) u59 59)⟩,⟨⟨Z335,Z4159,Z335,Z335⟩,Z1211,(R u98 Z2160 98),Z3559⟩,⟨(R u107 Z557 107),Z1404,(R u63 Z2402 63),Z3828⟩,⟨Z755,(R u98 Z1735 98),(R Z2751 u125 125),Z3944⟩⟩,⟨⟨⟨Z139,Z4061,Z139,Z139⟩,(R u82 Z997 82),Z2013,(R (R u126 Z3229 126) u128 128)⟩,⟨Z405,Z1262,(R u108 Z2262 108),Z3616⟩,⟨Z627,Z1453,(R Z2537 u97 97),Z3866⟩,⟨(R u32 Z785 32),(R u107 Z1790 107),(R u127 (R u119 Z2841 119) 127),Z3969⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4111,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1057,Z2046,Z3328⟩,⟨(R u65 Z452 65),(R u18 Z1303 18),Z2320,Z3691⟩,⟨Z656,(R (R Z1499 u95 95) u125 125),(R (R Z2620 u55 55) u59 59),Z3902⟩,⟨Z810,Z1852,(R Z2884 u55 55),Z3993⟩⟩,⟨⟨⟨Z287,Z4139,Z287,Z287⟩,(R u82 Z1113 82),(R u107 Z2102 107),Z3464⟩,⟨Z529,(R (R Z1363 u31 31) u59 59),(R u126 Z2361 126),Z3765⟩,⟨Z695,(R u126 Z1546 126),Z2694,Z3924⟩,⟨(R u82 (R u65 Z866 65) 82),Z1905,(R (R Z2964 u123 123) u125 125),(R Z4017 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4044,(R u1 Z102 1),(R u1 Z102 1)⟩,Z953,Z1962,(R Z3097 u44 44)⟩,⟨⟨Z342,Z4165,Z342,Z342⟩,Z1227,(R u108 (R u107 Z2205 107) 108),Z3574⟩,⟨(R Z588 u44 44),(R u32 Z1413 32),(R Z2458 u44 44),Z3835⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1740 98),(R Z2778 u62 62),Z3952⟩⟩,⟨⟨⟨Z173,Z4091,Z173,Z173⟩,(R u82 Z1007 82),Z2019,(R u63 Z3270 63)⟩,⟨(R u1 Z420 1),Z1268,(R u108 Z2275 108),Z3620⟩,⟨Z632,(R (R Z1469 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3881⟩,⟨(R u32 Z789 32),(R u34 Z1800 34),(R u127 (R u119 Z2849 119) 127),Z3974⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4126,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1070,Z2054,Z3339⟩,⟨Z472,(R u82 Z1316 82),(R (R Z2328 u111 111) u125 125),Z3733⟩,⟨Z660,(R u32 Z1503 32),Z2647,Z3911⟩,⟨Z818,Z1867,Z2922,Z3999⟩⟩,⟨⟨⟨Z305,Z4144,Z305,Z305⟩,(R u119 Z1162 119),(R Z2115 u97 97),Z3489⟩,⟨(R u107 Z542 107),Z1375,Z2368,Z3787⟩,⟨Z720,(R u32 Z1620 32),Z2700,Z3931⟩,⟨(R u82 Z906 82),(R u34 Z1916 34),Z2981,(R Z4024 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4029 u23 23),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z914 82),(R u98 Z1937 98),(R u126 Z2997 126)⟩,⟨⟨Z328,Z4149,Z328,Z328⟩,Z1182,(R u34 Z2135 34),Z3498⟩,⟨(R u107 Z547 107),(R (R Z1393 u95 95) u123 123),(R u126 Z2375 126),Z3803⟩,⟨Z735,(R u32 (R Z1630 u31 31) 32),(R (R Z2726 u55 55) u61 61),Z3936⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4053,(R u65 Z118 65),(R u65 Z118 65)⟩,Z970,(R Z1982 u55 55),(R u126 Z3221 126)⟩,⟨Z349,Z1241,(R u108 (R u107 Z2254 107) 108),Z3593⟩,⟨(R u108 Z606 108),Z1430,(R u108 Z2479 108),Z3849⟩,⟨Z778,Z1765,(R u126 Z2788 126),Z3958⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4104,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1021,Z2029,Z3317⟩,⟨(R u65 Z437 65),Z1282,Z2291,Z3639⟩,⟨Z647,Z1479,(R u98 (R u82 Z2586 82) 98),Z3886⟩,⟨Z795,(R u108 (R u98 Z1827 98) 108),Z2871,Z3979⟩⟩,⟨⟨⟨Z244,Z4131,Z244,Z244⟩,(R u18 Z1083 18),Z2064,Z3437⟩,⟨Z512,(R u82 Z1329 82),Z2342,Z3756⟩,⟨Z667,(R Z1525 u62 62),Z2664,Z3916⟩,⟨(R u18 (R u1 Z833 1) 18),Z1887,Z2946,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4034,(R u65 Z31 65),(R u65 Z31 65)⟩,Z937,(R u98 Z1944 98),(R u126 Z3010 126)⟩,⟨⟨Z332,Z4155,Z332,Z332⟩,(R u32 Z1200 32),(R u108 (R u98 Z2154 98) 108),Z3524⟩,⟨(R u107 Z554 107),(R u32 Z1400 32),(R u63 Z2392 63),Z3817⟩,⟨(R Z749 u31 31),(R u34 (R u1 Z1668 1) 34),Z2736,Z3941⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4058,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z982 18),(R u119 Z2003 119),(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨Z401,Z1254,(R u108 (R u107 Z2258 107) 108),Z3613⟩,⟨Z621,(R Z1446 u96 96),Z2511,Z3861⟩,⟨Z782,(R u107 Z1780 107),(R u127 (R u119 Z2834 119) 127),(R Z3963 u23 23)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4108,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1044 u23 23),Z2041,Z3324⟩,⟨(R u65 Z447 65),(R u18 Z1290 18),(R Z2300 u61 61),Z3680⟩,⟨Z652,(R (R Z1496 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),Z3899⟩,⟨Z805,(R u108 (R u98 Z1839 98) 108),(R Z2880 u55 55),Z3984⟩⟩,⟨⟨⟨Z276,Z4136,Z276,Z276⟩,(R u82 Z1103 82),(R Z2088 u43 43),Z3460⟩,⟨Z518,Z1343,Z2357,Z3762⟩,⟨Z671,(R u126 Z1535 126),Z2678,Z3921⟩,⟨(R u82 (R u65 Z859 65) 82),Z1898,(R (R Z2960 u123 123) u125 125),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4041,(R u1 Z99 1),(R u1 Z99 1)⟩,Z949,Z1955,(R Z3093 u59 59)⟩,⟨⟨Z336,Z4160,Z336,Z336⟩,Z1214,(R u98 Z2163 98),Z3560⟩,⟨(R u107 Z558 107),(R u32 Z1406 32),Z2435,Z3829⟩,⟨Z761,(R u98 Z1736 98),Z2753,Z3945⟩⟩,⟨⟨⟨Z146,Z4062,Z146,Z146⟩,(R u82 Z998 82),Z2014,(R u63 Z3235 63)⟩,⟨Z406,Z1264,(R u108 Z2266 108),Z3617⟩,⟨Z628,Z1455,(R Z2538 u97 97),Z3868⟩,⟨Z786,(R u107 Z1792 107),(R u127 (R u119 Z2843 119) 127),Z3971⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4112,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1058,Z2051,Z3333⟩,⟨Z460,(R u18 Z1305 18),(R (R Z2323 u111 111) u125 125),Z3697⟩,⟨Z657,Z1500,(R u119 Z2632 119),Z3906⟩,⟨Z812,Z1854,(R Z2911 u128 128),Z3994⟩⟩,⟨⟨⟨Z288,Z4141,Z288,Z288⟩,(R u82 Z1115 82),(R u107 Z2103 107),Z3465⟩,⟨(R Z536 u43 43),(R (R Z1364 u31 31) u59 59),(R u126 Z2363 126),Z3773⟩,⟨Z700,(R Z1547 u96 96),Z2696,Z3926⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1906 34),Z2965,(R Z4018 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4045,(R u1 Z104 1),(R u1 Z104 1)⟩,Z960,Z1965,(R u108 Z3111 108)⟩,⟨Z343,(R Z1229 u96 96),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3575⟩,⟨(R Z590 u44 44),Z1423,Z2459,Z3837⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1742 98),(R Z2779 u62 62),Z3953⟩⟩,⟨⟨⟨Z174,Z4093,Z174,Z174⟩,(R u82 Z1009 82),Z2020,(R u63 (R u32 Z3271 32) 63)⟩,⟨(R u1 Z421 1),Z1273,Z2276,Z3632⟩,⟨Z633,(R (R Z1470 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3882⟩,⟨Z790,(R u34 Z1802 34),(R u127 (R u119 Z2850 119) 127),Z3975⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4127,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1072,Z2055,Z3341⟩,⟨Z486,(R u82 Z1319 82),Z2329,Z3735⟩,⟨Z663,Z1506,Z2652,Z3912⟩,⟨Z821,Z1868,(R (R Z2933 u59 59) u61 61),Z4000⟩⟩,⟨⟨⟨Z309,Z4145,Z309,Z309⟩,(R u119 Z1168 119),Z2117,Z3491⟩,⟨Z543,Z1381,(R u126 Z2369 126),Z3789⟩,⟨Z721,(R u32 Z1623 32),Z2710,Z3932⟩,⟨(R u82 Z907 82),(R u34 Z1917 34),(R Z2990 u62 62),(R Z4025 u23 23)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
