import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2083891 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 106114751783057) (lf 136904298930329) (lf 100065759117336)) (node (lf 113811198697607) (lf 103366643826842) (lf 127558852821190) (lf 136351656640566)) (node (lf 119307280507029) (lf 15638012103) (lf 2007157) (lf 133056342933606)) (node (lf 1368103) (lf 7718232147) (lf 3195139) (lf 1368103))) (node (node (lf 11208351879) (lf 1499191) (lf 67075712827418) (lf 102265050841116)) (node (lf 7674638256168252833928) (lf 35738222010417) (lf 1925227) (lf 123158187999296)) (node (lf 3959660571) (lf 1679437) (lf 7986798647) (lf 3959660571)) (node (lf 1368201) (lf 14832836821) (lf 3211559) (lf 1368201))) (node (node (lf 5033287691) (lf 100617260679318) (lf 53332555800657) (lf 13825064995)) (node (lf 117108525703317) (lf 1728707) (lf 15906726093) (lf 15705071722)) (node (lf 103914386186381) (lf 43435743043599) (lf 1121530463204868280) (lf 103914386186381)) (node (lf 128654538793098) (lf 119311441649815) (lf 3277145) (lf 128654538793098))) (node (node (lf 1171471) (lf 16711688377) (lf 133606435250403) (lf 128654538260526)) (node (lf 118207768879251) (lf 127007486189767) (lf 4722875450107657584688) (lf 14362124374)) (node (lf 106113677893777) (lf 53331750395921) (lf 15839494332) (lf 106113677893777)) (node (lf 97318524510351) (lf 66526963769417) (lf 95667175669776) (lf 97318524510351)))) (node (node (node (lf 1204363) (lf 63225878470707) (lf 9150593986187708924056) (lf 13087473688)) (node (lf 927837190414786694) (lf 35738222026805) (lf 127558852591782) (lf 113262180548666)) (node (lf 119307817394325) (lf 15638143177) (lf 136905641320661) (lf 136355146301546)) (node (lf 12282355879) (lf 133605092909203) (lf 3326211) (lf 12282355879))) (node (node (lf 13356032135) (lf 65424633258023) (lf 6510321693) (lf 113260167282716)) (node (lf 10403094675) (lf 106115557171361) (lf 4501501008774590709802) (lf 12885819456)) (node (lf 102814874558611) (lf 14027432139) (lf 66528440164409) (lf 102814874558611)) (node (lf 1908913) (lf 16443416725) (lf 3277117) (lf 1908913))) (node (node (lf 11476787339) (lf 66524279136281) (lf 70375254458448) (lf 16241279011)) (node (lf 1237015) (lf 1679555) (lf 7584211023) (lf 16241942642)) (node (lf 8117414157133615939732) (lf 495439944778039310) (lf 1007731) (lf 8117414157133615939732)) (node (lf 7315365933) (lf 14430036119) (lf 3178857) (lf 7315365933))) (node (node (lf 3154239499) (lf 1531963) (lf 827491) (lf 102266795671606)) (node (lf 118209782145171) (lf 127008023109831) (lf 4501537042520553046098) (lf 133055269191766)) (node (lf 123705863905425) (lf 114912858316945) (lf 1007735) (lf 123705863905425)) (node (lf 96768768688270) (lf 136903762043093) (lf 13087408144) (lf 96768768688270)))) (node (node (node (lf 2617319431) (lf 133602945163411) (lf 6241738779) (lf 10201374744)) (node (lf 114908697059465) (lf 35738221912093) (lf 66528037642313) (lf 126456320278586)) (node (lf 7969714099905612644488) (lf 1663051) (lf 8121147507) (lf 7969714099905612644488)) (node (lf 15503646887) (lf 5973385299) (lf 3277077) (lf 15503646887))) (node (node (lf 10268778631) (lf 531455546046595094) (lf 14832803997) (lf 128653330300956)) (node (lf 12013723795) (lf 106115221553312) (lf 129207851638955) (lf 13826023502)) (node (lf 102265051635850) (lf 15906513101) (lf 4722911483302723125304) (lf 102265051635850)) (node (lf 1044936280432230536) (lf 531473140380483654) (lf 3227973) (lf 1044936280432230536))) (node (node (lf 13624500363) (lf 11511308765289750364184) (lf 15101272273) (lf 105564793733166)) (node (lf 5838675991) (lf 1745101) (lf 7449960495) (lf 123159127523406)) (node (lf 1745010702) (lf 13893165199) (lf 1007675) (lf 1745010702)) (node (lf 61026184060967) (lf 66526426882133) (lf 3195253) (lf 61026184060967))) (node (node (lf 5301985295) (lf 549472143847800858) (lf 4353927054535982596166) (lf 113261912113206)) (node (lf 963870386017198226) (lf 8486430125394151096454) (lf 134706483716307) (lf 15033303136)) (node (lf 1008894837687255184) (lf 123709085524113) (lf 8658034801) (lf 1008894837687255184)) (node (lf 35737416622125) (lf 136903762043081) (lf 126453501706256) (lf 35737416622125)))) (node (node (node (lf 4764917767) (lf 133053122240658) (lf 67076383981642) (lf 133051108442136)) (node (lf 7674566190327676371080) (lf 12685107357) (lf 16712016103) (lf 136351925076026)) (node (lf 7969822190145161560200) (lf 129206509461643) (lf 7986896999) (lf 7969822190145161560200)) (node (lf 127005338427527) (lf 14564368595) (lf 3260709) (lf 127005338427527))) (node (node (lf 13490069641) (lf 100617327796375) (lf 1843407) (lf 11677319203)) (node (lf 14161436819) (lf 680003) (lf 1062978719843958954) (lf 15033983072)) (node (lf 88521223397525) (lf 15906480269) (lf 136904835801273) (lf 88521223397525)) (node (lf 129205167055019) (lf 531472590289027094) (lf 3162439) (lf 129205167055019))) (node (node (lf 112710479126669) (lf 12416639129) (lf 1859683) (lf 117659421818926)) (node (lf 3691175943) (lf 56630687948871) (lf 62129856716849) (lf 13825343566)) (node (lf 1745010702) (lf 62128917192783) (lf 15906611389) (lf 1745010702)) (node (lf 495422350444281870) (lf 66526426882121) (lf 3187075) (lf 495422350444281870))) (node (node (lf 96216999387271) (lf 103916399583387) (lf 128108608643271) (lf 126456051843126)) (node (lf 48932092846103) (lf 5973286983) (lf 134156727894226) (lf 16241279077)) (node (lf 319523) (lf 1008921229322158224) (lf 8657969217) (lf 319523)) (node (lf 62126769446957) (lf 123709622493337) (lf 136349106503696) (lf 62126769446957))))) (node (node (node (node (lf 1138823) (lf 12953460881) (lf 136903761928345) (lf 102264782405656)) (node (lf 783705509597364358) (lf 103366643761306) (lf 127558852821158) (lf 105565599039546)) (node (lf 101715631349911) (lf 13490512009) (lf 13724904574675183108148) (lf 136354877866086)) (node (lf 56628540203047) (lf 5839151123) (lf 3227907) (lf 56628540203047))) (node (node (lf 13355835527) (lf 31339772796967) (lf 1810525) (lf 105563585773596)) (node (lf 3422724115) (lf 70373106745400) (lf 4501501009324950700106) (lf 12885729344)) (node (lf 221203) (lf 5436448843) (lf 7986667575) (lf 221203)) (node (lf 1908903) (lf 16443449557) (lf 3162419) (lf 1908903))) (node (node (lf 10403029131) (lf 1515577) (lf 576514084792107088) (lf 14362001443)) (node (lf 116558434312338) (lf 1859779) (lf 15906717900) (lf 917571)) (node (lf 103914654638229) (lf 61028197556239) (lf 136904768684216) (lf 103914654638229)) (node (lf 128655344099466) (lf 14430134471) (lf 3318163) (lf 128655344099466))) (node (node (lf 3154255887) (lf 136902151184537) (lf 128658297348290) (lf 11677859886)) (node (lf 100615582834823) (lf 113812943986823) (lf 1990771) (lf 126458199326806)) (node (lf 123705863938193) (lf 62128917192777) (lf 1056891) (lf 123705863938193)) (node (lf 96218744414351) (lf 53332287234073) (lf 100065222246416) (lf 96218744414351)))) (node (node (node (lf 1597579) (lf 92487031319405306755432466) (lf 6241804363) (lf 113259898847256)) (node (lf 927837190347636870) (lf 35738222026797) (lf 127008761233574) (lf 117660227125306)) (node (lf 119309428007061) (lf 14564270217) (lf 16443662549) (lf 16241279088)) (node (lf 11745419399) (lf 963886882651390098) (lf 3350935) (lf 11745419399))) (node (node (lf 7305658333200028598407) (lf 65424633159703) (lf 15101305045) (lf 117658213859356)) (node (lf 12013707411) (lf 106115490054320) (lf 130307900334283) (lf 133053792796736)) (node (lf 102814874558603) (lf 14832738507) (lf 4722911483303528562776) (lf 102814874558603)) (node (lf 1515657) (lf 9003002018649834406036) (lf 3350935) (lf 1515657))) (node (node (lf 13624270987) (lf 35737953542169) (lf 15101305049) (lf 16643981347)) (node (lf 1677910035) (lf 1745091) (lf 7584210991) (lf 16643981379)) (node (lf 8117414157133615939724) (lf 495439394686681102) (lf 8255332411) (lf 8117414157133615939724)) (node (lf 1433647) (lf 972895731106496662) (lf 3211625) (lf 1433647))) (node (node (lf 5301723147) (lf 67624059232283) (lf 860261) (lf 105565330604086)) (node (lf 118209782145159) (lf 127007486173319) (lf 4501537042520553046066) (lf 136353804124246)) (node (lf 123708011454617) (lf 114912858284177) (lf 1007727) (lf 123708011454617)) (node (lf 96768768655502) (lf 119311441764505) (lf 113259361976336) (lf 96768768655502)))) (node (node (node (lf 2617368583) (lf 133603213598867) (lf 8255152155) (lf 126454038577176)) (node (lf 114909770817679) (lf 11658617006051033448476) (lf 13282160193960349040712) (lf 128655343566906)) (node (lf 7969822190145161576596) (lf 7181295691) (lf 8121147495) (lf 7969822190145161576596)) (node (lf 15503515783) (lf 6241820755) (lf 3293461) (lf 15503515783))) (node (node (lf 13490004103) (lf 531454995955236886) (lf 14832738461) (lf 10469900316)) (node (lf 14161207443) (lf 1597507) (lf 129758144512202) (lf 14362001475)) (node (lf 102264984453258) (lf 14027432077) (lf 4722911482203211497528) (lf 102264984453258)) (node (lf 1400875) (lf 396364601467912214) (lf 3260741) (lf 1400875))) (node (node (lf 7453250302387237781643) (lf 12953526455) (lf 15101272225) (lf 11677491246)) (node (lf 47832447000599) (lf 116561924391106) (lf 7449927759) (lf 13825253454)) (node (lf 213014) (lf 936862535504150670) (lf 16443613405) (lf 213014)) (node (lf 61026184060943) (lf 53332287348809) (lf 3277173) (lf 61026184060943))) (node (node (lf 81605370723237347941498886) (lf 549471593488007194) (lf 4353927054535982596134) (lf 117659958689846)) (node (lf 963870386017198214) (lf 8486466154191170060422) (lf 134706483716275) (lf 133055940280416)) (node (lf 1008911880453062808) (lf 1008921229322191048) (lf 8658034785) (lf 1008911880453062808)) (node (lf 35737416622097) (lf 119311441666201) (lf 128652524994576) (lf 35737416622097)))) (node (node (node (lf 10134560903) (lf 133053390676114) (lf 50583038410778) (lf 136349643374616)) (node (lf 7674638247921714299016) (lf 12953559197) (lf 15638257865) (lf 13087801408)) (node (lf 1269787) (lf 927853687049044106) (lf 7986896983) (lf 1269787)) (node (lf 127005875298439) (lf 14832804051) (lf 3309861) (lf 127005875298439))) (node (node (lf 13490135177) (lf 101167352135846) (lf 1761487) (lf 12214255651)) (node (lf 7748434236364146507923) (lf 811075) (lf 129207784521898) (lf 15435874371)) (node (lf 103914654638235) (lf 8707854109071898132620) (lf 136905574121688) (lf 103914654638235)) (node (lf 129204361715851) (lf 14564384979) (lf 3211591) (lf 129204361715851))) (node (node (lf 85771571798154) (lf 16711622839) (lf 63229100089443) (lf 123156980039726)) (node (lf 5838659591) (lf 56630687883271) (lf 4722875450107926216784) (lf 133054732320846)) (node (lf 88521223381137) (lf 53331750412305) (lf 16376496348) (lf 88521223381137)) (node (lf 495422350444249102) (lf 66526426882073) (lf 3219847) (lf 495422350444249102))) (node (node (lf 113809185431687) (lf 102816351084699) (lf 128108608643239) (lf 128655075131446)) (node (lf 396347555212083220) (lf 7047028745) (lf 134156727894194) (lf 16643981413)) (node (lf 417827) (lf 1008921229187940496) (lf 8657838145) (lf 417827)) (node (lf 62126769446929) (lf 136903762026649) (lf 85772107743256) (lf 62126769446929))))) (node (node (node (node (lf 1204359) (lf 1466419) (lf 9150593986187843240136) (lf 105563317338136)) (node (lf 927820697673220230) (lf 102816283967642) (lf 1044962122311188646) (lf 12482797626)) (node (lf 119307817394327) (lf 14564335817) (lf 13724918087123332661300) (lf 15704391786)) (node (lf 10847144907794593103878) (lf 102158438002440724053245970) (lf 3285391) (lf 10847144907794593103878))) (node (node (lf 11208417415) (lf 65424767508519) (lf 6510321749) (lf 10469531676)) (node (lf 5570256915) (lf 70373106745392) (lf 4501501009324950700074) (lf 126456722931776)) (node (lf 221195) (lf 6241755211) (lf 2039929) (lf 221195)) (node (lf 1515697) (lf 14564368533) (lf 3277107) (lf 1515697))) (node (node (lf 11476770955) (lf 35737953558553) (lf 70375254491224) (lf 15435874339)) (node (lf 116558702747794) (lf 11953940565911115726914) (lf 7584211051) (lf 1597552)) (node (lf 121508719763613) (lf 495439944778072134) (lf 1121530463204868280) (lf 121508719763613)) (node (lf 4094009387) (lf 14430134423) (lf 3162467) (lf 4094009387))) (node (node (lf 5301739535) (lf 16711622809) (lf 133056343859394) (lf 133052584837166)) (node (lf 118207768879239) (lf 127008023060679) (lf 67627817787443) (lf 128657222615126)) (node (lf 123708011454621) (lf 53331750363153) (lf 1056887) (lf 123708011454621)) (node (lf 792729753094504590) (lf 66526963769369) (lf 102264245534736) (lf 792729753094504590)))) (node (node (node (lf 1597587) (lf 102816619585683) (lf 6241804315) (lf 117657945423896)) (node (lf 1187857) (lf 35738222026781) (lf 1908841) (lf 123157785346106)) (node (lf 119309428072601) (lf 15638012041) (lf 16712114389) (lf 16643981424)) (node (lf 15503581351) (lf 1089987672217763986) (lf 3244303) (lf 15503581351))) (node (node (lf 1122313) (lf 531455546046693414) (lf 15101305037) (lf 123155772080156)) (node (lf 14161191059) (lf 106115490054304) (lf 130307900334251) (lf 136352327729216)) (node (lf 85772310036618) (lf 15906480331) (lf 4722911483303528562744) (lf 85772310036618)) (node (lf 1908921) (lf 1761367) (lf 3178821) (lf 1908921))) (node (node (lf 11476885643) (lf 66524816023605) (lf 15101305041) (lf 100067235512366)) (node (lf 1677910023) (lf 1679561) (lf 7449960551) (lf 16644595832)) (node (lf 8117414155484147122316) (lf 14027448519) (lf 1007723) (lf 8117414155484147122316)) (node (lf 26941189349391) (lf 1777753) (lf 3244397) (lf 26941189349391))) (node (node (lf 3154239495) (lf 549472143847866410) (lf 958565) (lf 12214362166)) (node (lf 819738705199775878) (lf 127008023044231) (lf 4501537042520552914994) (lf 126458870415456)) (node (lf 123708011454609) (lf 123709085573265) (lf 974959) (lf 123708011454609)) (node (lf 96218677297294) (lf 123709622509769) (lf 117657408552976) (lf 96218677297294)))) (node (node (node (lf 4764852231) (lf 102266796662930) (lf 8255070235) (lf 128653061865496)) (node (lf 114910844559501) (lf 106115557187741) (lf 13282196222757368004680) (lf 12483166266)) (node (lf 7969822186296669536392) (lf 129206509478091) (lf 8121147479) (lf 7969822186296669536392)) (node (lf 100617059360903) (lf 6241853525) (lf 3178789) (lf 100617059360903))) (node (node (lf 10268844169) (lf 101717107957911) (lf 1008927826794610844) (lf 133051376877596)) (node (lf 12013756563) (lf 581699) (lf 129758144512170) (lf 14362894422)) (node (lf 1286173) (lf 15906611405) (lf 136905641238745) (lf 1286173)) (node (lf 58827831894059) (lf 531473140380483606) (lf 3293509) (lf 58827831894059))) (node (node (lf 86321394720907) (lf 106115288719513) (lf 15101206689) (lf 13087653934)) (node (lf 3691175955) (lf 1630279) (lf 7449927727) (lf 126457662455886)) (node (lf 213006) (lf 1712209) (lf 16443613373) (lf 213006)) (node (lf 61026049810447) (lf 66526963769431) (lf 3309941) (lf 61026049810447))) (node (node (lf 96216999387275) (lf 103916399648939) (lf 4353927054535982366758) (lf 123157516910646)) (node (lf 963870385950048390) (lf 8486466157489704943750) (lf 134706483585203) (lf 136354475212896)) (node (lf 1008911880453062800) (lf 941365585509941392) (lf 8658034753) (lf 1008911880453062800)) (node (lf 62126769446959) (lf 136903762043033) (lf 9664593936) (lf 62126769446959)))) (node (node (node (lf 13355786375) (lf 7852171315) (lf 67076383981594) (lf 95667980976156)) (node (lf 7674638256168252850316) (lf 105565801365660) (lf 16712016073) (lf 113262583201856)) (node (lf 3959660571) (lf 1053954476615417994) (lf 7986896951) (lf 3959660571)) (node (lf 1450151) (lf 16443416787) (lf 3326245) (lf 1450151))) (node (node (lf 1138699) (lf 101167352135830) (lf 15034138830) (lf 12482723875)) (node (lf 10182981059645553156114) (lf 1630403) (lf 1941613) (lf 15436636262)) (node (lf 121506840682651) (lf 1695823) (lf 136905574121656) (lf 121506840682651)) (node (lf 129205167022219) (lf 14564384967) (lf 3162451) (lf 129205167022219))) (node (node (lf 112159850864778) (lf 136901614297241) (lf 106993846205060452603936802) (lf 11677769774)) (node (lf 5838921751) (lf 98531217785703672605851654) (lf 4722875450107926216752) (lf 136353267253326)) (node (lf 106113677893785) (lf 62127843434513) (lf 16376496316) (lf 106113677893785)) (node (lf 495421800352890894) (lf 66526963769429) (lf 83572547584016) (lf 495421800352890894))) (node (node (lf 113811198713999) (lf 846779546229620890) (lf 128108608413863) (lf 12214730806)) (node (lf 396347555212083208) (lf 14027399367) (lf 134156727763122) (lf 128658296356966)) (node (lf 811043) (lf 1728595) (lf 3162371) (lf 811043)) (node (lf 12953460911) (lf 136904298930377) (lf 10200834072) (lf 12953460911))))) (node (node (node (node (lf 1597575) (lf 32439284424723) (lf 8265118743802991411352) (lf 10201096216)) (node (lf 927837190414786698) (lf 1548349) (lf 1044962122311188646) (lf 13087752250)) (node (lf 101715631349909) (lf 15638077641) (lf 16712114419) (lf 133056611369066)) (node (lf 10847144912192639614982) (lf 133605092925651) (lf 3293443) (lf 10847144912192639614982))) (node (node (lf 13355901063) (lf 65424767508503) (lf 6510321741) (lf 13087506460)) (node (lf 10134659219) (lf 70373106712624) (lf 4501501009324950503466) (lf 128655746220096)) (node (lf 483355) (lf 7315628109) (lf 66528440295513) (lf 483355)) (node (lf 1450121) (lf 16443482325) (lf 3211577) (lf 1450121))) (node (node (lf 10403045515) (lf 66524816023607) (lf 70375254491216) (lf 917539)) (node (lf 116558702772373) (lf 1646787) (lf 7584211047) (lf 16241279043)) (node (lf 8117288054694580748428) (lf 495439944778072078) (lf 8255332459) (lf 8117288054694580748428)) (node (lf 7315267629) (lf 118211661586583) (lf 3309923) (lf 7315267629))) (node (node (lf 43433863553039) (lf 1116998273120780440) (lf 133056612294850) (lf 136351119769646)) (node (lf 118209782161559) (lf 118210990497927) (lf 64329148424243) (lf 14362214486)) (node (lf 106113677861009) (lf 62128917192721) (lf 1056879) (lf 106113677861009)) (node (lf 96768768688294) (lf 103972048106303450790821912) (lf 105562780467216) (lf 96768768688294)))) (node (node (node (lf 106662426919046) (lf 133603213631667) (lf 8255152203) (lf 123155503644696)) (node (lf 88520417992841) (lf 35738221977629) (lf 66528037642343) (lf 12483076154)) (node (lf 6789122479188201341064) (lf 8560262142083443769480) (lf 136355885498580) (lf 136355683172466)) (node (lf 12282290311) (lf 1089988771729391762) (lf 3178773) (lf 12282290311))) (node (node (lf 84122371432583) (lf 531455546046693398) (lf 15101304989) (lf 126454307012636)) (node (lf 10403111059) (lf 106115489988768) (lf 130307900137643) (lf 13825065027)) (node (lf 102265051635858) (lf 14832771277) (lf 4722911483303528431672) (lf 102265051635858)) (node (lf 1908873) (lf 65426915254295) (lf 3195205) (lf 1908873))) (node (node (lf 13624369291) (lf 66524816023577) (lf 15101304993) (lf 102266258800686)) (node (lf 3691192343) (lf 1745097) (lf 7449960527) (lf 117661569302606)) (node (lf 8117414157133615890572) (lf 13893197967) (lf 8255266875) (lf 8117414157133615890572)) (node (lf 26941189316623) (lf 53332287348821) (lf 3285391) (lf 26941189316623))) (node (node (lf 5301723143) (lf 549472143847866394) (lf 1892455) (lf 13087719478)) (node (lf 963853893275631750) (lf 7896134315035445444742) (lf 4501537041969656250418) (lf 128657893703776)) (node (lf 864779649611399312) (lf 123709085556881) (lf 70376932425838) (lf 864779649611399312)) (node (lf 1450033) (lf 136904298930391) (lf 123154966773776) (lf 1450033)))) (node (node (node (lf 2617434119) (lf 133053390700723) (lf 8255004699) (lf 10201464856)) (node (lf 6493974569610265067656) (lf 12953559227) (lf 136904835915977) (lf 133053390143546)) (node (lf 7969822190145161576584) (lf 129206375243915) (lf 8121147447) (lf 7969822190145161576584)) (node (lf 127005875364007) (lf 7852433429) (lf 3195173) (lf 127005875364007))) (node (node (lf 110511187435657) (lf 101717107859607) (lf 1843415) (lf 136349911810076)) (node (lf 14161240211) (lf 614467) (lf 129758144315562) (lf 15033172035)) (node (lf 51131384569883) (lf 14832738445) (lf 136905641107641) (lf 51131384569883)) (node (lf 102816082649227) (lf 531473140380385302) (lf 3342661) (lf 102816082649227))) (node (node (lf 112710479093899) (lf 136902151184567) (lf 1013430876934635680) (lf 113261375242286)) (node (lf 5838659603) (lf 56630687899719) (lf 7449731119) (lf 128656685744206)) (node (lf 180238) (lf 53331750412365) (lf 16443482301) (lf 180238)) (node (lf 495422350444281894) (lf 53332287348761) (lf 3252619) (lf 495422350444281894))) (node (node (lf 113809185431691) (lf 103916399648923) (lf 4353927053985891008550) (lf 12214640694)) (node (lf 1253401) (lf 1646665) (lf 133605898215603) (lf 15435874405)) (node (lf 1008911880453030032) (lf 1008921229322190992) (lf 8657969249) (lf 1008911880453030032)) (node (lf 62125695688721) (lf 136904298930389) (lf 133050571571216) (lf 62125695688721)))) (node (node (node (lf 10134610055) (lf 4094107701) (lf 67076383916058) (lf 100066027552796)) (node (lf 7674638256168252850312) (lf 1581121) (lf 136355080093896) (lf 117660629778496)) (node (lf 237595) (lf 1053955576127045770) (lf 7986798679) (lf 237595)) (node (lf 1515687) (lf 14295916693) (lf 3162407) (lf 1515687))) (node (node (lf 2885804043) (lf 101167352037526) (lf 1843297) (lf 12885426211)) (node (lf 86321931657363) (lf 1663171) (lf 13429720636300764741676) (lf 15704342595)) (node (lf 86322065875085) (lf 61028331806795) (lf 136905573990584) (lf 86322065875085)) (node (lf 102266259726474) (lf 14564384919) (lf 3211609) (lf 102266259726474))) (node (node (lf 112160656171146) (lf 12953526425) (lf 106994141370980030466244642) (lf 126455514972206)) (node (lf 100615582834835) (lf 98531217821732469624815622) (lf 4722875450107926020144) (lf 123159664394326)) (node (lf 123705863938201) (lf 62128917192781) (lf 16376365244) (lf 123705863938201)) (node (lf 97318524510375) (lf 53332287332377) (lf 85771570872336) (lf 97318524510375))) (node (node (lf 113811198697611) (lf 103366643826858) (lf 127008828350631) (lf 133053121708086)) (node (lf 101715094462613) (lf 14564270279) (lf 133605831098546) (lf 15435956326)) (node (lf 1315106070263595042) (lf 5839167571) (lf 3187075) (lf 1315106070263595042)) (node (lf 11879702673) (lf 123709622395033) (lf 95667712540696) (lf 11879702673))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c460fb81fb0ca1 0x1c442f081f50bcd 0xd6426483448e23 0x131c26486d48e27) (w 0x1c5e28984708e2b 0x197a38cc71109c1 0x198a38dc6ff0996 0x1c6c38ec4c709aa)) (q (w 0x1c7e03181d88e37 0x184a390c18308ed 0x49c0a9472387ca 0x185a393c6990e4b) (w 0x1ca638686f107ca 0x1bb2041c0490105 0x1202391c7030e46 0xfcc169472b88c2))) (q (q (w 0x1cbe0fd84e08e5b 0x8f2398c5510add 0x1cd61208733833e 0x1cde28984c70add) (w 0x12ca39cc2470459 0x8f239dc2bf0586 0x175c2e6473d8486 0x12fe16284bf0b62)) (q (w 0x8fa2d8c1b903d9 0x11222e6c0e3032a 0x7d4153473f86aa 0x1d0e21486328e83) (w 0x8f23a2c0dd0e49 0xd9c224474781be 0x144c28a86e28e93 0x131426686fe8e97)))) (q (q (q (w 0x1c0c28f86ea8e9b 0x49c0aa474b8e96 0x199c28a86588e9f 0x145429186808ea3) (w 0x1bac28b86728ea7 0x145c33c47558ea6 0x148438147578a26 0x1c623abc7570d02)) (q (w 0x6d40ec4719891e 0x1d6e1ea84488eb3 0x168a3aec213001d 0x123c29845a38bb2) (w 0x7a402584b68ebf 0x1d8e06781568ec3 0x1d960ae815f0d41 0x150a3b3c1970905))) (q (q (w 0x141c27e476987ea 0xa6c14c86828ed7 0x1dbe14c82808edb 0x1a323b8c6b5001d) (w 0x1a6c00747738532 0x1dde35c800e8eeb 0xb4a3bcc687001d 0x1cb23bdc42d0856)) (q (w 0x10e4367472d87d6 0x4c4004812e8efb 0x1b7428b8670825f 0x1dfe05780f48263) (w 0x1e0634f85230cd5 0x1baa3c1c66f001d 0x1e1634f8673048e 0x1a023c3c1970481))))) (q (q (q (q (w 0x1e2633a867307aa 0x19d435082470de9 0x169c2ed85968f17 0x145437a45a782fe) (w 0x16142d2478d8dbe 0xb122c2c5990416 0x145434c45a58b5a 0x162c2ce478f8d16)) (q (w 0x11c0f6458b82fe 0x1e46283853e8b3b 0x9fa3c9c1a30a85 0x1dda3cac281009a) (w 0x79a3cbc65b036e 0x6e425b47998372 0x1ab428886aa8f37 0x19ac28b86ac8f3b))) (q (q (w 0x19d428b86f48f3f 0x1a7c28d86aa8f43 0x1e9628384fa8f47 0x14ea3d3c4610969) (w 0x15e435647a98a0e 0x15dc37a47ab8ae2 0x15cc35647ad8ae2 0x15d437a47af8d42)) (q (w 0x150a3d7c7af0af6 0xac420087b18352 0xbca3d9c25502d6 0x154434947b5857a) (w 0x131c36247b78a9a 0x65c24447b98d7a 0x1ef60cb81ec8f77 0x1efe31a828d0d2d)))) (q (q (q (w 0x1f0632884d70d39 0x1f0e15e82c30915 0x1bec128c5a704a1 0x6dc2ce82828b4f) (w 0x1f1632a800e8b3b 0x1f1e36784d30dc5 0x1bba3e4c6b1001d 0x47c31647cb88b6)) (q (w 0x1f3e0db81e88f9b 0x1f4626684c70e09 0x6243e9c1fd03d5 0x147c28c86e88fab) (w 0x1a4408e862e8faf 0x1bc42b9870c8fb3 0x83411e47ad8f5a 0x134433147db81be))) (q (q (w 0x131433047dd8e0a 0x199a3eec7dd0996 0x1bba3efc65907aa 0xdea3f0c65b09a2) (w 0xaba3f1c2cf05a2 0xf6c29747e5834a 0x1fa6104826e8fcf 0x14ba3f5c48f09b5)) (q (w 0x82411947ed87ca 0x1fc60d981dc8fdf 0x76a3f9c5d90af9 0xe9406247f583de) (w 0x15fc2be80008fef 0x1b9c1b384de8afb 0x1fe612487ec8aff 0xa8a3fdc2490461)))))) (q (q (q (q (q (w 0x7bc15247fd8f0a 0x2006102822e8fff 0x8c2401c2870545 0x7bc15348058302) (w 0x914123861a900f 0x193412386509013 0x2036124852e9017 0x12ea407c18303b9)) (q (w 0x12ea408c04d009e 0xa9a409c0490096 0x6cc0f64815848e 0x6e40f448178302) (w 0x206e03081d89033 0x143a40ec4bd09bd 0x60c0ed481f8746 0x208e067822e9043))) (q (q (w 0x18c2f748258492 0x20a60ce81e8904f 0x1582415c1ff03d5 0xc2c0d8482d897a) (w 0x20c614382a4905f 0x16f62d685d90b79 0x157a419c2970abd 0x7bc26f48358a1a)) (q (w 0xc0c18081b0906f 0x198c0f985f49073 0x20f60e581f51077 0x14b241dc7111075) (w 0x924356483f8a02 0x14b6247852c9083 0x11ca421c3fd05a5 0x211e24688458306)))) (q (q (q (w 0x8ba424c20909d9 0x123c26e484b8486 0x14ec0d6853e909b 0x21460f784e0909f) (w 0x16b2429c609001d 0x1fce16280010fe6 0x215615781a50559 0x76a42bc20f0481)) (q (w 0xa1242cc5ed03ee 0xe8c2ad485b841e 0x217e090862a90bb 0x1cd2430c2ff05dd) (w 0xe9c27c4863841e 0x219e14682a490cb 0x1112434c5630545 0x14ea435c56307ae))) (q (q (w 0x178a436c49d07e2 0x5fa437c64d00c6 0xcdc04d45858b0a 0x46c0a94871865e) (w 0x1fe628b87f890e7 0x13fa43ac0d102a5 0x14442b74877841e 0xc1c17e848890f3)) (q (w 0x21f623084f890f7 0x143a43fc11d10e9 0x15d4151488189ea 0x22162bc856e9107) (w 0xd1a443c5010a55 0xab2444c4c906b2 0x49c20f488b82ba 0xe0c1bf87f2911b))))) (q (q (q (q (w 0xffc1fc82d286ff 0x210e1fb88428707 0x1534189811f083d 0x224618984a8911f) (w 0x14c2449c06502a9 0x7b244ac48f07ca 0x135c2b748299052 0x2266289856e912f)) (q (w 0xa0a44dc20f09f5 0x13fc0c882150aaa 0xc041c5848309f2 0x118425a82ef059e) (w 0x227e1ac84da913b 0x1204450c1a30915 0xb4a452c4611147 0xf0c17284f90a16))) (q (q (w 0xc5c02788a5113a 0x118432a84bb0632 0x6f410a489d8012 0x24230889d09fe) (w 0xf2c1f585fe913b 0x3f2452c0c9019e 0x22942ff83e50492 0xd42f048a78c9a)) (q (w 0x229c454c15700ca 0xbc4452802d0cae 0x10f43268655113a 0x34c1db402d8cb6) (w 0xeda455c5ff114f 0x200427e48ad87b6 0x33c1e583a3115f 0x196416c88ac9163)))) (q (q (q (w 0x2407680cf1162 0x92428b889d0cbe 0x54a456c64d0bfe 0x22ce30e88b1823e) (w 0x56c45948b58182 0x22ba45bc8b50232 0x22cc02a8147074e 0x22dc12180ff0206)) (q (w 0xd1a07fc64d0a2e 0x55a081c06506b6 0x10dc01648af80ca 0x22ce45785e0805b) (w 0xf2c452802d01fe 0xbc4456864d07d6 0xb632b8655113a 0x195a07fc35d0cc5))) (q (q (w 0x22d408843eb9152 0x22a40b488b29153 0x3d406e83f907d6 0x22b43268009087a) (w 0xb432c865505e2 0xeda016c89d0cae 0x17fa1f5c64d0a42 0xb641f583fb01a6)) (q (w 0x213c1e683e90cb2 0xfae32f864d0a12 0x199a454c5710cc5 0x227432b83eb005a) (w 0x10ec1db8658805b 0x1dc39f835287d7 0x198a39fc4390cb6 0xf3439f85e10e92))))))) (q (q (q (q (q (q (w 0x10e432d8509109e 0xd841bf83b4915b 0xb6c39f85e10892 0x18e432983eb05ae) (w 0x197c290803d0cba 0x196406e84390cb6 0x10ec45687df0876 0x198a16bc4390cb6)) (q (w 0x196c16b82db8aee 0xb421d843905e6 0xb644e864d0caa 0xfec16bc8750bfd) (w 0x54a1b0c509109e 0x10ec32c837f81ba 0xfae016811b0c9a 0x1cfe28483e9109d))) (q (q (w 0x22aa456c8a502a5 0x142442783cd07f6 0x22ae326865f0a42 0x10f2459c4290889) (w 0x123c33148b5887e 0x22ac33388b78e2e 0x1934456865905b2 0x13425d84590236)) (q (w 0x134c32a82f1005a 0x227432f83eb0cae 0x187402a8052805b 0x55421485e100c2) (w 0x49c25684451126 0x218c1d1864f09f2 0x195c21b865b0796 0x6f442d40538876)))) (q (q (q (w 0xf2c1e6805287d7 0x193c09381530192 0xb432a82f107d6 0x142c27c40538876) (w 0x193a455c461113b 0x13f410788ad8e62 0x22e606483cb0746 0x13f245dc3e50889)) (q (w 0x22e40a948bd8a16 0x10ec32b84d30a26 0x199c17880530236 0x197c32a843b0e7e) (w 0x15ba029c02d1156 0x197c28f88b98e36 0x80c15848bf8aa2 0x193c45f86589183))) (q (q (w 0x147c2b748bf87d6 0x193c2a884d31187 0x231e2118444918b 0xb44558053117d) (w 0xd8608d8360917f 0xd5421c84490cb5 0xd4c32d83610fbe 0xd8602386590872)) (q (w 0x142427e820f1189 0x22da462c8ab0cbe 0x13425d88b788b2 0x196432b82d909a6) (w 0x231433388ab0cbe 0xbcc45f83610cae 0x22ac32a80530cb2 0xb6c32d402d805a))))) (q (q (q (q (w 0x1424427884300a7 0xb416dc8a90cce 0x2272016c2d10caa 0xb601683618956) (w 0x1d7427f84ad0509 0x54c327811b113b 0x10ec17888a50e4a 0x2302452c655005a)) (q (w 0x1d1432c48bf84be 0x195444e864f118b 0x227405a88bc913b 0x1954016800f114a) (w 0x12ec3ae81be913b 0x195416d48a589fe 0x84445e42db85a2 0x2294230889d0c9a))) (q (q (w 0xb632a802d001e 0xb244ec4d30add 0x1c94327402d86c2 0x229614c861c86c3) (w 0x23262af88bd8852 0x17fc0688361088a 0x210c1fd83a10cb6 0x1cfc32c884f079a)) (q (w 0x232e16886550a12 0x194411d82431105 0xa1c0968295031e 0x83c256827f050a) (w 0x2336002800310ee 0x63c467c259047d 0x32406885ff11a3 0x38c468436186c2)))) (q (q (q (w 0xd86466836091a3 0x222a464c4231191 0x234e12f88cd852a 0x193c28588c90889) (w 0xd8432688c51193 0x10e432c865b0fbe 0x23221b0c6670876 0x231626985130e62)) (q (w 0x22de28588b709f1 0x17fc07283cb05aa 0x196c46283cd07ca 0x195c269802d086e) (w 0x16de2db82c4918b 0x22da464c29b1115 0x134c462865905b2 0x232c33383610cae))) (q (q (w 0x120a016c65f005a 0xb6c01643618052 0x123c38b402d9156 0xb6e32f86630e36) (w 0x134c44fc48f113d 0x23160de875c916f 0xac2465c45905b5 0x92411748d584be)) (q (w 0xb6c16c865691af 0x20361ed880c91b3 0x137a46dc16b0559 0xbcc1a948dd86b2) (w 0x3441db42f38876 0xb4a470c5ff11bf 0x195401688e38982 0x2396093841c805b)))))) (q (q (q (q (q (w 0xb4c421839d109d 0x17142ec85ac91cf 0xc4420c45ad858a 0x13d412d823c8833) (w 0x19341e283bb109e 0x144c29086590cce 0x171632f802d0a3e 0xb432a838711c5)) (q (w 0x1544431864e91d3 0x32406e864d0ade 0xe7442787df076a 0x196426082d30732) (w 0xdf432a857711d2 0x171438d8663005a 0x115c0b485e091d3 0x10e432b835501fe))) (q (q (w 0x69411f40ff89b6 0xf6c07f85fe91d7 0xe6c333848f0762 0x130416988e70732) (w 0xb41be84bd0caa 0xb642e2871b0cc6 0x10dc32c84390cae 0x3fe32f88e90cb6)) (q (w 0x22a433384c111cd 0x1954474865b01fe 0x1f7c22240ff805a 0x239e1ac84428b8b) (w 0x150a474c0b30479 0x23b624c8483033e 0x1264477c1910905 0xb4c1cc884e91e3)))) (q (q (q (w 0x195401684c10a0e 0x23d629384da91e7 0x1204241802905dd 0x23e6175848a91ef) (w 0x19643a887df0761 0xb54016837d0786 0x3fc23088f31146 0x23ee1e1802c91e7)) (q (w 0x157c47ec2750429 0xe6c18d84fb0976 0x8fc1c582d1073a 0x6b40018005004e) (w 0x10e447b82ef0346 0x228c016865511f6 0x23cc32d80ff08c2 0x3fe2118442805b))) (q (q (w 0x231c479c5070ab5 0x23fe067815291f7 0x15dc32d877b11e5 0x12417949018caa) (w 0x239c0df86570006 0xf3425b865b04ea 0x108c195832f085a 0x23cc2ae84fd109e)) (q (w 0xb4c01689010a0e 0xb12481c6630caa 0x116427c49058b6a 0x116444384f8920f) (w 0x197c24785130ae2 0x195c16c82db0cc6 0x144c2b8852a9213 0x71c25f490b891e))))) (q (q (q (q (w 0x3fe07f8560838f 0x193c07f88bd0885 0x144c1ac856f0aa2 0x198c2b8871b0cbe) (w 0xc5c0de84b681ff 0xf2c07280e1001e 0x171c22f871705aa 0x17fc16285b50b86)) (q (w 0xf341f283e107ba 0x15bc2a8864f01fe 0x195432e86390ca6 0x123c289857109c6) (w 0x197c19086630e36 0x10ec32d86570942 0x157207fc667086e 0x22b444384fd04ea))) (q (q (w 0x144c2b88315096e 0x197c3ef8909091e 0x1964333871b0cc6 0x117c38b44bf81fe) (w 0xb142da85c30b8e 0x140448583d907a2 0x195c16c877b0ab6 0x194c25f865b0872)) (q (w 0x1284271865d0c72 0x199c247871b0642 0x3fc32c865f0cc6 0xb432a82d31206) (w 0x12fe032834681ff 0x193a2dac4530559 0x18e6093811f114a 0x1112207c40f068d)))) (q (q (q (w 0x16f41624717879a 0x221e06e822e8b7b 0x107a446c5511119 0x213a452c5510242) (w 0xb447988ad8742 0xc6a481c0ff0a12 0x242625a84b300a2 0x142c486c42b0ab5)) (q (w 0x24462b9865b121f 0x197c16c88cb09f1 0x244e211855a9197 0x196433388cb0cad) (w 0x2444463855a9197 0x232c21c865b0fbe 0xb407f89030cce 0x111a465c0ff0a16))) (q (q (w 0xd642ad89158846 0x142c33389110cc6 0x10dc21d865b0cae 0xb407f89031196) (w 0x232e3bd855a81ff 0x3fa481c275037d 0x240c2b048ab9156 0xcac3d384ff00a2)) (q (w 0x12cc32a88ab05a6 0x3fe07f802d08c2 0xa9a455c11b0509 0x9411d4903848a) (w 0x15c43334911847a 0xb0c23249019202 0x245e05580c488cb 0xbd21c5c2c10715)))))))) (q (q (q (q (q (q (q (w 0xaf417742f5857a 0xe36160838c85df 0xe3a18dc2bf0635 0xaf4178438f8582) (w 0xc7615f831c85e3 0x20ea18fc2bf063d 0xaf4430483b853e 0x124e235849290c3)) (q (w 0x1122281c46d0a05 0xad416f49198af6 0x1256235849485bf 0x82a282c46d0a09) (w 0xae41c2420b82f6 0x61e0bc8186870b 0xb720c2c1790309 0x5f422e42dd856a))) (q (q (w 0x5f60be845e88bb 0x1d2222fc5730ff1 0x192c2d347f98aee 0x1c6626387188b4f) (w 0x22da48dc57b0889 0x131c26d48b78aee 0x22562b98894923b 0x15ba453c3d7114d)) (q (w 0x161c000491f8a46 0x16262c480008b0f 0x22c0c5810001 0x16540bf40018b06) (w 0x16562cb817e8b07 0x5fa2cbc59902fd 0x16bc162417f8b36 0xb162d982c48b33)))) (q (q (q (w 0x167a2cdc5d90b71 0x176c2e8459f8bb2 0x16062ed85808b5f 0x16622cac5db0b29) (w 0x175c00045998bb6 0x165e2e785968003 0x164a162c5cf0589 0x170c2c345938b86)) (q (w 0x16ce2e189048b0f 0x11722c4c5ab0b11 0xaec0be445d8576 0x1176234845c82fb) (w 0x118a0bec46902f9 0xe7444044638586 0x16e6161800e8b57 0x3a159c2b3001d))) (q (q (w 0x1b2400745c38d7a 0x1746362800e8b9f 0x3a2ebc627001d 0x1b0400745d98d9a) (w 0x17a62f4800e8bb7 0x1c6239cc5170e71 0x144c44a47198ae2 0xb4c1ce88ca9103)) (q (w 0x225632a802d01fe 0x241601686551195 0xf461ec83d10b65 0x10dc32c843911b1) (w 0x171c0be43d98cbe 0x198c48583d107b2 0x10dc32c86530cba 0x140428386670cbe))))) (q (q (q (q (w 0xc8425084e3120a 0xbbc45043d1912a 0xc6c168838b000a 0x14421b843911ee) (w 0xf4423087a70966 0xf4632a802d01fe 0x15ba1ecc4cd0add 0x1340e048958a9a)) (q (w 0x236605987349143 0xa04482c04d0259 0x248e09682809243 0x2dc492c1c10509) (w 0x49c13749278012 0xf6628f83d89253 0x198a495c0d30769 0xdfa480c3311202))) (q (q (w 0xe6c432492d823e 0x13ec1ce84fe90cb 0x24c62678894925f 0x15ba499c7dd0add) (w 0x14542b749358ea2 0x24e612782a2926f 0x24ee3ee88950cc1 0x1084251837d120d)) (q (w 0x157c4868639097a 0x1954169877b0a16 0x10e432b8313099e 0x128e1e886610a9a) (w 0xe2a483c16308ad 0xd7425f490d8172 0x24fe0cd823e927b 0x24d24a0c1ad047d)))) (q (q (q (w 0x1240e049438a9a 0x251e28b856e928b 0x9fa4a4c37d09f9 0x215a4a5c2811142) (w 0x47c43a494d8322 0x133c21b8942929f 0xf4433084390cae 0x115c20082d687a3)) (q (w 0x18e419884370cb2 0xf4447985070abe 0x19424a1c4a3085a 0x14fc12182a91006) (w 0x141c2af894308a6 0xaa6251842d07a2 0x15821e8c2050e79 0x3740ab473d852e))) (q (q (w 0x25462a7856e9287 0x254e07480eb0f89 0x1dea4aac2ed0f89 0x22a415449578caa) (w 0x10040b5845692b3 0x157c31c88750bfe 0x24042bc86510a0e 0x19644ab82a90946)) (q (w 0x198c4ac8667086e 0x128e22c84e88553 0x1934480c51d0add 0x256621b865892af) (w 0x15ba4adc1210839 0x12f426d495d8a92 0x52c04a82ae92bf 0x3441da4095852a)))))) (q (q (q (q (q (w 0x12f441b496187b6 0x21e62a48878906f 0x10e432b89638992 0xaa433286630cce) (w 0x259e14c855e92cb 0x3a4b4c4c90add 0x200c2af496b8042 0x197c127875e92db)) (q (w 0x25c628084e892df 0x1944b9c11f02a9 0x57c2f0861d12eb 0x151c2b7497782d2) (w 0x25ee12182a692f3 0x5424bec54b0add 0xc4c1a24151823e 0x25a4331497f899e))) (q (q (w 0x260e286884e9303 0x260a4c2c0d102ad 0x15ba4b2c96507ee 0x130c2ad49878a36) (w 0x46c1bf49898a1a 0x263606481529317 0x222a46cc0b911b1 0x143c2ad498f84aa)) (q (w 0x244c01684c29323 0x264e32a82d30a16 0x198c4cac3590891 0x12d24ccc657132f) (w 0x158427888bd037e 0xe124cdc4231226 0xc5c25943858b7a 0x16f6489899b09e2)))) (q (q (q (w 0x158220cc4190965 0x228a45ec423117a 0x1e9c23081bd12aa 0x244e07f8389005a) (w 0xb7a473c8e70cc5 0xd1c3898015802a 0x199a4aac3590992 0x195c4b1c66312c6)) (q (w 0x26664cc865a9337 0xb4a4cec4c90cc5 0x15844cfc4310866 0x47c31c861d1343) (w 0x268e20f86398caa 0xd6425e88f50add 0x11841be841891eb 0xc4c4d1441981fe))) (q (q (w 0x144c32f84190cc2 0x195c33188f50ade 0xd061a0841a8833 0x244c31c815505b6) (w 0xdf401686570cce 0x171c0be866101fe 0xe1c16983210b66 0x1534327866101fe)) (q (w 0x197432a84190aa2 0xf741f087df0ca6 0x10664cd86650cce 0x255220dc99d0cad) (w 0x23d6189856f0a26 0xf8401686610a9a 0x16f407f495587aa 0x19822dec6651326))))) (q (q (q (q (w 0x193c2a885bd11ea 0xf543318955117a 0x109c2cc85bb0cca 0xf841ee86530cba) (w 0x26644cd841b0832 0x106632b86670cb6 0x233a20dc55112d1 0x22f607385bd8322)) (q (w 0x5242ec3a110b9 0x16641a383450b76 0x111a00ac3e10882 0x23d6331834586b2) (w 0x19844aac4610965 0x197c00a83110626 0x109421386530cba 0x11044af401587aa))) (q (q (w 0x149c3328663002a 0x199c4c0856d0a26 0x13e200ac8f512c6 0x1caa220c50b070e) (w 0x64411f48f58936 0x5600a899692d3 0x71a249c4930a55 0x123c26d84e1064e)) (q (w 0xc9e12c823c838f 0x136e24583010905 0xa024c9c2970505 0xa8a4cbc4fd0aae) (w 0xcac48449998486 0x10f24cdc46112aa 0x269621f89a3867a 0x257a4d3c2190509)))) (q (q (q (w 0xb9c16949a98ad6 0x110c21281c69357 0x194440582a2838f 0x202e2b08287052e) (w 0x202a4d6c2e511e9 0x10fc20c49a99352 0x193c07389a88833 0x26a61f285ff0aa2)) (q (w 0x13cc4d7c73310ad 0x12f42ad89091016 0x123c0e389a9116e 0xb3417b89ad0cbe) (w 0x195433183590832 0x199c19e86530cba 0x19842a8864f0ad6 0x542a486650a9a))) (q (q (w 0x13c42ae41c7934a 0x202e09582828833 0x5f416d48b7837a 0xf7419085b30b8e) (w 0xe1c47382d307c2 0x197432a80ff1226 0x154432786670ca6 0x1524332854d0cc2)) (q (w 0xdf41a0815485b7 0x3fc01682db0c72 0x153433085490cca 0x26940e38423002a) (w 0xb6e4398280805b 0xd0607280e10f89 0x1d7409480bf0175 0xd041e582e70f8a))))))) (q (q (q (q (q (q (w 0x110c1e683e50bfe 0x199c32a866306b2 0x26942a486650846 0xb3421a8299116e) (w 0x71c01682cf087e 0x1544327854d0cc2 0x10644844341802a 0x12f444f866287bb)) (q (w 0x197c14c834107ba 0xb3416789ad086a 0x199433081c7005a 0x15442a4854d0c9e) (w 0x10fc00a856b134a 0x56333833d0caa 0xb61e683ff11c1 0xa020e3c0b9124d))) (q (q (w 0x1cac32f43419142 0xd2418982d90cc2 0xbf42f08065068e 0xf761aa8371060e) (w 0x17841f0c0d1115d 0x3240ab44198bfe 0x18e64b186648887 0xaba44fc20f0475)) (q (w 0x198a450c29710a2 0x10dc49a48e192de 0xf761ee82a891cf 0x132400a88e70cb5) (w 0x13241ee48e78cc6 0x197c16c802c87bb 0xaa417f83090e56 0xf761ee8456805b)))) (q (q (q (w 0x13e427d82130715 0x24264cd84610aa6 0x45c08c80a70189 0x17fc1ed88e0814f) (w 0xac432880a711c3 0x199c18681ad0352 0xd7438c430d859e 0x245c4cb47198bc2)) (q (w 0x9c096838b0222 0xc3c17a8003000a 0x2384489c2cf006e 0xc3422686510e32) (w 0xcf416789090cbe 0xb41ee842f0caa 0x199c2a8864f0cc2 0x1d4433188e70a9a))) (q (q (w 0x18e415484370cb2 0x228238cc0150cb6 0x198c26485e106ba 0x178448982d68bc3) (w 0x197c247830d0e32 0x113430e811f1212 0x198401683dd085e 0x239c2a8854d0c9e)) (q (w 0x10dc32c87510cc6 0xb3c333833d0caa 0x5432d86390552 0xb5e1898346805b) (w 0xb400a89770cb5 0xc3620a8874805b 0x199c1ed8569076a 0x239c01685ff01a2))))) (q (q (q (q (w 0x5600a865b12b2 0xb632f85191139 0x9021eec2570555 0x46c0aa45e18436) (w 0xfc41f482d28c3b 0x120417f88f68c73 0x100c1fd82d28e33 0x22861318542913b)) (q (w 0x9fc14180b50431 0x239e106824091c3 0x2426274845911d9 0x96c4ab49278a02) (w 0x24d62a484990a86 0x12644abc25b0a85 0x198c264893492b3 0x152401680150cca))) (q (q (w 0xb3c4b2402d8cca 0x258e23d823e926b 0x11224b2c3cd1235 0xd64331496f879a) (w 0xb44bbc65b12de 0x258e29c8962932f 0x12024c0c5491301 0x146c4c049a5877a)) (q (w 0x544cb83ef0cb2 0x14f2016c665005a 0x141c427498184b6 0x24fe071893e932f) (w 0x23ea4d4c20f0501 0x16b40be48fb8982 0xb44bb899682fb 0x243427d45ad802a)))) (q (q (q (w 0x11c422c890d89f2 0x26c6290856e92ef 0x196416c851f12ed 0x26742468935086e) (w 0x141c29d84970cbe 0xb42d682a907fa 0xe041d84015802a 0x16b618a82d2805b)) (q (w 0x13a4277821d0a09 0x24d628682d28a0b 0x174c2e3845d0a09 0x24aa22ec2c50b66) (w 0x262416945c787ae 0xec400c82dc8ba7 0x13044c84019876a 0xb3c21a492b85a6))) (q (q (w 0x7e60fc858a92ef 0xab24c4c1610559 0x14d4486499d84ae 0xb3416884049367) (w 0x26de1098284936b 0xb4c49384970a75 0x131c22e83211306 0x197432a856f0e36)) (q (w 0x149433185490ca6 0xf341e983cf0942 0x249e1c0851b088a 0x24ce2a4851b1265) (w 0x196449989270b89 0x249e10284ee8b8b 0x195c21d85c50cc9 0xe644c145c5802a)))))) (q (q (q (q (q (w 0x197c23084f9121a 0x19643a8851f0a0e 0xf344cb87de9267 0x5432b843b088a) (w 0x23e22e2c65b0b8a 0xbac24449b98336 0xe641c649bb8336 0x26fe0ce8488937b)) (q (w 0x196400a843b0cad 0x16942cd80189383 0x54329865d1387 0x11224e2c3810a36) (w 0x109421389c506c6 0x19944e0866308de 0x11724e2c65b0b8a 0xd8c4e1445d8a36))) (q (q (w 0x271445c49c38892 0x19944e0851b0a92 0x271e0ce8482938b 0x12644e4c2650a85) (w 0x146c2a488b89397 0x1f7c1eb85ff1396 0x27041d689c5079a 0x12024e0c6650cb6)) (q (w 0x3fc17084db0346 0xdf44e142e188c2 0x194c32e846f05c2 0x27043318425084e) (w 0x5432b865b0b8a 0x374431864c85c3 0x15440a9864f0192 0xb8438d856f0826)))) (q (q (q (w 0x270421d86591266 0xb8600a86570b8a 0x19342e2c4991301 0x19643a885230a0e) (w 0x195c21d89c11276 0xf6432f464f802a 0x195c21d86590c9e 0xb84330854d002a)) (q (w 0x265c21d87de85c3 0x196c17089c1079a 0x130a170c0150cae 0xe041da43d985a2) (w 0x19763a5856e8c9f 0x193a32fc75d0501 0x1d4628d866181a2 0x195a495c77b1255))) (q (q (w 0x5617080150872 0x208a170c2610a79 0x9842a149338412 0x17fc33086649277) (w 0x15941fe84010552 0x14c21b8659079a 0x22a43334053802a 0x14e00a80530bff)) (q (w 0x19440b5816d0831 0x196421c86570af2 0x542bb865b086e 0x9840d482b08833) (w 0x542bc86510832 0x15e432880531276 0x542ff8663002a 0x14e1b38446802b))))) (q (q (q (q (w 0x106601280b3001d 0x187a2ffc8b30c3d 0x19ea330c4290532 0x6ec25b46678a9a) (w 0x2606214891a9153 0x1a024e0c1b303b1 0x6e414249c3849e 0x273623084ba938b)) (q (w 0xa924e7c1b303d1 0x1c40ec49d183f6 0x22ee45d860093a7 0xa924eac07102a9) (w 0x7c42c149d783ea 0x48c092858693b3 0xa2412582a293b7 0x7c60f8817e8497))) (q (q (w 0x19f24eec51912f9 0x1fe42f149df8992 0x193433889e180fa 0x149422e49e38996) (w 0x26441c08425084e 0xd4c21d84ab0ce6 0x15ac33b866d13c6 0x19ec26384230ce2)) (q (w 0x1cac240867f098a 0x131c26286790cf6 0xbdc16783cd0cfa 0x277c18282ff0612) (w 0x11742b3871688bb 0x264621c867488bb 0x11764ef867108ba 0x278e33d84c50cf9)))) (q (q (q (w 0xe8e1d1839909f1 0x1f433a87490bc5 0x159c18a83530872 0x132433884cb0c9a) (w 0x132c4f0864c8e93 0x132433884390cea 0x2174257882893c3 0x132c32689e106a6)) (q (w 0x11741e6874905a6 0x132433889e30cde 0xa6414147498cfa 0x2796030815493c3) (w 0x224a4f3c07903d5 0x6e414149e9824e 0x277c21c867093d7 0x27be23284ba93db))) (q (q (w 0x25ba4f8c4610745 0x27b433a83550ace 0x1c9433447498e92 0x27b60ba810e92df) (w 0xb24f9c3990715 0x15b43a482d5079a 0x131c33e49f58ce6 0xb433949f78cf2)) (q (w 0xba416a84610cfe 0x27ee0c6848293f3 0xb433f890d0a6a 0x15b41e68439136a) (w 0xba433982d105aa 0x19342b689f90e92 0xf344fb867d0996 0x27d433f402d8e92))))))))) (q (q (q (q (q (q (q (q (w 0x27c44fb47498876 0x19bc22e82d30e92 0x70c0f6402d805a 0xb601689e288bb) (w 0xb601689df0ce1 0xc6a3a4c5ff0ce9 0x277e25d84b5065a 0x15ba4fac2130501)) (q (w 0x1f40f549f98af6 0x52c054814e93fb 0x1ec03b878293ff 0x280e0c681e69403) (w 0x281614180b504fd 0x107a327c51b0c9d 0x17542814a078626 0x6d42524503843a))) (q (q (w 0x17560c081da894b 0x122a4b8c9710a75 0x7c0074805900a 0x12342704a098162) (w 0x283649382409417 0x13fa507c0b1001d 0x6dc4d34a11842a 0x284e0cb823e934f)) (q (w 0x1bc250ac1b50ddd 0x28543464a1783ea 0x286617288a2942b 0x12ea50dc2ed0915) (w 0xa143444a1d837e 0x122250fc2050412 0xd9c2f64a218612 0x2896174848a9447)))) (q (q (q (w 0x10d2513c785054d 0x157c2ae8a29866a 0x28b60fb85e49457 0x9b2517c1f51205) (w 0x8c2454a31836a 0x6040ee4a338042 0x28de0fa81d8946b 0x18aa51cc2430e81)) (q (w 0x6040eb486790ce 0x28f60c186ec9477 0x1ed23fdc0d30ff5 0xa344414a3f85fe) (w 0xcac47e84b89483 0x12e6260855b0aba 0x12e416086391219 0x141c27d84f90172))) (q (q (w 0x12e6283884f0746 0xcb625a832d0975 0x13242bc835d0e5d 0x1c403185ea91fb) (w 0x29161ae84e09487 0x33c523c07102ad 0x28f651e86749493 0x2652525c5790549)) (q (w 0x148c1da4a4d8aee 0x148c2e34a4f81ba 0x294608e86288b8f 0x1c434e4a538d12) (w 0x17dc10086aa94ab 0x2966189888894af 0x7a40f3804712d5 0x296e1418a0512d7))))) (q (q (q (q (w 0x143a276c38109d9 0x29762b0855d074e 0x111a48ec35d1239 0xbac0154a5f86b6) (w 0x298e26d82ee94c3 0x1a7a532c4610915 0x120a533c6a505b2 0x67c0f34a6988c2)) (q (w 0xe6c1c54a6b834a 0x6940cf81e494db 0xd6c1b386d894df 0x29ce44086a894e3) (w 0x29d631b83e50bf5 0x1a5253bc35d0691 0x10a43104a799102 0x22443684a7b8d1a))) (q (q (w 0x29fe0ca824094fb 0x1572540c8b30c45 0xccc02f4a838a0e 0x43a199c097013e) (w 0x130a3fbc1170fee 0x67c0f54a85866a 0x2a260dc89de950f 0x20ba545c1b90975)) (q (w 0x6e4535482f8612 0x2a3e13082b0951b 0x2a462ae8a850abd 0xe2a549c297055d) (w 0x6640f54a95886e 0x62c4f34a979466 0xdbc1b882d29533 0xcc418383729537)))) (q (q (q (w 0x7c01281ea953b 0x8ec550ca0f153f 0x68c29e4aa3847e 0x2a9e26584e0954b) (w 0xdde1bb82cd06f1 0xde60f580490385 0x2aa60d2819f14d6 0x1122555c2970555)) (q (w 0x15ec1534aad8ac6 0x256e2a8895a955f 0x11c2558c2611555 0xbfc3954ab38a32) (w 0x12642414ab58612 0x2ae6265856e956f 0x2aee24181a903d5 0x4ca55ec5710e61))) (q (q (w 0x1f7c32d4abf809e 0x1a641ed86028fbf 0x2b0e12b85429583 0x2b161ea83db0c1d) (w 0x2b1430d83d70de9 0x1b7c1f2860c958f 0x2b2e12982b09593 0xb441ba4acd83fa)) (q (w 0x2b243754acf859e 0xf5c30a4ac7958e 0x1240f34ad18dde 0x2b560fe82aa95a7) (w 0x8fc11d80b10435 0x8fa56cc18915af 0x39408b4adb8312 0x6ec3b04add8062)))))) (q (q (q (q (q (w 0x2b4e56981ea8ec3 0x1584021833900b9 0x7aa56fc149029e 0x137a570c1a90346) (w 0x2b962bc8ae383f6 0x118a573c26311b5 0x6dc5074ae9831a 0x137a575c2810506)) (q (w 0x25f2416c423105a 0x1d542b74aed8a22 0x1d66268875895df 0x2bc616682d1080d) (w 0x1062233c2c308cd 0x59c45f44198582 0x2b165628ac895e7 0x29fa272c4e50a05))) (q (q (w 0x15dc1a2450381d6 0x29162648a4494ff 0xe12252c54f0949 0xf5c46f43858572) (w 0x2036291880c91bf 0x112249cc5731271 0x145c4024ac98ae6 0x25c628e8970900b)) (q (w 0x21e04380030111 0x226078800501e5 0x12cc25a80510635 0x3ce26884a481e3) (w 0x28ba252c009134d 0x132c51b49a78af2 0x22462678890946f 0x24f204ac1610129)))) (q (q (q (w 0x14544b0493d8992 0x2bd62bc874092c3 0x6000858d00e5 0xbba039c1950bc1) (w 0xd86395846106c2 0x6242c6c37903cd 0x2bde0c081ea8e57 0x8fa57cc48d08e5)) (q (w 0x141c5524afb803e 0x2826504823a95fb 0x6fa57fc8651219 0x2c0625a84b300a2) (w 0x1b42581c19d15ad 0x1082582c5ef06ba 0x123c3874b078702 0x298c2454b098e02))) (q (q (w 0x2c2e057812c94c7 0x17a586c1890475 0x2bc1404b0f8672 0x2c4e073823c9623) (w 0x4b258ac02701dd 0xd7436d4b17800a 0x77c1554b198bee 0x165e2cb85a89637)) (q (w 0x4b22d4c26115a9 0x28165028283009e 0x162258ec1b914b5 0x6442324b1f819a) (w 0x2c8e107827e9643 0x83c44f80250479 0x29741ec850e964b 0xbb424443d99522))))) (q (q (q (q (w 0x7f45554b2788c6 0x14341d0853e9653 0x2cb624e85429657 0xb4a597c20302e1) (w 0x8457d4b31893a 0xc1c182854295f7 0xb8e17183529667 0x3ba59ac1fb1489)) (q (w 0x6540f64b378802 0x2cee057823c9673 0x2cec13e4b3d850a 0x204c2d8427d841a) (w 0x2cfe074823c9677 0x298a5a0c1970475 0x6745554b438322 0x2d1e0fe8a02968b))) (q (q (w 0x2d1a5a4c3d50889 0x5ac1584b478372 0x71c27e4b4b84be 0x2d3612c8ada838f) (w 0x19c25a7c18b03cd 0x1bf25a8c6d50306 0x76a5a9c4d509a2 0x141c29e4b5580c6)) (q (w 0x6d426884a696af 0xc4c36844a78a9e 0x1fa62a587e896b3 0x9fa5adc3131119) (w 0xa5c2ae4b5d852e 0x6040d981e68abb 0x19cc28e882296bf 0x1a4a5b0c6e90c1a)))) (q (q (q (w 0x1c025b1c54b0a8e 0x33c3064b658a42 0x148423a4b6781ba 0x147411744758306) (w 0x6d433d4b698412 0x15cc2b74b6b8cd2 0x175c214877696db 0x2dc608f862096df)) (q (w 0x2dce30180d10d15 0x2d9c30080d10ce5 0x19ec16b867096cf 0x2dde031897296eb) (w 0xf6c3a84b798c42 0x13440da871e96f7 0x2c006813296fb 0x2e0606e823096ff))) (q (q (w 0x7b25c1c11d11fd 0x9141514b85833a 0x2e260c7823e970f 0x2e2e07080e5001d) (w 0x76a49dc4991275 0x2e3e26b8b8d80e2 0x18b25c8c4d50add 0x18c0ab4b9392e6)) (q (w 0x21261c08848972b 0x2e5e28e85230dd1 0x2e6641e87110d51 0x2e6e2bc85750e19) (w 0x2e7604e81a70131 0x5b45cfc201055d 0x2e8e1298ad49743 0xd225d2c20f09f9))))))) (q (q (q (q (q (q (w 0x1b9a5d3c2d909a6 0x14cc0bf85b30922 0x109c212855f0a02 0x1acc2ba82430846) (w 0xa2c22286430dc2 0x1b7c1518575050e 0x90c12580f7158a 0x92e09388750aea)) (q (w 0x7aa248cb6702a5 0x15ec41845338316 0x552562c6df0b67 0x2eae0938ba980c6) (w 0x15ba5d6c0610e9d 0xd7c0be47c78f8e 0x6cc4af84b482fb 0x7ac03c875c975f))) (q (q (w 0x23641c54bb195a6 0x2ece2718ad691b3 0x1d9a47cc19911f1 0x4c0c34bb58352) (w 0xa02009c1d703b2 0x136c16941878252 0x160c2cf8012976f 0x167e1218af48027)) (q (w 0x14845cb84610dc5 0x144423086e89773 0x7a25ddc6eb0e96 0x1d43e74bbd8376) (w 0x28ce5198a628f9f 0x1172553c48d154d 0x100429f4bbf8102 0x2ade0c68ab69783)))) (q (q (q (w 0x10e43e34bc388c2 0x2f1e18a84b6978b 0x24be27f892f0715 0x5541388061139d) (w 0x2f263b1860c939f 0x280a46ac15d11a9 0x224c2f6437986f2 0x2a3e0b28a8e9797)) (q (w 0xaac46a824316c1 0x1a2c33986e90412 0x2f360fe88d496c3 0x1ce25e7c1b304e1) (w 0x212c1554bd18302 0x2f4e5b387249097 0x131c3728a690dc5 0x6a40ce86e7098a))) (q (q (w 0x273e2b589ce97ab 0x1a7c15281fb0dcd 0x7ac1a8848a97af 0x1b8c0c6846117b3) (w 0x131426386cf0dca 0x16ca5edc6e70992 0xcd444e4bdd83de 0x141c29f8a830abe)) (q (w 0x2f7415382430f0a 0x1a7c2bd86b503de 0x25464a886e497bb 0x1b7a5eacbd517b5) (w 0x2f6e1b3835d0efa 0x2d5c2f687ab17ad 0x6a40d281ff0dce 0x2f7436f4bd7850e))))) (q (q (q (q (w 0x2f6c26f4bdd885e 0x157c2838a2697b7 0x2f7434f857903de 0x1ff25ebcbd70dce) (w 0x2f7634f857911e6 0x22740d184c10b19 0x1636132884f16ae 0x1ad45ee85550ffa)) (q (w 0x2f5c3738579050e 0xc8c1c247fd8d3e 0x223422284470722 0x49c4948207083a) (w 0x10bc17b86df0aa2 0x15e43fe8423133e 0x1ad437082870dce 0x1a7c27186730d16))) (q (q (w 0x63423084da840f 0x1304169852d0dc6 0x1d5428589510d6a 0x158428085070dd6) (w 0x1e142af868b0dce 0x1b9c2bc855f0a0e 0x2a0c57742f78d3e 0x2bba191c69f0af2)) (q (w 0x154419185530b1a 0x81c373857905ee 0x1a2c35a8bd517ae 0x292c37342078d3e) (w 0x81c315869f051a 0xa7217bc1ef0d16 0x15d42b74323840e 0x15442838aee870b)))) (q (q (q (w 0x141c4a443918abe 0x15442b7875512b6 0x15e44e783910846 0x47417b83230dce) (w 0x1a2c103862b051a 0x1c9434542078d3e 0x1b9a103c20716ce 0xbde0c686e3098e)) (q (w 0x120a191c579054d 0xd9c57243918352 0x1ff626686e28b1b 0x81410482070dd1) (w 0x24a2103c6730d16 0xfc13949498aa2 0x55406a80d90afa 0x160c093855102a6))) (q (q (w 0xa2432186e10d66 0x1a7c33989490516 0x157a01fc68b040e 0x2f345e942078a0e) (w 0x111a4adc03f0d16 0x15c429649cf9446 0x14c3734a238a02 0x59c2f680538852)) (q (w 0x292e2b9825f0562 0x292c572cb830c19 0x7f4339895b0c56 0x1bac36f868b007e) (w 0x292e5a58ae492b7 0x2d2e339829b0c56 0x49c5a58ba11795 0x7f44ad84390d9e)))))) (q (q (q (q (q (w 0x14a4adc03f0d16 0x27f2029c6df0aee 0x14c2b785ed05ee 0x1b7c2bb843d0aa2) (w 0x12645ab40538d16 0x14845cb86e305ef 0x18ac130805313fb 0x7f437386730536)) (q (w 0x18aa029c03f12b6 0x98c248811d16c2 0x7f402982ab040e 0x2d2e01f895b0d16) (w 0x2a3c3158a4b0ce5 0xfc4ad81fd1696 0x8044e74a4b8d16 0x1b7c37385770846))) (q (q (w 0xaac1318bd2939f 0x256c34589cf00a6 0x1512029ca4b007e 0xff42ab8261093a) (w 0x2b92131c6b50ef6 0x10bc315826315ce 0xfc339868b00a6 0x2e4201fca4b12b6)) (q (w 0x8a413640538a42 0x135c3be41d783ae 0x82413642298cb2 0x15165cb856e84c7) (w 0x154426a852113f1 0x1df6339869f0dbe 0x14844adc9f90dbd 0x1df434549cf89aa)))) (q (q (q (w 0x1b9a3bec03f0cb2 0xfc32c8a4b8996 0x15ec572c56f151f 0x1a7c3aa85510dbe) (w 0x7d43734b4b8d16 0x2ee437281b503ae 0x12e20ebc2050f4a 0x1b925b0c6731772)) (q (w 0x15bc0eb8b611462 0x15ec54781d78ce6 0x1a2c01f86590dbe 0x2e5c525856e9463) (w 0x19643398a311707 0x28c636f857b007e 0x1ba45dcc4610971 0x28c42a7854b0dca))) (q (q (w 0x1a2c3be86e31696 0x3cc372477d8d3e 0x10c4486845908c2 0x141c5418207097a) (w 0x273c5c180f38dc6 0x18ac14386df0af6 0x1df45a58551051a 0x1964339868b0d3e)) (q (w 0x1d54572477d807e 0x154436f86eb0ae6 0x26c433949cf8d16 0x26c637385770996) (w 0x1b8c170c49905c1 0x141c1704a318a0e 0xb4443285d295cb 0x26c45184865859e))))) (q (q (q (q (w 0xfc32c86df0efa 0x132c3398545139e 0x1b9c2bb803f0cb2 0x1a42c345458dbe) (w 0x2be45ab458780da 0x1164371818304c2 0x1b9437484b91772 0x15142b4854f0a96)) (q (w 0x1a2c4e786e70996 0x1df401f86590ce6 0x1df605c82148a8b 0x26c65418a85040d) (w 0x273e230850b176d 0x1bac2b785710dcd 0x18aa518ca8f0eaa 0xa1c1468207085e))) (q (q (w 0x15e437341d783ae 0x75e34f81d7150b 0x75c5cb8a850add 0x1964339868b0452) (w 0x1a7c5188545007e 0x1264231890c807f 0xff41fb88cb0982 0x9843c88b571086)) (q (w 0x28c42a286b50a0e 0x1fa433941d7807e 0x2b9c2484229824e 0x1ba40938229050e) (w 0x1a2c518803f03ae 0xfe34585510a8a 0xf9a0ebc57b0545 0xa92114c5990b7e)))) (q (q (q (w 0x32439244918af6 0x1a2c26386e31426 0x2b4c5504a31807e 0x2a3e0cb8a130476) (w 0x624550cad31545 0x2be62bd880695cf 0x8f25a5c25b007d 0x1f5c2b74b83931a)) (q (w 0x92c12c860c976f 0x1a2a125c03f0d16 0x2f2e2bd874b0e62 0x1ba2125c24b0dd5) (w 0x37c3b84bd58a22 0x19762bd865c97af 0x2f76262868b0a9e 0x27e2125c24b0d3d))) (q (q (w 0x152c4ad4bdf8aa2 0x2ed42308bbb0dd2 0x1ad45188bcb151e 0xfc32c86df0d16) (w 0x2ed65ee86de92b7 0x17b415385290ff1 0x2a3c0f7895103fe 0x1bac2bd868b0d6a)) (q (w 0x2ed401f86e5098a 0x1a7c125895b0dca 0x92e32c86e70dbe 0x27e2403c80703cd) (w 0x6a45ab49519462 0x1f5c2a5895092b7 0x1b8c345895b0dd2 0x81c184899e92a3)))))))) (q (q (q (q (q (q (q (w 0x7aa518c79116ae 0x6245514bb58312 0x2a8e5da86b51026 0x2eee2838aa51541) (w 0x1ad44a88aa308ca 0x2b5a4a8cb4b007e 0x2d2c4a881971786 0x1ba24a8c03f0dbe)) (q (w 0x1a2c4ad8aa393ba 0x1b8a5e5c6e3098a 0x1ad45e58bbb176e 0x1314345854f007e) (w 0xf343fc85ec976f 0x2a3c56b879103fe 0x1b945a58bb7032e 0x1964373824b12a2))) (q (q (w 0x1b7c2bd803f0d6a 0x6b4477424b8d3e 0x25463a086e691df 0x219e35a899f10cd) (w 0x2f7a562c1f51589 0x1b9c34584cb0e96 0x2d2e125869f0dbe 0x157c4e7c4c1139d)) (q (w 0xa34315899f0ac2 0x64426d82a5050e 0x7d42bd868b0d6a 0x136e373803f08c2) (w 0x2d2c26d8aed0dd1 0x15ec34586e70996 0x1bac125869f0dbe 0x153c32e86de89b7)))) (q (q (q (w 0x197637284d10d16 0x4a463c8c70ac1 0xa2c0fa81b509a2 0x15ec23789d70512) (w 0x1a2c01f82210dce 0x1b9432e86e10c86 0x92c36f869f09b6 0x136e48a85608027)) (q (w 0x3cc321c46711e1 0x256a079c28d0c56 0x2b14373465d84b6 0x2a8a370c24b0d3e) (w 0x1244146862b1462 0x15ec34586b504b6 0x132c371803f0dbe 0x122248ac6e703ea))) (q (q (w 0x6444ac8ac585fe 0xfc2b08867092e 0x2b1420348678d16 0x150c286889d0322) (w 0x2b1612d86b50a7a 0x125c169899f1069 0x18ac43384c1158a 0x1a2c35a82a5051a)) (q (w 0x20d636f857b007e 0x2452433c1f50921 0x1b9c0fa86e1106a 0x1b86125869f0026) (w 0x243241ac1f50b65 0x118c551850710ca 0x1b9c26586b50dc6 0x11bc079886690cb))))) (q (q (q (q (w 0xfc373883510ca 0x1b8434586df0af6 0x4e34f824b0026 0x97424b84030a85) (w 0x92e038874e81e7 0x20aa370c74b0f8d 0x17b432c86e1032e 0x1d3c449806100e2)) (q (w 0x1a2c2a886cf007e 0x49c34f86eb0aea 0x1b8600984390d16 0x2eea3e3c9d50cb1) (w 0x197635a865d04b6 0x20d637187d71789 0x65c01f825b15ad 0x154401f865d106a))) (q (q (w 0x2a1437080130d16 0x49c36787c70d3e 0x4e009868b0872 0x1bf2033c06703b1) (w 0xa8a32ec74d0fa2 0x133c36d46e1848e 0x146c387474d8e0e 0x7cc40a47c78a2a)) (q (w 0x20d603189428fa3 0x219600381951541 0x1a02405c1b71015 0x2a1631b8915925a) (w 0x2632551c20f1705 0x2d4c0ed4ac58236 0x6440de81f300c6 0x8ec3bb87970302)))) (q (q (q (w 0xa1412c88d10fb6 0xad415c83b88f2f 0x19740dc871a95db 0x2ede0168b4b9396) (w 0xebe22283af02a5 0x173a149c5970525 0x147c28d8701127e 0x2eee03f88288b2f)) (q (w 0x19f25e2c83b0549 0x146c33f4bcb94fe 0x29fc3824bdd8a46 0x1c8616c872097c3) (w 0x250a443c523110d 0x7fc54c4be380e2 0x2f9608f83ae9533 0x18b25f3c08103d9))) (q (q (w 0x132c3784be9925a 0x146c5f6c56f17d7 0x1dda5f7c20f0de6 0x1e5c11e812b01c6) (w 0x47c2ef47978fb6 0x2fce4a1867097e3 0x177a5fac92d0c65 0x2fde496894300c6)) (q (w 0x2fe622283d50bf1 0x2fee26784c50db1 0x29c42f583590be9 0x2ff60d1823e94e3) (w 0x19d25ffc8b10c6d 0x250c5db4c0197d2 0x6cc03181f303b2 0x300e24c8488976f)))))) (q (q (q (q (q (w 0x301606e8247045d 0x5160a2813d0501 0x301e291851f0cf1 0x101a604c24510d1) (w 0x14fc29e83a10612 0x303624c871a9817 0x303e3388a4d0cf9 0x1802608c3ad0879)) (q (w 0x18124e1c8091386 0x2d9a404c8091082 0x7fc5da4841875a 0x62447581ea9827) (w 0x4f41038218982b 0x178a60bc2990252 0x545a58bb7123e 0x60c41d8b549697))) (q (q (w 0x1e44380867f0bee 0x15ac2a482651396 0x1725a5c0151696 0x2fc0e0814d0982) (w 0x81c2b082190012 0x2d2e5a58282976f 0x30661e6829902b6 0x86448b80b10229)) (q (w 0x99442787910a1a 0x20d42f34c1b806a 0x306460fc66b183b 0x306600a815b182e) (w 0xf3460c8c1b02e9 0x19fc5dc867a9833 0x305c1bf85fe9843 0xa645a54c238236)))) (q (q (q (w 0x3096283890c9697 0x267c161800d0432 0x100c1fd843b176e 0xa640ad82831696) (w 0x81c5148a829697 0x70426088c69453 0x34004889d118f 0x306c1fd8a290432)) (q (w 0x13045e34c278506 0xb0c231889d178f 0x141c5ab890d0932 0x247a614c3fb0876) (w 0x18d431985490996 0x30a422284290cc2 0x309c13a8c1b021a 0x30646118b4b02ea))) (q (q (w 0x56c60e4b4b802a 0x307649686229833 0x2d2c60cc66b1832 0x20d42f74b4b802a) (w 0x19d45f4867502b6 0x2d2e00a8b4b1847 0xb4c08a80070efd 0x10ec2a1849d035e)) (q (w 0x20c1a94c2784ca 0x22741bd8007057a 0x13042578c270806 0x157c09c850d0382) (w 0xa0413f87950ac2 0x20e14c815b028a 0x12be01a82650229 0x4b40578c278152))))) (q (q (q (q (w 0xf34615c2810f2a 0x15242a68706985b 0x1c6c25a856f185f 0x213c4e5855508ca) (w 0xafc2d64c3184f2 0x31408a45ad8966 0x704001800901ea 0x1554232849d0b5a)) (q (w 0x213c4e585430a1a 0x30c4142803504ca 0xf3421d8c2d132e 0x30ce2a48ab8985b) (w 0x2f7261acc1d0cd5 0x30b61e68c2d132e 0x2274463837f0ce9 0x3408d827f1856))) (q (q (w 0x231e1408795025a 0x112416983550675 0x7040058051008a 0x1554232849d0b5a) (w 0x272c2a1850d0aae 0x30c41428265109e 0x272c45c4c2b932e 0x265c61586f30a92)) (q (w 0x20c0ba8c2d118e 0x23ec23148c79696 0x2d5c1618499113a 0x30cc31948fb8f4a) (w 0x5447d89810c6a 0x300408680151832 0x20c0ba8c2d118e 0x148c3a448c79696)))) (q (q (q (w 0x20c0ba8c2d118e 0x2d4c2b747499696 0x30bc45b85ce918f 0x2d2e2b788fb8a92) (w 0xa643ed88d1181a 0x300612e8543041e 0x2fbe379854917dd 0x25a40c788fb1171)) (q (w 0x1f6c6008105047e 0x3006107829904ba 0x165c38088b70c85 0x9743ed851f0a36) (w 0xa64600820f0b2f 0x4143c946438e92 0x190c3c9c23d0476 0x12da321c74904ba))) (q (q (w 0x2c4714c01940a 0x152461785cf0b5a 0x127460684650ade 0x83c3ed88d112b2) (w 0xf3429f850d0a86 0x13b431a4c1984ba 0x30ae61784450852 0xb4c005864f0b9d)) (q (w 0x119406485ad0982 0x2564257849d1856 0x83c10287db11a2 0x143448b85010a86) (w 0x1112257c25d0a7e 0x130444e800b16de 0x2a942808c2b0b5a 0x1f6c4b4818f08ca))))))) (q (q (q (q (q (q (w 0xfec201820f040a 0x41412e823f095e 0x5460c8bef095e 0x1d24107864302ea) (w 0x18d42148be4895f 0x190c257851b0de6 0x9743c98749041e 0x15dc35444af8e92)) (q (w 0x1bc23a4c57b0c87 0x1d243508b6f8af2 0x2082257c4af17df 0x2704141482189aa) (w 0x292c03181f3182e 0x12f42bf4c2b8532 0x1b8c079899f0ac2 0x1ba42a4856f0fae))) (q (q (w 0x292c14c8c2b041e 0x540ad85ed03e6 0x12da2bfc57b0d6a 0x28a4260831504ea) (w 0x1b943c883fb113a 0x1ad42a4854d0dd2 0x27f42b743158876 0x10ec3398a4b062a)) (q (w 0xc540868c1a862b 0x43621d86df0af6 0x1b8c214871712b1 0x292c374895d0fae) (w 0x10ec107857b0c56 0x542bf8175021a 0x10ec25786df0d3e 0x13f40e389f2821b)))) (q (q (q (w 0x2e5c5b085070f22 0x1e4218ac43b0ce6 0xc544ae86e90e2e 0x10ec21480151496) (w 0x1b7c041862b04ca 0x9743c940838876 0x1a7c2bd810d0106 0x20e21d84af0dbe)) (q (w 0x17e2086c4cb0cf9 0x19f218acc05106a 0x178c257c7890ff2 0x81400a843b062a) (w 0x56c00a8c1f0ea6 0x24b431b457f8106 0x1c5e3a98205180a 0x1c5c3c9c7890bfd))) (q (q (w 0x19aa38bc7af0876 0x1c5c61a49fd925a 0x1c322bfc0830afe 0x1c3c2a4856f0996) (w 0x166415c80188e2f 0x11ac2e485cb0b36 0x157c280852b0926 0x108c213842506ca)) (q (w 0x13542fa84451232 0x23ea00cc3d50996 0x641b2c56f11a2 0xa643e380150e2e) (w 0x172626586a88927 0x1aac2a48b618ade 0x540ad84930f8e 0x307e18c84b68927))))) (q (q (q (q (w 0xf54615c8b30c65 0x30ce2658c318e1a 0x18d261bc95d0e1d 0xf544ae8c399166) (w 0x30ee10787c7186e 0x83424980151866 0x20c3d7857f041e 0xf543fc4493867a)) (q (w 0x91c17588048aff 0x19f438685d101ba 0x201626585c90e36 0x12f42fc858d0e19) (w 0x17dc3fc870a8b1b 0x178c1b3867c9867 0x16341ea88150892 0x179c2bf86a88b1b))) (q (q (w 0x20142c6857f8d5a 0x4a40e084ad1732 0x1584140827f0f2a 0x540ad81450532) (w 0x20165fa867c8b1b 0x201461ec2470e81 0x5454283d50bfe 0x20c3d7858d186a)) (q (w 0x644231458d8926 0x2a160de8c1e8bff 0xf5400c88791865 0x24bc2bf87c70e2e) (w 0x158409481c1095a 0xa64140827f0f2a 0x15fe00a815b028a 0x15ba38bc8950e11)))) (q (q (q (w 0x7d44184c1f875e 0x175c3198795186b 0x32407180df1162 0xc9a2ebc015064e) (w 0x175c31188b10192 0xcf4249858d0afe 0x124e04187af0876 0x2fb22bfc54d0ddd)) (q (w 0x5410786f30a92 0x163412c87968b1b 0x21e22c6c15b0bde 0x5410786f317d6) (w 0x1e5c4c683268f2f 0x1bd4611858d0f9a 0x10ec24986a10f1a 0x124e04187af002a))) (q (q (w 0x1a7c3cbc78512a1 0x5404187af0926 0x23443b849518876 0x83c14087950252) (w 0xa6452588790dd2 0x1ebc24986eb02ea 0x254421d80150106 0x30fe21d8a4a9847)) (q (w 0x18ac4c6c11f1319 0x83c193843b02b6 0x308c61f88790dd2 0x1ebc24986eb12a2) (w 0x20e21d80150106 0x19f2249cbb70501 0x7d446e495197c6 0x2ede041843c91bb)))))) (q (q (q (q (q (w 0x130444e4be3875a 0x126448684630586 0x9944278b5707f6 0x132c36c4c238a0e) (w 0x29c42234c4189ae 0x31162a686d69887 0x19a623c8950d4d 0x25742fb406783e6)) (q (w 0x1b743e885ea9893 0x17e412385e29897 0x313e1bf867c989b 0x2e2612e80e31711) (w 0x2572628c7a30add 0x6f41ec4c538a36 0x240436d4c558506 0x2e640ec4c578ce2))) (q (q (w 0x316e038897298b3 0x188a62ec3a9122d 0x318652a8c5f92e6 0x18ca631c0470259) (w 0xbc41e54c65823e 0x31a63e689d498cf 0x312c34e4c6b8da2 0x20b46214c4b8ce2)) (q (w 0x7cc6208a710db2 0xa6400a869d0bd6 0x15242058504905b 0x16bc23486f90a3a) (w 0xf9c2e085bf058a 0xadc192839505f2 0xd6c1a383490892 0x124c141439589ae)))) (q (q (q (w 0x6cc62c43e78532 0x108c1f38c1704fe 0xa6441684d71886 0x5404181751486) (w 0x237440a870c87cf 0x102e25e84d703e6 0x17e412387410be9 0x108c2b0840b08d3)) (q (w 0x135c46e867c8817 0x108c2b0840b097a 0x103e207856e8817 0x102c2f3879f06b6) (w 0xa646258c4309ae 0x102e00a81751486 0x102a249c7d10dd5 0xf9e3a4808307ce))) (q (q (w 0x1bc459a848d1391 0xfd45b785ef0da2 0xf9c36f86a10106 0x1f4437a440b97c6) (w 0x19d42f7840b0f5e 0xf9e00a83e70d42 0xa941a2813702a9 0x315a09bc1f500e2)) (q (w 0x1e421a2c6db0a92 0x31041a2840b84ca 0x384613434587ea 0x306c3ca8281025a) (w 0x31944ea450587ea 0x16fe28e895c8b5f 0x1aaa2e0c67d0e16 0x17044eb866b0b7e))))) (q (q (q (q (w 0x135c2828287132e 0x56c21e83f5068a 0xd160ad8c6b0e92 0x1b7412387410db1) (w 0x14163d786710d3a 0x1d0412381370c6d 0x16fe4b9861e826f 0x542d78071026e)) (q (w 0x4de00a87af18c2 0x170603889730c6d 0xd14282813718d1 0x20c00a83e702b6) (w 0x1da40738bfc868b 0x10f2282c25d07cf 0xd1412e808307ce 0x215c0d98a3487cf))) (q (q (w 0x83c58947d19646 0xa9c43c82430db6 0x1b742f581f31882 0x1094114482d802a) (w 0x111c22482f9064a 0x17e41ad8349068e 0x135c36586fb0dea 0xbe607387d08453)) (q (w 0xb3c014819105e1 0x16ac40f850f0796 0x9640738b13047e 0xbe462184230abe) (w 0xa6441684d71486 0x14443794325802a 0x8a4192858d05f2 0x3dc14c882d09ae)))) (q (q (q (w 0x5d41f387af068a 0x540418bb71486 0x21e4355422997c6 0x1f043568327041e) (w 0xf9c3d780830452 0x8a61a28bb701ce 0x1b6c192c20f064d 0x1b7462088790b1b)) (q (w 0x522d5c0e7002a 0x39c19245c18b82 0x135c43c86348fa3 0x20b63e8807112e6) (w 0x20c2d580150b82 0xd145db83e70f5e 0x150a041c22902b6 0x307a114c265181a))) (q (q (w 0x17921a2c1270aa2 0x21bc03180dd0e4a 0x1d3c4a1866887cf 0x17921f3c01507ce) (w 0xf9c00945ab8e62 0x19f22e0c08307cf 0x272634a886f8e8a 0x24b43104a358996)) (q (w 0x187a59ac6691627 0xd142a88429123e 0x542bd8a35166a 0x2ede3a2868c946b) (w 0x28d60098a350cea 0x170604185c102b6 0x55208ec11d02a9 0x1d143354be383a6)))))))))) (q (q (q (w 0x20c2e080130d06 0x305e26586948b83 0x1e445ab810517f9 0x305c2b785490d2e) (w 0x258c4864c2784ba 0x1e445ab810507f6 0x146c34886970a0e 0x9740098c270a3e)) (q (w 0x258e04180150b82 0xa9c147829104a1 0x2eac2fa4251854a 0x17da613c0150996) (w 0xa941438207130e 0xd14211883b0aa2 0x25f2625c01500c6 0xb0c486497d8a36))) (w 0x1e442838a3107f6 0x309c625874e98af 0x312e4b180830026 0x62cc28d0c65)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1582191371073917348503010435743750),(9,117660630597718),(10,1425454),(12,255916268624917899434498142320470513950767),(22,119309226336310),(31,117660227911766),(41,576527829425381423),(51,4058639516323945988113),(57,73146875099735434166681735),(65,8265006138966349717657),(67,113261375783055),(68,117659959230615),(74,66498631687124958158471313),(83,65289816507427531120648328),(120,1062978719843991756),(121,1121523314298642585),(127,8966176081197418266670),(129,495449290626908177),(134,100063007653935),(142,3959660558),(151,12483526811),(152,1117005969500332110),(155,5030592241109978195130580254597199),(162,995398333932773533),(168,1946337294),(190,18943791114693778954520362599643152450),(191,1819509228529090594),(194,1324114368627269638),(195,846779546229514387),(227,73753441168057331587858579),(235,53330676514872),(248,122105197422654854925770786),(252,123616834470152191827386402),(259,136905506914492),(261,11289920815357093109778),(276,1121515066149249135),(293,5302083631),(296,2596445565102386115847306002800664),(305,4501523500931586908202),(318,6936818046012461760659),(329,30225396254380090575831068),(340,1094498417932353582),(345,80273610948675),(354,14794739153262386675778),(363,495454788252196878),(365,103366643826710),(366,12027736546106405347334),(367,12027736550504451858438),(368,136905574113473),(369,7674777890850203615367),(375,963883583378350214),(376,1035941177416278150),(377,569515289851756770775348134022),(378,1035945575865442438),(379,136905507004600),(380,4929157904730662054951379100098574),(390,67625804259353),(394,614061785168878193301109751855),(397,113263389532298),(398,128656552321162),(399,128656686538890),(401,62126769504304),(402,1094477526070403222),(403,100617260572822),(406,129207784546474),(409,53198639723788536736989320),(416,8633923006042299809963),(418,4722861932161144643643),(432,73450914556265487358607560),(434,40212960428544080511326227914464084078),(443,123159329751184),(444,8634116660276386717862),(447,5838921754),(449,1013429226861772953),(450,549505682912428097),(453,117661972979858),(454,133055135768722),(455,133055269986450),(456,127008761061542),(458,2698564413534456481407249591413418719369633806),(465,133605831155925),(471,4722902464557790978074),(488,100615380738099),(492,136355684106428),(494,1121502422705299632),(496,47834057613329),(499,7896071256942939848848),(501,8966176068551893532811),(517,136905506881689),(519,38689980154716620715581454),(524,116009685147786),(525,576525631073411131),(544,133605831139541),(545,1237006),(558,8633913992245169733770),(559,544999333096251417),(561,15705358563),(562,16242229475),(563,16242262243),(564,74958714054896727305347088),(570,4058752127206894788655),(584,53330676514864),(585,614082941739651827186230747153),(586,1621361843598311496),(593,8375371313497647243346),(594,8929066404873044705419),(595,486447588594638895),(599,74961665921322413036322833),(604,1121529913650462902),(607,495439944778072081),(621,1062952874743177296),(626,1819521877275213875),(630,4501537042520552955954),(641,968374537145409671),(642,136903627563161),(662,38690090871222506590363704),(665,96768768458887),(674,1008923976758902870),(686,134156257861819),(702,14351864145614343323654),(703,128657893843040),(704,14499438098204019736582),(705,1747451634491162658),(706,282280554242613596177798807570),(707,14942159963120948363279),(708,15089733908562725388294),(709,1842027226665943074),(710,62266579616679824385261646),(713,3318037),(714,1769969632628015138),(715,5050919211114693488032109070049367),(716,14499591248083033849922),(717,3187015),(718,846779546028261515),(719,101712409403439),(721,3186995),(722,14315123807345938333762),(723,74957828291419568188260376),(724,136902151209135),(725,6862837384142958477328),(726,8707921672962383143112),(727,85769423806511),(728,1058448728514674830),(729,103910358917168),(730,1013429226123526328),(731,15052993570294320398402),(732,124804368777350),(734,127005875183766),(735,100066027552782),(736,67707741969673977163161753),(737,1035908187906162790),(738,136905574113463),(739,436896998114123801),(740,105560565874735),(742,828762948495417479),(743,1089951383434608754),(744,80273610948720),(745,9187532511980132303042),(746,752161614132011022),(747,463044889616804194444953780289),(748,1116972981198831736),(749,1053922586415644778),(752,8929061901822569136274),(756,657604719695413264),(767,128658095661223),(782,1269774),(796,1121515618656944322),(801,105561774104640),(807,63227824889878),(814,15705358447),(815,73449401725068866288173190),(816,6973711533054597242934),(819,128655075270710),(880,576527277119471671),(904,864786795631353905),(905,508960089509019718),(906,126457662546031),(907,9150638973249540505710),(908,70126220951343373106135234),(909,15436464239),(910,11677851751),(911,495422350444281873),(912,292187098531859826960205537327),(913,9150621011629736509529),(914,483350),(915,136351925075990),(916,1117015863091658841),(917,1053944579668443311),(918,977399330331181209),(919,38689795687281930933903377),(920,70376663924795),(921,100617260687510),(922,12282380438),(923,576527830633816167),(924,544971292731129894),(925,15839617219),(926,129757137608891),(927,136905506873557),(928,576522879072927791),(929,85769423954013),(930,5838954551),(931,828762948696744083),(932,12885958753),(933,136354878636151),(934,1089999766509469807),(935,483342),(936,63227824889881),(937,136351656632407),(938,136353804632183),(939,136354878374007),(940,481917598943272974),(941,576527279267176528),(942,8965991420966902775942),(943,38690090871220856651710520),(944,1062978716488294539),(945,3691192334),(946,725165861937872960),(947,1044962122311065775),(948,1121523864993988761),(949,136905506832562),(950,103914385440826),(951,102816283861146),(952,963850593868234838),(953,1008910230916694074),(954,864771402066083904),(955,1008886590141939808),(956,837749804301860922),(957,123709890822338),(958,116010960470195),(959,963870386218524806),(960,963875885588340800),(961,819735405792378934),(962,9150548936445525671993),(963,1040432131183337622),(964,9150593984536427307062),(965,9150593972441799458873),(966,1117015867252465760),(967,1117010367815278650),(968,136905506881720),(969,614085967227473240034116378678),(970,103366643826827),(971,614082944101267448821977718831),(972,1058448728581857446),(973,1062978718233223343),(974,1117025761380720704),(975,1116998272918937664),(976,1117015865104982112),(977,1089988770453708864),(978,136905506963634),(979,1094504467595583658),(980,136905507012824),(981,136352327802993),(982,16644833409),(983,136354475802753),(984,136903694680241),(985,1121520015226888345),(986,1035945575462789254),(987,15704998011),(988,15436636271),(989,1044962120432017583),(990,1040432130981970062),(991,8929061886975671803965),(992,927847088032440384),(993,15503745190),(994,783706608773414958),(995,136355683164247),(996,927821796849270862),(997,8634085096041432768608),(998,123155772080155),(999,842269899086766219),(1000,1094492919501873305),(1001,106114617491598),(1002,106115154436238),(1003,133055269232743),(1004,1035930179346415643),(1005,842274297670213779),(1006,15704899695),(1007,9150593984535890436142),(1008,1053965469784858720),(1009,123159598211216),(1010,106115490062496),(1011,38690090871222504845148185),(1012,517946946456313882),(1013,38690090848701209583083600),(1014,38690090871222505516236825),(1015,4353949547791886106646),(1016,770176012574310414),(1017,2028448957264014187361744988487686),(1018,797197610338533390),(1019,55616491363022193669849224),(1020,62128917250065),(1021,4464643538426188316697),(1022,1035945569489346646),(1023,97315369525308),(1024,806209208243904534),(1025,103912439291960),(1026,100066028027991),(1027,6457126129003051622456),(1028,1116998270905163831),(1029,846779546028187787),(1030,4722911482202070376473),(1031,4058747597217444741134),(1032,129207784136843),(1033,129207784038539),(1034,576527277119430704),(1035,96216797241383),(1036,1058448728581857422),(1037,644075223075119146),(1038,8744333213820420489264),(1039,136355885498585),(1040,463901001410535438),(1041,531455546046693401),(1042,545000429789265945),(1043,1008885487811026959),(1044,11745443982),(1045,96218408689806),(1046,4361181109673914194012873274548271),(1047,977391632407462054),(1048,103912439291952),(1049,134155184119995),(1050,47832447180817),(1051,8744553898448700424272),(1052,905332938857906342),(1053,95667175825457),(1054,79169199677487),(1055,9039481123398356893752),(1056,100065759387671),(1057,1121520016837673154),(1058,35667370430758769427669039),(1059,70424282919606135317520431),(1060,36876591452328369815248951),(1061,58337607564875981765623830),(1062,38690090848701209583083568),(1063,16712106200),(1064,6530723924975274491984),(1065,684627416971264024),(1066,12953551008),(1067,1094477526070509718),(1068,529881862313108488206638432270),(1069,1094477526070542490),(1070,15839469781),(1071,963856087936098331),(1072,977398780709625990),(1073,133603213631638),(1074,828762948562706567),(1075,508960088569380911),(1076,67624327675960),(1077,553996086655246361),(1078,136905573982409),(1079,100063075033147),(1080,8154384215269987958920),(1081,1269782),(1082,5838684185),(1083,1094498968359362743),(1084,70376865292398),(1085,127007620407462),(1086,1099011915513651410),(1087,47832715468825),(1088,4464621029226963206169),(1089,66524816048184),(1090,549504033309442113),(1091,47832514355250),(1092,508960089509019662),(1093,869298094524833945),(1094,6174621755),(1095,58830046748701),(1096,549497984988602410),(1097,5301813265),(1098,70376663924843),(1099,576527830432210991),(1100,576527830633791591),(1101,1099011914909311159),(1102,1121515617918664857),(1103,1094477526137757862),(1104,1121523865061171353),(1105,15503999174),(1106,50582501416989),(1107,4353868498392762998809),(1108,1062978718233125003),(1109,102816283967515),(1110,136905574031573),(1111,5301780497),(1112,237590),(1113,70375254458397),(1114,14362984545),(1115,1058449279075721355),(1116,1035923580397764726),(1117,55011733179191314420039734),(1118,127008022913177),(1119,106113610752145),(1120,106115221422225),(1121,576527829895536727),(1122,73450914385104509913620614),(1123,8634112124787297796143),(1124,106115221397657),(1125,1099008066551611586),(1126,869297544769020057),(1127,100616455266454),(1128,12282175623),(1129,106115422724249),(1130,106114684526745),(1131,4464643520833666621462),(1132,117661972979895),(1133,1013416031648415897),(1134,316946806270231601955834699823),(1135,531478088182710297),(1136,1089974476467519658),(1137,1067482318531788994),(1138,67076383981627),(1139,842273746773524627),(1140,950360688727310483),(1141,100617193570454),(1142,136904701657304),(1143,127008761127095),(1144,136904701657271),(1145,136905507045596),(1146,1094503917571088582),(1147,70126220951341723301773506),(1148,1040455772629491847),(1149,73146948904716231641186427),(1150,508963937799643153),(1151,3691200537),(1152,576527830231138359),(1153,576496490122706969),(1154,94018714427538),(1155,8302025743848535466129),(1156,616563962999745065610640253010),(1157,544999334170386520),(1158,1099011914909532372),(1159,133606502310101),(1160,101167352135815),(1161,181855382048789458900420213348846143520070603411497105),(1162,1116992771199787037),(1163,116560246309013),(1164,53332220182593),(1165,53332488683585),(1166,38689795678274733222780945),(1167,576527829895405623),(1168,6936818042713121456274),(1169,6936818042712114741386),(1170,8633918497494601515146),(1171,6604483882421463040082),(1172,67074236309554),(1173,74962330098708305973674178),(1174,5838921757),(1175,1094498968627724434),(1176,70376663900239),(1177,4353949547791953354777),(1178,1121531011081502914),(1179,576527830633791575),(1180,544988885588344857),(1181,136904701575361),(1182,62127709175825),(1183,1040432681274515591),(1184,128105386918038),(1185,5838921742),(1186,128654538793103),(1187,576527830633791543),(1188,4027015218),(1189,1053945679448522926),(1190,1094501715594895510),(1191,5838708761),(1192,819716710671704111),(1193,7932924206094562181166),(1194,1094504467595583690),(1195,136904768684215),(1196,136904701575351),(1197,136905506619569),(1198,70376663965806),(1199,8744333213820420685904),(1200,66526292623385),(1201,5050874653131481468747841809678394),(1202,119303521927233),(1203,134155184070813),(1204,127005942538390),(1205,7158129430352400441490),(1206,1098999263947923512),(1207,102266795638806),(1208,616564265231199967617458257975),(1209,237582),(1210,5301837841),(1211,1008927826257715356),(1212,576525631207882859),(1213,101713416036400),(1214,576523981604708411),(1215,58829241442374),(1216,53332220059677),(1217,16711876821),(1218,5838675982),(1219,576527830231138391),(1220,869298094524833937),(1221,10402586679),(1222,1237021),(1223,869298094457725081),(1224,113811668074550),(1225,106115422830746),(1226,576522881220673615),(1227,16712098008),(1228,101713416036412),(1229,73450951463264434129584322),(1230,1121502422705299616),(1231,121509458231453),(1232,1062959476242874525),(1233,15034138703),(1234,1044962122311344343),(1235,508942495712141337),(1236,1094478076094898330),(1237,7933054826979652026503),(1238,1094503917571203273),(1239,1094477526070608022),(1240,136905507029180),(1241,75264598438093461523185876),(1242,1117015867454570701),(1243,1094477525197996179),(1244,1040455772629557383),(1245,1044962121035997319),(1246,133055471313042),(1247,127558852591793),(1248,770176012641493006),(1249,1116992773347090489),(1250,1058448728716075162),(1251,127558852821169),(1252,102266796114007),(1253,136904701575321),(1254,1094503917571096746),(1255,74055672636498179599646886),(1256,576522879072960529),(1257,495439392941662250),(1258,5301985306),(1259,576522879072960559),(1260,117269494144196338226946082),(1261,1823994135250690054),(1262,576523981604839483),(1263,1058470171071824010),(1264,102815746990234),(1265,128655075172406),(1266,1171482),(1267,792729752825897095),(1268,5302083601),(1269,1058449279075868826),(1270,4543735175809403536546901261418632),(1271,1090000317876617386),(1272,1094503917571219669),(1273,119311374639250),(1274,1094478076094660755),(1275,126456051916854),(1276,549504033108009025),(1277,127558852821167),(1278,864791189852258333),(1279,8117414157133615882380),(1280,7637771781922016583734),(1281,127005405601962),(1282,914334090999971996),(1283,549497984585949210),(1284,58639691477378641496760458),(1285,8596759261230744076336),(1286,453136230334535913870138818642),(1287,873796744135131270),(1288,8966135548799832473746),(1289,1040432681274695830),(1290,8634085135073625366571),(1291,1008859097451601967),(1292,127008761372873),(1293,1040455773166289031),(1294,8670987639222433071242),(1295,62265952296756033513513011),(1296,1040450824424702118),(1297,9039449596551362306104),(1298,1040455773166624934),(1299,614082944101267448821977718832),(1300,9187573046576338665628),(1301,1099001468609331356),(1302,6862837375892594237487),(1303,4722875425365357355033),(1304,9187573030082053603485),(1305,8523413693231168536719),(1306,554661822215587239718049513537),(1307,508942495175229454),(1308,833236307391553583),(1309,752161614132011050),(1310,8486511180284925698087),(1311,1035947225669755014),(1312,544971292999614493),(1313,113259361722383),(1314,4722875446807444717585),(1315,5301985302),(1316,43434400669721),(1317,117655193960495),(1318,62128917250127),(1319,48384350765111),(1320,927827290380263451),(1321,927843788289327131),(1322,927847080649941007),(1323,8929021365024385925136),(1324,508965588275159054),(1325,7158183480145401471146),(1326,136355684122812),(1327,576514084792033297),(1328,69823103782471361639809159),(1329,8523413693231168536710),(1330,1094503917571063974),(1331,8486466149785069477952),(1332,1094503917638443174),(1333,12416573610),(1334,121510397894802),(1335,101716571013262),(1336,113259362132049),(1337,58032903917492130325921817),(1338,9150287705671201398812),(1339,4169459600052776476686),(1340,56219515188070186161209369),(1341,1008908581582118970),(1342,554659401781061525331895910442),(1343,62128917282895),(1344,7084252356221592076352),(1345,136905507045564),(1346,1062978718568767627),(1347,101716638163086),(1348,8670987641421523443850),(1349,1058470170803527855),(1350,129205167136943),(1351,8523269561548874842287),(1352,16376479932),(1353,106115422879904),(1354,123709286932626),(1355,1040455770549117063),(1356,11745239175),(1357,1013426478418247825),(1358,1067481219825541326),(1359,96768768532615),(1360,7158165463547868733606),(1361,1094477526137757722),(1362,136905573728423),(1363,8596759261228730548271),(1364,128655344214191),(1365,106115422945456),(1366,67626475389008),(1367,53330676482096),(1368,136902151200944),(1369,4243246590093725286470),(1370,1094503917571219657),(1371,136904701657263),(1372,576527830432489519),(1373,1040455770481934478),(1374,545000433682071611),(1375,111612913737874),(1376,9150422813659485626426),(1377,1121523865061171383),(1378,1269911),(1379,1117015867252736089),(1380,66526963761232),(1381,106115154444448),(1382,106115154436256),(1383,117112015798416),(1384,8634085116382599127127),(1385,96768768655499),(1386,106115490054319),(1387,1089973376754573478),(1388,1089973376754573487),(1389,101167352111254),(1390,7969961814928219381895),(1391,8117414157133615890576),(1392,15637799054),(1393,38689795687284129957158929),(1394,136905507004609),(1395,873799495061995695),(1396,128658095595687),(1397,58639839069350577686372486),(1398,64877025058838),(1399,9150548930944343949422),(1400,1008925627905581208),(1401,12953264273),(1402,62126769504303),(1403,96768768458791),(1404,97313289150520),(1405,101167351849095),(1406,136905506619559),(1407,1099011914909589718),(1408,1062978719843827886),(1409,1089973376754573489),(1410,8265069165717538734161),(1411,549502382296875034),(1412,9150675058121249792105),(1413,85772310077578),(1414,101167352135855),(1415,130302598029450),(1416,846779546229465235),(1417,837755298436825143),(1418,963879731866034322),(1419,85772309971079),(1420,8929151952371149840465),(1421,7121289990348647784615),(1422,8670843516337842946223),(1423,123615100178949695544115210),(1424,133056142172327),(1425,1094478076094898346),(1426,1094477526137757831),(1427,8634121186418619629703),(1428,106115422945455),(1429,136904030462136),(1430,136903694819512),(1431,8265010637067546493080),(1432,1121524414548639938),(1433,136903225057464),(1434,837769596718735418),(1435,75263934283242612441890950),(1436,824254950485901447),(1437,8670987630975357599883),(1438,6899911046516069187731),(1439,968375087236792467),(1440,1040432681274720431),(1441,8523413693231168675974),(1442,106115422945447),(1443,1058472918978617519),(1444,576527279267217495),(1445,4908808646061550547800877064700014),(1446,100617059246230),(1447,96768768688263),(1448,8486430115490425069607),(1449,128658296397871),(1450,495422350444249105),(1451,136905507012792),(1452,1008919573410086987),(1453,58830046748731),(1454,106115422896298),(1455,96768767647783),(1456,7084126252134899908655),(1457,128655343706227),(1458,1089997561647743031),(1459,117659959230487),(1460,517946396499173398),(1461,8633913996085943459883),(1462,549505682912428129),(1463,123153960140865),(1464,102265050841115),(1465,963872585039691799),(1466,70729761325729785745686542),(1467,3154354193),(1468,837755296490577937),(1469,66528171712537),(1470,481917598943272977),(1471,13087752347),(1472,531472588544073766),(1473,101167352135706),(1474,97318524502158),(1475,576496490458308633),(1476,136901479833735),(1477,968380582781444234),(1478,495439392941662246),(1479,43433930907686),(1480,576527830432407599),(1481,123155772080142),(1482,3154296849),(1483,133055269232695),(1484,864786795630829615),(1485,16644055105),(1486,936836693155233932),(1487,869298093920878737),(1488,1013416031648342161),(1489,106115490046127),(1490,1099011913835569335),(1491,463918595744325646),(1492,3154329617),(1493,3959808017),(1494,1171515),(1495,581900127495812405858616868907),(1496,601697498894834647785387901073),(1497,837770698042949747),(1498,100617126535310),(1499,1008908577555537975),(1500,1121529913650503862),(1501,113811198918795),(1502,1058442681200525451),(1503,70729798237268071574225031),(1504,1121530462734844057),(1505,1121529913650503855),(1506,783705508590133308),(1507,129206509478058),(1508,963853888912809998),(1509,819708464670040118),(1510,106114617417881),(1511,770182610516664346),(1512,752167662586880050),(1513,117659959230523),(1514,1089988765688979542),(1515,64684283546847403920375894),(1516,8523413689380864647334),(1517,529877026609830041787184840721),(1518,133053121749079),(1519,531485235679338555),(1520,1053900593431281743),(1521,61026184060954),(1522,4722902464557790978077),(1523,932341341542989959),(1524,1008892084881121335),(1525,123152752181295),(1526,8264717872852311474223),(1527,15033958529),(1528,85771570864144),(1529,927841584635559950),(1530,85769423872055),(1531,702640712545919023),(1532,74958714054914321974747152),(1533,13825335403),(1534,128105454166166),(1535,136349911810070),(1536,8707921652069984190620),(1537,136904701427878),(1538,4464643538426859544626),(1539,126456051982423),(1540,553978492321456153),(1541,75264635291046463315312792),(1542,136904835448943),(1543,927841585306730550),(1544,15034073175),(1545,100617059180686),(1546,100617059221646),(1547,102262030942255),(1548,41376420290638352093606432773669568601),(1549,75263602084204057594110097),(1550,864776896201097271),(1551,38690127728671410220621850),(1552,9187518980284488695862),(1553,1121529913784582297),(1554,1121529913046384852),(1555,95667176202299),(1556,75264598366025419909841049),(1557,702631918130962520),(1558,2776724562091269358948465747085218642100166743),(1559,16242262139),(1560,9150287692478068564055),(1561,1089950282312065112),(1562,851250705901035567),(1563,9150675002046559469678),(1564,8928926763593688162392),(1565,5030500626595267881741321350422615),(1566,4722911480551326539823),(1567,113806903263279),(1568,13825335343),(1569,927820696666251356),(1570,128656685883470),(1571,8633940988001189216320),(1572,8928872720398428258320),(1573,338958460178047764004719166308022018121793),(1574,9150404794861318774800),(1575,100063075033114),(1576,73147908157910118145310784),(1577,70376462598231),(1578,9150675035036404891787),(1579,75264598352504175667159193),(1580,702623118883528763),(1581,5301985309),(1582,134702188167317),(1583,105563585773582),(1585,85772310036623),(1586,10469900315),(1587,569517707998579937309006938246)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2083891,get4 s2083891 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2083891 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x49c62c8be30549 0x18d25f1c0150996 0xa941438207130e 0x7d43194c598aa2) (w 0xd14211842918b2 0x312c0ad8be318b3 0x258c0418013002a 0x312e1e687f892c7)) (q (w 0x315c3794c618f22 0x7cc152897d050e 0x25f612e85ef02ea 0xa34634ca170549) (w 0x2fac4be815b0c5a 0x1a342e08013002a 0x1a522e0c08312c6 0x11124b1c5e50ff2))) (q (q (w 0x258c0ad897d94f6 0x20c009869907aa 0x74c3a749638b82 0x31b60c88ad698d7) (w 0x2602613cc2712c5 0x132c386863307aa 0x1704613815b002a 0x15ba4c0c0830026)) (q (w 0x2eac2fc4c278f6e 0x18da637c551126e 0x15441a28429126e 0x258c4c08c6f02b6) (w 0x17040418013002a 0x15bc5f5801492c7 0x1e3434685511303 0x17062e0808312c6)))) (q (q (q (w 0x258e2f2835b1231 0x11ae236846b0a55 0x11b62e0857b16dd 0xd12295cbab0bcd) (w 0x56c31184290b92 0x1a8400980150a56 0x14ae041846d0d06 0x11b42e0c6430d41)) (q (w 0x2c8456b446d8a56 0x297c4cb83948a57 0xe56292857b01ee 0x97452fc5d5047d) (w 0xfd41ca866901ce 0x1a240f984d7075a 0x138434a43958876 0x258c223840f0a4e))) (q (q (w 0x7cc1ad83950d32 0x290c34485e509ae 0x1d3a1cac57b0876 0xe5421d85279486) (w 0xe562368083002a 0x258e346824b0da1 0x10ec0418015072a 0x316c310439588da)) (q (w 0x10ec6204b218d12 0xa940e682709757 0x29443148551051a 0x1d3c2bd843b00e2) (w 0x187c28b8636839b 0x540e68b2094a3 0x56c236843b0106 0x20c00a8963072a))))) (q (q (q (q (w 0x1d3a0e6c46d0876 0x10ec0e6868314aa 0x20e041801508da 0x5426580630be9) (w 0x544a18a4a839b 0xe540168228872b 0x1e542dc41cd839a 0xe561078b25125e)) (q (w 0x1f7445b893f0ba1 0x16cc236c7db0e36 0x73412e85f503e6 0x27820e6c0150996) (w 0x16ce08d81d90366 0x16ca4f0c29918ad 0x16ce031815503e6 0x31be2a48c570bed))) (q (q (w 0x17b42f1852313f1 0x31ba638c0150b66 0x542d98c7104ca 0x7cc24845b38532) (w 0x1f6c5c488fa98e3 0x2f6c3734c7384ba 0x3cc4cf8561097a 0x1f5c2cb86b50dc6)) (q (w 0xa1c1ca8c730ade 0x1f6c2bd81f318e2 0x165c2b74bdb84ba 0x1f6c1ca8c6f18e7) (w 0x2f6c14c85ed04ba 0x15ec00a81cd0b66 0xa6400c870c839b 0x542bd84cb0ada)))) (q (q (q (w 0x6600a81cd1496 0x7cc0ed82230629 0x15ec15384af00c6 0x7cc51381f30eaa) (w 0x11a42f142238af6 0xd92111c57b0446 0x90c3ed83950f8e 0x88c2bd8299054e)) (q (w 0xe5218ac01503e6 0x1ba415382430fb6 0xc5437588790532 0x54111857b03e6) (w 0x1f6c1ca8c48862b 0x17e428a829904b2 0x6411183150bda 0x662bd8015039a))) (q (q (w 0x19dc31d82510c3d 0x3dc0f988350af6 0x7362928019002a 0x540e68bf70bc5) (w 0x2ddc31541cd8032 0x540e682238bda 0x2fdc24941cd8032 0x24b42ef43158af6)) (q (w 0x7343c983150bda 0x73600c857b002a 0x132c11483cd1855 0x314a18ac57b002a) (w 0x1be412843658af6 0xe541b286490c6a 0x3dc18a8c71050e 0x542bd81f30442)))))) (q (q (q (q (q (w 0x94612e87db0a4a 0x94418ac9730c55 0x18ca128c01500c6 0x118443b44698996) (w 0xf5438787030e12 0x1074222837d0702 0x1344234811f0852 0x11a62bd856b09aa)) (q (w 0x15ec31a820f0bad 0x25cc00a846906ca 0x94418a801500c6 0x17d2128c01500c6) (w 0x27cc5d243158996 0x17dc1b2c5070f22 0x9743ed831512ba 0x10a42f6811f075e))) (q (q (w 0x17b42ef842917f2 0x7342bd801504a2 0xf3411440198032 0x12020e6c57b088a) (w 0x130416982c3057a 0x8a438d87dd0806 0x15842af850d181a 0x7360e684230532)) (q (w 0x2e02114c57b0e81 0x28e462b42518486 0xebe1e689ca862b 0x15ec223817d08e5) (w 0x278437c417d8306 0x124e4f086c688d3 0xf3c2a1848d02f9 0x124c22283cd07a6)))) (q (q (q (w 0x90c2a6854908d2 0x5f62bd822913f2 0xa64114c26518ad 0x15bc2a4867f08d3) (w 0x5f62bd817d0927 0x27e4257c41302a5 0x15ec249417d82fa 0x1c2a0bec17d01ba)) (q (w 0x1524128829918ae 0x5f433e818313f2 0x9464e5870082fb 0xf34249c4af0889) (w 0x15342a48c20895f 0x175e0e689f88b67 0x12bc14c822904a1 0x5f42bd85d70a92))) (q (q (w 0x15ba114c015039a 0x8a406e86790b66 0x7342bd801502fa 0x5414c831482fb) (w 0x7360be8bdd0af6 0x8a62118661040d 0x5f429181cd0cf9 0x73626589f882fb)) (q (w 0x9462a484690dd1 0x73612881cd0dcd 0x22741b480590131 0x148437180351396) (w 0x19cc00a81cd0d6a 0x89c153425180c2 0x73437381f502ae 0x540be867304a2))))) (q (q (q (q (w 0x132c5fa417d8af6 0xfec51441cd802a 0x306c61642278f22 0x104c2228251879a) (w 0x7342bd89f906fe 0x10a4128891a839b 0x7362bd81cd0c3e 0x2f7430f822917c9)) (q (w 0x5f42bd81cd0a46 0x213a0e6c0190106 0x2574374850712ca 0x18ac2148a4b0af6) (w 0xf3451c87908453 0x18ac214857b1236 0x19cc1148b970dce 0x54041817d039a))) (q (q (w 0x91c386417d8032 0x132c0e98aaf039b 0xd7c2d24229802a 0x48c209857d088e) (w 0xf3c1e9857b06fe 0xc56209844484a3 0x1bec325825106fe 0x15ec4fc8c3d0d96)) (q (w 0x1c32128c06900da 0x15ba128c25107aa 0x8a412883cf8926 0x250c06e857b002a) (w 0x94608680148453 0x109455683630b49 0x15f433e891b084e 0x9442b7849301ae)))) (q (q (q (w 0x15ec00a806d00d2 0x946336863b0cee 0x15bc48d841302a9 0x8a43c48251021a) (w 0x5f43aa857b002a 0x5f42bd80150f2e 0xa64236410d887a 0x5f612e80150996)) (q (w 0x83c59285b9125d 0xd40ce80968453 0xa645a5425180aa 0x4ac3b8859707a7) (w 0x11a614c825d0fb6 0x12be5ce836b133d 0x23ec0be857b18e5 0x9743ed82991712))) (q (q (w 0x1dc257814a8b2f 0x165c35a877100aa 0xa6462b8b8908d2 0x9743ed857b02fa) (w 0x5f660c828480ab 0x1c6c234c98d12d1 0x54265863304ba 0x20c00c810d00aa)) (q (w 0x18d408f8c1e895f 0x10a431a4597930e 0x15ec2cb89f90a36 0x119444e89588b2f) (w 0x13c54284bb0982 0x1f6c096804d0016 0x30bc2cb45b384ba 0x6f40be45b38b66))))))) (q (q (q (q (q (q (w 0x2e242a485cf1872 0x16cc2cb8569185e 0x5f612e87db0af6 0x25743eb84690dc5) (w 0xd940be86e90c56 0x9743ed8055095e 0x43400c857b0106 0x4a412c822880ab)) (q (w 0x66c530417d8256 0x11a601780e300f6 0x132c14c825908d9 0x11241aa809888db) (w 0x45c08783cd027e 0x165e3e3856e895f 0x1ec25745b38af6 0x4a41e9802f01c6))) (q (q (w 0xf4e2bd82590f8e 0x12be37588790dd1 0x5f62bd817d07a6 0x1dc21e9c29918a9) (w 0x83447d83d30b2e 0xa6414088d1041e 0x15ec00a846d02fa 0xf4e0018b1682fb)) (q (w 0x9dc23284bb07b1 0x6740d4823b0912 0xd404c8097069a 0x134021804f1546) (w 0x46c3ed812d00ee 0x43402a817d04b2 0x176a04bc0830032 0x9de2688b5308d2)))) (q (q (q (w 0x45c08783a5122d 0xd3601780e31222 0x227c49783eb0bfd 0x30c461f43eb841e) (w 0x21e42e7446d8996 0x16ca114c2290bb2 0x30ec1424597985e 0xfac2578597037a)) (q (w 0x1f6c1a6846d0452 0x9640be857b002a 0x640418055012e 0x1d7200cc43d021a) (w 0x6202ac281116e 0x1409940199346 0x11843ee40978006 0x1dc5ce410d8e36))) (q (q (w 0x4fc44e813306d2 0xd40878117017e 0x1de04b877f16fe 0x1de20bec1270cd1) (w 0x27240094229868a 0xd3600c80150996 0x1de1f3826500ed 0x8a6003800b0451)) (q (w 0x287421184c30ac1 0x3415f82c90452 0x2cc2114c2c30016 0xfae2a1853f0a1a) (w 0x250c500446d913a 0x11b402c8b9d00c2 0x1640a344af8026 0x464201889d133e))))) (q (q (q (q (w 0x12be25780bf006a 0x284450e8bdd184d 0xb04005800d057e 0x143429f45978586) (w 0xdac1b482d3113a 0x9940098597095e 0x10f42bd83e700ee 0x1de00c8083069a)) (q (w 0xd402c889d0231 0xbca1a6c0bf028e 0x2dfc0998abf008e 0x2d43a34097812e) (w 0x1b040f98b7c85e7 0xafc50e85e90ef2 0xb0c003800b001a 0xda612e846c83e7))) (q (q (w 0x150c3c881a315ad 0x30a410d8b8286d7 0x4cc026811b06d6 0x86a179c25d05e6) (w 0x40411e823f15fa 0x23440078057028e 0x51e219825d06d6 0x37c11f81a1021d)) (q (w 0xbcc1f3c147017e 0x7ce12e81f306d2 0x10cc179834d028d 0x17420a3c25d06d2) (w 0x2c2bd8229186a 0x9dc00a8007001a 0x2c00682bf143a 0x540f981470586)))) (q (q (q (w 0x640098083087a 0x9741f3407780ee 0x6403b8a34828f 0x545f18c1683e7) (w 0x25943c842778af6 0x47c60f85490d2e 0x31642bd862114f6 0x9742bd801504ee)) (q (w 0x64009807703e6 0x124c60b89f880ef 0x19a434c80dd07aa 0x132c43741f38af6) (w 0x54009875503e6 0x4c00a81f317be 0x75413941f38eaa 0x8f43a782050ad6))) (q (q (w 0x2abc12187250192 0x132c34a8015024e 0x6403b81f3002a 0x54265869518d6) (w 0xc540aa41d58032 0xf542bd80630ade 0x844128800e84ef 0x1a5c064823d047e)) (q (w 0x1842b785490926 0x8a451b88d107aa 0x5409a8293038a 0xa1c347863d0af6) (w 0x2abc121824d12fa 0x9dc2f283d50af6 0x1a542bd82a5002a 0x9460fa86948453)))))) (q (q (q (q (q (w 0x543c786990452 0xa9c11085a68453 0x12442bd828b0512 0x7d4386427781ee) (w 0x9de00a827705e7 0x8a413b851517bd 0x7cc009808303aa 0x5200cc01900ee)) (q (w 0x75621d80779882 0x25ec3c841f38032 0x27e428e86db0453 0x19c41fa81f30af6) (w 0x1b6a13bc0190876 0x1b6218ac5490816 0x5413b834d83ea 0x6421d83f5062a))) (q (q (w 0x2e3a13bc0190a0a 0x15ec1538225844a 0x14644e58678862b 0xa9c12187910cfe) (w 0xf9e1fa857b062a 0x102e1ac840f14fd 0x1c2a236c0710af6 0x11b42a484918f22)) (q (w 0xfd42bd82a70486 0xf9e00a83e713f2 0x276c14180170fe1 0x7c40ab81550236) (w 0x5411581dc802f 0x46c33e82830366 0x54038815702aa 0x19f428e849083e3)))) (q (q (q (w 0x7c4143899907ea 0xf9c0fa857b13f2 0x5400c81f304ee 0x15244cb870a83e3) (w 0x7cc1f381f503e2 0x5413b801907ea 0x27e20f8c0190a0a 0x1b740f982f3062a)) (q (w 0x1a0400a80190876 0x1c4205422b83e2 0x7cc2bd870d0ad2 0x8ac00a843b0dba) (w 0x1c0a115c1f10032 0x9de28c823f0322 0x1c3a179c24312d1 0xc9c107825904ee))) (q (q (w 0x7cc11580e713f2 0x1c3a13bc1f10032 0x8ac13b85490fa2 0x27e20f8c01903e2) (w 0x91c557422b8a2e 0x1b6a1f3c34d04ef 0x15242c6440b8a22 0x1632248c0e70876)) (q (w 0x27e4073843b0a22 0x10ec1f386710922 0x12461ac867c87cf 0x91c4fc85291232) (w 0x111a257c57b054e 0x12bc2b48491081e 0x1c42bd82a7048e 0x118450d440f802a))))) (q (q (q (q (w 0x7740c081830dfe 0xa0c4fa81b30ba2 0x1c2c45b81550236 0xa1c03885af0e0a) (w 0x7d4115854d0a92 0x5400c83e7081e 0x228a248c1f303e2 0x124433e44af857a)) (q (w 0x7c41f3840f03ea 0x103e00a801903e6 0x5a248c57b0dc1 0x5e1518071049a) (w 0x149421d81370532 0x18ec33682a50cee 0xf9c20784910af6 0x5400c81f303e2))) (q (q (w 0x90c4b48700826f 0x27e415388790a26 0x16f4380440f8af6 0xbe44fc85130a22) (w 0x5403880e7050e 0x1524236870a8923 0xa1c17c84910ad2 0x5a236c01500e2)) (q (w 0x144432486c70df2 0x1c417c840f13f2 0x11b400a857b01ce 0x103e14c882c802f) (w 0xf9c09b857b002e 0x640f981f1002a 0x103c17c870a802f 0x11b44eb80170a92)))) (q (q (q (w 0x7c41f38071026e 0x642bd801503e6 0x14844e586d4802f 0xfd42a8867113f2) (w 0x4de21d86890dba 0xc540fa824b0d29 0x92c33441f1802a 0x4dc4fc81f103e7)) (q (w 0x5400c801703aa 0x7561fa8996826f 0x15442a486990d2e 0x1a6412586dc83e3) (w 0x540f881370a0a 0x4de00b80190876 0x19c428b8c4113f1 0x8ac33441f18876))) (q (q (w 0x7c60f8824b09ae 0x8ae2bd87410d29 0x7c42a88669048e 0x90c52f41f1802a) (w 0x10ec34484d701ce 0x1a24038857b054e 0x540f882510876 0x144c17986d484a3)) (q (w 0x10ec2bd89f9054e 0x10ec5d5834d01ce 0x7c4128824b002a 0x5400c8017026e) (w 0x9464eb869483e3 0xa4c0e488dd0d29 0x1a3c31e857b049a 0x1a242b5857b054e)))))))) (q (q (q (q (q (q (q (w 0xa8411541c9826a 0x15ec59082510392 0x4dc0f885510876 0x5e00a8019002e) (w 0x148c00ccb6f1301 0x4de00b86df0cea 0x2fac1b289870de5 0x9743ed86df002a)) (q (w 0x2dbc09b80170dea 0xf343274137802e 0x7c62ba8c3c8393 0xa02115c5151809) (w 0x7c437842519316 0x14542ba8bec8527 0x5c09b80150dbe 0x1ddc1068186826f))) (q (q (w 0x9945184187916e 0x1d0437842a18d72 0xbce2b180150f16 0x83c0c380e3064d) (w 0x9a43b982a105e6 0x153437785490de6 0x9941134187802e 0x61c2a486f305e6)) (q (w 0x4b2150c017026e 0xc9c140879501be 0x1bcc150820f05e7 0x5c09b81870a92) (w 0x5c00a8a171062 0x2edc09bc1370ac6 0x61e00b86df0cea 0x51c4ff8191012d)))) (q (q (q (w 0x1584198833915ae 0x28c41b482cd0866 0x2fb204bc6b904ba 0x20c04b87af0f1a) (w 0x61c00b8137002a 0x25e2bc89d68107 0x1a3414680150de2 0x5c09b80830c5a)) (q (w 0x51e44286f08107 0x31a200cc0170031 0x20c14380190aca 0x6621e8017002a) (w 0x62041c4611685 0x5c09b868d0aa2 0x1b4426b81468033 0xfd44e541378876))) (q (q (w 0x145c29086f50dda 0x5400c8675026e 0x6044674137802e 0x1b4403884d703b6) (w 0x4dc07380150876 0x5450b80170032 0xfd41144137802e 0x51c3c582a6828f)) (q (w 0x61e256827e828f 0x76e0d6819f0905 0x11840c9c1931435 0x1bcc2b181468453) (w 0x5c00c81370a92 0x15243798a170fa2 0x6400a868d026e 0x1d643774137802e))))) (q (q (q (q (w 0x251c37a41479772 0x2404379428d8cea 0x2084376828d028e 0x10ec368807109ae) (w 0x51e5b786750aa2 0x1bb2150c8990dd9 0x8fc2b781910a26 0x14145b786f504b2)) (q (w 0x1b4426b814701ce 0x4dc2a880150876 0x5c50b80170032 0x308c5414017802a) (w 0x1f1c5ea86ea8033 0x51e107894a826f 0x1c1217cc3d50a61 0x148c39043158a9a))) (q (q (w 0x19c412386dc864f 0xd960608118869b 0x301c37185210ce5 0xf9e24c853c86d3) (w 0x1c02207c81313bd 0x11b63eb86e30a36 0x13ea248c38109dd 0x20a294c4f90efa)) (q (w 0x28ec11f408391a2 0x165e3b686228b1b 0x15242d3cbb90d55 0x153402986508b67) (w 0x16b22ebc6a50d4e 0x1a922d6c2d30982 0x124a029c66b00a6 0x30722ffc6ad07aa)))) (q (q (q (w 0xeb433580190eda 0x15442a486ab0bfe 0x14c33586a101ba 0x123c5d781dc8033) (w 0x12e435686a906b2 0x19ac352818309aa 0x7762a486ab0d3a 0x1ab4239848f0d51)) (q (w 0x1aac0ee845903aa 0x1a7c21d8a550a92 0x148426a86a10032 0x14c33586a50306) (w 0x5c33586510bae 0x1aa200cc0170b82 0x1a9c35083131112 0x5c3288a550d3a))) (q (q (w 0x7763cf856e80a7 0x14c21d87811129 0x5c32886a709a2 0x175e3e0856e88e7) (w 0x19ac2eb851d0b4d 0x5c23980190b66 0x16ce3cf85d68b4f 0x13fc196c8c50659)) (q (w 0x228c17283c305a6 0x10f434184410452 0x1aac230869b0aa2 0x5c2d385b30a92) (w 0x2d82114c4730032 0x169e328843b0f02 0x15243558bb90bfd 0x19ac21d869f01ba)))))) (q (q (q (q (q (w 0x1a8423982290b4e 0x1a843218019002e 0xfd43c84019802e 0x11ce26a88988453) (w 0x169e12e8aa50475 0x13542d9c51912b9 0x1aac35280170ca2 0x2e4432845d7802e)) (q (w 0x14f6279853c8bff 0x97460882290d3d 0x1a0a114c019002e 0x1a92390c551064a) (w 0x39c390865108e6 0x8a43568c110d3e 0x8a600b80190bae 0x194426a895d0d55))) (q (q (w 0x1a9421d869f0a3e 0x1a7c28f85fe88e7 0x5c114843b0d4a 0x169e28385a68baf) (w 0x83c11e80c90925 0x9642ffc5510d06 0x83c2d386ad07aa 0x11cc2eb85510d06)) (q (w 0x1a84114843b0d3e 0x2432114c0170032 0x11ce3c8850707f6 0x5c35086430451) (w 0x169e21486228453 0x1944268850518a1 0x97417b86a70a9a 0x175e00b80190452)))) (q (q (q (w 0x141435587a312b9 0x190e32886a90996 0x974321846108e5 0x5c2e085d70a0a) (w 0x223a239c2290032 0x145444a45058852 0x1344029843b0d3e 0x1ab43d786510d4e)) (q (w 0x2572029c01708e6 0x1e7435587af0f82 0x2d0a2e0c01708e6 0x17042308019127e) (w 0x6412c80530452 0x14e1148019117a 0x1a7c28a8b610ca1 0x1aac2a486ad0876))) (q (q (w 0x5c23980530f5e 0x19442ff8b608453 0x1a7c1ea851504b2 0x1ab402982290876) (w 0x1a8400c84730f5e 0x146433c4017802e 0x2d9433f40198a3a 0x153c38340538032)) (q (w 0x1b92114cb630d2e 0x222a239c6e90a8e 0x2aaa2e0c29b04be 0xc4c49e45d784be) (w 0x1a5429686988bff 0x46c0ac46438d22 0x1c860d489c682b3 0x17ca3a3c54d0e11))))) (q (q (q (q (w 0x153437e47599126 0x1df64b986288ee7 0x1dfe34a81b50e09 0x1bf23c5ca2d0d29) (w 0x7dc2f5478d8a32 0x22fc00b47978db2 0x1fc64b986208fa3 0x1f4452188c90a4e)) (q (w 0x1fc2293c017002a 0x290c0ae87d18e9e 0x149c00b8167002a 0x149e28b8b6c82bb) (w 0x57600b825f02b9 0x149e33885270db9 0x1fc60ae8297002d 0x554632881d09b5))) (q (q (w 0x1eb45218c4114e2 0x233421e87691726 0x6a415581ef1486 0x97c57987f10556) (w 0x57600b801502ba 0x1a2a26dc5150db9 0x27a42f747f190be 0x8fa416c6d10d1a)) (q (w 0x1cc43464835968a 0x21be21d8aee90bf 0x22265ab8bdd0add 0x1264445c3690add) (w 0x222612f843b1112 0x232444485511669 0x15dc4e4488984be 0x10ec2a280171112)))) (q (q (q (w 0x2c4c3c9488982ba 0x1eb443785450aa2 0x97c464843b1112 0x19fa2a2c15d002e) (w 0x15bc2a4849301ba 0x2fdc33e486f97ba 0x2572437c86f0aee 0x1b9c3748b970aee)) (q (w 0x22841e6886f0ce6 0xa5c464843b044e 0x10ec5fb8792844f 0x89c11180150f5a) (w 0x10ec2a28aab0352 0x2bcc12f88c9002a 0x2012113c15d002e 0x54265825f1192))) (q (q (w 0x132c3738017044e 0x540ae843b044e 0x10ec1bf86de844f 0x232411386750f9a) (w 0x89e00b825f02ba 0x151614087950259 0xd161a28b71183d 0x15dc2fa8b770c65)) (q (w 0x88e11186588f27 0x1f362a88b790bc9 0x10a431782f70c69 0x15bc1a2851b0a3e) (w 0x1794630869485ef 0xbdc2a485510d2e 0x2b0c082823e85ef 0x2aac15681a9033a))))))) (q (q (q (q (q (q (w 0x95446482f7052e 0x10a431b42f795e6 0x1f342b783450a2a 0x3241ea83ce868b) (w 0x67409b823f186e 0x1f6c14b8aab072a 0x2bcc21d82f7068a 0x16f217bc2551192)) (q (w 0x1c6c3198345931a 0x95446482f70996 0x1e4c0ae8017044e 0x89c12a88c915e6) (w 0x2bcc1118015002e 0x954464815d0876 0x17ba0aec017044e 0x23243168af316ee))) (q (q (w 0x196c00b822704aa 0x302c2af401782ba 0x15242a8869682bb 0x89e39886028447) (w 0x1c3217bc5510c05 0x81a1cac67d0a2e 0x18621e7c5071816 0x154433445bd8a92)) (q (w 0x1e4e4d288ec8cb7 0x3442b783d70925 0x1ab428385c48f9b 0x147c3d186a50a2a) (w 0x172434f87cd0b8b 0x10fc0e580170c0a 0x146c61945c98876 0x2e542f647db87ae)))) (q (q (q (w 0x2d523edc7db100b 0x34411f85ed0302 0x5c1e787db0192 0x1f6e0f7843f0396) (w 0x21be21d87cd1009 0x21bc068895d0dd1 0x5c21d83cf0fb6 0x18623edc43f0396)) (q (w 0x1f6c2de860d130e 0xf7415683cf02c2 0x10fc0e5801704ae 0xaba1e7c29b0876) (w 0x17e23edc1610406 0x34428a87db172a 0xa6c3ed486f8536 0x17b43fc86e68fb7))) (q (q (w 0x2b1c43787db8fb6 0x21be21f81cb002e 0x2b1c43787cd0fb5 0x1f6e21f81cb002e) (w 0xbdc437c0c910c5 0x1454563856f0926 0x72c00b860d0c36 0x16f42b74493887e)) (q (w 0x183430d85150926 0x72c00b83cf0fb6 0x2b5a1e7c43b087e 0x124e0c8849916ae) (w 0x54c3f8851f0fb1 0x141c552823f0192 0x95c14b849308da 0x1f6e59782ac8fb3))))) (q (q (q (q (w 0x95c3ec83dd87ba 0x22c431547d9887e 0x186a3f8cbff0a2a 0x18aa444c51501a2) (w 0x1fc444488a19166 0x72c00b87d9158e 0x1f3411347d9887e 0x10fc56388a1044f)) (q (w 0x1f6e3ed82aa8fe3 0x1f6a444c8950c29 0x10fc3f8829704a6 0x72c00b82268fe3) (w 0xdac1e688a1087e 0x1f643f88257052e 0x72c00b843b079e 0x1fc412b83dd087e))) (q (q (w 0x10ec0e580170fb2 0x1b8a113c43f079e 0x3244b4861301a2 0x72c00b86331162) (w 0x94c21f84cb09aa 0x2c521e7c2270876 0x8fc11d84890162 0xaac0ce81a90e36)) (q (w 0x10fc0e580170536 0xf3c113843b04a6 0xf3e12982ac844f 0x2612113c2270b91) (w 0x22cc31443dd80e2 0x182c1f286dc8b93 0x1fc653a8c5b0fb3 0x1f422d7ca4d0b5d)))) (q (q (q (w 0x17262e488a180e2 0x10fc0e580170fb5 0xa5c2e448b384a6 0x72c00b87f11166) (w 0x95c3ed45c9887e 0x1a24529826e8fb7 0x68c5ab82230b5e 0xefc11e823f040a)) (q (w 0xa1c14b836b079a 0x22d42e482570fb6 0x16be21f81cb002e 0x1a622e4c54d140d) (w 0xf9434c47db824e 0x17e41f285dc8fe3 0x111422387d906b6 0x158440e872886b7))) (q (q (w 0x111c1e684230a86 0x7bc0d48a710892 0x94c15682ab02c2 0xa6c21f81cb002e) (w 0x1aa22d7cc410b5e 0xf9440ec44906b2 0x5c302825b0d5a 0x16bc34e843f0396)) (q (w 0x207434e48b3844e 0x1a942d986aa903b 0xf9435689590f22 0x1814459881d079a) (w 0x5c11385af0f82 0x1a22113c43f0396 0x180a2d7c68b0876 0x34439245b38fe2)))))) (q (q (q (q (q (w 0x1f641ac87288f83 0x1fc621f8445088e 0x18aa26dc4db0d9d 0x1c3240ec6370a2a) (w 0x1b52459c6e70a2a 0x182c36e86d91102 0x22f653f86a8916b 0x262245fc7250d11)) (q (w 0x127420348c98536 0x23365ab87910746 0x215a45fca47117d 0x1c452948cf803e) (w 0x1a6247dc15702a6 0x16e2480c6910a26 0x1c0248bc0e901d6 0x17e248dc5110a26))) (q (q (w 0x146438749658a26 0x1c2a48dc91b0e06 0x1444386497d94fe 0x102c36e49818e16) (w 0x262628c86fe8817 0x263636a85190db5 0x1a223c6c78d0e0d 0x154434a49a38aa2)) (q (w 0x1a6453c8690934b 0x276e0c88390938f 0x89a4f0ca050975 0x41441a49f9853e) (w 0x95414b82ad1586 0xafc18c800e820b 0x185c1eb86e69403 0x285e56886e4940f)))) (q (q (q (w 0x286e37f851f0dcd 0x2876317851f0c55 0x28a630183d70d15 0x28b62fd83d70c55) (w 0x1c224e3c9c70c05 0x72c5cc4a318a26 0x21061108840946b 0x22423c9c4990f25)) (q (w 0x2c458848918a9a 0x28ee2918b809473 0x21323f3c5150fcd 0xeb42e2484d8ae2) (w 0xc9e26983268b8b 0x21223fdc5170ff5 0x84c0e348498a92 0x237626b88dc838f))) (q (q (w 0x19a1b5c25b06d5 0x96c249406789ae 0x292e2b9852e8927 0x2122426c4c71099) (w 0x15e446e48498a46 0x15d62ba881491bb 0x17e240ac4290bbd 0x2b2a529c5ed0a2a)) (q (w 0x26143074a5f8406 0x15442f24a618dbe 0x2a0e16084f894f3 0x15ba542cb030561) (w 0x2bb43594aa38446 0x2afe0c48798955b 0x1a32565c20d001d 0x1b62568c68b07aa))))) (q (q (q (q (w 0x2bb638a86ff09a6 0x1f0c5474b038ade 0x13343804b11832e 0x1ff43724b158e0e) (w 0x1bb426986d08ffb 0x2c861ea890a962f 0x1b9c597c7510c2d 0x21360f7884c966b)) (q (w 0x1bb253aca750c59 0x94c6364b438e6e 0x94c0fe8a8e9697 0x2d8626786d496a7) (w 0x17c25b1c5510d21 0x131c3484b659126 0xf543784b6f8d2a 0x1a625bbc70d0dce))) (q (q (w 0x153c3774ad195a2 0x4842e44b798d1a 0xf3e14b83ce96fb 0x2ef259fc20d167d) (w 0x193c3554b7f80ea 0x2e0e1278af49703 0x170a5c4c24f1101 0x25fa5c9c5d1098e)) (q (w 0x1ccc473497f86b2 0x29bc44f4733841a 0x6dc14280470312 0x93c4e34a6f841e) (w 0x153435349c78c06 0x2eae4e082849733 0x1b6a5d7cacb0501 0x39c5eb4bb78a92)))) (q (q (q (w 0x2f563988688977b 0x43a3bcc5510ef1 0x9ca5ebc0bf02b6 0xe1c27e4bdb840a) (w 0x2f7607488e6870f 0x136622484d9054d 0x15ba5efc5510d05 0xa645d744d989b2)) (q (w 0x2f8e42d891a975f 0x1a9a5f2c5510d31 0x176a5f5c6a5099a 0x23a25f6c5c3099a) (w 0xc0c08a48e98172 0x299c34e430385fe 0x2d865b086fc94cf 0x2d8426684d30dad))) (q (q (w 0xa8c1e8826e96c3 0xf460ca8bbe84df 0x232a5fbc1a503d5 0x25ea465c2cd0982) (w 0x12744ab4bf99076 0xe1e285838697ff 0x13fa602c0c30299 0x30361088c078712)) (q (w 0x31b2180c30105e1 0x25ec11f4c1191de 0x30664e182a6982f 0xb4a60dc1b71051) (w 0x345084c1d8d8a 0x44260fc2c30582 0x145c33d4c21818a 0x30a6404866a9847))))))))) (q (q (q (q (q (q (q (q (w 0x30ae5fd84c90e09 0x1b52616c5171261 0x2392618c6dd0a26 0x14844984c3386fa) (w 0x1bbc5ac888c986b 0x30e606788ae986f 0x1c92611cc230e11 0x133c3534c3b819e)) (q (w 0x8144944c3d8d3a 0x274e0da89d29253 0x30fe03c8211001d 0x312634e84d30d49) (w 0x1a92628c2a10de9 0x1b5a62ac6ad0a26 0x15bc36bcbfb1856 0x315e5ad8c2297f7))) (q (q (w 0x54566816116c9 0x17e25b2c6ed13f2 0x2df43194c599126 0x148433e4b7d8e0a) (w 0x144c37f4c5b8dfe 0xc4c211888c98c3 0x31ae368888d8dde 0x309a637c1310add)) (q (w 0x28c437e4c2784d2 0x1eac5cd86a88dfb 0x18b45ac88a48f57 0x29fc3d048a58dde) (w 0x223c3164a31872a 0x2c427f4b598dde 0x1ebc6134b9b9422 0x31ce0738b4c98e3)))) (q (q (q (w 0x1fc463ac437002e 0x1b5c21b8c7098ef 0x111463a87d898e3 0x10dc21186d10262) (w 0x108c63b8c5698f3 0x10dc3d78c79111a 0x3186630870c98af 0x44262bcc5718e1)) (q (w 0xa82638c0bf01c2 0x110421a4b17962e 0x31de4cd8461066a 0x266c2a98c3310f9) (w 0x2c5c619c5510846 0x154421b87af0dea 0xb344bb4b1798ae 0x31dc2a88b0292ef))) (q (q (w 0x31ee21f87af087e 0x31f62898a7f0dfd 0x31f663e8a7f0e19 0x108c63b8c7b1862) (w 0x26b41694c7b887e 0x2c5c63d84330862 0x1ebc581443198ae 0x31e2581c551087e)) (q (w 0x1ebc2118b0318fa 0x10c62188b17087e 0x1cc2581c5530a51 0x265c2184b1798b6) (w 0x316e5ad813098af 0x31ee36e85710db1 0x31f638485710e09 0x31fe36885730db9))))) (q (q (q (q (w 0x32063d68c410e61 0x320e2b8835d0bf1 0x308c52885050261 0x1b5c61387a114a3) (w 0x1eb43984c858f5a 0x31dc5768c878eae 0x1fc2644c437190a 0x1eb46134c8b8f5a)) (q (w 0x316c6114c278dae 0x308e21b8423184e 0x322c368841b0de1 0x1e8262dc7ad0846) (w 0x2f342118c5b1916 0x11845814c5b886e 0x5464087571336 0x2c0e21b826918b6))) (q (q (w 0x308e62b8c891846 0x30da4a4c2051291 0x108c21b87ad0fe2 0x89c61b4c5b98e6) (w 0xa7c2118c5b002a 0x314261bc4370f5a 0x31462a88aed0f5a 0x1eb42118c730fe2)) (q (w 0x315c6118c3718ee 0x89c6284c5b886e 0x1eb414f8c5b002a 0x315c6118c3718ee) (w 0x322c4464c37886e 0x263c2118c2718f2 0xa6c21b87ad1846 0x2e7a446cc57186e)))) (q (q (q (w 0x224c4b2498f82c2 0x15bc618812716ca 0xa6c4c78b5315da 0x2d924b2c5510f5a) (w 0x1b440938c331132 0x5462082270dea 0xa7c2a8888d12ca 0x1eb462b8c23186e)) (q (w 0x1dea446c997086e 0x2ad45a143ed87da 0x108c1f688a4931f 0x10bc63543ed911a) (w 0x31dc15043ed87da 0x13243d686f50aa2 0xfb421b86d10de2 0xa844c7899e8543))) (q (q (w 0x10dc37a87ad0de2 0xa862a8888d07da 0x102400b8c731909 0x10fc44683a112ee) (w 0x1cb464543ed8542 0x223421183ed0866 0x32221f6c2a1087e 0x25dc204801718e6)) (q (w 0xa8421f888d0742 0x89c4b28014931f 0xfb44c787ad1606 0x10c414f82a1087e) (w 0xfb61f788a48543 0x1b62218c7490889 0x2296222857716fa 0xfb2170c2e108c5)))))) (q (q (q (q (q (w 0xa841e68423114a 0xa841f8899f111a 0x49c5e743ed911a 0xcac1438551096e) (w 0xe8421a8a2b066a 0x2234150850707de 0xa841f8899f07da 0x172436042a1911a)) (q (w 0x13e409385530966 0xb0c16082bf0d62 0x762150c4230542 0x223a0ecca43146a) (w 0x188434986890846 0x60c2f143ed8542 0x203c33543f18be2 0x197a407ca550d4a))) (q (q (w 0x6644f3465f9016 0x223e094800e911b 0x1d7449248a58256 0x66c0758856924b) (w 0x26a4026888e92cb 0x1d5c2b7498f9646 0x1bb461a867493cf 0x30e42f74a358dde)) (q (w 0x16e2581c6750c1e 0x29341ca4b438252 0x6441e28856872b 0x6346014b65974a) (w 0xbb40cc848a96fb 0x202c447865e973f 0x19c44d3860a911f 0x309e34e86d91847)))) (q (q (q (w 0xa045a1c12b1685 0x19f452486169867 0x7bc1438a5a986b 0xcac3cd4c378546) (w 0xe9c5d24c39866a 0x60c5c6439b8736 0x60c33e4b8d83ea 0x11143684c518dfe)) (q (w 0xe9e1d3884e98af 0x108c62dca7f0d29 0xa8421b86890d1a 0x224c20b8b6c98d7) (w 0x21b44cf41038206 0x2db649886a6882f 0x182c639c0cf1161 0x3206569875c98f3))) (q (q (w 0x149e3688c450a4d 0x29fc3774c858dae 0x1ebc21189310e0a 0x10dc2118c851462) (w 0x28d63d78a349463 0x1ebc51a893117c1 0x149e5b085270eae 0x1b6251ac43718ed)) (q (w 0x1bd25b0c34d15ea 0x19d25f0c1f114fe 0x1843be4bcb9796 0xe1c1028bd10b62) (w 0x31e400b8c39086a 0x1df636e86290ce2 0x91c5e8cc37054d 0x7fc0f44c378372))))) (q (q (q (q (w 0x25cc44980610bf2 0x6e461b8637023e 0x18cc6398616986f 0x30dc00a801717c2) (w 0x1df45e587af0846 0x10dc5188c6b0846 0x1a7421188bc8efb 0x1df621b877d0d42)) (q (w 0x1c12149c2930de9 0x2e3437848bd9262 0x126c5934a318dda 0xa644478199173e) (w 0xa4e3f882928937 0xa4c34088bb0ce9 0x1ebc24d8015002e 0x1df4217899f0a4e))) (q (q (w 0x3062149c42318d6 0x69c1bb830f07e6 0xb9c0f781ff0352 0xa640dc888f14b6) (w 0x1fc4518449b8f5e 0x26b46208b611796 0xa4c24d8015002e 0x267c21787af0846)) (q (w 0x311a149c77d18d6 0x1e7c3d7849b987a 0x1ebe08185e68a4f 0x22ee0dc8a5b03fe) (w 0x5400b8a490c09 0x149c4d68c491176 0x1ab433586a10f3e 0x10bc4cf82930d3a)))) (q (q (q (w 0xa4e635877d0532 0x1852293c8b50da1 0x2d64368477d8a9a 0xa5c4908b5c9177) (w 0x26b644985e29243 0x1b4463f87d918ad 0x1eb43f888ba9463 0x175a3f8c4370846)) (q (w 0xa4c3f8801703fa 0x2c0a3f8c43718d6 0x21540b08a3106b6 0x1fc421b84230f5a) (w 0x234c6358293052e 0xd6e1498c6b0fe2 0xa5c0dc81fd14b5 0xe2451c8c668fe3))) (q (q (w 0xa04490840907a6 0x26a45dc297070e 0x12dc023833506e6 0x264c502812d0086) (w 0x15721b9c977052e 0x12ca502c4f3095a 0x110421a832b066a 0x2aac0d583729463)) (q (w 0x215450281710406 0x25dc14b88bb0426 0x1fc400b84371462 0x10dc6358293146a) (w 0x51442a437386b6 0x68c0154145852e 0x13e41dd83c5061e 0x21c50280f10aa6))))))) (q (q (q (q (q (q (w 0x4f40b0899306ee 0x1d7442a82e70066 0x267c2198437028a 0xdcc3f88297116e) (w 0xce635829306b6 0x17ba09ec1a512b5 0x51637786f10bfe 0x310a149c3a1074d)) (q (w 0x309c05081450e92 0x12645ab81a50356 0x118c5be8173002a 0x213c1dd83bd09f2) (w 0xa4c21a832f066e 0xa4e21b85070846 0x141c14983f5109d 0xeec3b542938066))) (q (q (w 0xcac25b8275109e 0x141c51584350ab2 0x31ac14988ad086e 0x213a149c0330a0e) (w 0xa4c2ae83350c72 0x105c019850718d6 0x190a019c0330a0e 0x316c34642939202)) (q (w 0x108c34483ed085e 0x241459143378542 0x303444d85571352 0x26a40268b2286b7) (w 0xf2448b88a286e7 0xe9e0cb8a6f10ae 0x83c3ca855716c9 0x2534074812c87db)))) (q (q (q (w 0x25941d383ed124a 0xe9c231835a874f 0x7021adc033066e 0x263c59183730a06) (w 0xcdc107835b0532 0x245c43143378066 0xcd419584b7037a 0xcc1cd8a31086a)) (q (w 0x63c42b4335886e 0xcd414c898f01d6 0xce019833718d6 0x30b219ac4090795) (w 0x12cc36043378ae6 0x1b3421b86b9066e 0x13e43c185530a0e 0xafc358868710ee))) (q (q (w 0x1c160800b001a 0xce15080330586 0xa8628b851d0e1d 0xa8433f85110d01) (w 0x1b74267870886b7 0x107c19f84468737 0x140c074800e867f 0x29ac11f43a78482)) (q (w 0x7c0f643ed8312 0x105e1068239001e 0x1c2a2aec01f1671 0x2fdc00a45738aee) (w 0x1d261618a828c87 0x8ca1dbc2d5076d 0xb641dc48ad8306 0x2416229853e9177))))) (q (q (q (q (w 0x2dc2492c3130cf5 0x17b24a6c1530e4a 0xa5c470496580c6 0x264e0fe8ab092ef) (w 0x2e5a4f0c1b913c1 0xb541a44a058876 0x7d41128af49463 0x8844e58052946b)) (q (w 0x2a0e1508b9707ea 0x1b6a581c437172d 0x18640678a05148e 0x12b45354b399506) (w 0xf7c1f185b696b3 0x2d962b2844896c3 0x23840dc846711d9 0x2d840fc82890d2e))) (q (q (w 0x2e1c1438b65079a 0x159432486c70df2 0x5454186190542 0xd6411080531672) (w 0x281436d8b030de6 0x9142b282a70642 0xa9a0fcca830c32 0xb9449a43218aca)) (q (w 0x8840298b7d109e 0x2e5c36482a10c72 0x1c2c0fc8b39002a 0x14c49d82a083f3) (w 0x14e11081f90d56 0xf341f789950de5 0x2e5c150856500a6 0x14e3858a050db6)))) (q (q (q (w 0x520fcc43708d9 0x90c0f782a1951e 0x7bc0fb82a0926b 0x265603081568543) (w 0xa944eb89350545 0x28164ca87bc926b 0x10042a1848d11f9 0x17dc1ee861904ba)) (q (w 0x1b6c38580530cfe 0xf7430c48fd8872 0x10e436d88fd02d2 0x10b422b4a838dd2) (w 0x44c1d48a9b05a6 0x10045e08a470192 0xf7430c80f304ba 0x1b6c029867f0d92))) (q (q (w 0x23f454186e90872 0xbba47ec4370dd2 0x2df41fe8a13004e 0x19fc21b895904b6) (w 0x23f400a843900a6 0x3244578a5691fb 0x95c3648a13151e 0x295e029867f0d56)) (q (w 0x18d2541c16d14bd 0x1c44ce816502a2 0x2b0c1f786e901a2 0x1b241508a45091a) (w 0x295c3328a830bee 0x1c2c21c86db04ae 0x1aac3d986190aca 0x546029867f11fa)))))) (q (q (q (q (q (w 0x6040a8829715ad 0x2a0c2fb82a1171e 0x1aac12b8a570cca 0x14c33f86c911fa) (w 0x7e421c86db0e16 0x7e61ce838c82a3 0x121a150c47d182d 0xe3624c895910c2)) (q (w 0x6944778abf08cd 0x10dc09b447d9426 0x7d4355415182a2 0x14c33f856513f2) (w 0x19fa243c1510de6 0x1f1c236805312b2 0x5a3e3c3cd075a 0x1b6a47ec1510396))) (q (q (w 0x1ba452bc0710876 0x55c07c82a69607 0x1f1c47e86191606 0x19fc2b289f90d56) (w 0x3e60a886f300a6 0x27e400a8aab15b1 0x1bcc029867f0aca 0x27e400a81fd02a2)) (q (w 0x95c0a886f30aca 0x23f635580530cfe 0x1b2447e8b531235 0x159435589f9002a) (w 0x54437980530cfe 0x14c0c4867e91fb 0x2ce607485ce9607 0x7ac569823f15f6)))) (q (q (q (w 0x19fc547846d1606 0x11b2547c6c900a6 0xd6448c4b038876 0x8ec0db821a96a7) (w 0x14c33f81970f7a 0x86e581807f0012 0x2df2581c0eb1671 0x65c11d8a0f05d6)) (q (w 0x1b2410d8b0308da 0x150a10dc0530cfe 0xd645a983cd1416 0x2a3c0f7856d0aca) (w 0x1b6c0a886f311fa 0x19fc56d870b0436 0x14c33f825b00a6 0x282e06585888437))) (q (q (w 0x284a547c1a515b1 0x246c3de80610886 0x694029867f0436 0x86c48d819703ce) (w 0x268259cc0530cfe 0x1eec3df84ad05ca 0x23bc0d6847d08ce 0xa1c59c81370d92)) (q (w 0x8fc12185650546 0x19fc10d891b032e 0x2b4a23ec8fd00a6 0x11f458181b7151e) (w 0x246c09b81971672 0x86e029867f0436 0x11f6001800901dd 0x2961c980a50fe5))))) (q (q (q (q (w 0xb742dd81230b01 0x2941d986490d8e 0x54c0ab806d00d2 0x291c32486c70df2) (w 0x111410d86650192 0x1594224835f06c6 0x1c2c0a886f30f8e 0x1992034c6e90fae)) (q (w 0x1992036c21b01f2 0x55c034821b14ae 0x7142c640698192 0x1994029867f0ada) (w 0x1bca029c0690436 0x1ba2034c15116ca 0x109422240a58876 0x1b1c37c858b0b6e))) (q (q (w 0x54437985650c92 0x121c121821f00a6 0xd7c1b1821b0cca 0x1c2c0a886f300d2) (w 0x86c33288fd15ea 0x23f42b289d70e16 0x14e10d86650e16 0x1994385848700d9)) (q (w 0x1c2a029c0530436 0x14c2b740699572 0x3e6262856e80db 0x52c1d281090185) (w 0x241418045029a 0x1c41a541098256 0x5a41c1845682a3 0x86e0fa870a838b)))) (q (q (q (w 0x221210fc2990c69 0x132c3e642dd8996 0x1f3430c434b8aee 0x14c21d80170dd2) (w 0x105c11f435f8de6 0xd8e0dc81890476 0x7f42ce88310d55 0x624535836303de)) (q (w 0x6e42b186c9157e 0x1b6a1c9c223185e 0x15ac2b1835f11ba 0x158c113843f0cca) (w 0x2c221d2c3930cca 0x10bc29d8635068a 0x18641c181c50aa6 0x10e436d86c907ba))) (q (q (w 0x2c6424684370dd2 0x86c26f84dd06aa 0x10e4260856b0ac6 0x30bc38583a50de6) (w 0xd161c98665097a 0x199212ac25511b5 0x186436d839307ba 0xd14355829704aa)) (q (w 0x10dc37484390446 0x12f438583a50de6 0xd1614b885484ab 0xe962258bff0ef5) (w 0x20c43648a5d0ac2 0xe4c33285630436 0x6542d8439384aa 0x13760db83ec890f)))))))) (q (q (q (q (q (q (q (w 0x16065f3807f001d 0x162e10680af0509 0x1f9a2c6c20d1679 0xb541dc45b78a02) (w 0x16ee22c88908773 0xe32324c1970915 0x89c350438d8322 0x2a2440589e08d8f)) (q (w 0x229402a46f98872 0x184038864280ab 0x1efe45785e68c87 0x22bc2f38a9b120d) (w 0x14344a78623085e 0x10e434e869b109e 0x2fbc21b869f01a2 0x2d5c55486508f8f))) (q (q (w 0x1a9c24c8313094e 0x13043b6829908c6 0x141c103890d097a 0x253c3118b8111e6) (w 0xf34225884307ee 0x1a7c34d80d10f8e 0x2fbc21c869d086e 0x188c4ba85e6894f)) (q (w 0xca422b876502d2 0x116c35384c10966 0x11943bd82d31566 0x141c246849d0d56) (w 0x150c3528a671306 0x100413289cb109e 0x10fc2b384a70c0a 0x10e434e84370d36)))) (q (q (q (w 0x47c2cb44a797de 0x129c3d54597824e 0x15942b184e8894f 0x1bfc24c88f68ecb) (w 0x119c166876508b6 0xe0436284c30e0a 0x242222dc6e70e16 0x1bfa3b2c5650ac6)) (q (w 0x19f406e87651176 0x210c60e849d12ae 0x1c2c1c0845b0982 0x1b6437382070a1a) (w 0x157c28087ab0d8a 0x10e421b85650ac2 0x2fbc21784a70af2 0xf342008b2e8ecb))) (q (q (w 0x1c2c424867d06d6 0x1db634a85010a0e 0x10043e3c8750c2d 0x1a54093876d109e) (w 0x4c25385790f56 0x1d9414c8bef086e 0x1db64a786168ecb 0x10dc373884f0802)) (q (w 0x116e260845a8faf 0x210c24e8957189d 0x1434283845b183a 0x10e436287d70a02) (w 0x45a22dc4370dce 0x17d40b4803704ba 0x224c06486170cfa 0xde0a9894f125a))))) (q (q (q (q (w 0x30740b4836f08ad 0xdc30b85f50ef6 0xde362894f1126 0xc4c22c84b30e09) (w 0x158c21084e90622 0x141c38583810aca 0x112c01b47d78a02 0x116c3eb855b0856)) (q (w 0x18cc3d586d90dce 0x10e421b876518ca 0xde253857917de 0x193a18dc32b0635) (w 0x34c335445b81a6 0x15d42fc44a78c0a 0x1d964e18c288aeb 0x15ba3d5c61d0505))) (q (q (w 0x2e1c30747d7806e 0x1fce01b86a10cea 0x3c2266c4cd0ddd 0x1b52418c4b30652) (w 0x229662088919186 0x14ec28489870db5 0x142426d856e8a13 0x10dc3678c4108a2)) (q (w 0x2a9c21c86b11536 0x142621c86d906aa 0xbba45dc25b15cd 0x2bb432b8489111a) (w 0x31142b748c39882 0x31ec21b84db11b7 0x1fac36a48dd8872 0x1b6c4878361097a)))) (q (q (q (w 0x230c46e856f0a92 0xd540d6819f034a 0x1b7456782cf0db2 0x10e463d843709b6) (w 0x230e57a80148fd7 0x6c434e809103d6 0x230c34e40918562 0x1154048820303fe)) (q (w 0x1fac21c8acf0db2 0x47c1b286288123 0x3743fd81530c16 0x7d432b81890ce2) (w 0x1a740d08181054e 0x1154048819d0562 0x1b7436786d908a2 0x1fac21c8c7b086e))) (q (q (w 0xd3444f86da8123 0x142434e89a30a92 0x10e463d81ef0406 0xd4127860a86cb) (w 0x230e15881b10d3a 0x230c0ff83650029 0xd9621c86dd08aa 0x230e2a48ba50db5)) (q (w 0x22941cf83a91346 0x62430580150232 0x1a741a6824f0322 0xd940d0819d0562) (w 0x1b3c22884550122 0x31ec36e8acf086e 0x1422048c7eb0872 0xe7c1d48bd51186)))))) (q (q (q (q (q (w 0x5408c8c4103ea 0xd341278aa10c16 0x1b7456786d90d62 0x68c63d843709b6) (w 0x6bc0d482b10d3a 0x115422887eb0122 0x1845f943658872 0x1d0432b81eb1542)) (q (w 0x6a4158869d06ca 0x11543f580910346 0x10dc36786d90d62 0x2f42048c43918f6) (w 0xd3451d43658372 0x12021cfc1970ce2 0x16c2284c8f705fa 0x11fc17e82ef0046))) (q (q (w 0xca44aa892a8e83 0x2a6c43d83750662 0x2bb432b8091031a 0x10e43588c410dae) (w 0xdd64ae86da8653 0x31ec1ba846111b5 0x10e421b84db0652 0xca463d88da86eb)) (q (w 0x1fae21c843709b6 0x1a74150834d054d 0xac454b80270e22 0x6a40ed82ef1536) (w 0x142418388a30122 0x1b64358843706ea 0xa8622a843918f6 0x31ec3f5895f1061)))) (q (q (q (w 0x1b54247832906aa 0x10e436e86d90542 0x29ac0dc8bd4860f 0x10dc26d82b10872) (w 0x118c194845518f6 0xc1e21c82a1060e 0x31ec183872f0d39 0x1b54247832906aa)) (q (w 0x17ac36e86d90542 0xd5463d88510872 0x1b6436a848f0652 0xc1e15084390dba) (w 0xc1c00a879709c1 0x123c194835518f6 0x10e436e86d90daa 0x24454d42a18542))) (q (q (w 0x24621c86b10542 0xe7a150c16d1525 0x28ec33843078302 0x2432194c181032e) (w 0x10e44cd842b0aa6 0x19c21a6c461086e 0x34406e860b064a 0x242c36a43258192)) (q (w 0x2e9443b850108c2 0x19c412485b686eb 0x12da1cfc6dd0c16 0x4a44974317862e) (w 0x152419286da88ab 0xed42b785099346 0x10e421b84db0d9e 0x15bc28481528b6f))))) (q (q (q (q (w 0x10dc26d86cf0a13 0x57c314811f0872 0x24b433845eb8872 0xf342f584568e23) (w 0x47c28445b78b6e 0x136c367842f0c52 0x14262db8439086e 0x2e94107855705e5)) (q (w 0xdf421786290e22 0x24428483810db6 0x10e421b86cf18f6 0xbcc21c8bd485e7) (w 0x10dc63d860b09b6 0x136c5ea42f38872 0x16de21c843718f6 0xa642b084c111b5))) (q (q (w 0x1ac41c1843709b6 0x17ae0af84570872 0x18a408f832502a5 0x1b6c17985b70bd6) (w 0x1b3c30585090702 0x10e40488c7b086e 0xe2c1ba839e8123 0x157c02a850b000a)) (q (w 0x152436d842f0532 0x1b7436786b1188a 0x18a42b78439086e 0x3dc1ed8bd5129e) (w 0x1b7436786d90122 0x10e463d843709b6 0x277c0c68b3a8123 0x3de0dc843908c2)))) (q (q (q (w 0x11644ca80c91419 0x6e43de81971466 0x287a179c6cf0702 0x28cc22c849102b2) (w 0x1b6c26d85b100c2 0x1b3c33880dd0372 0x31040c6865682b3 0x1b6c179815915da)) (q (w 0x15ac21b84db01ee 0x310432b8aed0dae 0x7b20acc4390122 0x6040d984591466) (w 0x824119827309de 0x1b3c06e81270702 0x2aea179c439086e 0x77c4ef43259466))) (q (q (w 0x24bc0b580090562 0x90c12482050c16 0xc1c19482330d3a 0x1b3c06e84db0dba) (w 0x6042308439086e 0xbcc36d8461064a 0x15ac21b84db0ce2 0x310432b8aed0dae)) (q (w 0x10e40ac86890122 0x108c5ac855a83bf 0x14041028b4111ca 0x116426d84e909de) (w 0x1b3c23086db0702 0x65c1928439086e 0x195c0ac868903be 0x15ac62086d715da))))))) (w 0x24621c84370122 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1582191371073917348503010435743750),(9,117660630597718),(10,1425454),(11,15033811097),(12,126456051982451),(22,119309226336310),(25,133605495595214),(27,1572993),(31,117660227911766),(41,16241320050),(42,73450914385105060206190726),(51,355820107844632593),(52,8928800659505855479855),(54,1089941486756053102),(57,73146875099735434166681735),(59,13825851503),(65,73450914551752541345341593),(67,113261375783055),(68,117659959230615),(72,16644841550),(74,66498631687124958158471313),(75,62126769537071),(82,133054799429718),(83,65289816507427531120648328),(120,1062978719843991756),(121,1121523314298642585),(123,8966176092743968186543),(124,576527830432489579),(127,8966176081197418266670),(129,4464643551073390944273),(130,9187523489936329597081),(132,8117544776917985763467),(134,133605897912431),(142,3959660558),(151,12483526811),(152,1117005969500332110),(155,136355683942519),(158,16712097969),(162,1053965467771469903),(163,8966171565502290649262),(168,495439394686681135),(174,75264635291042613279785112),(190,102266795638811),(191,1819509228529090594),(194,1324114368627269638),(195,8744815161657947283634),(201,127008761372807),(226,68010194857576208979402897),(227,9003105611335123452051),(228,119304729845782),(230,1116954284601581623),(234,136905506873497),(235,53330676514872),(236,7600923328669009961002),(237,15503999161),(238,74960485185556822413393984),(248,544997681681326127),(249,837769591551082543),(252,134706416476306),(259,136905506914492),(261,11289920815357093109778),(269,1089933786348920879),(271,1089975026222776348),(273,16241868923),(274,4390680905253208326191),(275,824229107063062575),(276,133056611958907),(277,544983388030165042),(293,5302083631),(296,846779546228940855),(298,1090001414233481330),(305,4501523500931586908202),(311,453131393819600686969470279706),(315,544988885588303920),(318,6936818046012461760659),(326,74961665777177539824697440),(329,74961887156120822445719608),(336,1013416031581241489),(340,1094498417932353582),(345,80273610948675),(354,14794739153262386675778),(363,495454788252196878),(365,103366643826710),(366,549504033309073455),(367,12027736550504451858438),(368,1121530463339176129),(369,7674777890850203615367),(375,963883583378350214),(376,1035941177416278150),(377,4685793744356220434237514360250423),(378,1035945575865442438),(379,102264782938136),(380,38690090871215908446724152),(384,1049465170840576134),(385,7416487435122425118868),(390,67625804259353),(394,15704481904),(395,1062978718434410635),(397,121509860958346),(398,128656552321162),(399,128656686538890),(400,65425304387632),(401,62126769504304),(402,8523413693231168610470),(403,3800470679781707800623),(406,601709891823448838970495361158),(409,53198639723788536736989320),(410,5030592243830799285141530316308630),(411,544994385294123063),(415,38690127733175009847926810),(416,8633923006042299809963),(418,12953542816),(421,4353940561485499850777),(422,8966176092743968465090),(429,136355683680375),(431,73148277160370875917025390),(432,73450914556265487358607560),(433,71031550081334360990408842),(434,71031550081329409496195128),(436,126458199982199),(437,136903694696631),(441,1094478076094898315),(443,123159329751184),(444,8634116660276386717862),(447,5838921754),(449,1013429226861772953),(450,549505682912428097),(451,133605092925618),(453,117661972979858),(454,75264155684703897294135430),(455,133055269986450),(456,127008761061542),(457,8929237542205150609473),(458,9150404781119571165263),(461,1117021364273741935),(465,133605831155925),(466,1121520017106026679),(467,64986920965243517535568010),(471,136904701059161),(475,896281202939060246),(476,896281202871910422),(487,106115422937248),(488,70729798237272470224715911),(489,10470252679),(492,136355684106428),(494,47834057793561),(496,47834057613329),(499,136905574113464),(501,1121515068162851000),(502,100617059385494),(504,8486322008206566809616),(517,1117025762320244814),(519,1058470171071824015),(523,480377259277109102104450097290),(524,116009685147786),(525,576525631073411131),(536,105559626580056),(544,133605831139541),(545,1237006),(554,73450582433783175621877915),(557,517962341498150937),(558,8633913992245169733770),(559,544999333096251417),(561,15705358563),(562,16242229475),(563,16242262243),(564,8523328107792261324935),(565,576527280676577368),(566,133056343752823),(569,1089999767046414422),(570,4058752127206894788655),(574,117657945956491),(579,8670811988390866698375),(585,136904701329591),(586,1621361843598311496),(589,8634004073581015646272),(593,8375371313497647243346),(594,8929066404873044705419),(595,7084369463005371957271),(599,15503999171),(604,1121529913650462902),(607,495439944778072081),(614,1053965465556934752),(620,316949526648496158049571446840),(622,842273747377504395),(626,1819521877275213875),(630,4501537042520552955954),(641,968374537145409671),(642,58830382293021),(659,74961887327300491655364664),(660,1099011914909302966),(661,1089995916877168823),(662,38690090871222506590363704),(665,96768768458887),(670,9187573050975391776947),(674,846779546229506194),(686,824254950485975175),(697,133049564938337),(698,9150233614644098236432),(702,14351864145614343323654),(703,128657893843040),(704,62569069289981063516536975),(705,1747451634491162658),(706,282280554242613596177798807570),(707,14942159963120948363279),(708,15089733908562725388294),(709,842273747041968275),(710,842274297670353043),(713,3318037),(714,1769969632628015138),(715,105565800366107),(716,14499591248083033849922),(717,3187015),(718,846779546028261515),(719,101712409403439),(721,3186995),(722,14315123807345938333762),(723,864776896872423488),(724,136902151209135),(725,6862837384142958477328),(726,8670987644721400709314),(727,102260353384506),(728,1058448728514674830),(729,9150422813660022513722),(730,1013429226123526328),(732,124804368777350),(733,124801751048234),(734,133051108515864),(735,100066027552782),(736,12953297049),(737,1035908187906162790),(738,864791741755744320),(739,436896998114123801),(740,58830046748698),(742,828762948495417479),(743,1089951383434608754),(744,80273610948720),(745,9187532511980132303042),(746,752161614132011022),(747,106115422879897),(748,1116972981198831736),(749,1053922586415644778),(752,8929061901822569136274),(756,657604719695413264),(767,62129588264977),(782,1269774),(796,1121515618656944322),(801,101715966287887),(804,1040455772025577647),(807,63227824889878),(813,102266796204086),(814,15705358447),(815,601697498931764164178862096518),(816,6973711533054597242934),(819,128655075270710),(867,8265006136764238659631),(875,15705161839),(880,576527277119471671),(892,8670987651866951114927),(894,1117021365884346474),(905,508960089509019718),(906,126457662546031),(907,9150638973249540505710),(908,70126220951343373106135234),(909,15436464239),(910,11677851751),(911,495422350444281873),(912,15503999153),(913,9150621011629736509529),(914,483350),(915,136351925075990),(916,1117015863091658841),(917,1053944579668443311),(918,977399330331181209),(920,70376663924795),(921,102816619348115),(922,12282380438),(923,576527830633816167),(924,544971292731129894),(925,15839617219),(926,129757137608891),(927,136905506873557),(928,4766938253770728806273945974562991),(929,85769423954013),(930,5838954551),(931,136355146326136),(932,16376553667),(933,136354878636151),(934,1089999766509469807),(935,483342),(936,63227824889881),(937,136351656632407),(938,136353804632183),(939,136354878374007),(940,1053921484756082714),(941,576527279267176528),(942,8965991420966902775942),(943,38690090871220856651710520),(944,1062978716488294539),(945,3691192334),(946,1116998272919207993),(947,1044962122311065775),(948,1121523864993988761),(949,136905506832562),(950,83570400616477),(951,102816283861146),(952,963850593868234838),(953,128658296496230),(954,864771402066083904),(955,1008886590141939808),(956,837749804301860987),(957,123709890822338),(958,128653062004760),(959,1053944574902657067),(960,963875885588340800),(961,819735405792378934),(962,9150548936445525671993),(963,1040432131183337622),(964,9150593984536427307062),(965,837748699420827695),(966,1089999768120123498),(967,1117010367815278650),(968,136905506881720),(969,136904701657303),(970,103366643826827),(972,1058448728581857446),(973,1062978718233223343),(974,1117025761380720704),(975,1116998272918937664),(976,1117015865104982112),(977,1089988770453708864),(978,136905506963634),(979,1094504467595583658),(980,136905507012824),(981,103366643761166),(982,16644833409),(983,475412500879735703284944068672),(984,136903694680241),(985,1121520015226888345),(986,1035945575462789254),(987,15704998011),(988,15436636271),(989,1044962120432017583),(990,1040432130981970062),(991,864770298594459670),(992,5838954521),(993,15503745190),(994,783706608773414958),(995,83570400616474),(996,927821796849270862),(997,8634085096041432768608),(998,4722897968105324732441),(999,842269899086766219),(1000,12483526670),(1001,106114617491598),(1002,106115154436238),(1003,105561304514670),(1004,9150512885652569923662),(1005,136351925075995),(1006,15704899695),(1007,9150593984535890436142),(1008,1053965469784858720),(1009,123159598211216),(1010,106115490062496),(1011,4722911482202070384665),(1012,517946946456313882),(1014,38690090871222505516236825),(1015,4353949547791886106646),(1016,1058452578013503663),(1017,8265006136216093720636),(1018,797197610338533390),(1019,55616491363022193669849224),(1020,62128917250065),(1021,544983387358937113),(1022,1053968771004096598),(1023,97315369525308),(1024,806209208243904534),(1025,103912439291960),(1026,963849490866233366),(1027,6457126129003051622456),(1028,1116998270905163831),(1029,846779546028187787),(1030,4722911482202070376473),(1031,569514684835354519770178641962),(1032,129207784136843),(1033,129207784038539),(1034,702640713217318928),(1035,96216797241383),(1036,1058448728581857422),(1037,644075223075119146),(1038,1117010365802012700),(1039,136355885498585),(1040,463901001410535438),(1041,531455546046693401),(1042,545000429789265945),(1043,1008885487811026959),(1044,11745443982),(1045,96218408689806),(1046,1008919578712080480),(1047,977391632407462054),(1048,1062978719844016334),(1049,134155184119995),(1050,869297544769233046),(1051,8744553898448700424272),(1052,905332938857906342),(1053,95667175825457),(1054,79169199677487),(1055,9039481123398356893752),(1056,83568722632727),(1057,1121520016837673154),(1058,35667370430758769427669039),(1059,70424282919606135317520431),(1060,522480784532529207),(1061,58337607564875981765623830),(1062,797203662082244711),(1063,16712106200),(1065,684627416971264024),(1066,12953551008),(1067,1094477526070509718),(1068,529881862313108488206638432270),(1069,1094477526070542490),(1070,15839469781),(1071,8264979084929233961056),(1072,977398780709625990),(1073,133603213631638),(1074,828762948562706567),(1075,508960088569380911),(1076,67624327675960),(1077,553996086655246361),(1078,136905573982409),(1079,133603213631511),(1080,8154384215269987958920),(1081,1269782),(1082,5838684185),(1083,1094498968359362743),(1084,70376865292398),(1085,127007620407462),(1086,1099011915513651410),(1087,47832715468825),(1088,4464621029226963206169),(1089,66524816048184),(1090,549504033309442113),(1091,47832514355250),(1092,8633760844016094396440),(1093,8486466144290800091246),(1094,1040428282691068039),(1095,73449401725068867697614982),(1096,69520835262927375776276558),(1097,5301813265),(1098,70376663924843),(1099,576527830432210991),(1100,576527830633791591),(1101,1099011914909311159),(1102,1121515617918664857),(1103,1094477526137757862),(1104,102265051013167),(1105,15503999174),(1107,4353868498392762998809),(1108,1062978718233125003),(1109,102816283967515),(1110,4353895502396998934550),(1111,5301780497),(1112,237590),(1113,136353804116080),(1114,74961887246206007857758264),(1115,1058449279075721355),(1116,1035923580397764726),(1117,1121502972125511855),(1118,1053912689468637263),(1119,113262180294678),(1120,106115221422225),(1122,73450914385104509913620614),(1123,8634112124787297796143),(1124,106115221397649),(1125,1099007516795838658),(1126,75264598406567164418392216),(1127,8965959893569615552647),(1128,12282175623),(1129,106115422724249),(1130,106114684526745),(1131,4464643520833666621462),(1132,117661972979895),(1135,531478088182710297),(1136,1089974476467519658),(1137,1067482318531788994),(1139,842273746773524627),(1140,116010826260627),(1141,100617193570454),(1142,136904701657304),(1143,127008761127095),(1144,136904701657271),(1145,136905507045596),(1146,1094503917571088582),(1148,1040455772629491847),(1149,927843788289073174),(1151,3691200537),(1152,1117019163908300858),(1153,576496490122706969),(1154,1121530462734844065),(1158,1099011914909532372),(1159,133606502310101),(1160,101167352135815),(1161,181855382048789458900420213348846143520070603411497105),(1162,1116992771199787037),(1163,1022435325195247754),(1164,53332220182593),(1165,136355684073591),(1166,38689795678274733222780945),(1167,576527829895405623),(1168,869297544366358674),(1169,6936818042712114741386),(1170,1053942373665038390),(1171,6604483882421463040082),(1172,98414478458939),(1173,74962330098708305973674178),(1174,5838921757),(1175,1094498968627724434),(1176,70376663900239),(1177,4353949547791953354777),(1178,69822624243674542282121276),(1179,576527830633791575),(1180,544988885588344857),(1181,136904701575361),(1182,62127709175825),(1183,1040432681274515591),(1184,128105386918038),(1185,5838921742),(1186,128654538793103),(1187,576527830633791543),(1188,12012978235),(1189,1053945679448522926),(1190,12483526678),(1191,5838708761),(1192,819716710671704111),(1193,7932924206094562181166),(1195,136904768684215),(1196,136904701575351),(1197,136905506619569),(1198,70376663965806),(1200,66526292623385),(1201,1008919578711687215),(1202,963849490866233359),(1203,134155184070813),(1204,127005942538390),(1205,7158129430352400441490),(1206,1098999263947923512),(1207,102266795638806),(1208,616564265231199967617458257975),(1209,237582),(1211,1089977225246589098),(1212,576525631207882859),(1213,101713416036400),(1214,1089933788496756815),(1215,508965588275159110),(1216,136355683164272),(1218,5838675982),(1220,126451824091248),(1221,10402586679),(1222,1089997567486255182),(1223,73449401725068868234485894),(1224,113811668074550),(1225,136902151200943),(1226,1171478),(1227,16712098008),(1228,101713416036412),(1230,1121502422705299616),(1231,121509458231453),(1233,113262180917326),(1234,12483256432),(1235,508942495712141337),(1236,1094478076094898330),(1237,7933054826979652026503),(1238,819734302320672794),(1239,1094477526070608022),(1240,136905507029180),(1241,75264598438093461523185876),(1242,1117015867454570701),(1243,1094477525197996179),(1244,1040455772629557383),(1245,1044962121035997319),(1246,133055471313042),(1247,127558852591793),(1248,770176012641493006),(1249,1116992773347090489),(1250,1058448728716075162),(1251,614087779583049866617788309562),(1252,102266796114007),(1253,136904701575321),(1254,1094503917571096746),(1255,74055672636498179599646886),(1256,576522879072960529),(1257,4058765624810899111983),(1258,5301985306),(1259,576522879072960559),(1260,117269494144196338226946082),(1261,127008761110705),(1262,576523981604839483),(1263,1058470171071824010),(1265,128655075172406),(1266,1171482),(1267,9150620988538381877358),(1268,5302083601),(1269,1058449279075868826),(1270,4543735175809403536546901261418632),(1271,1090000317876617386),(1272,1094503917571219669),(1273,119311374639250),(1274,1094478076094660755),(1275,126456051916854),(1276,869295341987176495),(1277,127558852821167),(1278,864791189852258333),(1279,8117414157133615882380),(1280,1058459725509836934),(1281,127005405601962),(1282,1040432130981969942),(1283,963853890657984601),(1284,58639691477378641496760458),(1285,123615100178949695544049670),(1287,873796744135131270),(1288,8966135548799832473746),(1289,1040432681274695830),(1290,8634085135073625366571),(1291,8634085150470546735193),(1292,127008761372873),(1293,126458199466096),(1294,1035945572509343772),(1296,1040450824424702118),(1297,9039449596551362306104),(1298,1040455773166624934),(1299,614082944101267448821977718832),(1300,7896044216647773003834),(1301,1099001468609331356),(1302,7895909108658951888924),(1303,4722875425365357355033),(1304,896276804355612686),(1305,8523413693231168536719),(1306,4390834039735837974575),(1307,508942495175229454),(1308,103366643605651),(1310,8486511180284925698087),(1311,1035947225669755014),(1312,544971292999614493),(1313,113259361722383),(1314,4722875446807444717585),(1315,5301985302),(1316,43434400669721),(1317,4464643554371925901368),(1318,62128917250127),(1319,48384350765111),(1320,74962034820175094168346721),(1321,1117010364996706320),(1322,927847080649941007),(1324,508965588275159054),(1325,7158183480145401471146),(1326,136355684122812),(1327,106115154313361),(1328,1008923974476496910),(1329,8523413693231168536710),(1330,1094503917571063974),(1331,8486466157489234174016),(1332,1094503917638443174),(1333,12416573610),(1334,121510397894802),(1335,1094477526070583435),(1336,113259362132049),(1337,58032903917492130325921817),(1338,9150593952648576835612),(1339,4169459600052776476686),(1340,102264246067216),(1341,1008908581582118970),(1342,554659401781061525331895910442),(1343,62128917282895),(1344,7084252356221592076352),(1345,123708011634833),(1346,8929093428670436401312),(1347,101716638163086),(1348,8670987641421523443850),(1349,1058470170803527855),(1350,129205167136943),(1351,1089973376687415471),(1352,16376479932),(1354,123709286932626),(1355,1040455770549117063),(1356,11745239175),(1357,1013426478418247825),(1358,1067481219825541326),(1359,96768768532615),(1360,7158165463547868733606),(1361,1089973372995944558),(1362,136905573728423),(1364,128655344214191),(1365,106115422945456),(1366,117655663566870),(1367,53330676482096),(1368,136902151200944),(1370,1094503917571219657),(1371,136904701657263),(1372,576527830432489519),(1373,1040455770481934478),(1374,545000433682071611),(1375,1058448729051627695),(1376,9150422813659485626426),(1377,1121523865061171383),(1378,1269911),(1379,1117015867252736089),(1380,66526963761232),(1381,7158178974346951868550),(1382,106115154436256),(1383,117112015798416),(1384,9150593984536695742522),(1385,96768768655499),(1386,106115490054319),(1387,1089973376754573478),(1388,1089973376754573487),(1389,101167352111254),(1390,7969961814928219381895),(1391,8117414157133615890576),(1392,15637799054),(1393,38689795687284129957158929),(1394,136905507004609),(1396,128658095595687),(1397,58639839069350577686372486),(1398,15436726383),(1399,9150548930944343949422),(1400,1008925627905581208),(1401,12953264273),(1402,62126769504303),(1403,96768768458791),(1404,97313289150520),(1405,101167351849095),(1406,136905506619559),(1407,1099011914909589718),(1408,1062978719843827886),(1410,8265069165717538734161),(1411,549502382296875034),(1413,85772310077578),(1414,101167352135855),(1415,130302598029450),(1416,1040432681274704047),(1417,837755298436825143),(1418,1089999768120082543),(1419,8486321999414836445243),(1421,7121289990348647784615),(1422,8670843516337842946223),(1423,123615100178949695544115210),(1424,4464634545523806445655),(1425,1094478076094898346),(1426,1094477526137757831),(1427,8634121186418619629703),(1428,106115422945455),(1429,136904030462136),(1430,136903694819512),(1432,1121524414548639938),(1433,136903225057464),(1434,963853890859434072),(1435,75263934283242612441890950),(1439,968376736571383955),(1440,1040432681274720431),(1441,1022419930287661190),(1442,106115422945447),(1443,1058472918978617519),(1444,576527279267217495),(1445,1089998116370202807),(1446,100617059246230),(1447,96768768688263),(1448,8486430115490425069607),(1450,495422350444249105),(1451,136905507012792),(1453,58830046748731),(1454,106115422896298),(1455,96768767647783),(1456,123314123386405014953541657),(1457,126456320450662),(1459,117659959230487),(1460,517946396499173398),(1461,8633913996085943459883),(1462,8633940988001188962368),(1463,126456320352314),(1465,963872585039691799),(1466,70729761325729785745686542),(1467,1117015867252408409),(1468,1053965470590263392),(1469,66528171712537),(1470,136904701427887),(1471,1058442681200550027),(1473,544997681681260569),(1474,97318524502158),(1475,576496490458308633),(1476,4464621029226963279897),(1477,968380582781444234),(1480,576527830432407599),(1481,1035908187906162799),(1482,3154296849),(1483,133055269232695),(1484,128655746359360),(1485,8966135548799832473751),(1486,936836693155233932),(1487,1040455773166362759),(1488,1013416031648342161),(1489,106115490046127),(1490,1099011913835569335),(1491,463918595744325646),(1492,3154329617),(1493,56523849801488973494083598),(1494,1171515),(1495,58639802157838136153030790),(1496,601697498894834647785387901073),(1497,837770698042949747),(1498,100617126535310),(1499,133054732394574),(1500,1121529913650503862),(1501,113811198918795),(1502,6752197464743073595478),(1503,70729798237268071574225031),(1504,1121530462734844057),(1505,1121529913650503855),(1506,783705508590133308),(1507,129206509478058),(1508,963853888912809998),(1510,106114617417881),(1511,770182610516664346),(1512,58639802121816484214218808),(1513,117659959230523),(1514,7600896298275690102862),(1515,55616380669045303061651592),(1516,8523413689380864647334),(1517,806211407468380186),(1518,968376736504135827),(1519,105565599522880),(1521,74961887160654662267519095),(1522,136351925100664),(1523,932341341542989959),(1524,1008892084881121335),(1525,1053968769527701568),(1526,8634112134683976319087),(1528,85771570864144),(1530,85769423872055),(1531,101716570980494),(1532,833261598239883329),(1533,1053955571093291126),(1534,128105454166166),(1536,8707921652069984190620),(1537,136904701427878),(1538,544757697290689817830759743628),(1539,1094498968694833299),(1540,553978492321456153),(1541,75264635291046463315312792),(1543,927841585306730550),(1544,1089998118584795319),(1545,100617059180686),(1546,100617059221646),(1548,9150404799263593209904),(1549,102816082411659),(1550,116561924391024),(1551,133603750527158),(1552,534854175943384603354314457224),(1553,62266395009605503776464943),(1554,1121529913046384852),(1557,128656685785167),(1559,16242262139),(1560,1117019165250478158),(1561,8375668589010365948038),(1562,819738702581981231),(1565,3959873561),(1566,1053955575388168256),(1567,601697498747260694643942219914),(1568,13825335343),(1570,128656685883470),(1571,8633940988001189216320),(1572,1035941176878686272),(1573,119304595709969),(1574,9150404794861318774800),(1575,100063075033114),(1576,1035927977369919527),(1577,70376462598231),(1578,1117019164310954048),(1580,1116971880478793754),(1582,134702188167317),(1583,105563585773582),(1584,136354877857904),(1585,85772310036623),(1586,10469900315),(1588,8264717858555103248431),(1590,1089998115900424375),(1591,74961001694390886280839246),(1592,65289927079803932852248712),(1594,14429905049),(1598,136355146375274),(1600,601697498894834647785387901062),(1601,9150233649832362909775),(1603,9150621011631749840955),(1605,9150593980136367595612)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2083891 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19c20acc25b1681 0x13bc10281590412 0x1b6c1c0851b08b2 0xbcc33841598d9e) (w 0x298c00280270bc2 0x268c04881590916 0x1b3c36d851b0d12 0x1fba0acc439086e)) (q (w 0x65c33881df81ba 0x146c34481590302 0x10e421b86cf0db6 0x77e28d81de82b3) (w 0x1a22119c2570fad 0x10e421b86cf1092 0x14040e4853e85e7 0x10dc367809105e6))) (q (q (w 0x2b6433880dd0872 0x10e436d84370d9e 0xc1e13080368393 0x1c540e483298ade) (w 0x268c04886d902b2 0x10dc36786db0a36 0x2d440ef41598872 0xac43eb41c98ce2)) (q (w 0x2b5c0ce836b08a6 0x268c04881c90466 0x1b3c36d851b0d12 0x56400a8c41086e) (w 0x77e63681c98872 0x19c4179850107cd 0x10e436d809103be 0x5462083290392)))) (q (q (q (w 0x1b3c36d851b02b2 0x10e44d18091086e 0x726183809082b3 0x21d4338825d0c15) (w 0x24421b86cf06fe 0x77e21c8689024e 0x49c21b88750d9d 0x1c5444842338d12)) (q (w 0xbce21b86cf0db2 0x566048850702b1 0x5645e088750c15 0x49c04884370d9e) (w 0x56621c81df0d12 0x210a0efc43905e5 0x141c3d482f39196 0xca621c86b1188a))) (q (q (w 0xca40ef81c916ad 0x16d42a141df8122 0xdc14b826106eb 0x193c068860a873f) (w 0x15ba1f3c3cd0802 0x77c36d8549073e 0x1b6438a86d50a3e 0x24421c84370d9e)) (q (w 0x11644b841df82b2 0x19c406e83b90902 0x146c2a4840104ba 0x10dc36786db0702) (w 0xee4240439f8872 0x128c36786db0a36 0x1b3c36d851b0a02 0xee41f3853a8773))))) (q (q (q (q (w 0xe041cf860b01a2 0x10dc36786db0a92 0xe7e0ef80910872 0x2e943dd81c713e5) (w 0x293c1d9867105aa 0x19c20e3c3cd0d9e 0x71c1be8ba5123e 0x182c1b080d10dae)) (q (w 0x1b3c20083fd0a6e 0x77c0ac8439086e 0xe7c0e480910652 0x71e048839f0f52) (w 0x150c1f38b570db5 0x10e421b86cf038e 0x24424c81c78122 0x6a415880368393))) (q (q (w 0x1b640e487150ade 0x72621c81c708a6 0x1b54338847b113d 0x1e420efc51f0a46) (w 0x71c0ef80910392 0x10e421b86cf02b2 0x141c17987908393 0x77e21c86b1188a)) (q (w 0x1e4421b83f71365 0x71c04881df0392 0x77e179853e8393 0x1c5455588850d39) (w 0x146c21c84990352 0x1b6c2a484370d9e 0x2440ac81c70392 0x71c0d684390db2)))) (q (q (q (w 0x566236856e8123 0xa5c37c82c30fe1 0x177c1f085fa838f 0x45a0e4c16d02d6) (w 0x7c08842f3834a 0xbc050809f027e 0x4fe14a8282805f 0x1832112c2250641)) (q (w 0x1b3c21c80171206 0x72c3398565044a 0xd445fb8b56844b 0x1d540c68b7d0932) (w 0x2e5c1b48225002a 0x1832112c43d0ce6 0x90c12285430802 0x15941128499054e))) (q (q (w 0x896339875506d2 0xd4414ac02305dd 0x19cc5ab8b968643 0xca634f875504c2) (w 0x1d541b48499044a 0xe7e00b8406844b 0x120438c82ff0872 0xece24c86b511da)) (q (w 0xca21dcc4990f51 0x5424c86e703ea 0xca61b48755044a 0xd4401188610f51) (w 0x2adc5748b7d03d6 0xda424c83291786 0x7bc3398b970eaa 0xc845fb4225844a)))))) (q (q (q (q (q (w 0x2df43d48b5705fe 0xeca190c499031a 0x1a7a194c8ed0746 0x196414b803713ae) (w 0xc8601f82870642 0x72c4d884610651 0x545e189b08653 0x15ba190c3210652)) (q (w 0x5ac00b4329844a 0x15c411288948767 0xc8437284c50dd6 0x184518848887c3) (w 0x63450181ed0352 0x76c3908aaa87cf 0x7c434f447b88c2 0xc84375867308f6))) (q (q (w 0x7c632c803f07c2 0xc860c683911405 0x11840f883918372 0x2f420f8c03f07c2) (w 0xf8601b869f0f0a 0x1ad40dc84b90fe2 0xdc5134491807e 0x6944ad84a38d3e)) (q (w 0x1baa26dc1ef03fa 0x2ac41218a911446 0x89401f8aab052e 0x200c41f8a9089d3) (w 0x8943758785091e 0x136c274869f006e 0x13a60f886e30922 0x29ac284cafd03cd)))) (q (q (q (w 0x141c3d28a9104ea 0x1a7c0fd84a28a77 0x136c29d84e88947 0x128a248c03f0922) (w 0x29ac0fe81a916ae 0x118c0dc81ff0bda 0x128e01f81f10922 0x1ad43f88afd07c1)) (q (w 0x6e425181e7033e 0x7c401f849108c6 0x28bc555869e87c3 0x1b7c00b85770c1a) (w 0x19cc01f80710122 0x80c34f44918cb2 0x183424881ef1206 0x24436f80170aee))) (q (q (w 0x1964339896500e2 0x128e112895c8923 0x136e01f82031555 0x27ba274c89d0f21) (w 0x7d4410453b89c6 0x16d632c86730d3e 0x16d446081671791 0x124442c84910ce6)) (q (w 0x196426586730306 0xa5c4e088e08307 0x132c2f6896503ee 0x1b8c01f81f10cb2) (w 0x55a248c4db0306 0x128c37444db96ce 0x60c37184cb03e2 0x60e32c8491006e))))) (q (q (q (q (w 0x60c1218af50cb1 0x18ac0b087e483e3 0x2d9c0a98297023e 0x60c0f8869f04be) (w 0x201432c4491807e 0x128c12f8b668947 0x7c434f81830922 0x60c1f086e88307)) (q (w 0x894264895c83e3 0x2f1c1f54491806e 0xfc0c186b50372 0x1b9423980f887d7) (w 0x2f1c44e83ea88e7 0x90c35a84910d9e 0x19cc122860d0f0a 0x138c23981b90d3e))) (q (q (w 0x60c01f8225006e 0x1842d843eb83e2 0x6645f3449182aa 0x11cc35a83648333) (w 0x1a7c0f884e307d6 0xfc0c18225006e 0x151c2628328844b 0x264c37543298dca)) (q (w 0xca401f81830ae2 0x60a0f8c1f1044a 0x7c40dc897707c2 0xfe01f8183044a) (w 0x1b9a0c1c2471105 0x1524355403f807e 0x8963b282a283e3 0x19ea194c29f0fad)))) (q (q (q (w 0x67c15843e18b92 0x17d4331820103d6 0x18401b806500e2 0x19404842018122) (w 0xdc100816d0bea 0xfae14d88548403 0x31940aa4473806e 0x18ca239c20108e6)) (q (w 0x11cc37844a38eda 0x16d623089de88e7 0x594632820102a9 0x806378803708e6) (w 0x15ba189c313097d 0x2c6c13e44738cba 0x7f41298aa084fb 0x201a25fc6c50312))) (q (q (w 0x2b6c0c48243006e 0x25e22dbc4bf0d52 0x16dc0dc87050dae 0x17443858bf70102) (w 0x12fc01b84dd041a 0x62442b898115b6 0x6241208adb04b6 0x3244ca8bf6897f)) (q (w 0x8ec11bc4bf046e 0xa9435444dd8312 0x79c0f781fd006e 0x12fc14384dd0472) (w 0x7b4023841689bb 0x137413f82830472 0x137625f84178d8a 0x11ca2dbc65d0fad))))))) (q (q (q (q (q (q (w 0x9d40dc82371682 0x21da239c4dd006e 0x227c0cb841908c6 0x11ca2e4c1b70372) (w 0x1c2c2a389810faa 0x1c1425f82370b92 0x2a82239c4dd0372 0x1b1423981e303c2)) (q (w 0x2822239c4dd046e 0x1b140db823703c6 0x276c2db45e1897e 0x119c4c081eb03fa) (w 0x8dc2e4870b0a8e 0x17840dc8705097e 0x9f43eb45b789ba 0x65c0ca865d0ba2))) (q (q (w 0x26040db84730b6e 0x8dc2e4870b0a8e 0x13740dc8705097e 0x17242c585d084fb) (w 0x11ce11b84bf164a 0x1c1423989790e15 0x3a407585d089bb 0x8ec1758a0e8a8f)) (q (w 0x1b5c32e81970916 0x8dc362846709ba 0x174226ec4bf08e6 0x12fc0dc858b0aba) (w 0x157401b84dc8abb 0x12fc2a386e70a36 0x2c32239c4730e16 0x8dc25f86c5141e)))) (q (q (q (w 0x16a413a81e489bb 0x9400f823b03fa 0x9f411b84bf09ba 0x6dc20b41e588e6) (w 0x1a0a0f2c4bf03ca 0x1a5211bc699048e 0x514368427d824e 0xc16182837a882f)) (q (w 0x1c021bdc51900a5 0x6ec25d44739722 0x9ac43444bb8632 0x9ae067824502a6) (w 0x88c14c88b7185d 0x2edc2a4897c897f 0x7a40ce85b089bb 0x24b433f45478372))) (q (q (w 0x18d421b86e90726 0x253c2de455d885e 0x7c414b82ad04be 0x10bc22786350aba) (w 0x157621b86e90446 0x71c06e8a470029 0x2edc39e82550cfe 0x157421b86e90872)) (q (w 0x19fa12ac223185e 0x9540f883931286 0x2edc03884370dd2 0x1194207455d8872) (w 0x151c15281ef1406 0x19940dc88e1050e 0x9540f883930aba 0x30bc11185630872))))) (q (q (q (q (w 0x12fc1b188e084ab 0x29ac4b986350532 0x88c61781b90d92 0xe4e030854686c7) (w 0xd8e1118c2f06c6 0x158c25e84df0e15 0xd8c1af440f8ad6 0x2edc12a856b0ac6)) (q (w 0x954379870b06b2 0x10a410f8560897f 0x88c2b18447081e 0x1bcc1b180150436) (w 0x2ef210dc4bf04aa 0x103c39e421f81c6 0xd8e111821b03e2 0x59c2de87cd0149))) (q (q (w 0xd9c1ac85f7176e 0x15a42b5856306c6 0x215438582550de6 0x88c10d81f1052e) (w 0x2ac43f6870e814b 0xaac121825f0b7a 0x20cc28080a503de 0x158c10d81f1052e)) (q (w 0x95437982230ad2 0x12d45018464814b 0x1b240dc8b1d0ab2 0x1bcc2b1844683e3) (w 0x86e052842304aa 0xd8e2b5856306bd 0x15ac2b1835f09b9 0x29421182550de6)))) (q (q (q (w 0xd641b18bb686bf 0x7c412a86f30e16 0x111c1118c2f014a 0x108c12a86f30ac6) (w 0x7fc2fb40a5814a 0xd7c385821b06ce 0x29605282550de6 0x1d450184651511)) (q (w 0x151c0dc81ff00fa 0x2d605a8c6283e3 0x23e08a808f0225 0x7d42b5861d1755) (w 0xfe41ff892a8437 0x95624784748447 0x2921afc0c9148d 0x15e44e840a58a92))) (q (q (w 0x176c01b897886c7 0xffe064899487f3 0x2fb426a85b10ca9 0x2cdc1cf440f8b86) (w 0x13b43b84475877e 0x12fe2e78437014a 0x3bc21d8a470f91 0x14fc28084bf002e)) (q (w 0x32410287c508ea 0xdec16582c7046a 0x3c3e1820f0b86 0xfe2165c20d0472) (w 0x103c1658a8b0fa6 0x8e43e185c306f6 0xafc10785cf0b72 0xafe1ff820d001e)))))) (q (q (q (q (q (w 0x1974165c0a50add 0x119c4ed803708da 0x83c2d888650fa6 0xafc0758afb0472) (w 0x209c0ab43f9846a 0x17d225fc9f9081f 0x17742f784dd8696 0x540ab806312ca)) (q (w 0xdc45c44df88da 0x6c405284df0406 0xc24244846d0612 0x3ac11c80c9041e) (w 0x8d41fc80270036 0x8d459682bf01c6 0x6c4218b2c8037 0x8d415f8007059a))) (q (q (w 0x13b623687d68037 0xa5c55581a906e9 0x119c47884ec86eb 0x12d460184648a93) (w 0xb4c260856104ea 0x31042a481df0a1a 0x8e43bd8375002a 0x8d401380eb000e)) (q (w 0xafc10780a50872 0x231a2a4c01b07f2 0xafc075846d014a 0x1f2c376455d841e) (w 0x2aac10184de8b17 0x3ac07180c9006e 0x15241fc8235057e 0x1f5a26fc55d041e)))) (q (q (q (w 0x16b4595850d1066 0x10f4052846d08ca 0x137c11a801b000e 0x152415f80eb041e) (w 0xfe400a83f90e36 0xafc01382391806 0x3ae28d80528037 0x2943eb42bf8ade)) (q (w 0x1f5a26fc0eb07f3 0x2274077454989aa 0xb4423a455d8c72 0x16b632786e688eb) (w 0x174a2dbca070de1 0x14d41cf8c0b05a2 0x2944c687d6873f 0x6dc11c81ec8a6b))) (q (q (w 0x5406489950036 0x173e07582ca8b7b 0x267c0a680170185 0x4222f0c543093a) (w 0x17842ae81098866 0xa0c0228a910a1a 0x2c00188b70256 0x15741668474808b)) (q (w 0x18ba23ac00b0006 0x17861bd878d0a0a 0x29429a81450ade 0x5c0b980a10bd7) (w 0x6a40d78aab006e 0x72c107833912b2 0x150c54e85bd1882 0x17843eb4173846a))))) (q (q (q (q (w 0x130a2f0c535028a 0x72c022847502e6 0x8d4106801b0b7a 0x5cc2608b3082e7) (w 0x14342a1800b0ac2 0x16f40e584750a7e 0x5ce11a820d0036 0x178232ac1bd1801)) (q (w 0x6a40d78aab0136 0x2942a18c4112b2 0x195e2bb89f88bc3 0x10c21a832f0bc1) (w 0x19542868283008e 0x5cc23a853f0aa6 0x8d42de81cb008a 0xcbe107801b041a))) (q (q (w 0xb4c43880370bd5 0x6a424e81af1556 0x1954197804912b2 0x150c28681730aa6) (w 0x83c02284750a7e 0x8d400d800b041a 0x1162de8c410396 0x14d2024c3c90915)) (q (w 0x3bc1c687b3148e 0x83c0de8467086e 0x16f462080030192 0x116106801b008a) (w 0x1160228ac50505 0x5ce4de81f90a7d 0x32452388b10c51 0x11602282990b7a)))) (q (q (q (w 0x7e65388b050de1 0x4142ae810902e1 0x2c00181a91586 0x10e414b82ad1556) (w 0x6c1068aab0406 0x3ba082c235008a 0x1674084c0170876 0x6c02284390006)) (q (w 0x42211ac20d0472 0xc11a82751776 0x83400d80450872 0x19643ef864e8037) (w 0x22dc25f866512a6 0x4140b883d90f5a 0xaac41a82030192 0x2e8c1298017055a))) (q (q (w 0x12d2022c20f052e 0x195c3e241058372 0x1e5451c85d10eee 0xa5c0228911047a) (w 0x94c022823b0312 0x8d621d8032808b 0x79c550873b0385 0x7f40c4825315a6)) (q (w 0x1d24550432f808a 0x7f40c4825315b2 0x1141978ba30aaa 0xb5e16b86ee865f) (w 0x2b5a1c6c43b0dbd 0x18b221ac19d027a 0x1a3430786df10fe 0x15dc25186e688eb)))))))) (q (q (q (q (q (q (q (w 0x8fc1df847513f2 0xdac1978017002a 0x11421a82ab0536 0x2cd42b9447584ae) (w 0x1bca251c9f90aee 0x128c30786df0ea2 0x1141b583cd002a 0x13aa251c32f002e)) (q (w 0x11411486f30b16 0x1a5412586d88453 0x1bb41bd8228897f 0x1cd410284bf0cae) (w 0x2c04251843b077e 0x2bf428085550a56 0x10d41558475154a 0xcbc00a836b0926))) (q (q (w 0xe32114c257008a 0x92c39286d101a2 0x1eb44fc868d0c1e 0xcbc00a8229002e) (w 0x1ac41694045808a 0x227a114c37106da 0x24f2197c19704b6 0x13cc120437b924a)) (q (w 0x11d63ec8448871b 0x150a251c2971339 0xf0451f44eb9086 0x14d60cf82aa8783) (w 0x26722aecb550bc9 0x15722c5c1650536 0x157634a878b0996 0x1122deca830f59)))) (q (q (q (w 0x6c11f45e18122 0xa401388568bd7 0x8601088ce8cab 0x3c2dc82c110ed) (w 0x1b7232cca390caf 0x1c410d46639706 0x17ae2f5823a8437 0x1b82339c1f50e09)) (q (w 0x96c2f546cf8ac6 0x172411e46e1831e 0x1a9c33982a48df3 0xa5c00a82870ac6) (w 0x30bc0c4889e8ce7 0x19cc13c8a6b0ce6 0x94c15186a68e1f 0x218c42d85c90486))) (q (q (w 0x158c14386730e1e 0x21d437245c9985e 0x62412c83a70c2a 0x2c8c1b986c10df2) (w 0x30bc2e489a90236 0x19622e4c5c91296 0x15342e4437386e6 0x1a0c2a786a68b93)) (q (w 0x17262e487b68a9f 0xda32cc33d1855 0x141c27c4673808a 0x1be611a8afe8dcb) (w 0xda114c36f0451 0x135c0a845bd8b7a 0x1b1e33986c682a3 0x422387c4c914ed))))) (q (q (q (q (w 0x56c01741098872 0x1c4629088ac805f 0x24d2111c4010445 0x15ec26c45798af2) (w 0xcfe2b3833e89b3 0x7722bdcc49101d 0x9a455141dd806e 0xce01989128e2b)) (q (w 0x1c6614f80370549 0x1cda1e0c0270781 0x20429947218ae2 0x1cde1518b988e5f) (w 0x7023b6c49908c5 0x1534360478583fa 0x1e36525857e8f17 0xaa3cbc0611055))) (q (q (w 0xa641284087810e 0x199c3db892d0c62 0x1512128c54d0b92 0x118c27f87b70712) (w 0x8b40e7818508de 0x15a42ca85850b42 0x1724128803f09c6 0x55406a80d9185e)) (q (w 0xa1c147829102a6 0x4d42b182a3054e 0x199c2b4856308d6 0x45a06ac5c91482) (w 0x7ac0ff81a702ea 0x11fc0aa80610c86 0xf2c3be8437002e 0x31140a980c9019e)))) (q (q (q (w 0xfc27f84630876 0x4d414f8c2f04a2 0x3541e685c90cce 0x4d4143854481ab) (w 0xe242b182a30f6e 0x1724128803f01aa 0x1ce431d40d5985e 0x172406a817b02f2)) (q (w 0x1724123866681ab 0x18c206ac0d501b3 0x30cc27f41798a9a 0x5ee3db8c2f0532) (w 0xe242ed812b0501 0x1724128803f02f6 0x5ee3db8299185e 0x6162a680790eb1))) (q (q (w 0xb4c2f98331005d 0xac1738af91126 0x1df40728031030a 0x15a452583cd07ca) (w 0x31140c5854d0d82 0x10dc2bf402f8876 0x15842af8501005e 0xfc1c381c10502)) (q (w 0x36461785c904a2 0x5ec00187b70532 0x9fc06a81790a9a 0x3540bc87b70532) (w 0x30bc128803f046a 0x1e142eb402f8b92 0x2d7414b8281009a 0x23fc333404d8f6e)))))) (q (q (q (q (q (w 0x2e64026877d0b92 0xa5c39b402f805e 0x90c3db8563050e 0x81c2198a2a809b) (w 0x2d5c31c83ef009a 0xb0c23184990f52 0xbc3a387a50a0e 0x1724128803f070e)) (q (w 0x46c140402f985e 0x1df2017c7b7005e 0x91c122874703aa 0x199c128803f185e) (w 0xbc14b8b990b92 0xa1c2b182a30f6e 0x1edc01782971732 0x1366418200805f))) (q (q (w 0x3562fc85710be9 0x10dc0b281c90c55 0x5ee529856e81b3 0x8ea06cc97301b1) (w 0x36402241858baa 0x83c3db41c98bc2 0x21d42f641cf8b92 0x47c0b585dd086e)) (q (w 0x72403281650bbe 0x726022816d0bc2 0x2b3400a41d594be 0x178419e8a430403) (w 0x9160e48a5f0392 0x2a12128c1c9079d 0x2732147c2510392 0x27a434542918622)))) (q (q (q (w 0x94c14743118bda 0x9443db889684a7 0xc4c63e428f8bc2 0x1362de80d5009a) (w 0x294c28a85ff0e11 0xa3c45981d50622 0x10dc128843f009a 0x1362f084d7008a)) (q (w 0x1c7c49e81b30521 0x22cc0ea8a5303ee 0x135c02284370e96 0x13602682530bc2) (w 0x188206ac24512e5 0x35431b8633157a 0x1342f084d704a2 0xfaa026c1c90402))) (q (q (w 0x1772026c04d0392 0x1ecc2f0835d130a 0x17aa06ac16d009a 0x95c21a41c9968a) (w 0x3545d341d5809a 0x2c145d340d58bc2 0x7de2bb85e1067a 0x3540fb816714c1)) (q (w 0xac206ac3ad0aee 0x80625181f783aa 0x356026825701aa 0x2d2a122c1890029) (w 0x13412b849916ae 0x94c4c2861284a7 0x1ecc339428f84a2 0x94a147c04d051e))))) (q (q (q (q (w 0x35414742539556 0x15dc08e868c851f 0x474345429184a2 0xa441478251086e) (w 0x2b5c2838904851f 0x912148c04d04ae 0xcf40b682911486 0x7dc33982458bc2)) (q (w 0xa3c0e4804d04ae 0x9120e4c04d04ae 0x19ca0fbc6f104a2 0x4740fbc1f7087e) (w 0x5208ec1c90d2a 0x79455581810fea 0x95c0fb811d0bd6 0x8040e48567009a))) (q (q (w 0x80208ec04d04ae 0x18aa0e4c04d04ae 0x18bc4ab80d507de 0x19402681910346) (w 0x4740b285e10bbe 0xaaa06ac1c902da 0x18b40e4c29b033a 0x13412b857701aa)) (q (w 0x72431940d5823a 0x474026825701aa 0x2a0c45785de81ab 0x32408e85e10b16) (w 0x13412b80d5047e 0x123452240d58ce6 0x15742368714823b 0x6244ab801507de)))) (q (q (q (w 0xa440c08afd0346 0x95c1588aab02da 0xcf4576804d01aa 0x6742f540d58bc2) (w 0x95c06a81d50393 0x95c0e440d5809a 0x35412981d5009a 0x116022804d04ae)) (q (w 0x136477819f0719 0x122a06ac8130a8d 0x21f423083c3031a 0x35606a8a888393) (w 0x5421d81c915d9 0x10ec57641d589ae 0x814412861683ef 0x21427f80ab011e))) (q (q (w 0xf241de83c30ba2 0x2a842458ad30cfa 0x6340ed81a915c2 0x2e7c21d856d13f6) (w 0x132436284d7002a 0x13240fb84610e1a 0x23c28381d4811f 0x1b5a047c43b0dae)) (q (w 0xa1c5e741d58876 0x273c09385610f4e 0x8d406a818d0d12 0x118404786b10ad6) (w 0x75421d8aed0392 0xa0a047c43b00ee 0x4520e4c9df1022 0x74011802917ee))))))) (q (q (q (q (q (q (w 0x296a00ec0e50796 0x7560db859d033a 0x4cc0978043029d 0x180c12786988087) (w 0xf943cf8a4a83ef 0x1f0c64042019272 0x9160c689fb0352 0x94621b843b1915)) (q (w 0x3114129c3e51499 0x95e3be8747062a 0x11041968a1905a5 0xf944a38c0e851f) (w 0x1a0452486dc8523 0x25fc30b43118522 0x223a189c6150c16 0x10a431b832d8532))) (q (q (w 0xc4c18880150522 0x1eb412b88a305aa 0x83c04784370876 0xcd2128c251051e) (w 0x94416382c1057a 0x83c0768441086e 0x5a128c7930426 0x91621b8251048a)) (q (w 0x1ddc00b81b70641 0x9461098437048a 0x1e4c37a87a111ad 0x19d4128860f019e) (w 0x83c1028437048a 0xc7c19d41938326 0x13fc1e188a2848b 0x1a220c9c19304a3)))) (q (q (q (w 0x644245428f824e 0x64c1c483c3042a 0x12411f429184a2 0xc4a024c1db0322) (w 0xc8400a828d0622 0x70e3d687b70386 0x1a2434a85b31499 0x9b62a8826c83b7)) (q (w 0x6cc13681db0d19 0x273c2b082870f4e 0x8140d781150386 0xb542418507183e) (w 0x122c1de81ad0916 0x8d421b843b0906 0x2c40558009011e 0x9440c980491422))) (q (q (w 0x70a058c29109f2 0x5c0df82d50b6a 0x2c40d1818d0902 0x23c21b843b0a0e) (w 0x124508800909f2 0x1a52024c1930522 0x148439840b1962e 0x64e37686750d1a)) (q (w 0x6be62e8c070189 0x6fe1c4821309fd 0x4ca0e1c19d11d5 0x240424133808e) (w 0x2ac60341db800a 0x4e432f40ab8186 0x290c0ab40c38286 0x1bf40fa89d28427))))) (q (q (q (q (w 0x94663089011862 0x19cc3db86c70ade 0xa9462a426d808a 0x5439581ef0ade) (w 0x11433987b704da 0x1b1c12887d6851b 0x1edc0e1872b002a 0x2b7c4a64251808a)) (q (w 0x5439581ff02ee 0xa1c12880c904da 0x1240478235051a 0x2ac02284370876) (w 0xdaa055c44118ea 0x2ac37281778776 0x9461e28b9a8157 0x279a136c7ad13cd))) (q (q (w 0x1eb404787b70092 0x2ac21b85290a0e 0x8de11b86688157 0x73633e81cd0d51) (w 0xa362b088370555 0xa463d6875717a9 0x10dc0478049190d 0x16cc0b381128623)) (q (w 0x40c56485e5079a 0x6bc188869506b2 0xa443ab82510882 0x10dc04780490a52) (w 0xa3405841678876 0x1eb414d88c914e2 0xc440b3869884a3 0x8d421b843b04a2)))) (q (q (q (w 0x1a620b3c049011e 0xbdc5b188810e62 0x90c12f826d0162 0x1243d6875702ce) (w 0xa4a0b3c437011e 0xa363d687570e62 0xa463ab8bdf0add 0xa44123865b0add)) (q (w 0x154419442918eae 0x8dc14886ad0527 0x14043d68757051a 0x12404781670a52) (w 0x10dc3d6885f086e 0x59e0248757011e 0xa3603080c91829 0x1a3437a85130e61))) (q (q (w 0x16cc3af42918dda 0x1cc434a868303ee 0x2932188c0450f5a 0xc4436a86ff0e46) (w 0x1122188c7ad0522 0x30c428983590e46 0x1eb4148831118c2 0x1c9c146874e8523)) (q (w 0x1b7434c824b002a 0x10dc21d8c750522 0x59e024808f02ce 0x59c37281770971) (w 0xeec42740ab8156 0x186a0b3c5070dca 0x1a0438686ad134e 0x19ac411860482ef)))))) (q (q (q (q (q (w 0x5c3b282a30523 0x13ec102843b01aa 0x1240b3889b0eae 0x20cc2af8037050e) (w 0xc4621b80ab046a 0x126a148c1d70521 0x10ec3b287f303ae 0x5d2189c437006e)) (q (w 0x29ac08a8113006a 0x3141888313002e 0x1d5c143829904ea 0x13ec44d855f1066) (w 0x1242208235086e 0xf140b380ab037e 0x11c5c2896a8227 0x1f5a188c285025a))) (q (q (w 0x5c06a802f011e 0x13d421d80ab086e 0x234c49043138226 0x13d405581bf0626) (w 0xbc2b743138226 0xdc19ac0d5063f 0x1fcc0eb857a871b 0x1f5a1e7c765050e)) (q (w 0xf3c0d984b5005e 0xe3400a85450aaa 0x10ec04784371242 0x59c3ab80ab037e) (w 0x29cc302438d8092 0xf3e35086a50d5a 0x275433888ff0c15 0xfbc19a801487df)))) (q (q (q (w 0xa0408d80370eae 0x14b439143358532 0x1d5c62c83ef9496 0x1ca452544358f5a) (w 0x1d5c29384350e1a 0x6740d38086886b 0xb5c368408783fa 0x6ac4f2802a85af)) (q (w 0x58404382ab033e 0x46c007833510aa 0xe3414c82810f2a 0x12404787570626) (w 0x59c05581bf0876 0x13d41e183c50582 0x44c27a89af0226 0x99a043c0ab078a))) (q (q (w 0x2fdc19880170e7a 0xddc17e809305a6 0x29ac00b4093857a 0x158439e827504ce) (w 0x41c00e8c808227 0x13fc0558437002e 0x130c0de81c8820f 0xbf600182f1059a)) (q (w 0x10d43788b0505ad 0x290c0b8813f0236 0x24c08382670136 0x11040478235086e) (w 0x140443b81670092 0x5415e824309f2 0x24e055843b17ee 0x24c00b82af04cd))))) (q (q (q (q (w 0x2fdc19c84c10382 0x1d74173802305a6 0x110421b82bd05fa 0x13fc0b3843b0092) (w 0x13e42aa80ab10ee 0x10d411786748127 0x1d5c08d8b0b02c2 0x208c307409b8192)) (q (w 0x16fa083c2430cea 0x190c45a413f845e 0xddc04a8107027e 0x70426082d3061e) (w 0x8d421b809b0506 0x1d5c055843b0882 0x215406482430092 0x39454f816704ce))) (q (q (w 0x140427f8205000e 0x13e42aa80ab10ee 0x1e0a04ac0930796 0x8140df8095045e) (w 0x2ac43b875709fe 0x324121804902ce 0x3b204ac0930796 0x254001859d002e)) (q (w 0x44c2aa80930796 0x6940cf81ad0356 0x59c0df8235086e 0x21c43b84f909fe) (w 0x5d405340938156 0xa6414b81ff034e 0x25600b859d15a6 0x1f243c183370bb5)))) (q (q (q (w 0x10dc21d85d90eee 0x2ac43b8167037e 0x29c03a81748137 0x68414c829703d2) (w 0x6dc04a81d5033a 0x39406a809b0016 0x110421b843b002e 0x25604980ab010e)) (q (w 0x10dc14382910fe5 0x2bd437840e5840a 0x19f44118616820f 0x1d9400a83cf15ea) (w 0x81421b8aab03d6 0x1240b3875709fe 0x3b400f80250126 0x6fc0438877012a))) (q (q (w 0x2abc083413f8156 0x7bc0248437079e 0xa460b38765002a 0x10ec14882030425) (w 0x2ac43b80950192 0xa460438015027e 0x39614b876501c9 0x149c0a282570add)) (q (w 0x7fc01b8765028b 0x4fc14880d50fa6 0x2540768025003e 0x6fc21d808f086e) (w 0x2ac04388770eae 0x51204ac04902ce 0x1d74011853303fe 0x35415e875705fa))))))))) (q (q (q (q (q (q (q (q (w 0x2b543b280370ac2 0x1ab4100860481db 0xa5c3b287f303ae 0x8d421b80ed050e) (w 0x140427f843b011e 0x59c055887709f2 0x2541e580930092 0x199c2b740ed810e)) (q (w 0xdc3b288891046 0x26ac462413f8eae 0x10ec22081c90982 0x8d42b082bd0156) (w 0x290c0e087aa828b 0x4fc155820305fa 0x540728561028a 0x23c11a843b01da))) (q (q (w 0x21dc3ab84ff040a 0x24c02481670156 0x39604380950796 0x15fc3a382770ccd) (w 0x3b60f7856f1732 0x1d74014802303d6 0x23c11a856105fa 0x35402488770eae)) (q (w 0x39400b8b29006e 0x2541e582bd086e 0x59c04384ff0126 0xbc2014c43b0156) (w 0xa640d78303003a 0xf2c07280170052 0x21c27c8093012a 0x10ec0248441086e)))) (q (q (q (w 0x1d44f6401d8156 0xa60f381e90342 0x21e0d381ff13d9 0x79c014818b0135) (w 0x6bc14b83bf010e 0x9d425a84410532 0x21dc27c85550226 0x59c00e83bb09fe)) (q (w 0xa621b82350156 0x1d943f981d7079d 0xa400b4087886e 0x10dc1438297010e) (w 0x2ac43b81670092 0x752014c01d0776 0x26a043c12d0016 0x1e342b740938776))) (q (q (w 0x1bd4526870c812b 0x43c12180950dba 0x62c015807902ea 0x10dc01b80930062) (w 0xef41df83cd011e 0x3540b387570a02 0x110427c81af0876 0x21dc0438283036e)) (q (w 0x1240df801d0776 0x2b52043c0ab0052 0x1d5c076409584be 0x42c0a6409b806e) (w 0x26c52d81b104f6 0x62c3968339093e 0x202c04980070062 0x10dc1f98095010e))))) (q (q (q (q (w 0x13fc0b38049011e 0x158400e83bb10ee 0x2ac06a82350052 0xb3426140878876) (w 0x10ec06a80870812 0x59c0558441086e 0x8d40148561003a 0x1d5c5258176810f)) (q (w 0x1d941e781070eca 0x1c42049c015002e 0x1a04381861b019e 0x24c15582430a5e) (w 0x140410283cd0f5a 0x2ac43b875709f2 0x13fc00a80290092 0x59c04380170776))) (q (q (w 0xaa024c01d086e 0x7240d988c51036 0x6740f780150986 0xb1c166830b0092) (w 0x158404380170812 0xefc1de84ff0052 0x8d421b801d0776 0x2ac21d8441011e)) (q (w 0x33c45f401d82ce 0x183a014c6710c16 0x1cc2024c6750ec6 0x52043c6890262) (w 0x251c30d40939492 0x1a02049c7b70126 0xca204ac6991876 0x90204dc61b0a2e)))) (q (q (q (w 0x6246098917187e 0xbc2055c01d0586 0x20bc20440e59072 0x10ec13380e50796) (w 0x187405d40e5886e 0x18454c80e5017e 0x142c22181ff03d6 0x23cc2ad829d09e6)) (q (w 0x6e425680610ac2 0x118411a81e703d6 0x2a6400783890156 0x7fc5bf801d0586) (w 0x9ac440869881cb 0x64c3b280b105ee 0x2d8c5ef865b006e 0x3860708bd681db))) (q (q (w 0x1f42076c0ed04d9 0x12b40f4410b81c2 0x42c14e80610ac2 0x8d421b80ed01c2) (w 0xb0c54c800f011e 0x68c0cf8b570342 0x2ac00e846101ca 0x26da055c1ff16fe)) (q (w 0x20640dc80610c3a 0xb0c54c800f0156 0x2ae0ff8b7f003a 0x238a072c15b18e1) (w 0x141c479873f10da 0x3b600e82c3046a 0xa940fd8c4d0545 0x17d4081870c8217)))))) (q (q (q (q (q (w 0xdc08586f10db2 0x1ebc35641038eae 0xa1c08186a10d3a 0x11843ab855f0207) (w 0x179c4f486828217 0x7ec55741138d3a 0xa4c3468695046e 0x14b2098c7570226)) (q (w 0x17e42f885f5189a 0x155413f81130262 0x11843ab8037095a 0x1582098c4f30a02) (w 0x1d5c08581310206 0x23c11a843b01da 0x2ac21b801d08c2 0x2afc0d2889e8207))) (q (q (w 0x3b423a410b8312 0x4c601b843b13d2 0x22ec11d81a90a79 0x4fe0c482c304b6) (w 0x17e42f88b890bb9 0x4c600e84610262 0x4c438687291591 0x4c621d843703f2)) (q (w 0x44c09889c70d31 0x31d4085882d027e 0x74230843b0206 0x182a055c4370156) (w 0x30d2081c6d90cc6 0x1d941e7810315ea 0x74230843b01da 0x10dc0558017002a)))) (q (q (q (w 0x1a544378a468263 0x7da0a2c0710e9e 0x90c0c2820f0496 0x1c40a281f515ea) (w 0x1b1c047843b0206 0x10dc0988017086e 0x2ae07680ab002a 0x90c363803712d9)) (q (w 0x8fc279872b002a 0x8d40e1824110ae 0x7405584630322 0x219c25f4103886e) (w 0x258c363855f050e 0x8ec44f801509e6 0x12240d481ad15a6 0x64408183c9122e))) (q (q (w 0x118c11a84370876 0x19c2081c01d0156 0x28d4194413183e6 0x1edc0478029186a) (w 0x10ec05581030262 0x29543b186048053 0x40c21d81310052 0x181461d86828053)) (q (w 0xef42a141458cd6 0x56e24c814d96fa 0xdc2b785170129 0x1edc04d41678f6e) (w 0x94c33e409b82ce 0x26c34086750c02 0x2aa40ad8087028a 0x10dc21d8029002a))))) (q (q (q (q (w 0x2ac2318037011e 0x31ba014c103003a 0x15d42f1409b806e 0x1940f581ef03fe) (w 0x296434a414580c2 0x5143a7868d0d26 0x44a04dc7b70136 0x26c341874f0f2e)) (q (w 0x5c554818d02b6 0x23c21b843b0052 0x40c00e80ab08c6 0x10c452687428053) (w 0x1e841c286f48137 0xf346378c5f0136 0xe2407084790796 0x2ec400781b1005e))) (q (q (w 0x10dc21d888d006a 0xa40818037011e 0x1841618ad31716 0x2ac231818d03d6) (w 0x5d43fb409b803a 0x44e22486d081c3 0xc520a2c3950f41 0x5143eb857f149a)) (q (w 0x44e0fc80370226 0x4e427b81430501 0xf3456e83cb022a 0xbb401880e10226) (w 0x2e2c04d808503b6 0x10dc21d8ad303d6 0x6340148103011e 0x7416180ab08c6)))) (q (q (q (w 0x45406181748137 0x2c9c1e483bd022e 0x6a40d381ff0912 0xa416184370136) (w 0x740558463031a 0x322c60c85a68137 0x2c9c1968417006e 0xa408181ef0352)) (q (w 0xb0c0558463031a 0x10ec21b809b003a 0x10dc4b98a748187 0xf2c278811312ce) (w 0x18404282ed153e 0x10ec0618ad303d6 0x40c0478235086e 0x2ac231818d0052))) (q (q (w 0x181204dc09b003a 0x30e0ab866b019e 0x15ba08ac2c30659 0x1bba08bc02f14a2) (w 0x45408bc11714fa 0x2ec4501802f0366 0x10dc21d81ff111a 0xa401b8459011e)) (q (w 0xb0c0558463031a 0x44a08ac103003a 0x10ec08a809b079a 0x2ac081808f086e) (w 0xbc07281168137 0xef43ae85b9010a 0x2b4c2448b270366 0x6ac1338a6b17ee))))))) (q (q (q (q (q (q (w 0x10ec04d81a5035a 0x1164161808f086e 0x6340148103006e 0xa600e80ab08c6) (w 0x118c5be83bd0771 0xa600e80290156 0x2dd43b18a351111 0xdc047843b06b2)) (q (w 0x30d421b80490186 0xa400b80150156 0x182a024c4370206 0x10ec02486710ec6) (w 0xa421b80170206 0x29540388c228093 0x1c436c409b8876 0x5c00a80490136))) (q (q (w 0x40c21b843b0052 0xa5c279894a8053 0x2ba41bc40499066 0x11dc5b1409b88c6) (w 0xb5441c81810ade 0x142c39683cb05a6 0x16c2ad833b09e2 0x6ec25684b11716)) (q (w 0x1164161808f046a 0x10ec5798377179a 0x118407687570f5a 0x7f412f8aab0136) (w 0x11400e8437002e 0xf14181405b8052 0x31439684fd061e 0xe1c260855505a6)))) (q (q (q (w 0x76c04282150ec2 0x7a40d181a10316 0x2aac04d805b03ce 0x7f45e683770556) (w 0x10ec00b8af304be 0x11400e82c3086e 0x32405d405b8052 0x13cc285894d018e)) (q (w 0x1840f484ad0ab6 0x2a6400783890fa2 0xa6c0b8812f16fe 0x16c11a82ab0562) (w 0xb0c3f881fd086e 0x1f42055c029003a 0x12b403085610536 0x2ac0cf8a6b03d6))) (q (q (w 0xb0c11a81fd0fe2 0x21a055c029003a 0x1eb4047843b1142 0x2ee0148045086e) (w 0x90c0aa83ef0fb5 0x2c40c98a4304a2 0x21542af81610a02 0x8d421d80bb0536)) (q (w 0x10dc3d6805b011e 0x7423080ed0eae 0x2ac0148045002a 0xa5c27981868157) (w 0x8d405588330e7a 0x2792055c029003a 0xa040f580b18236 0x12427981fd15d2))))) (q (q (q (q (w 0xa411a8833052e 0x26a024c01d0156 0x24c043409b83fa 0x540988ae50f5a) (w 0x2ac23180490136 0x7404784370876 0x7602d8029008a 0x1c0a014c0430291)) (q (w 0x7b2021c6dd09a6 0x31a435040498b02 0x12202dc045006e 0x65c06f8a0f0376) (w 0x3c2043ca131682 0x23e22b84b30656 0x1a92049cbeb0add 0x19e204dc6a9098e))) (q (q (w 0x15a445340ab81ba 0x1a0c2a586aa8177 0x31e01d80a68187 0x4e0098045007d) (w 0x1eda072c459108d 0x29428386f908c2 0xb3413284e881db 0x4fc496865a8207)) (q (w 0x1884052801d0026 0x5c0818113933e 0x10e434687cd05ee 0x3b434882d90d12) (w 0x4c2b4856b0ac6 0x141c37c8687003a 0x2ec32d40ed814a 0x4c17b8c0b04b6)))) (q (q (q (w 0x5a05dc0a5003a 0x1a3405d84030226 0x1be4343884f0896 0x154407680a50a0e) (w 0x2d8c422865a8177 0x16a076c5690ad6 0x7c1a983551232 0x11c416c89a30212)) (q (w 0xa1c2b4856b16c6 0x1b1c10883cd040e 0x3b411f83c1008a 0x6a425681e7002a) (w 0x233422c84ab0ed6 0x210c18484070732 0x23cc260889d091a 0x14e400e80130e92))) (q (q (w 0x2ec42784990346 0x2f7a02dc0a50a0e 0xa1c17b865b1812 0x213c260889d040e) (w 0x96c13085070e92 0x2ec02d8b5711e6 0x2f9402dc7b7014a 0x299c12a866a8177)) (q (w 0x3b635686a50d52 0x40e14c8b25131d 0x28413c8b0f0ac1 0x43c225845114d6) (w 0x4a405780a90222 0x298a054c009006a 0x10e4122410f837e 0x52089c36f00b2)))))) (q (q (q (q (q (w 0x2ccc22b411585ba 0x10e4576411787fa 0xe0c063877a825f 0x10b4215842f04be) (w 0x19f41bd85e2818f 0x4e6217894c8263 0x17c0048c210192 0x10ac21780610132)) (q (w 0x112c227844d085a 0x3c20a1c42f0fa2 0x11c422c890d0aa6 0x18a42648632828b) (w 0x1b6a0adc439085e 0x107c4b983810686 0x15bc0ad811f083a 0x108c21c80a501d6))) (q (q (w 0x2074079861e82c3 0x133c2b78523143a 0x18a431881790ef6 0x10bc21b84390c4e) (w 0xbcc04f40f3806e 0x25cc0a980610192 0xb640a2409f823e 0xcc50e862f091a)) (q (w 0x3cc3bd834d025e 0x58404f86270c52 0x10ac21784370872 0x112c227844d085a) (w 0x18aa019c143006e 0x10bc21b8033013e 0xce225844f089a 0x9fa04fca390a89)))) (q (q (q (w 0xc6a05ac283016a 0x224c2f440f38096 0x1c005800d0d62 0x10bc0d280a68287) (w 0x516225844f0856 0x54521842f18bd 0x20f415341618872 0x58400a8243006e)) (q (w 0x113c22580a7150e 0xcc0a2842f0856 0x113c22580a6828b 0x3d412c842f0856) (w 0x5140ed8c21003e 0x10bc21b84390066 0xce225844f0856 0x29e08f81270c41))) (q (q (w 0x51621786270ef5 0x50a0b0c0350065 0x1dec0a2811f0872 0xce019803b02c2) (w 0xee019844f018d 0xec313892d0cdd 0xcc022803f085e 0xa5c4a64033886e)) (q (w 0xcc0228b6710aa 0xee21b842f089e 0x1b9a063c0a50fae 0x24408f84c90f8e) (w 0x50e019843702b6 0x4dc35a83a5007d 0x31a0a2c43701d6 0x2bba063c1450286))))) (q (q (q (q (w 0x1b0443b8c25099e 0xb0c16086b10f16 0x2d6c3844143806e 0x15bc00985150f1e) (w 0x10dc21c80910dae 0xec01b84230f6e 0xe2c0598856828b 0xf820adcba50322)) (q (w 0x30243be416186fe 0x15bc0b3cb990cce 0x10e436b8a91050e 0x1d5401d8033006e) (w 0x514486846302b6 0x31c4cb84370856 0x290c26d41718896 0x5e65cc81dc82ef))) (q (q (w 0x6dc0078a9917e1 0x5e44578af5002a 0x46c63289f50506 0x2d9c3b2814302c2) (w 0x50e36b8423007e 0x51c04f81890481 0x155c0488143041e 0x10dc21c814502e2)) (q (w 0xec019842b085e 0x50e22580c7132e 0x27e04f87330a89 0x2e920a2c42f0aae) (w 0x10ac21b814511b2 0x236427e4145818e 0x586063842b086e 0x6b454f82f5061d)))) (q (q (q (w 0x8ec12081ab034a 0xf7417b41718312 0x228400a41798ade 0x1cec230877b02e2) (w 0x5140b08553011e 0x10dc217844f0872 0x50c048844b018e 0x1d2c0bc408f889a)) (q (w 0x6443e141458026 0x5860a180c7069a 0x540a9828d0fa1 0x29c0b0812f028a) (w 0xdc21b808f041e 0x265c21780330076 0x23e048844b018e 0x23c0198b670271))) (q (q (w 0x11842574139886e 0x5160a180c7069a 0x6e42ac80f3096d 0x3b2079c9eb0a8e) (w 0x3194079801515ea 0x4bc3b281530236 0x23c5b38139028a 0x10e406389970286)) (q (w 0xcc01d844b086e 0x21d40094033885e 0x1e0201dc0a7086e 0x132430b408f8b8a) (w 0x184a076c60b018f 0x186c30084930a3e 0x3b43eb85150a46 0x10e401d82f70026)))))))) (q (q (q (q (q (q (w 0x964295403b886e 0x634424867d064a 0x4c264870b15da 0x542af8501086e) (w 0x24401984391882 0x132434a40ed8076 0x10e4076868901e7 0x3ac05280370ade)) (q (w 0x3b614e84370026 0x273a097ca9b0389 0x135c5768015031a 0x5a40ff809c8273) (w 0xcc419c87b702f6 0x81c01b84370982 0x244038801500ca 0xa742b087d100c2))) (q (q (w 0x50e01d80ed0066 0x307a0a2ca530b55 0x50c0a2812f1826 0x1941038037086e) (w 0x1840488071002a 0xa742af850b0fa2 0xee01d80ed0066 0x2bb436b846113f5)) (q (w 0x1c400a8ae10076 0x10e404887d100c2 0x1454498403b81da 0x3b635886cd0d82) (w 0x2c040a1c18d0649 0x210c4cb416188c2 0x37457989ac82e3 0x29c009894d16ce)))) (q (q (q (w 0x24401d8437008a 0x179c60980148077 0x29e030866b14aa 0xdc30580c70add) (w 0x1c945b380d1008a 0x4c07580a50872 0x1143eb40c7886e 0x5ee3e0801282f3)) (q (w 0x5941f54185886e 0x61e0c282f682cb 0x1360c8804d047d 0x180430984930c35) (w 0x15bc28f8515030a 0x59401b84370026 0x50a0c2c1870076 0x3104576801508c2))) (q (q (w 0x10e436b8439086e 0x31e06381850287 0xcc47984c102e1 0x50c01b8730830b) (w 0x31c291803b02ca 0x18620c3c4370026 0x148c499418b96d2 0x62c11984c90e16)) (q (w 0x21040c3880907f2 0x31c21b80130a46 0x62e01d81650872 0x7ac57684ad1465) (w 0x310400a8aa914d6 0x148c0cf83f9034a 0x106c60e41938026 0x31c29184c10122))))) (q (q (q (q (w 0x59401b84370026 0x15840c5850d0076 0x148c1fc41a78066 0x10e40d386d7035f) (w 0x61c06384370026 0x6ba0d3c03b02ca 0xb34275849715da 0x15840c981a7058e)) (q (w 0x10dc00980330872 0xec0b28187018e 0x2e1c30b418b8316 0xdc04884c90d52) (w 0x62c14381af0327 0x61c06384370026 0x64a0c5c03b02ca 0xcc0c5855f050e))) (q (q (w 0x15bc063803b02ca 0x61c0528165006e 0x10dc00980c70a46 0x16c2b740c78076) (w 0x124c3484187806e 0x247c33481870a3e 0x31c01b84370026 0x31c34480f300b6)) (q (w 0xc341c241878872 0xed432786970286 0x61c56086990f1e 0x2dcc30180130d06) (w 0xec0b28437018e 0x61e01d85c1018f 0x2bc02e80350221 0xa40a4814f0012)))) (q (q (q (w 0x143c40f82d10182 0x2b7c02c812e80bb 0x31c0af8033029e 0x13457741498076) (w 0x130c19884570202 0x61c01b815f086e 0x2b7c0a1855f0ac2 0xec01980c702be)) (q (w 0x11840418a10809b 0x20c3db804c8107 0x2fc54a84370872 0xec063815f15be) (w 0x136019855f0a16 0x1d2c0a181870fad 0x57c2af805d009a 0x10dc019803b018e))) (q (q (w 0x2694247891c8107 0x268c05d8b6314f2 0xdc21c804d0106 0x157c02e84bd030e) (w 0xec063815f0ac2 0x1de449b404d8066 0x1c005800d0d9a 0x4c01984c1025e)) (q (w 0x61c01b80c7086e 0x3b6076812e8107 0x2640a589ff0265 0x20c07683310672) (w 0x142c0a1804d006a 0x10e42b0855f00ba 0x57c21b80130066 0x61c01b803b018e)))))) (w 0x9b 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1582191371073917348503010435743750),(9,14362820694),(10,1425454),(11,15033811097),(12,126456051982451),(13,1121499123834839191),(14,1990871),(16,1094477526070321287),(20,66497856892333821558685842),(22,119309226336310),(23,15704932475),(25,1843421),(27,1572993),(29,15101018268),(31,14362787926),(33,1117019165250486383),(34,1581239),(36,7637825841062141542546),(38,136354542878906),(41,16241320050),(42,73450914385105060206190726),(45,16711630971),(51,355820107844632593),(52,8928800659505855479855),(54,1089941486756053102),(57,73146875099735434166681735),(59,13825851503),(67,4766938247725361725835215040094342),(68,117659959230615),(71,963875881360220224),(72,1843278),(73,70730646814491218501615680),(74,1116994974384062489),(75,62126769537071),(77,126456723005504),(79,846779546565230748),(82,1982587),(83,7600923284684786499599),(84,4564005203595511721741588641243281),(85,1035927976699158551),(88,1269903),(90,846779545692635279),(93,12483256440),(97,1089976675423182912),(99,15101018264),(106,1058470171071963311),(108,1013416029835616270),(112,4543735175809403536546901127200904),(114,70428304345846849644978223),(117,16241320023),(120,1062978719843991756),(121,102262031114298),(123,8966176092743968186543),(124,576527830432489579),(127,8966176081197418266670),(129,8965991420967238688925),(130,1062978719843836079),(131,1008859097451659311),(132,932340790511943814),(133,1094503914618151087),(134,133605897912431),(135,601708682897633724091247779974),(137,584378429005172683356905808010),(138,783693413291532353),(139,9187491979583284510880),(142,8596759261228663439377),(151,68010194875590607488884881),(152,1053942378027147318),(155,136355683942519),(156,606664070238193073536411492431),(158,16712097969),(159,1121529913113239727),(161,16309297263),(162,74961296860319260638822416),(163,8966171565502290649262),(164,8301989702955546656916),(166,9187523510828929581231),(168,43435675926575),(172,8929260077246053302382),(173,73753441154561378394529975),(174,75264635291042613279785112),(176,73450951463264433659822266),(178,15101075613),(179,8633941017690284974140),(184,1121529912979194050),(185,1121529362283692178),(187,7896134305136686268463),(188,100613502189678),(189,117660226904089),(190,102266795638811),(191,1819509228529090594),(193,66524816048183),(194,1121529913650454722),(195,15101075642),(204,1040445325121503367),(225,12282372246),(226,68010194857576208979402897),(227,1058469620443734191),(228,8670987641421590651050),(230,1116998272918880313),(231,133606367748219),(236,7600923328669009961002),(237,113259563843727),(239,9187577556224152453304),(242,102816619552880),(248,1090000314990715025),(259,136905506914492),(261,11289920815357093109778),(265,113259361722390),(269,56523849661879036393562159),(271,824242854582894678),(273,8929282601297477386393),(274,74960485185570016955211836),(275,824229107063062575),(276,1013426478417846350),(277,544983388030165042),(305,4501523500931586908202),(311,453131393819600686969470279706),(318,12483166235),(327,113262180548635),(330,963883583378350223),(336,1013416031581241489),(340,1094498417932353582),(345,80273610948675),(351,1089941486756020311),(354,14794739153262386675778),(357,133049497862254),(365,103366643826710),(366,549504033309073455),(367,12027736550504451858438),(368,1121530463339176129),(369,7674777890850203615367),(375,963883583378350214),(378,1035945575865442438),(379,102264782938136),(380,38690090871215908446724152),(384,1049465170840576134),(386,1008925627570028688),(387,16711622785),(392,58639802135330034694717586),(394,15704481904),(395,1062978718434410635),(398,128656552321162),(399,1053940177930469486),(400,127008761045162),(401,62126769504304),(403,3800470679781707800623),(404,67078129041473),(406,8965991420966634496134),(407,9187573050422951600303),(409,53198639723788536736989320),(415,4501505506876257329178),(416,8633923006042299809963),(418,12953542816),(421,4353940561485499850777),(429,136355683680375),(431,10134085679),(432,73450914556265487358607560),(433,62126769537041),(434,71031550081329409496195128),(436,126458199982199),(437,136903694696631),(441,8965964399369407094918),(442,1121520015226921144),(447,5838921754),(449,1013429226861772953),(450,549505682912428097),(453,117661972979858),(455,133055269986450),(456,1058472921193210031),(457,129205167054863),(461,1117021364273741935),(463,338960122098487518779364425885189563334808),(465,133605831155925),(467,64986920965243517535568010),(471,136904701059161),(473,106114550341785),(475,896281202939060246),(488,70729798237272470224715911),(489,10470252679),(492,136355684106428),(499,8523183985454473674831),(502,100617059385494),(504,8486322008206566809616),(508,133053792829550),(511,1237135),(517,1117025762320244814),(519,1008885487811026966),(524,116009685147786),(545,1237006),(554,73450582433783175621877915),(557,517962341498150937),(558,8633913992245169733770),(559,544999333096251417),(561,15705358563),(562,16242229475),(563,16242262243),(564,8523328107792261324935),(566,133056343752823),(569,73148498165486801895964719),(573,1094503917571023035),(574,117657945956491),(579,8670811988390866698375),(584,1058448728514674714),(585,136904701329591),(586,1621361843598311496),(594,8929066404873044705419),(595,7084369463005371957271),(604,1121529913650462902),(605,1058470171138973835),(614,1053965465556934752),(620,36876591438807675395645496),(621,117659959230478),(622,43525683374625041508671504),(623,133053792763991),(626,1819521877275213875),(630,8929260077250348269678),(641,968374537145409671),(642,58830382293021),(644,9187573024583690084522),(660,1099011914909302966),(666,106115489988775),(669,1058472369826644083),(675,129205167054990),(676,864758206584119343),(679,1053947878404218944),(697,133049564938337),(700,8523269560994420498492),(702,14351864145614343323654),(703,128657893843040),(705,1747451634491162658),(707,14942159963120948363279),(708,15089733908562725388294),(710,842274297670353043),(713,3318037),(715,105565800366107),(716,14499591248083033849922),(717,3187015),(718,846779546028261515),(719,101712409403439),(721,3186995),(722,14315123807345938333762),(723,864776896872423488),(724,136902151209135),(726,963833549692796950),(727,102260353384506),(728,1058448728514674830),(731,1008923974476628057),(732,124804368777350),(733,124801751048234),(735,100066027552782),(737,1035908187906162790),(739,436896998114123801),(742,828762948495417479),(743,133049497796695),(745,9187532511980132303042),(748,1116972981198831736),(757,1121499123901980838),(796,1121515618656944322),(804,1040455772025577647),(807,63227824889878),(810,1094484123408851079),(811,8965959893568273334406),(812,15704383567),(813,102266796204086),(814,15705358447),(816,6973711533054597242934),(819,128655075270710),(867,1008911881928704047),(871,554009278982619191),(875,15705161839),(880,136901748514951),(882,136905506963666),(903,508950193299922958),(905,508960089509019718),(907,9150638973249540505710),(908,4362567728),(909,15436464239),(910,11677851751),(912,67078330392679),(914,483350),(915,136351925075990),(917,1053944579668443311),(919,113811266068615),(920,70376663924795),(921,102816619348115),(922,12282380438),(924,544971292731129894),(925,15839617219),(928,4766938253770728806273945974562991),(929,85769423954013),(930,5838954551),(931,136355146326136),(932,16376553667),(933,136354878636151),(934,1089999766509469807),(935,483342),(936,63227824889881),(937,136351656632407),(938,136353804632183),(939,136354878374007),(941,576527279267176528),(942,8965991420966902775942),(946,1116998272919207993),(947,1044962122311065775),(948,1121523864993988761),(949,136905506832562),(950,136904903041251),(951,102816283861146),(952,963850593868234838),(953,128658296496230),(954,864771402066083904),(956,837749804301860987),(958,128653062004760),(959,1053944574902657067),(960,963875885588340800),(963,1040432131183337622),(964,9150593984536427307062),(965,15705071739),(967,1117010367815278650),(968,136905506881720),(972,1058448728581857446),(973,1062978718233223343),(974,1117025761380720704),(976,1117015865104982112),(977,1089988770453708864),(978,136905506963634),(982,16644833409),(984,136903694680241),(986,1035945575462789254),(987,15704998011),(988,15436636271),(989,1044962120432017583),(990,1040432130981970062),(991,864770298594459670),(992,5838954521),(993,15503745190),(995,83570400616474),(998,4722897968105324732441),(999,842269899086766219),(1001,106114617491598),(1003,105561304514670),(1006,15704899695),(1008,1053965469784858720),(1009,123159598211216),(1011,4722911482202070384665),(1012,517946946456313882),(1020,62128917250065),(1021,544983387358937113),(1022,1053968771004096598),(1023,97315369525308),(1024,806209208243904534),(1030,4722911482202070376473),(1034,702640713217318928),(1035,96216797241383),(1041,531455546046693401),(1042,545000429789265945),(1044,11745443982),(1045,96218408689806),(1048,1062978719844016334),(1053,95667175825457),(1060,522480784532529207),(1061,58337607564875981765623830),(1062,797203662082244711),(1063,16712106200),(1065,684627416971264024),(1066,12953551008),(1067,1094477526070509718),(1069,1094477526070542490),(1070,15839469781),(1073,133603213631638),(1077,553996086655246361),(1081,1269782),(1082,5838684185),(1083,1094498968359362743),(1084,70376865292398),(1085,127007620407462),(1089,66524816048184),(1091,47832514355250),(1093,8486466144290800091246),(1094,1040428282691068039),(1097,5301813265),(1100,576527830633791591),(1103,1094477526137757862),(1105,15503999174),(1108,1062978718233125003),(1109,102816283967515),(1111,5301780497),(1112,237590),(1113,136353804116080),(1118,1053912689468637263),(1123,8634112124787297796143),(1126,75264598406567164418392216),(1128,12282175623),(1129,106115422724249),(1130,106114684526745),(1135,531478088182710297),(1136,1089974476467519658),(1139,842273746773524627),(1140,116010826260627),(1142,136904701657304),(1143,127008761127095),(1146,1094503917571088582),(1148,1040455772629491847),(1149,927843788289073174),(1158,1099011914909532372),(1159,133606502310101),(1162,1116992771199787037),(1165,136355684073591),(1167,576527829895405623),(1169,6936818042712114741386),(1171,6604483882421463040082),(1172,98414478458939),(1173,74962330098708305973674178),(1174,5838921757),(1175,1094498968627724434),(1176,70376663900239),(1179,576527830633791575),(1180,544988885588344857),(1181,136904701575361),(1183,1040432681274515591),(1184,128105386918038),(1185,5838921742),(1186,128654538793103),(1188,12012978235),(1189,1053945679448522926),(1192,819716710671704111),(1195,136904768684215),(1196,136904701575351),(1197,136905506619569),(1198,70376663965806),(1200,66526292623385),(1203,134155184070813),(1204,127005942538390),(1207,102266795638806),(1209,237582),(1213,101713416036400),(1220,126451824091248),(1221,10402586679),(1222,1089997567486255182),(1223,73449401725068868234485894),(1224,113811668074550),(1226,1171478),(1227,16712098008),(1228,101713416036412),(1231,121509458231453),(1234,12483256432),(1236,1094478076094898330),(1240,136905507029180),(1242,1117015867454570701),(1243,1094477525197996179),(1244,1040455772629557383),(1245,1044962121035997319),(1247,127558852591793),(1249,1116992773347090489),(1250,1058448728716075162),(1252,102266796114007),(1253,136904701575321),(1254,1094503917571096746),(1260,117269494144196338226946082),(1261,127008761110705),(1262,576523981604839483),(1265,128655075172406),(1268,5302083601),(1269,1058449279075868826),(1272,1094503917571219669),(1273,119311374639250),(1274,1094478076094660755),(1275,126456051916854),(1277,127558852821167),(1278,864791189852258333),(1280,1058459725509836934),(1281,127005405601962),(1282,1040432130981969942),(1285,123615100178949695544049670),(1287,873796744135131270),(1289,1040432681274695830),(1290,8634085135073625366571),(1291,8634085150470546735193),(1293,126458199466096),(1296,1040450824424702118),(1298,1040455773166624934),(1300,7896044216647773003834),(1302,7895909108658951888924),(1307,508942495175229454),(1310,8486511180284925698087),(1313,113259361722383),(1315,5301985302),(1317,4464643554371925901368),(1318,62128917250127),(1319,48384350765111),(1322,927847080649941007),(1326,136355684122812),(1330,1094503917571063974),(1331,8486466157489234174016),(1332,1094503917638443174),(1333,12416573610),(1334,121510397894802),(1335,1094477526070583435),(1341,1008908581582118970),(1343,62128917282895),(1344,7084252356221592076352),(1349,1058470170803527855),(1350,129205167136943),(1351,1089973376687415471),(1352,16376479932),(1354,123709286932626),(1355,1040455770549117063),(1356,11745239175),(1357,1013426478418247825),(1359,96768768532615),(1360,7158165463547868733606),(1364,128655344214191),(1365,106115422945456),(1366,117655663566870),(1368,136902151200944),(1370,1094503917571219657),(1371,136904701657263),(1372,576527830432489519),(1373,1040455770481934478),(1379,1117015867252736089),(1381,7158178974346951868550),(1383,117112015798416),(1384,9150593984536695742522),(1385,96768768655499),(1388,1089973376754573487),(1392,15637799054),(1393,38689795687284129957158929),(1397,58639839069350577686372486),(1398,15436726383),(1400,1008925627905581208),(1401,12953264273),(1402,62126769504303),(1403,96768768458791),(1405,101167351849095),(1406,136905506619559),(1408,1062978719843827886),(1411,549502382296875034),(1416,1040432681274704047),(1417,837755298436825143),(1418,1089999768120082543),(1423,123615100178949695544115210),(1424,4464634545523806445655),(1425,1094478076094898346),(1426,1094477526137757831),(1439,968376736571383955),(1440,1040432681274720431),(1441,1022419930287661190),(1443,1058472918978617519),(1444,576527279267217495),(1446,100617059246230),(1447,96768768688263),(1451,136905507012792),(1454,106115422896298),(1455,96768767647783),(1456,123314123386405014953541657),(1457,126456320450662),(1459,117659959230487),(1461,8633913996085943459883),(1462,8633940988001188962368),(1463,126456320352314),(1467,1117015867252408409),(1468,1053965470590263392),(1469,66528171712537),(1470,136904701427887),(1473,544997681681260569),(1480,576527830432407599),(1481,1035908187906162799),(1482,3154296849),(1484,128655746359360),(1486,936836693155233932),(1487,1040455773166362759),(1488,1013416031648342161),(1490,1099011913835569335),(1491,463918595744325646),(1492,3154329617),(1494,1171515),(1495,58639802157838136153030790),(1497,837770698042949747),(1498,100617126535310),(1500,1121529913650503862),(1501,113811198918795),(1503,70729798237268071574225031),(1506,783705508590133308),(1510,106114617417881),(1513,117659959230523),(1516,8523413689380864647334),(1517,806211407468380186),(1518,968376736504135827),(1519,105565599522880),(1521,74961887160654662267519095),(1523,932341341542989959),(1524,1008892084881121335),(1525,1053968769527701568),(1526,8634112134683976319087),(1530,85769423872055),(1531,101716570980494),(1532,833261598239883329),(1533,1053955571093291126),(1534,128105454166166),(1538,544757697290689817830759743628),(1540,553978492321456153),(1544,1089998118584795319),(1545,100617059180686),(1546,100617059221646),(1548,9150404799263593209904),(1549,102816082411659),(1550,116561924391024),(1554,1121529913046384852),(1559,16242262139),(1566,1053955575388168256),(1568,13825335343),(1571,8633940988001189216320),(1573,119304595709969),(1574,9150404794861318774800),(1575,100063075033114),(1576,1035927977369919527),(1577,70376462598231),(1582,134702188167317),(1594,14429905049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2083891 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6a40ce82950911 0x243404c80a108c6 0xb3416883310672 0x10e42aa84c300bb) (w 0xd401d815f086e 0x24a427f4083818e 0x3b616182c10d0e 0x44c04c804b0675)) (q (w 0x3b40978a9b00b2 0xcc3db8083121e 0xd4143803b02be 0xc9c32d4083818e) (w 0x1164468856f16c6 0x7fc00a8b010116 0x28404c874b0096 0xdbc04881610676))) (q (q (w 0xcc21c84c100b2 0xec0af84370026 0xd40a18187006e 0x2e9c5b1404b818e) (w 0xcc0e283550ade 0xdc06384370026 0x1660488071030e 0x2c006877901d9)) (q (w 0x1d5402c40a1800e 0x3d454f8361002a 0x2cc12c81a5035a 0x30408883ab0232) (w 0x4bc1c182cf0a16 0x10e401a80830096 0xec063815f0066 0x10dc14381430142)))) (q (q (q (w 0x1a544f485f48097 0x27a41b1868280b3 0x24401b8059028a 0x12c0a18187086e) (w 0x1222025c04d050e 0x464177804d835a 0x30456780351532 0x63422b887b1256)) (q (w 0x310436280150446 0x10e426486d715da 0x31c0af8033086e 0x15bc048804b0076) (w 0x3ac0c38037014a 0xd621b80130096 0x57c014800d0291 0x157c286803b018e))) (q (q (w 0x2772014c0350066 0x1a1c47685c315da 0xb0c003800b0d92 0xb4c13281168097) (w 0x10e401480bf0096 0xcc41038187006e 0x57c20084570ac2 0x157c286803b018e)) (q (w 0x213a014c0350066 0x272c232404b8aaa 0x10e40258bfb1062 0x115c02d8187006e) (w 0x57c01980350802 0x3ac01d8029018e 0x10044cb84370026 0x13b2014c0c7006a))))) (q (q (q (q (w 0x9944e5837515da 0x29401484370872 0x96c5fe8542806b 0x6e13f88e10036) (w 0xee24c8aed02b1 0x135c0ec404b8a86 0x6e436b85ce80b3 0x10e40488059002a)) (q (w 0x1660d980370052 0x307433784c9123d 0xcc41b882291536 0xfc02c816308ae) (w 0x6c01b80a504b6 0xa6421b81650ac2 0xa4427850d132e 0x59401b804b0066))) (q (q (w 0x265c05284370872 0x10dc21c803a8037 0x5201dc037014a 0x137c36b8c4103e2) (w 0x255c01f843902de 0x1d0400a404b886e 0x2bb462088ed0912 0xfc21c84df0dae)) (q (w 0x150c0cf843712ae 0xd401d804b08ae 0x6c0198029132e 0xd613083748037) (w 0x132436b84c11839 0x1f5c29181308077 0x5c40c2816700ba 0x24401d85cf0e92)))) (q (q (q (w 0x156c2af803f050e 0x10e429b825b0356 0xd401b8033086e 0xfdc20084530052) (w 0x77c3b6404b87fa 0x141c612874916ae 0x8c0424059886e 0x7b40f88b7d062e)) (q (w 0x17aa011c1b9031a 0x173c01f805d8322 0xd401b843702b2 0x12c02c80a50052) (w 0x8c00a408387ee 0x2bb4620803b183a 0x24404184c90dae 0x1641fe80290872))) (q (q (w 0xd400d83f70096 0xa645fa401b8052 0x7940dc867d11c2 0x135c00a86d70dce) (w 0x10dc21c80910992 0x2d1c3eb40238052 0xd605280d508ca 0xe404c8453061d)) (q (w 0x8c1fc403986e2 0x12e21b801b026e 0x540b5816d02ed 0x12c022829710aa) (w 0x4dc0148439006a 0x8e01184370036 0x8c025829707b1 0x24da011c01b0052)))))) (q (q (q (q (q (w 0xdc35a86cd0f16 0x199c3678746806b 0x224c053404b839e 0x1d2c2bc88b280b3) (w 0x13444f40838eaa 0x291c154404d8322 0x3244cc823b0312 0xb34048820f0e6a)) (q (w 0x78c05482848133 0x2a64199800f0eba 0x313400a81690f9e 0x7343b281fb012e) (w 0x8c00d82a3054a 0xa5c01b8299050e 0x286014819d0342 0x282053c0dd0b7d))) (q (q (w 0xa5c01b82c90132 0x2860148023050e 0x1c401f80a7148d 0xa8c04b81cc814f) (w 0x7fc0ed40a9806e 0x6e427981e70622 0x15ba05fc5b1020a 0x5405f804b8096)) (q (w 0x10e457680a10152 0x156c16480830132 0xa640198297006e 0xa400d8023050e) (w 0x1b5c02540a1886e 0x30621c80f7017f 0x28406080a90551 0x20c16680370132)))) (q (q (q (w 0xa1c01482970592 0x26621b801b0046 0x552050c037188d 0x5202cc92d00b2) (w 0x3060308a550a8e 0x1a7c2cb80590c45 0xa6421b84390132 0x2660488029052e)) (q (w 0x56c3aa804b0141 0x155401d890d08c6 0xb3416880990982 0x8c00d84370872) (w 0xa414b8037050e 0xd7c00a403b8122 0x244107810b0e6a 0x25cc4a1861e8097))) (q (q (w 0x542a380610133 0x130c025803f0152 0xa1c14c82970076 0x10dc014801b0046) (w 0xd44518b928097 0xaf4005800d0e76 0x2fa005c2c3000e 0x2c04180370872)) (q (w 0xa1c01482970096 0x28621b801b0046 0xe42b7821b0be9 0x2c9432a8021035a) (w 0x540d980a900ce 0xf4c02f89c5050a 0x2bb404880370006 0xdc4cc40678872))))) (q (q (q (q (w 0xa9401c883a8153 0x22c054889f0346 0x42c39a847d00be 0x89401b84370872) (w 0x10dc03382f5006e 0x76c18840398872 0x4bc5e281b90a8e 0x3c423084f30072)) (q (w 0x2c04182d30142 0x10e4025855b121e 0xa1c011801b086e 0xa5c01b80330532) (w 0x299a005c03b0052 0x16201cc2d511ea 0x165c21b869f0872 0xa414b82990c46))) (q (q (w 0x21da005c0910016 0x181201dcb23095a 0xd542f3880d038a 0xec33583490e1e) (w 0x1a7c01b8005152a 0x1a6c21c869d086e 0x188c08f80588077 0xb4c01c803b00aa)) (q (w 0x130406086a90272 0x157c28585010ac2 0x1a7434d80290016 0xcc34f80230872) (w 0x2db400d86ad086e 0xdc34f869d011e 0x1f4a01cc4370872 0x1c400a81fd0a6a)))) (q (q (q (w 0x76c491403b80c2 0x8bc3e9859d040a 0x5941558243033e 0x2c21c8ba103fa) (w 0x37400d87550052 0x12e21b8045007e 0x15601482030541 0x212c0d280d90559)) (q (w 0xec025894b040a 0xa4005801b0eaa 0x10dc022803f01ba 0x15402281310122) (w 0x11404c403b8122 0xec0e380151486 0x11401f805502ca 0xee01484370872))) (q (q (w 0x29c025c20f013d 0x254202ac091086e 0xfc0488071146e 0x6cc0dc8015086e) (w 0x166014803b0072 0x16410784551351 0x6e4256801500aa 0x15840148023086e)) (q (w 0x72202ac0330016 0x10e402a827f09e6 0xcc005855f0052 0x15343eb40558046) (w 0x8ac33d40598eaa 0x10dc01f80590e12 0x1b5c01c827f040a 0xec02a84390016))))))) (q (q (q (q (q (q (w 0x17ca02cc0290036 0xd74571405f9262 0x6c3aa831e80cf 0x10e421b80550dae) (w 0xa413d803b006e 0x2a64007408380b2 0x1d9457a408b836e 0x22f419c8b9d02d2)) (q (w 0x10dc3aa80370986 0x22c4a28091002a 0xe428585611536 0xcc2af86d7006a) (w 0x6c01d80550872 0x8c4fa8059086e 0x166014800b0106 0x24445e806700bd))) (q (q (w 0x158425e875500b2 0x2c36b8039006e 0xec02a84390066 0x2a7a019c4370036) (w 0x12c081898f034a 0xcc1078735028e 0xec02a86d7006a 0x10e400d80230016)) (q (w 0x188a005c029086e 0x924127861f008a 0x4dc2f580128037 0x97449f402381d6) (w 0x246c00e874a8067 0x6e00d85fa8073 0xee10880af0f0d 0x2712025c00b0879)))) (q (q (q (w 0x7405240558eba 0x17e09e8ab080b3 0x19e4f88ab505a5 0x10e435083d70ff1) (w 0x1ab401986050d52 0x11428f86a50a2a 0x1172019c0450bce 0x10e43638015065e)) (q (w 0xbac532803300f6 0x147c35686a50336 0x1dd434f85150f46 0x49c2104033808a) (w 0x11421c86c68107 0x6cc5ed86828117 0x1143ba819517ce 0x6945a0809a811f))) (q (q (w 0x7ac01b856f011e 0x1143ba81950102 0x114341812717be 0x2460458014811f) (w 0x204243408f811e 0x23c3ba80910133 0x24a04fc0450066 0x24e01b84671372)) (q (w 0x6540408bf71649 0x28402280928143 0x27c04880451732 0x1143ba8033011e) (w 0xac0d5823e8067 0x23e1ea83b08057 0x17ba048cb910dc5 0x24e2f685dd0f9a))))) (q (q (q (q (w 0x119a04fc1cf0149 0x13617589b9009a 0x54026874b118d 0x1b8404f8045006e) (w 0x2c5432787fc814f 0x1d2c04f8b2502f2 0xdc4bd80c9158e 0x7ac60a81ef008a)) (q (w 0x38c5a640a9832a 0x28423340a98152 0x29c04080a91372 0xc00280330dc2) (w 0x1d4438540a18872 0x15bc26586170dce 0x29400a8045006e 0x26409b8017158e))) (q (q (w 0x66c1758a650872 0x2fe42f540a78142 0x11401b819b014e 0x26400180050066) (w 0x2e5404940a78142 0x1d2c00a810d0127 0x24bc01b87350192 0x5c3708005041e)) (q (w 0x28404c80a7008a 0x1d4430940a98872 0x2945c886e30e02 0x1d2c5638045006e) (w 0x5c05386e10152 0x10e40508099002a 0x5040d2809c8133 0x216c591812d0276)))) (q (q (q (w 0x1400183530962 0x27632a8b2500f6 0x2741aa8449020d 0x90c4978ac708c6) (w 0x2c941078439002e 0x140198045006e 0x27600a80990006 0x1d2c02285490c25)) (q (w 0x2dec23940a1814a 0x1d2c02280370122 0x1f32048c0a1014a 0x1bac38186f509aa) (w 0xdc05084390122 0x2743a58015008a 0x1c2a048c439002e 0x29409b82dd0b5a))) (q (q (w 0x10e40268ac714ca 0xbac234802b0192 0xcc00a80910336 0x26403d8003000a) (w 0xae04c807b1826 0x2d5c547404d8dc2 0x7ac02681a9034a 0x5c03dc081032a)) (q (w 0x26613e87c68123 0x276026805b02f1 0x262050c04d02f5 0x10e402680130122) (w 0x24fc5df839e814f 0x125c00381ad0872 0xc21d804d1376 0x1e175819b14ca)))))) (q (q (q (q (q (w 0x66c11d84f30a7d 0xcc2cf80071372 0x1ec00a8003000a 0x1e21d80a70876) (w 0x4c075807b0229 0x14019805b000e 0x26421d804d0006 0x10ec02680130122)) (q (w 0x1403940078872 0x184c05086908067 0x24404e80130a3e 0x1ce21c80070876) (w 0x1c6c039843b0099 0x10ec03d4007800e 0x173400b4007800e 0x2ec121824f05ee))) (q (q (w 0x1ee00183d080e7 0x2d8a048c5510d19 0x2694246848f1376 0xbe400940998176) (w 0x10e400e80730122 0x29405d8bdf0132 0x1ce2b48045006e 0x1c039843b0055)) (q (w 0x1ce05988628057 0x2661078877125e 0x186a04ec0af0e65 0x15ac37586f50f9a) (w 0x22c400d40a18ad2 0xdc28380a11106 0xa1c00a808b175e 0x26a44e280c901be)))) (q (q (q (w 0x1145d2809d10c6 0x83c01784390056 0x2400e80990586 0x29bc084401b80e6) (w 0x26400d85b910c6 0x6e052802b003a 0xac3bc82110e69 0xbda039c0a50036)) (q (w 0x2ec21c80171706 0x54022801b17be 0x2763e682f68117 0x2442b4856b002e) (w 0x29400e80130872 0x28403f8c148143 0x6c022803700e6 0x6ec42681e880e7))) (q (q (w 0x37c04e40a780fe 0x12f4053809d8ef2 0x1cc01585690ad6 0x29400e80130176) (w 0x27c21c80910142 0x29e02280370036 0x15a42b580370139 0x2460098091008a)) (q (w 0x29c04883191151 0x29400e80730056 0x6c04f84390142 0x2d8c4d28045006e) (w 0x276c5ec402b8036 0x2694045818900e7 0x29400d802b08c2 0x1fc60d401b813e))))) (q (q (q (q (w 0xce07180328057 0x22e28e801d00a5 0x1bd2048c1b70f79 0x27633a860f0ff6) (w 0x15ba04fc2991645 0x29403640a18ae6 0x28605086f280db 0x17da053c0cf1729)) (q (w 0x2a63328ba915e6 0x2a4469811f0c69 0x1c2c265806c8153 0x29c2fb406d8cca) (w 0x1bcc14b885502da 0x11433f806d0ae6 0x2a633280a90c32 0x2a42b980290de5))) (q (q (w 0x199402980688053 0xa6014806c80d3 0x1a2029c0530141 0xa60528029006e) (w 0x1a6012801f0b61 0x6e438384c50e15 0x2c029406d8052 0x2a2c58a4053814a)) (q (w 0x7a4501834f08ca 0x1a5c029802900da 0x280c380406d824e 0x1b6c3a684d30372) (w 0xa4093869700da 0x964509406d80a6 0x34406e86190cfe 0x1222050c0290192)))) (q (q (q (w 0x151c0ce81a906a2 0x1b6c38381270d2e 0xa438584c9098a 0x1c2a014c06d00a6) (w 0xa4036c701098e 0x1b4029402980a6 0x1ba4050815280db 0x1c2c26486db0876)) (q (w 0xa6029802900da 0x26fa029ca0b16c1 0x29ac5a0406d8352 0x65c0d281e68143) (w 0x1d43df40a98372 0x284c57d80c9001e 0x834024869d0152 0x6e40cb85b10d36))) (q (q (w 0x2a60dc80a1008a 0x34405dc64f0051 0x1ab205fc0450d3e 0x2fc1e683db12b2) (w 0x2a3a05fc0450d3e 0x11432880c18152 0x31c12c8b10818f 0x11432880bf0c0a)) (q (w 0x6a40d68b10817f 0x304063c19714d2 0x15bc26486a88183 0x10ec12d869d0f3a) (w 0x30c05f80c11622 0x194401b80a9018e 0x119c60840a9808a 0x276c54f40bf8152)))))))) (q (q (q (q (q (q (q (w 0x9d413d894115d6 0x1d9c0cb869b017e 0x11432880a908ce 0x2fc4778b40817f) (w 0x11432880a908ce 0x2a432884670642 0x110c3c340bf808a 0x20403f87750422)) (q (w 0x30605f80450ca2 0x2b4c3ba80210e55 0x2fc0548651032e 0xdc08e40c3808a) (w 0x1c3a063c5e70d52 0x31c3dd80d985aa 0x1a74354865103de 0x30c02285e70182))) (q (q (w 0x1502060c0c103b6 0xd9c3ad86ad1896 0x1142f380370d42 0x1a74174869f0872) (w 0x1eec5a084f301b2 0x1aa44ed81a9034a 0x3040f585e7017e 0x3060228651032e)) (q (w 0x227a061c0650d39 0x31e030845d17ee 0x1a9c01b80f90d51 0x2fc06381b70a9e) (w 0x30403087bd032e 0x145402280a90ca2 0x276a063c0450d3e 0x2fc06386ad027e)))) (q (q (q (w 0x65c060806103d6 0x30a063c0450ca2 0x1140d487bb05d2 0x31c0cb806103d6) (w 0x11432885e70182 0x1140ff86508183 0x24dc35640c38182 0xbc1d3869f04b6)) (q (w 0x1f43ba8c3d0422 0x2c440f58ad3111a 0x2a405f80c10186 0x1a6c01b8651032e) (w 0x7401440a9808a 0x3065328028817f 0x30e21284270b49 0x136a063c5770c2d))) (q (q (w 0x7ac0308045003a 0x36614b82ab033e 0x3b62f180650ce1 0x1962fc80650db9) (w 0xa5c155825f01b1 0x6e41ec40d983fa 0x7f40228ab111c2 0x19d206cc29701b2)) (q (w 0x183a078c67d0aee 0x13742ee40c7818e 0x2c20740f7972a 0x2d9c00a80eb01ee) (w 0x17c02280d9007e 0x1fea02fcab10406 0x18c2ee85f907e2 0x272031c04502ae))))) (q (q (q (q (w 0x90c443409d947a 0x18e03182030556 0x18c33e834b0c01 0x2743aa8297040a) (w 0x36400a8b670016 0xb6c022803f00be 0x18e022829716ce 0x27630b80d30cf9)) (q (w 0x193401f87550695 0x36433e805f0c02 0x1143388991008a 0x3ac5b38a4681d7) (w 0x3ae06c80450c9a 0x3de12188011295 0x297425683b70909 0x6b407b8a6911c2))) (q (q (w 0xa5c10182ab033e 0x5b45638b67008a 0x17c3aa80d9007e 0x3ae0758063008a) (w 0x3de3fc88150889 0x1eb43aa87dd0125 0x2ea049c01516ce 0x18c01f809308f6)) (q (w 0x1145b3805f158e 0x2154075800b01b2 0xecc156405f852e 0x17c06c829704be) (w 0x1dfc2bb8a1480bf 0x24e2bb870480c7 0x24e049800b0ddd 0x2c0318345006d)))) (q (q (q (w 0x17c00e88e08177 0x6cc01b8045052e 0x180c05385e481d7 0x2dac031816b02da) (w 0x6d401b804501d6 0x702031c0bb0126 0x11447082190012 0x26c410b89b1006e)) (q (w 0xdc022800b0f5a 0xb8437240938396 0x85410b80b90a0e 0xdc02287ad052e) (w 0xa2049c0930016 0x13fc01440a784c6 0x2ee1a08b5c8173 0x3ae34a85770d19))) (q (q (w 0x3e631985770c59 0x1bfa080c203006d 0x3aa081c6ed0aee 0x72c04980bb024e) (w 0x3ac1048273006e 0x26c401480630ac6 0xdc0e580930176 0x2c07840bb8016)) (q (w 0x2ec082c037008a 0x1e9428382e08177 0x18c2b180eb014e 0x2ec14b82870126) (w 0x18e0058105006e 0x18c049c00b0f59 0x29e18387b080c7 0x3c406781010425)))))) (q (q (q (q (q (w 0x2c0638037008a 0x10ec00581cb002e 0xa6c14b88fa8177 0xdc02280f1019e) (w 0xaaa080c00b018e 0x10ec05d8101060e 0x2c01b81cb002e 0xf3422d80c68177)) (q (w 0x256c01480a7002e 0x11401f80f10396 0x2c18380370176 0x1143f480f0814f) (w 0xa6c07c8121050e 0x3ac18380a70556 0x2c01b80bb00be 0x2d5c0728102814f))) (q (q (w 0x29c0148bb90972 0x18c07885670aca 0x2c1838037008a 0x52031c00b0f5a) (w 0xdc04980630b52 0x2ee5b3864e814f 0x9c401481b30a11 0x3ac07c81210fd2)) (q (w 0x24c130800b01e2 0xa6c14380450ac6 0x5401b80a7052e 0x18c00a81fd00c6) (w 0x18e2b78037806e 0x10ec37583ed1229 0x24e0948637015e 0xb2a053c9951051)))) (q (q (q (w 0x1c344db8703098e 0x2eec04085d90126 0x1baa057c0371052 0x284c34080dd0876) (w 0x29ac05380c9015e 0x216c3de891a814f 0x2bc21d8754815f 0x1762063c0a700fe)) (q (w 0x1d5c1ad8199136e 0x1762072c0c7014e 0x246c040819717ba 0x39442d80af026e) (w 0x1d2a057c0a7018e 0x1d52063c1990876 0x7b421d874b032e 0x24c06385d900fe))) (q (q (w 0x1e82049c0a7015e 0x1d5431b8505086e 0x1ef41ad89cd0e12 0x4ac02380930dba) (w 0x1762023c039009e 0x1c3201dc03b0042 0x176457d82430646 0x7bc01d813717ba)) (q (w 0x1ef40cb80a903ce 0xee02380390396 0xec1ad801d0ea9 0x18422181c28077) (w 0x17e41ae83e6808f 0x1b7450181ff0e1a 0x1d5a027c56d0126 0xee01d804f17c6))))) (q (q (q (q (w 0x17e435683630e19 0x7b40f3807503fa 0x1baa027c283050e 0x1b7445780dd003a) (w 0x6743e785f90d02 0x13e049804f10b6 0xa0c14387ff169d 0x2d3a053c6ad006e)) (q (w 0x13c3ae80a703fa 0xb2a027c6cd050a 0x13c04980430076 0x284c10c4043806e) (w 0xa1404281db00d2 0x6a45348a6b0a8e 0x10c50181ff031a 0x1292027c1b90126))) (q (q (w 0x6a4534804f008e 0x10c2a38a03031a 0x30ba021c0b10372 0x24002802f0eba) (w 0x1e403a85d88013 0x3c0f08a96808f 0x1b3401d891b036e 0x3a027c04308ce)) (q (w 0xec3a981b70042 0xdc38b40218d9a 0x1bac2dd8b9e80eb 0x6dc00780210072) (w 0x1b3401d804f0366 0x76c36e80430e12 0x10c1cd8075011a 0x4dc5ee835a8043)))) (q (q (q (w 0x13c2dd810e809f 0xec01c81b303c6 0x10c38486dd00f2 0x15bc01085f9008e) (w 0xdc02187470736 0x37447386808043 0x10ec37589950192 0x2042ec809303c6)) (q (w 0x1a92010c02100fe 0x147c01dc6c70152 0x2a02021c69f0f02 0x1e42023c6a1006e) (w 0xf5c356860504ba 0x1a7c02383cd07aa 0x27f4005801d0d42 0x7600e869f0c46))) (q (q (w 0x10f2023c9c50029 0x222a027c01700fa 0xdc48f4079806e 0x2165d681ea80fb) (w 0xa2046c4f90051 0x118401440a789fa 0x2c63ae8028815f 0xa2063c4e308cd)) (q (w 0x13dc01440e589e6 0x3c601b82a681d7 0xa207cc0370889 0xdc29841018a0e) (w 0x416271838e8207 0xa2083c037088d 0x8440144109841e 0x44601b82a2821f))))))) (q (q (q (q (q (q (w 0x1192089c03709c1 0x215c014411589c6 0x3fe07f8028822f 0xa208ec03710f1) (w 0xe8c0144121921a 0x4ae44f80288253 0xa2096c0370fcd 0x2d5c014412f974a)) (q (w 0x4ce10380288263 0x1cc209cc92f0051 0x1dac014413b806e 0x4360868028827f) (w 0x1f3209bc4e3026d 0x138c4704141806e 0x516271846c8287 0xa20a3c037044d))) (q (q (w 0xdc44c41498a52 0x53e271891a8297 0x102a0acc4e31319 0x2334014415b89c6) (w 0x58657e802882bf 0x9ba0b1c4e315b1 0x138c1ad4165806e 0x5ae01b8c1882cf)) (q (w 0x8620b6c98f0051 0x4f4014416f89c6 0x5c601b8c52827b 0xa20bbc4e3151d) (w 0x1d240144179984a 0x61627181f082f7 0xd920c3c03712b9 0xdc5a4418b806e)))) (q (q (q (w 0x138c01b82be8323 0x29627180a48327 0xa20b9c4e302e5 0x218c014419d8cae) (w 0x69e1b980288343 0x8a0d5c4e3185d 0xcb4014402389c6 0x6be4cb8028835b)) (q (w 0xa2085c10b0051 0x19c014409f813e 0x6c601b8ab880cf 0xa2019c4e30065) (w 0x264014405580aa 0xde01b80f68133 0xa207bc95b0051 0x1464031401d803a))) (q (q (w 0x6d628e80628053 0x3e20dbc4d10029 0x5c20dfc68d14f6 0xfa016c03f005a) (w 0x28820e0c2211626 0x2b405c41c385fe 0x2b61d48c5d018a 0x19f4526843b0ce1)) (q (w 0xb41e6800b0cea 0x3160dc80c68173 0x18a054c6c70151 0x31447c41c5898a) (w 0xf5426c40c58332 0x6c0314199848e 0x72626686ec838f 0x10e40098ac70769))))) (q (q (q (q (w 0x3bc003804d0e96 0x10ec059837d0192 0x16e45078138839b 0xb0408281cd01c6) (w 0x1a4a071c43b0166 0x1ec03181b70e4a 0x13400d81050182 0x1e3a03dc48b0b72)) (q (w 0x1c026807b0e4a 0x324071848b0b72 0x1ee20c843b0166 0x11f400b807f1825) (w 0x2cc1c587e30872 0x30603d84390876 0x38e11c84630271 0x5c03f80c106a5))) (q (q (w 0x1ec21c843b08fa 0x1ef407181ec8183 0x1fc060831900a2 0x1ec23e8439002e) (w 0x146059843b020a 0x1ee21c8091002d 0x2461b6816908ad 0x2aec0758aa91681)) (q (w 0xd443de81970376 0xd4403d40c1802e 0xb3c3da84390182 0x9c077838b020a) (w 0x1ee02883c70166 0x9c03d82c1001d 0x1f8a028c0b300a2 0x52203dc3530872)))) (q (q (q (w 0x5c5f380690962 0x22403d831d0872 0x7c01380250006 0xb44082805101ea) (w 0xe059838b073a 0xc0488a99002d 0x3d404489f314da 0xe21d80510166)) (q (w 0x1bc200fc07d007d 0x7c33a4025838a 0x1bbc37884c5008a 0x1bba00fc0d916f2) (w 0x19d40458b79004a 0x7e00f80d9008a 0x60a012c501014d 0x221c1028281050e))) (q (q (w 0x1acc06e8aac804f 0x148c05f86b280a3 0xad40a840698a3a 0x10ec028407b856e) (w 0x2260e980f080fb 0x20e15c82b70105 0x22e15c82b5011d 0x142041c5510105)) (q (w 0x2bc1c8405180b2 0x132403e86ae811f 0x1a4361805100c6 0x1a638986ae80a3) (w 0x12e05f833d0095 0x69c45882990c49 0x19b4357843b009a 0x68402580c900a2)))))) (q (q (q (q (q (w 0x1a12025c0510cda 0x13ba025c04b0106 0x1f602582b90576 0x1b0a041c0a50095) (w 0x97450986530996 0x3241eb86cb0c0e 0x1acc55683b10116 0x14433682b9056a)) (q (w 0x131c361408b8ada 0xa402540918d76 0x20e04886bb0106 0xad400b88df0c0d) (w 0x12c28d81cb0d6e 0x1ec357843b0d66 0x1a603486c280f7 0xad428d86b305d2))) (q (q (w 0x31c32486b7056e 0x144336804b0942 0x246041807b0ca6 0x12a410281b30141) (w 0xaec15b809100fa 0x194c04180510cda 0x2894045407d80f6 0x31c03e84cf0d5e)) (q (w 0x65c35b804b0942 0x19b4041807b0ca6 0xaec493407d80a2 0x2462b6804b0572) (w 0x3a415981bb1409 0x1e1c064808b0a06 0x14433686b70122 0x1afc041807b0ca6)))) (q (q (q (w 0x1c4c361407b80fa 0x1acc21d806880fb 0xadc15a80630a36 0x12e03d86b70096) (w 0x1adc15b82b500f9 0x19b4025801b0d5e 0x10a025c00b00a2 0xea028c51d017e)) (q (w 0x14405f866b0a32 0x4940aa403b8086 0x32c58f404380d6 0x2fc21e40518096) (w 0x1ee0f2869480d3 0x3a03ec1970921 0x482041c1bd031e 0x40409883fb0eda))) (q (q (w 0x22e13280bf035e 0x5c1328ae10261 0x267c3a781be8123 0x1e640bc84ad0ab6) (w 0xfec201817b03ce 0x6bc0808161079a 0x2fc132809100c2 0x2c09e80170116)) (q (w 0x32411f8b668117 0xe644a4813e8123 0x127414381bf080e 0x3dc555829b079a) (w 0x6bc080813102ba 0x2fc045800b04c2 0x57c3b681308143 0x101c1d085d28167))))) (q (q (q (q (w 0x5ec0d78af10386 0x2c059819f0202 0x5e2059c0bf0116 0x118a060c0bf0252) (w 0x2ce0d780c10166 0x1a8430285a710d5 0x18c02d89670222 0x29ac01f8369021a)) (q (w 0x19c050824304b6 0x2c578810102f6 0x217425680bf0116 0x4cc14380c10166) (w 0x19f206cc1af0742 0x7404b86171812 0x28402d89670212 0x4fc1d08133050e))) (q (q (w 0x3640b081e701fe 0x12b4080808b027a 0xe6405980c110ba 0x502071c2cf035e) (w 0x25c30b86f11436 0x1e409786c70026 0x79c07f810d01c6 0x12b414380d902c2)) (q (w 0xe841cc885d0266 0x4f406080a1059e 0x2c57880b300ce 0x4040bd80bf0116) (w 0x2741184079835e 0x4fa04bcc510cfa 0xed4117837d040a 0x25c57a84a70cd6)))) (q (q (q (w 0x25e05f8369007e 0x16c0318bd316dd 0xda404b8015151a 0xc24098824304b6) (w 0x2cc0338079080e 0x4041e68af102f6 0x2c04580bf035e 0xd3c06a405b8142)) (q (w 0x55a033ca8b0a8e 0x1e606e83290112 0x17aa044c0dd0c9d 0x22e12d89570346) (w 0x10cc14c80571809 0x68c2a1863907d2 0x1b842f58b3f0b86 0x18bc35e8c7504b6))) (q (q (w 0x64093811f0d22 0x15e08d8145029e 0x11a04bc3931285 0x18a023c65909ae) (w 0x12c2c4409d8cba 0x2ce02582c48143 0x15f2060c04b0b31 0x12c2c340d58096)) (q (w 0x38e0258b6081b3 0x30a000c04b0001 0x12c02940c38096 0x14e13480128097) (w 0x2a2074c0450d8d 0x145403140a9808a 0x3be28a819881d7 0x18c2078c0dd13c5))))))))) (q (q (q (q (q (q (q (q (w 0x64c01f40f5898a 0xa6052802881ef 0x12ec03f87bd0229 0xa1c08840ff8376) (w 0x109c273841c820b 0x2cc272820b024a 0x16442c985a301aa 0x28c1cb80bd0b1e)) (q (w 0x3f407d82fb0022 0x117c0818231043a 0x461f280cf1046 0x291c36c843b0b59) (w 0x49c03d801507ca 0x22cc08681408147 0x28c05f80990dce 0x1494093827d00f6))) (q (q (w 0x3cc2d740a382a6 0x2f624c85428167 0x2cc576818d0109 0x280c0dc843b075a) (w 0x5421d8aed0dae 0x532042c43b1882 0x5405fc1a50352 0x21421d8aed1882)) (q (w 0x1b4426486f0819f 0x9ca079c4370876 0x3b41048739102e 0x1a740aa806100ca) (w 0x132444985f480cb 0x1a40fe81ff00ca 0x49c0678059086e 0x10ec03481770876)))) (q (q (q (w 0x2092032c269086e 0x19403b40ed8412 0x1845da40658876 0x10ec032807702aa) (w 0x23543a140fb824e 0x9ca07ec6a90c2e 0x3f4081c73916be 0x13242b6820901da)) (q (w 0x16403b8127067e 0x10ec21b806900ca 0x132433e870d01e6 0x1a72076c0cf01f6) (w 0x19c410486dd0206 0x90c0c0822c81fb 0xa1c0d982ab03ce 0x3f410487e904e6))) (q (q (w 0x3ec09380ed0ce2 0x10ec034806500ee 0x33c2b68059086e 0x6140ed816e80cb) (w 0x1a436b80470a8e 0x10ec03280b3086e 0x46c26b8015075a 0x1ec02c80f3067e)) (q (w 0x19426484d7002a 0x16c41ff83ec808f 0x310400a81970372 0x1940598aed0dae) (w 0x1b7203bc3ad0876 0x3b614386710306 0x5407681fd0d39 0x540dc81431882))))) (q (q (q (q (w 0x10dc03486d71882 0x33c03280850166 0x10ec0238077075a 0x6e414c8142808f) (w 0x5436b874300f6 0x10dc03484c909ae 0x10ec07980650166 0x1f203bc047075a)) (q (w 0x6e44f581430236 0x310400a8aed0dae 0x10a403b86290532 0x3cc03280b3008e) (w 0x10dc21d8069075a 0x19602c8062808f 0x2c4203bc0c7156d 0x56c338825b017e))) (q (q (w 0x10dc03481590a3a 0x10400040858876 0x16404280628003 0xa240bf4041808e) (w 0x51c32086d30516 0x1a24031851d0ce2 0x540348059008e 0x10dc21d86d10082)) (q (w 0x32406580d902ca 0x147433881470c82 0x182c344828f00c6 0x1a402c8047002e) (w 0x5421b843b0da2 0x10ec14781530082 0x21621d86890e9e 0x21402ec25b00b9)))) (q (q (q (w 0x21401486d4810b 0x10dc21d804700d2 0x56c1c286dc810b 0x1640348147010a) (w 0x10400a86d1008e 0x19c2020c43b086e 0x10ec0348041036a 0x1060238059086e)) (q (w 0x192042c12301a9 0x1742494065808e 0x1444386898900bb 0x19421b843b00d2) (w 0x552059c041149a 0xd641a381070822 0x172c24a8112817f 0xf8c1ef84270182))) (q (q (w 0x3061ac810706b2 0x109c025c04b02a5 0x65c3228057020e 0x5406081ef03d6) (w 0x184038806b00de 0x144428c8359017e 0x109c035804a80af 0x494042404b8692)) (q (w 0x30c2cd82df0096 0x3340ab404b87c6 0x19428c804b00de 0x10ec03480470082) (w 0x12e05983ad086e 0x12c322805d0c95 0x1a403285110a32 0x12e08384370876)))))) (q (q (q (q (q (w 0x38c021805102a5 0x104059804b06ae 0x28403781568087 0x10c092812300a2) (w 0x104025835701c6 0x2cc02b86470166 0x1a40328041008e 0x1582021c4370876)) (q (w 0xb9416984c1020a 0x67c063850d0912 0x108c24c88ed109e 0x640b380b90cde) (w 0x1a4032851d0086 0x29fc12184370876 0x1474021867d0082 0x10dc21d806900ca))) (q (q (w 0x2e40b38019017a 0x1a4032851d0086 0xea020c4370876 0x59c05c80411276) (w 0x19428e80430032 0xee21b843b00d2 0x1060cb85eb1765 0x1bdc288805d0df5)) (q (w 0x19428e86770a32 0x10dc21d80690076 0x10e045836a8077 0x5ca014c0290c25) (w 0xfd418083cb11d2 0x39c12e85cd0ed2 0x1a402e8029002e 0xec02384370876)))) (q (q (q (w 0x12e09386828053 0x186a01cc03900c5 0x1a40148c75023a 0xec02384370876) (w 0x1460da86008053 0x147405c89cb0031 0x10dc21d806902ce 0xec014805100ca)) (q (w 0x10ec0348059008e 0x1743764019886e 0x18c08e85190dea 0x11c02c843b00d2) (w 0x19d2014c019086e 0x10ec0348029036a 0x640238059086e 0x1edc014c05f0033))) (q (q (w 0x640b8860c8077 0x64424860c808f 0x544f58a1680a3 0x46c2db84cb098a) (w 0x1445148b6702a6 0x18043078019008e 0x54c08f8a2c808f 0x28a40238b670532)) (q (w 0x10c300860f00a2 0x40400c83cd158e 0x213c00c8ac70a02 0x10e00c83cd158e) (w 0xf5c01f808b0025 0xf3400c8ac70086 0x11c0b886de808f 0x16c56340518032))))) (q (q (q (q (w 0x10a028c01900a2 0x6402386df0f82 0x2b1c1e6808a8087 0x11c021868d0032) (w 0x5404b8a1680af 0x1b7c37884cb098a 0x1a3402b86750032 0x10e02380510086)) (q (w 0x1b7a023c05f0d41 0x14634680190f82 0x15e00c8137030d 0x1b9a021c00b0085) (w 0x11434f824f09b2 0x1bac00c86df0ad6 0x193a02cc019026e 0x15c02c80d10086))) (q (q (w 0x193c01f40598086 0x1965b380430032 0x192025c04b10e9 0x5b202cc01900b2) (w 0x3240d040658532 0x134032862b1162 0x6400986b500d2 0x1454393406b80b2)) (q (w 0x6c031806b01a2 0x18da037c05900d2 0xb0c28a88b100ca 0x1bc02680630132) (w 0x64034801b01a2 0x1c9a035c06b00b2 0x134032406f81a2 0x22c431b806f00cb)))) (q (q (q (w 0x64375806901a2 0x114025406f8d9a 0x28a025c0190026 0x136400c801301a2) (w 0x15ac12780430ada 0x164035806f0096 0x14041be812e8097 0x47c525841d00e3)) (q (w 0xa1c49c40858852 0x93c042862b02da 0x26416180450d3e 0x2584038812c810b) (w 0x1340428071849e 0x642b5856d00d2 0x27c0dc8bea810b 0x3a400e80a9002a))) (q (q (w 0x1bc022804b010a 0x12e021805900d6 0x1b7c02c807100a2 0x12c35086f50032) (w 0x1d4c0a0404b808a 0x1460258019007e 0x704008c1350021 0x1ae334863d0d1e)) (q (w 0x1aa037c24912dd 0x645b3806f0e4a 0x12c01f8753012a 0x74400a406b8032) (w 0x1a040b5818b0462 0x19f2037c9c30d9a 0x92038c56b09b2 0x8142e3845f06fa))))))) (q (q (q (q (q (q (w 0x2d9c0378071110e 0xfc3a980590086 0x12c4e1806b0032 0x19c00a402580a2) (w 0x1be3a9807480a3 0x199c01780d31001 0xfc3a9806f01d6 0x9402589c30032)) (q (w 0x8c40f78af6805f 0x1c240db802102d6 0x270c01f87530d02 0xba010c01916ce) (w 0x1be025802513c6 0x840378873004d 0x1ac00c803f16ce 0xbc012804b1386))) (q (q (w 0x9602f86ac8043 0x92017c05f0cd5 0x12c01740258032 0xbe010806b0032) (w 0x18fc35180110039 0x64134805f0492 0x1d4c02c8025005e 0x1ac00c804b007e)) (q (w 0x10541bf40118042 0x1a3200ec0d3076a 0xfc33a80d30e4a 0x1e402840218032) (w 0x9600c803f015e 0x1bb426a818b0029 0x11c33a86b9004a 0x6401f875300c6)))) (q (q (q (w 0x1a844c58026804b 0x8401287e1003e 0x19d4124801d00c6 0x16402180110dea) (w 0x64025803f0ea6 0x7601d8b988023 0x1832008c00b0021 0x4402180190c9e)) (q (w 0x46c400876e803f 0x194300876502a6 0x182400f87250c06 0x64306861b0a2a) (w 0x7e00888b10bf6 0x58c00a81b10c2d 0x44306861b0a2a 0x20c29d40218032))) (q (q (w 0x13410689691402 0x90c048823d0042 0x6c00880c90c12 0x185a010c01916ce) (w 0x10c010802589b2 0x1814306861b0a2a 0x645b3801b0022 0x6244ec80148043)) (q (w 0x18442c1828b0e32 0x9e08486030bfa 0x66c0ca871d0c25 0x9c06a803d10a6) (w 0x24411e810f00c6 0x14542fe8243049a 0x35c5b380c90c36 0x64008860d01b6))))) (q (q (q (q (w 0x14540218021004a 0x44302860d0c36 0x7c00c8b670036 0x4400c860f087a) (w 0x6421e401b8016 0x18043a2860c803f 0x6c02f8603008a 0x185a00dc0110032)) (q (w 0x14541c24021898a 0x181400c860d0c36 0x84008801b0efa 0x6e008801b0c2a) (w 0x2d9c02f87250c05 0x4400d80450032 0x51400dc05d0023 0x61c00c851b007e))) (q (q (w 0x16a010c01100b6 0x10c00c80130ea2 0x16343b840258022 0x135400a81b90976) (w 0x643fe825b0dc6 0x440218751000e 0x6c08a8019087a 0x1e00580250042)) (q (w 0x10c00c8751007d 0xd3c2a34007800e 0x1c02d40159516 0x17405d40078022) (w 0x6430680110086 0x131c0b8401b800e 0x184c00c860d0c2e 0x4402d80070036)))) (q (q (q (w 0x65c0118062800f 0x1c00b801904ba 0x272c003401180ae 0x6400880f68037) (w 0x87c5a64011814a 0x90c26c4021800e 0x15ac00c8ad11766 0x2b2c45540238ada)) (q (w 0x8c06281b900fa 0x1f0c05480ff00f6 0x8e0038017032e 0x1ca012c1a917b1) (w 0x65c0118027818e 0x19a2011c007002e 0xfc568802f8112 0x19840a1403b8032))) (q (q (w 0xf5404b803d81f2 0x5c01d81b90126 0x7c011803f000e 0x2aea021c0190022) (w 0x3c40ab8061031a 0x8c01f8043018e 0x4400380170032 0x9640434023803e)) (q (w 0x10e0cb87c3000e 0x10c063817717b1 0x9a400b8033032e 0x1d143c44047800e) (w 0x2c1a025c01900a6 0x36c0aa87f90002 0x5f433e864f01ae 0x14c13481cb0c76)))))) (q (q (q (q (q (w 0x5c02580890032 0x14c19e856b000e 0x7c01180470032 0x31402140018022) (w 0x8e00380170d1a 0x8c13480330085 0x65c0138007002e 0x193a011c007002e)) (q (w 0x5c04b868d0096 0x1b7c33a80dd000e 0x131437840278032 0x401180270dde) (w 0x102000c01f0022 0x1a008c00704ba 0x6e401e4023875e 0xfc011802f012e))) (q (q (w 0x19d2011c0190022 0xfc011868d012e 0x1c00b80010022 0x2e400d40238032) (w 0x4401f87450022 0x1d1433a40118032 0x400880228037 0x5c03b8007002e)) (q (w 0xfa000c001000e 0x58a008c0190042 0x8600a800704b2 0x1c0c011c4c70275) (w 0x64a013c3d516ee 0x2ac06e867d098e 0xec0a280270c9e 0x12ec00880a50032)))) (q (q (q (w 0x408a801f0042 0x18a013c007002e 0x29400c814516de 0x150c0308ae0805f) (w 0x5c00382650e9e 0x2240164033800e 0x640178033079a 0x7c01084bb0022)) (q (w 0x1c00b8001022a 0x8c3784011804e 0x51400886ed0d1a 0x7c00a80010032) (w 0x408a8007002e 0x560e480628023 0x51400881ab0139 0x600580190002))) (q (q (w 0x18ca008c1c10cd1 0x1c8431b401f81ea 0x2a82010c62f0c66 0x9640c4871903de) (w 0x3945484023800e 0x2c44043828713b6 0x96446880231682 0x65c3e180a90002)) (q (w 0x71a011c007002e 0x1a401180190e96 0x6ec00740278002 0x23440c480df0092) (w 0x1ee432e8007169a 0x8c0038017004e 0x402d800100d2 0x18c20981908047))))) (q (q (q (q (w 0x1a34334869906fe 0x4ec00c80130ea6 0x9e00c80130ea6 0x1a0c34c80ef1391) (w 0x64009868d0cd2 0xb601180270ad6 0x2bc0c6802513f5 0xbe00089e3004b)) (q (w 0x1a9a012c0010049 0x313c262870901de 0x1c00b802f004a 0x9c2b580190026) (w 0x13143774033824e 0xb401986f1004a 0x8c0138007002e 0x642013c00100d2))) (q (q (w 0x2b441bf8a4f081a 0x4c34686690d32 0x27dc0a5402d8032 0x1c0a019c6790d02) (w 0x4ec04d84c701de 0x4c3a98c4f0066 0x49c2a880270032 0xb400d8023005a)) (q (w 0x16c01180190026 0x24b400f401b8002 0x1d4c031801f805e 0x7402280190026) (w 0x40348025053e 0x2f3400d8007002e 0x7600d8007002e 0x1544010892d0065)))) (q (q (q (w 0x114008801d0026 0x5c5e680190036 0x402d801b000e 0x37c03f819c8023) (w 0x134095811717ee 0x40038019032e 0x64027882a8027 0xfa00dc007002e)) (q (w 0x4c0478019003e 0x1c00b80010022 0x6401f875300c6 0x5c00880690026) (w 0xda00ec001000e 0x7418a874707aa 0x6401f818d0036 0x440348013011e))) (q (q (w 0x6e0008007002e 0x6b4175806d0e5d 0x6c0c687c3003b 0x1c00b800100d2) (w 0x402d401b8022 0x42c231401b8036 0x7e00080190132 0x1e6c05b8555014d)) (q (w 0x2d400780550162 0x6e42a38081069e 0xac00082c308c6 0x2fb401a800e8043) (w 0xc1417140238032 0x26d40948405063a 0xc04680ad0232 0xc40d2817501c2)))))))) (q (q (q (q (w 0x3c39780811532 0x4403380690032 0xe00380170002 0xd4001800900c5) (w 0xac01080670cba 0x1c00b800100d2 0x6c00c874b0022 0x152001c00100b6)) (q (w 0x118c2a380811686 0x2c843a340098586 0x140401c8773062a 0x197400c803f1522) (w 0x8c040882904ea 0x19c02d80190272 0x1a400f802b0012 0x4008801b0006))) (q (q (w 0x6b2007c007002e 0x40078005001a 0x1c00b80110006 0x645f486de8007) (w 0x403480130cea 0xc00380170022 0x440038017003a 0x403480030d72)) (q (w 0x19c2bf8014800b 0x1c00b8021001b 0x147c00080690022 0xc36f80050dda) (w 0x24006400f8032 0x1bb428f800f0056 0x5c0008069000a 0xc36f8011000e)))) (w 0x2c00880290032 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  intro h15 h16 h31 h45 h79 h84 h95 h109 h119 h120 h123 h125 h126 h128 h136
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have u140 := (R Z3436 u212 212)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2083891 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1216,Z2268,Z3923⟩,⟨Z345,(R (R Z1496 u95 95) u125 125),(R (R Z2641 u119 119) u123 123),Z4048⟩,⟨Z595,(R u98 Z1828 98),Z2965,Z4155⟩,⟨Z917,(R u45 Z2076 45),Z3319,Z917⟩⟩,⟨⟨(R u65 Z126 65),Z1341,(R (R (R u45 Z2302 45) u47 47) u173 173),Z3945⟩,⟨Z405,Z1617,Z2700,Z4070⟩,⟨(R u45 Z628 45),Z1905,(R u63 Z3036 63),(R u45 Z628 45)⟩,⟨(R u84 (R u82 Z999 82) 84),(R u98 Z2154 98),Z3500,(R u84 (R u82 Z999 82) 84)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1393 u95 95) u123 123),Z2446,Z3993⟩,⟨Z498,(R u98 (R u65 Z1694 65) 98),(R u126 Z2787 126),Z4094⟩,⟨Z705,Z1971,(R Z3121 u123 123),Z705⟩,⟨(R (R Z1072 u81 81) u86 86),Z2205,Z3729,(R (R Z1072 u81 81) u86 86)⟩⟩,⟨⟨Z300,(R u84 Z1438 84),Z2525,Z4029⟩,⟨Z542,Z1778,(R Z2884 u184 184),Z4116⟩,⟨Z817,Z2026,(R (R u126 (R Z3227 u125 125) 126) u128 128),Z817⟩,⟨Z1158,Z2240,Z3900,Z1158⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1248,Z2275,Z3927⟩,⟨(R Z351 u79 79),Z1501,(R (R Z2645 u119 119) u123 123),Z4053⟩,⟨Z604,(R u98 Z1839 98),Z2994,Z4160⟩,⟨(R u84 Z948 84),Z2106,Z3327,(R u84 Z948 84)⟩⟩,⟨⟨(R u65 Z130 65),Z1356,(R u45 Z2333 45),Z3949⟩,⟨(R u65 Z437 65),Z1644,(R Z2726 u181 181),(R Z4075 u120 120)⟩,⟨Z650,(R u98 Z1932 98),Z3081,Z650⟩,⟨(R u84 (R u82 Z1009 82) 84),(R u98 Z2163 98),Z3602,(R u84 (R u82 Z1009 82) 84)⟩⟩,⟨⟨(R u65 Z232 65),Z1404,(R (R (R Z2460 u16 16) u47 47) u176 176),Z4011⟩,⟨Z512,(R u98 Z1731 98),(R u63 Z2814 63),Z4098⟩,⟨Z720,(R (R Z1983 u47 47) u167 167),(R u63 (R u45 Z3136 45) 63),Z720⟩,⟨(R u18 Z1094 18),(R u111 Z2214 111),Z3793,(R u18 Z1094 18)⟩⟩,⟨⟨(R u15 Z314 15),Z1447,(R u34 (R u18 Z2551 18) 34),Z4034⟩,⟨Z554,Z1789,(R Z2933 u185 185),Z4121⟩,⟨Z821,Z2041,(R u63 Z3237 63),Z821⟩,⟨(R (R Z1179 u95 95) u119 119),Z2252,Z3905,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1277,(R u45 Z2285 45),Z3932⟩,⟨Z386,Z1514,Z2664,Z4059⟩,⟨Z613,Z1852,(R u63 Z3019 63),Z613⟩,⟨(R u84 Z952 84),(R u34 Z2119 34),Z3417,(R u84 Z952 84)⟩⟩,⟨⟨(R u84 Z175 84),(R (R Z1366 u31 31) u155 155),(R u126 Z2374 126),Z3956⟩,⟨(R u65 Z446 65),(R (R Z1657 u95 95) u128 128),Z2745,Z4080⟩,⟨(R (R Z668 u79 79) u109 109),(R u98 Z1943 98),(R Z3096 u188 188),(R (R Z668 u79 79) u109 109)⟩,⟨(R u84 Z1021 84),(R (R Z2191 u47 47) u171 171),Z3635,(R u84 Z1021 84)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1418 u20 20),(R u111 Z2466 111),Z4019⟩,⟨(R u15 Z519 15),(R u98 Z1739 98),(R u63 Z2821 63),Z4105⟩,⟨(R (R (R (R u15 Z746 15) u16 16) u47 47) u143 143),(R u111 Z2002 111),(R u63 (R u45 Z3140 45) 63),(R (R (R (R u15 Z746 15) u16 16) u47 47) u143 143)⟩,⟨Z1136,Z2226,Z3843,Z1136⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z1471 u31 31) u157 157),(R Z2615 u179 179),Z4038⟩,⟨(R Z561 u79 79),Z1795,Z2946,(R Z4137 u120 120)⟩,⟨(R Z825 u79 79),Z2055,(R u63 Z3269 63),(R Z825 u79 79)⟩,⟨Z1184,Z2257,Z3912,Z1184⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1285 u81 81) u90 90),(R (R (R u45 Z2297 45) u47 47) u173 173),Z3937⟩,⟨Z401,(R u126 Z1536 126),(R u84 Z2682 84),Z4063⟩,⟨Z617,Z1894,(R u63 Z3029 63),Z617⟩,⟨Z962,(R u98 Z2145 98),Z3493,Z962⟩⟩,⟨⟨(R u84 Z186 84),Z1381,(R u127 (R u111 Z2416 111) 127),Z3981⟩,⟨(R u65 Z452 65),(R u34 (R u1 Z1668 1) 34),(R Z2751 u125 125),Z4086⟩,⟨Z698,(R u98 Z1950 98),Z3117,Z698⟩,⟨Z1064,(R (R Z2196 u47 47) u171 171),Z3642,Z1064⟩⟩,⟨⟨Z288,(R u84 Z1428 84),Z2488,Z4023⟩,⟨(R u15 Z529 15),Z1763,Z2869,(R Z4110 u120 120)⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),Z2019,(R u126 Z3223 126),(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨(R (R Z1153 u31 31) u151 151),Z2231,Z3866,(R (R Z1153 u31 31) u151 151)⟩⟩,⟨⟨Z332,Z1481,Z2623,Z4044⟩,⟨Z575,(R u34 Z1801 34),(R (R Z2959 u123 123) u125 125),Z4147⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2062 u120 120),(R u63 Z3273 63),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1197,Z2262,Z3916,Z1197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u84 Z1225 84),Z2269,Z3924⟩,⟨(R Z347 u79 79),(R (R Z1497 u95 95) u125 125),(R (R Z2642 u119 119) u123 123),Z4050⟩,⟨Z597,(R u98 Z1829 98),(R Z2990 u62 62),Z4156⟩,⟨Z935,(R u45 Z2077 45),Z3321,Z935⟩⟩,⟨⟨(R u65 Z127 65),Z1343,Z2329,Z3946⟩,⟨(R u1 Z414 1),(R (R (R Z1629 u16 16) u31 31) u160 160),(R Z2721 u181 181),Z4071⟩,⟨(R u45 (R u15 Z631 15) 45),(R u34 Z1906 34),(R u63 Z3037 63),(R u45 (R u15 Z631 15) 45)⟩,⟨(R u84 (R u82 Z1000 82) 84),(R u98 Z2157 98),Z3553,(R u84 (R u82 Z1000 82) 84)⟩⟩,⟨⟨(R u65 Z225 65),Z1394,(R (R Z2456 u47 47) u176 176),Z3995⟩,⟨(R (R Z509 u66 66) u90 90),(R u98 (R u65 Z1695 65) 98),(R (R (R Z2802 u86 86) u114 114) u120 120),(R Z4095 u120 120)⟩,⟨Z709,Z1974,(R (R Z3122 u123 123) u128 128),Z709⟩,⟨(R (R Z1074 u81 81) u86 86),(R u111 Z2207 111),Z3756,(R (R Z1074 u81 81) u86 86)⟩⟩,⟨⟨(R u15 Z308 15),Z1439,(R (R Z2537 u81 81) u114 114),(R Z4030 u120 120)⟩,⟨Z546,Z1779,Z2912,Z4118⟩,⟨Z818,Z2028,(R u63 Z3232 63),Z818⟩,⟨Z1167,Z2241,Z3901,Z1167⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1260,(R u45 Z2281 45),Z3928⟩,⟨(R Z352 u79 79),Z1502,(R (R Z2646 u119 119) u123 123),Z4054⟩,⟨Z607,(R u98 Z1840 98),(R u126 Z2997 126),(R Z4162 u120 120)⟩,⟨(R u84 Z949 84),(R Z2112 u109 109),Z3328,(R u84 Z949 84)⟩⟩,⟨⟨Z139,Z1361,(R u126 Z2367 126),Z3950⟩,⟨(R u65 Z440 65),(R (R Z1654 u95 95) u128 128),Z2732,Z4076⟩,⟨Z652,(R u98 Z1936 98),(R Z3092 u188 188),Z652⟩,⟨(R u84 (R u82 Z1010 82) 84),Z2166,Z3613,(R u84 (R u82 Z1010 82) 84)⟩⟩,⟨⟨(R u65 Z233 65),Z1406,(R u111 Z2462 111),Z4013⟩,⟨(R u15 Z513 15),(R u98 Z1732 98),(R u63 Z2815 63),Z4099⟩,⟨Z721,(R (R Z1984 u47 47) u167 167),(R u63 Z3137 63),Z721⟩,⟨Z1129,(R Z2220 u123 123),Z3794,Z1129⟩⟩,⟨⟨(R u15 Z315 15),Z1457,(R u34 (R u18 Z2557 18) 34),Z4035⟩,⟨Z558,Z1791,(R Z2934 u185 185),Z4122⟩,⟨Z822,Z2044,(R u63 Z3238 63),Z822⟩,⟨(R (R Z1180 u95 95) u119 119),Z2253,Z3906,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1280,(R u45 Z2286 45),Z3934⟩,⟨Z388,(R Z1525 u62 62),(R Z2670 u20 20),Z4060⟩,⟨Z614,(R u45 Z1866 45),(R u63 Z3023 63),Z614⟩,⟨(R u84 Z953 84),(R u34 Z2122 34),Z3418,(R u84 Z953 84)⟩⟩,⟨⟨(R u84 Z177 84),(R (R Z1367 u31 31) u155 155),(R u126 Z2375 126),(R Z3957 u120 120)⟩,⟨(R u65 Z447 65),Z1659,(R (R Z2747 u119 119) u125 125),Z4081⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z1944 98),(R Z3097 u188 188),(R (R Z670 u79 79) u109 109)⟩,⟨Z1023,(R (R Z2192 u47 47) u171 171),Z3637,Z1023⟩⟩,⟨⟨Z244,(R u84 Z1425 84),(R u111 Z2468 111),Z4020⟩,⟨Z522,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R u63 Z2823 63),Z4106⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R Z2007 u119 119),(R u126 Z3220 126),(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1139,Z2228,Z3847,Z1139⟩⟩,⟨⟨Z323,(R (R Z1473 u31 31) u157 157),(R Z2616 u179 179),Z4039⟩,⟨(R Z563 u79 79),Z1796,Z2947,Z4138⟩,⟨(R Z826 u79 79),(R Z2058 u120 120),(R u63 Z3270 63),(R Z826 u79 79)⟩,⟨Z1190,Z2258,Z3913,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1286 u81 81) u90 90),(R (R (R u45 Z2298 45) u47 47) u173 173),Z3938⟩,⟨Z402,(R u126 Z1542 126),(R u84 Z2683 84),Z4066⟩,⟨Z618,(R Z1900 u109 109),(R u63 Z3030 63),Z618⟩,⟨Z963,(R u98 Z2148 98),Z3495,Z963⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z1389 u95 95) u123 123),(R u127 (R u111 Z2425 111) 127),Z3983⟩,⟨Z455,(R u34 (R u1 Z1669 1) 34),(R (R Z2752 u119 119) u125 125),Z4091⟩,⟨Z700,Z1955,(R (R Z3118 u123 123) u128 128),Z700⟩,⟨Z1065,(R u111 Z2197 111),Z3644,Z1065⟩⟩,⟨⟨(R (R Z294 u66 66) u86 86),(R u84 Z1429 84),Z2499,Z4025⟩,⟨(R u15 Z530 15),Z1766,(R Z2880 u184 184),Z4111⟩,⟨Z814,Z2020,(R (R u126 (R Z3224 u125 125) 126) u128 128),Z814⟩,⟨(R (R Z1154 u31 31) u151 151),Z2233,Z3868,(R (R Z1154 u31 31) u151 151)⟩⟩,⟨⟨Z333,Z1490,Z2624,Z4045⟩,⟨(R (R Z588 u16 16) u140 140),(R u34 Z1815 34),(R (R Z2960 u123 123) u125 125),Z4149⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2063 u120 120),(R u63 Z3274 63),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1202,Z2265,Z3918,Z1202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1235,Z2270,Z3925⟩,⟨(R Z348 u79 79),(R (R Z1499 u95 95) u125 125),(R Z2643 u119 119),Z4051⟩,⟨Z598,(R u98 Z1836 98),(R Z2991 u62 62),(R Z4158 u120 120)⟩,⟨(R Z940 u20 20),Z2088,Z3324,(R Z940 u20 20)⟩⟩,⟨⟨(R u65 Z128 65),Z1350,(R u45 Z2330 45),Z3947⟩,⟨(R u1 Z424 1),(R (R (R Z1630 u16 16) u31 31) u160 160),(R Z2722 u181 181),Z4073⟩,⟨(R u45 (R u15 Z633 15) 45),(R u34 Z1910 34),Z3071,(R u45 (R u15 Z633 15) 45)⟩,⟨(R u84 (R u82 Z1007 82) 84),(R u98 Z2158 98),Z3559,(R u84 (R u82 Z1007 82) 84)⟩⟩,⟨⟨(R u65 Z226 65),Z1400,(R (R (R Z2458 u16 16) u47 47) u176 176),Z4005⟩,⟨(R (R Z510 u66 66) u90 90),(R u34 (R Z1729 u2 2) 34),(R u63 Z2808 63),(R Z4096 u120 120)⟩,⟨Z713,(R (R Z1979 u47 47) u167 167),(R Z3123 u128 128),Z713⟩,⟨(R u18 Z1081 18),(R u111 Z2209 111),Z3765,(R u18 Z1081 18)⟩⟩,⟨⟨(R u15 Z309 15),(R u84 Z1440 84),(R (R Z2538 u81 81) u114 114),Z4031⟩,⟨Z547,Z1780,Z2919,Z4119⟩,⟨Z819,Z2029,(R u63 Z3233 63),Z819⟩,⟨(R Z1176 u95 95),Z2242,Z3902,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1273,(R u45 Z2283 45),Z3929⟩,⟨Z353,Z1503,Z2647,Z4056⟩,⟨Z610,(R u98 Z1841 98),(R u126 Z3003 126),(R Z4163 u120 120)⟩,⟨(R u84 Z950 84),(R Z2115 u109 109),Z3385,(R u84 Z950 84)⟩⟩,⟨⟨Z141,(R (R Z1363 u31 31) u155 155),(R u126 Z2369 126),Z3952⟩,⟨(R u65 Z441 65),(R (R Z1655 u95 95) u128 128),Z2733,Z4077⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z1937 98),(R Z3093 u188 188),(R (R Z666 u79 79) u109 109)⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2170,Z3632,(R u84 (R u82 Z1011 82) 84)⟩⟩,⟨⟨(R u65 Z237 65),Z1407,(R u111 Z2463 111),Z4017⟩,⟨(R u15 Z517 15),(R u98 Z1735 98),(R u63 Z2817 63),Z4100⟩,⟨Z722,(R u111 Z1989 111),(R u63 (R u45 Z3138 45) 63),Z722⟩,⟨Z1132,Z2223,Z3813,Z1132⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z1469 u31 31) u157 157),(R u34 (R u18 Z2561 18) 34),Z4036⟩,⟨(R Z559 u79 79),Z1792,(R Z2935 u185 185),Z4135⟩,⟨Z823,Z2046,(R u63 Z3241 63),Z823⟩,⟨(R (R Z1181 u95 95) u119 119),Z2254,Z3907,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1282 u81 81) u90 90),(R u45 Z2295 45),Z3935⟩,⟨Z395,Z1529,(R Z2671 u20 20),(R Z4061 u120 120)⟩,⟨Z615,Z1881,(R u63 Z3024 63),Z615⟩,⟨Z960,(R u34 Z2128 34),Z3488,Z960⟩⟩,⟨⟨(R u84 Z184 84),Z1370,(R Z2377 u109 109),Z3958⟩,⟨(R u65 Z449 65),(R u34 (R u1 Z1663 1) 34),(R (R Z2748 u119 119) u125 125),Z4082⟩,⟨Z671,(R u98 Z1948 98),Z3111,Z671⟩,⟨Z1038,(R (R Z2193 u47 47) u171 171),Z3639,Z1038⟩⟩,⟨⟨Z275,Z1426,(R u111 Z2470 111),Z4021⟩,⟨(R u15 Z524 15),Z1746,(R u63 Z2824 63),Z4108⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),Z2011,(R u126 Z3221 126),(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1145,Z2229,Z3848,Z1145⟩⟩,⟨⟨Z329,Z1478,(R Z2619 u179 179),Z4041⟩,⟨(R Z564 u79 79),Z1798,Z2948,Z4139⟩,⟨(R Z827 u79 79),(R Z2060 u120 120),(R u63 Z3271 63),(R Z827 u79 79)⟩,⟨Z1191,Z2259,(R Z3914 u120 120),Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u18 Z1297 18),(R (R (R u45 Z2299 45) u47 47) u173 173),Z3943⟩,⟨Z403,(R (R Z1547 u86 86) u90 90),(R u84 Z2693 84),Z4067⟩,⟨(R u15 Z621 15),(R Z1903 u109 109),(R u63 Z3031 63),(R u15 Z621 15)⟩,⟨(R u84 (R u82 Z997 82) 84),(R u98 Z2151 98),Z3496,(R u84 (R u82 Z997 82) 84)⟩⟩,⟨⟨Z194,(R (R Z1390 u95 95) u123 123),(R u111 (R (R Z2430 u79 79) u109 109) 111),Z3985⟩,⟨(R Z484 u2 2),(R u98 (R u65 Z1689 65) 98),Z2753,Z4092⟩,⟨Z701,Z1958,(R (R Z3119 u123 123) u128 128),Z701⟩,⟨Z1069,(R u111 Z2201 111),Z3697,Z1069⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1430,Z2511,Z4026⟩,⟨(R u15 Z531 15),Z1769,(R Z2881 u184 184),Z4112⟩,⟨Z815,Z2021,(R (R u126 (R Z3225 u125 125) 126) u128 128),Z815⟩,⟨(R (R Z1155 u31 31) u151 151),Z2235,Z3895,(R (R Z1155 u31 31) u151 151)⟩⟩,⟨⟨Z336,(R Z1494 u95 95),Z2630,(R Z4046 u120 120)⟩,⟨(R (R Z590 u16 16) u140 140),(R u98 Z1826 98),(R (R Z2961 u123 123) u125 125),Z4153⟩,⟨(R u18 (R u1 Z840 1) 18),Z2064,Z3317,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u84 Z1213 84),Z2266,Z3920,(R u84 Z1213 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1247,Z2271,Z3926⟩,⟨(R Z350 u79 79),Z1500,(R Z2644 u123 123),Z4052⟩,⟨Z603,(R u98 Z1837 98),(R u126 Z2992 126),Z4159⟩,⟨(R Z941 u20 20),Z2093,Z3325,(R Z941 u20 20)⟩⟩,⟨⟨(R u65 Z129 65),Z1351,(R u45 Z2331 45),Z3948⟩,⟨(R u65 Z434 65),(R (R (R Z1631 u16 16) u31 31) u160 160),(R Z2724 u181 181),Z4074⟩,⟨(R u45 (R u15 Z634 15) 45),(R u34 Z1922 34),Z3079,(R u45 (R u15 Z634 15) 45)⟩,⟨(R u84 (R u82 Z1008 82) 84),(R u98 Z2160 98),Z3582,(R u84 (R u82 Z1008 82) 84)⟩⟩,⟨⟨(R u65 Z231 65),Z1401,(R (R (R Z2459 u16 16) u47 47) u176 176),(R Z4009 u120 120)⟩,⟨(R (R Z511 u66 66) u90 90),(R u98 Z1730 98),(R u63 Z2811 63),Z4097⟩,⟨Z719,(R (R Z1982 u47 47) u167 167),(R u63 Z3135 63),Z719⟩,⟨(R u18 Z1089 18),Z2211,Z3773,(R u18 Z1089 18)⟩⟩,⟨⟨Z310,(R Z1443 u90 90),(R (R Z2539 u81 81) u114 114),Z4032⟩,⟨Z548,Z1781,Z2922,(R Z4120 u120 120)⟩,⟨Z820,Z2031,(R u63 Z3234 63),Z820⟩,⟨(R (R Z1177 u95 95) u119 119),Z2247,Z3903,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1274,(R u45 Z2284 45),Z3931⟩,⟨Z384,Z1512,Z2652,Z4057⟩,⟨Z612,Z1850,(R (R Z3015 u90 90) u114 114),Z4165⟩,⟨(R u84 Z951 84),(R Z2116 u109 109),Z3412,(R u84 Z951 84)⟩⟩,⟨⟨Z172,(R (R Z1364 u31 31) u155 155),(R u126 Z2371 126),Z3955⟩,⟨(R u65 Z443 65),(R (R Z1656 u95 95) u128 128),Z2736,Z4079⟩,⟨(R (R Z667 u79 79) u109 109),(R u98 Z1942 98),(R Z3094 u188 188),(R (R Z667 u79 79) u109 109)⟩,⟨(R u84 (R u82 Z1012 82) 84),Z2180,Z3633,(R u84 (R u82 Z1012 82) 84)⟩⟩,⟨⟨(R u65 Z238 65),Z1413,(R u111 Z2465 111),Z4018⟩,⟨(R u15 Z518 15),(R u98 Z1736 98),(R u63 Z2820 63),Z4103⟩,⟨Z723,(R u111 Z1999 111),(R u63 Z3139 63),Z723⟩,⟨Z1135,Z2224,Z3823,Z1135⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z1470 u31 31) u157 157),Z2594,Z4037⟩,⟨(R Z560 u79 79),Z1794,(R Z2938 u185 185),Z4136⟩,⟨(R Z824 u79 79),Z2052,(R (R u63 (R (R Z3247 u31 31) u47 47) 63) u191 191),(R Z824 u79 79)⟩,⟨Z1182,Z2255,Z3909,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1283 u81 81) u90 90),(R u45 Z2296 45),(R Z3936 u120 120)⟩,⟨Z400,(R u126 Z1530 126),Z2681,Z4062⟩,⟨Z616,Z1888,(R u63 Z3025 63),Z616⟩,⟨Z961,(R u34 Z2137 34),Z3489,Z961⟩⟩,⟨⟨Z185,Z1375,(R u127 (R u111 Z2414 111) 127),Z3959⟩,⟨(R u65 Z450 65),(R u34 (R u1 Z1666 1) 34),(R (R Z2750 u119 119) u125 125),Z4085⟩,⟨Z681,(R u98 Z1949 98),Z3113,Z681⟩,⟨Z1063,(R (R Z2195 u47 47) u171 171),Z3641,Z1063⟩⟩,⟨⟨Z282,Z1427,(R Z2487 u128 128),Z4022⟩,⟨(R u15 Z525 15),Z1754,(R u63 Z2826 63),Z4109⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),Z2013,(R u126 Z3222 126),(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨(R (R Z1151 u31 31) u151 151),Z2230,Z3854,(R (R Z1151 u31 31) u151 151)⟩⟩,⟨⟨Z330,Z1479,(R Z2620 u179 179),Z4042⟩,⟨Z565,Z1799,Z2958,Z4141⟩,⟨(R Z828 u79 79),(R Z2061 u120 120),(R u63 Z3272 63),(R Z828 u79 79)⟩,⟨Z1192,Z2261,Z3915,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u18 Z1299 18),(R (R (R u45 Z2300 45) u47 47) u173 173),Z3944⟩,⟨Z404,Z1606,(R (R Z2694 u114 114) u120 120),Z4068⟩,⟨(R u45 (R u15 Z622 15) 45),(R Z1904 u109 109),(R u63 Z3035 63),(R u45 (R u15 Z622 15) 45)⟩,⟨(R u84 (R u82 Z998 82) 84),(R u98 Z2152 98),Z3498,(R u84 (R u82 Z998 82) 84)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1392 u95 95) u123 123),Z2435,Z3987⟩,⟨Z486,(R u98 (R u65 Z1692 65) 98),(R Z2778 u62 62),Z4093⟩,⟨Z702,Z1961,(R (R Z3120 u123 123) u128 128),Z702⟩,⟨(R (R Z1070 u81 81) u86 86),(R u111 Z2203 111),Z3726,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u84 Z1437 84),Z2513,Z4028⟩,⟨Z541,Z1770,(R Z2883 u184 184),Z4115⟩,⟨Z816,Z2025,(R (R u126 (R Z3226 u125 125) 126) u128 128),Z816⟩,⟨Z1156,Z2236,Z3896,Z1156⟩⟩,⟨⟨Z342,(R (R Z1495 u95 95) u125 125),Z2636,Z4047⟩,⟨Z594,(R u98 Z1827 98),(R (R Z2964 u123 123) u125 125),(R Z4154 u120 120)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),(R u45 Z2065 45),Z3318,(R (R u18 (R Z900 u2 2) 18) u20 20)⟩,⟨(R u84 Z1214 84),Z2267,Z3922,(R u84 Z1214 84)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
