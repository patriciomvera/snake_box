import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s1640060 : Store4 := (node (node (node (node (node (lf 155655) (lf 16980123837) (lf 134156727894194) (lf 155655)) (node (lf 116558434312338) (lf 7315529805) (lf 3309929) (lf 116558434312338)) (node (lf 1368103) (lf 14430134423) (lf 15033171998) (lf 1368103)) (node (lf 32439284424723) (lf 827491) (lf 15436636262) (lf 32439284424723))) (node (node (lf 11208351879) (lf 614467) (lf 136905574121688) (lf 11208351879)) (node (lf 119307817394327) (lf 14027448463) (lf 13087408144) (lf 119307817394327)) (node (lf 7046897705) (lf 136903761928345) (lf 105564793733166) (lf 7046897705)) (node (lf 30790016974870) (lf 127558852591782) (lf 14362124374) (lf 30790016974870))) (node (node (lf 1207006483456303114) (lf 47834058006599) (lf 991329) (lf 1207006483456303114)) (node (lf 102264984453258) (lf 1728595) (lf 113259898847256) (lf 102264984453258)) (node (lf 1941675) (lf 123709890863261) (lf 126456051843126) (lf 1941675)) (node (lf 66524279136281) (lf 129758144512170) (lf 128658296356966) (lf 66524279136281))) (node (node (lf 97317584773257) (lf 14564335817) (lf 3326269) (lf 97317584773257)) (node (lf 106113677893785) (lf 16443416787) (lf 113260167282716) (lf 106113677893785)) (node (lf 96768768655502) (lf 15101305049) (lf 138550948364346) (lf 96768768655502)) (node (lf 103366643826842) (lf 15638077617) (lf 103366643826842) (lf 103366643826842)))) (node (node (node (lf 1597575) (lf 1581121) (lf 112434676557187076642734132) (lf 1597575)) (node (lf 47830836387863) (lf 13758980237) (lf 3342709) (lf 47830836387863)) (node (lf 56628540137479) (lf 53332287348761) (lf 16643981342) (lf 56628540137479)) (node (lf 102816619585683) (lf 1892455) (lf 16643981379) (lf 102816619585683))) (node (node (lf 13745036271623) (lf 1663171) (lf 2072701) (lf 13745036271623)) (node (lf 7969822186296669536392) (lf 53331750412305) (lf 126453501706256) (lf 7969822186296669536392)) (node (lf 58827026554891) (lf 6174621722) (lf 123156980039726) (lf 58827026554891)) (node (lf 101717107957911) (lf 16712016103) (lf 136353804124246) (lf 101717107957911))) (node (node (lf 25840603766799) (lf 56630151012359) (lf 3162371) (lf 25840603766799)) (node (lf 121508719763613) (lf 5839151123) (lf 126454038577176) (lf 121508719763613)) (node (lf 1548429) (lf 1135030266232471756) (lf 138550679928886) (lf 1548429)) (node (lf 136902151184537) (lf 1639378441399468108) (lf 133056611369066) (lf 136902151184537))) (node (node (lf 5570453523) (lf 8560262142083443769480) (lf 3227973) (lf 5570453523)) (node (lf 106113677861009) (lf 16443482325) (lf 126454307012636) (lf 106113677861009)) (node (lf 35737416622097) (lf 15101272225) (lf 123158187999296) (lf 35737416622097)) (node (lf 35738222026805) (lf 15570960560) (lf 35738222026805) (lf 35738222026805)))) (node (node (node (lf 106662426919046) (lf 106115557171361) (lf 139104933028053) (lf 106662426919046)) (node (lf 100615582834823) (lf 14832738445) (lf 3309953) (lf 100615582834823)) (node (lf 127005338427527) (lf 123709622509769) (lf 14362001443) (lf 127005338427527)) (node (lf 102266796662930) (lf 57181517430822) (lf 117661569302606) (lf 102266796662930))) (node (node (lf 2730307288387953983499) (lf 1646787) (lf 139104597410012) (lf 2730307288387953983499)) (node (lf 32437673631771) (lf 15101206735) (lf 138548129792016) (lf 32437673631771)) (node (lf 11745452171) (lf 6510321693) (lf 136351119769646) (lf 11745452171)) (node (lf 101167352135830) (lf 136355080093896) (lf 128657893703776) (lf 101167352135830))) (node (node (lf 43432789794823) (lf 127008023044231) (lf 3326221) (lf 43432789794823)) (node (lf 17044242358287) (lf 133605092909203) (lf 138548666662936) (lf 17044242358287)) (node (lf 1433647) (lf 1135028616360984732) (lf 113262180548666) (lf 1433647)) (node (lf 136352328261784) (lf 16980484331) (lf 138554706460786) (lf 136352328261784))) (node (node (lf 12013723795) (lf 7181295691) (lf 3244369) (lf 12013723795)) (node (lf 1008911880453062800) (lf 48934106587207) (lf 138548935098396) (lf 1008911880453062800)) (node (lf 12953460911) (lf 63229100089443) (lf 136352327729216) (lf 12953460911)) (node (lf 11658900736126696718364) (lf 63779392733234) (lf 11658900736126696718364) (lf 11658900736126696718364)))) (node (node (node (lf 2582715319200744800263) (lf 106115490054304) (lf 2039929) (lf 2582715319200744800263)) (node (lf 819738705199775878) (lf 43985767317518) (lf 95667175669776) (lf 819738705199775878)) (node (lf 126455515504774) (lf 136904298930389) (lf 16643981347) (lf 126455515504774)) (node (lf 4094074931) (lf 128108608413863) (lf 133054732320846) (lf 4094074931))) (node (node (lf 11476885643) (lf 1745097) (lf 1139544861982818492) (lf 11476885643)) (node (lf 3959676955) (lf 15101206729) (lf 95667712540696) (lf 3959676955)) (node (lf 102816082649227) (lf 105181121531399715324264476) (lf 13087719478) (lf 102816082649227)) (node (lf 31339772813337) (lf 59380809351210) (lf 15704342629) (lf 31339772813337))) (node (node (lf 44531361882121) (lf 7047028807) (lf 3326245) (lf 44531361882121)) (node (lf 53330676293663) (lf 6241820755) (lf 100066027552796) (lf 53330676293663)) (node (lf 26391433494542) (lf 15034138830) (lf 126456320278586) (lf 26391433494542)) (node (lf 32989308665882) (lf 1941709) (lf 32989308665882) (lf 32989308665882))) (node (node (lf 14161436819) (lf 129206509478091) (lf 3162467) (lf 14161436819)) (node (lf 417827) (lf 47834259308566) (lf 12885426206) (lf 417827)) (node (lf 1450129) (lf 133606435250403) (lf 14362894422) (lf 1450129)) (node (lf 12685107357) (lf 134706483716275) (lf 12685107357) (lf 12685107357))))) (node (node (node (node (lf 9518817198302440800262) (lf 139101174472861) (lf 134156727763122) (lf 9518817198302440800262)) (node (lf 116558702747794) (lf 14027432139) (lf 3342697) (lf 116558702747794)) (node (lf 30239724216359) (lf 972895731106496662) (lf 15435874334) (lf 30239724216359)) (node (lf 63225878470707) (lf 860261) (lf 15705071722) (lf 63225878470707))) (node (node (lf 13355835527) (lf 680003) (lf 136905574121656) (lf 13355835527)) (node (lf 119309428072601) (lf 1712209) (lf 113259361976336) (lf 119309428072601)) (node (lf 1400875) (lf 9150593986187708924056) (lf 13087653934) (lf 1400875)) (node (lf 30790016876566) (lf 127008761233574) (lf 126458199326806) (lf 30790016876566))) (node (node (lf 10537279629) (lf 56630151028807) (lf 991297) (lf 10537279629)) (node (lf 1286173) (lf 5839167571) (lf 117657945423896) (lf 1286173)) (node (lf 1548465) (lf 139103322218653) (lf 128655075131446) (lf 1548465)) (node (lf 106115288719513) (lf 129758144315562) (lf 133056342933606) (lf 106115288719513))) (node (node (lf 7674638247921714299016) (lf 15638077641) (lf 3350935) (lf 7674638247921714299016)) (node (lf 123705863938201) (lf 14832836821) (lf 117658213859356) (lf 123705863938201)) (node (lf 96218677297294) (lf 15101305041) (lf 13087801408) (lf 96218677297294)) (node (lf 103366643761306) (lf 15839592656) (lf 103366643761306) (lf 103366643761306)))) (node (node (node (lf 1204363) (lf 4362575929) (lf 139104933028083) (lf 1204363)) (node (lf 47832447000599) (lf 14832771277) (lf 3252619) (lf 47832447000599)) (node (lf 88859811120682653817520134) (lf 48934106505241) (lf 16912449566) (lf 88859811120682653817520134)) (node (lf 133603213631667) (lf 56631493189671) (lf 16644595832) (lf 133603213631667))) (node (node (lf 83572548509830) (lf 1728707) (lf 139104664527069) (lf 83572548509830)) (node (lf 7969822190145161576584) (lf 12396644407632368042000) (lf 128652524994576) (lf 7969822190145161576584)) (node (lf 58827831861259) (lf 5503533082) (lf 126455514972206) (lf 58827831861259)) (node (lf 101717107859607) (lf 15638257865) (lf 138552827412566) (lf 101717107859607))) (node (node (lf 43432789811215) (lf 56630687883271) (lf 3187075) (lf 43432789811215)) (node (lf 6936696433977169445004) (lf 7718199315) (lf 128653061865496) (lf 6936696433977169445004)) (node (lf 1941693) (lf 1008927826794610844) (lf 105565599039546) (lf 1941693)) (node (lf 105565532897432) (lf 16980484331) (lf 136355146301546) (lf 105565532897432))) (node (node (lf 10403094675) (lf 1663051) (lf 3293509) (lf 10403094675)) (node (lf 123708011454617) (lf 16443416725) (lf 128653330300956) (lf 123708011454617)) (node (lf 12953460911) (lf 15101206689) (lf 126456722931776) (lf 12953460911)) (node (lf 35738222026781) (lf 129757943038128) (lf 35738222026781) (lf 35738222026781)))) (node (node (node (lf 1105927) (lf 106115557105825) (lf 136355885498580) (lf 1105927)) (node (lf 118209782161559) (lf 8707854109071898132620) (lf 83572547584016) (lf 118209782161559)) (node (lf 127005875298439) (lf 136904298930391) (lf 15033172003) (lf 127005875298439)) (node (lf 133053390700723) (lf 56631426072614) (lf 123159127523406) (lf 133053390700723))) (node (node (lf 10403029131) (lf 1679555) (lf 139104597409980) (lf 10403029131)) (node (lf 2080612379) (lf 14027448465) (lf 85772107743256) (lf 2080612379)) (node (lf 15772016811) (lf 6241820701) (lf 138550143057966) (lf 15772016811)) (node (lf 101167352037526) (lf 1925227) (lf 133055940280416) (lf 101167352037526))) (node (node (lf 43433863667727) (lf 7896134315035445444742) (lf 3178789) (lf 43433863667727)) (node (lf 18144022470681) (lf 963886882651390098) (lf 10469228572) (lf 18144022470681)) (node (lf 26941189349415) (lf 1843415) (lf 117660227125306) (lf 26941189349415)) (node (lf 1531963) (lf 15906726093) (lf 138555109113976) (lf 1531963))) (node (node (lf 14161207443) (lf 5302214667) (lf 3162451) (lf 14161207443)) (node (lf 1008911880453030032) (lf 48384350765126) (lf 11677319198) (lf 1008911880453030032)) (node (lf 11879702673) (lf 106993846205060452603936802) (lf 138551351017536) (lf 11879702673)) (node (lf 12953559227) (lf 63779392602162) (lf 12953559227) (lf 12953559227)))) (node (node (node (lf 9597689991) (lf 106115489988768) (lf 66527500640313) (lf 9597689991)) (node (lf 963853893275631750) (lf 43985767284750) (lf 100065222246416) (lf 963853893275631750)) (node (lf 126456052375686) (lf 136903762026649) (lf 16912449571) (lf 126456052375686)) (node (lf 1499191) (lf 127008828350631) (lf 136353267253326) (lf 1499191))) (node (node (lf 13624369291) (lf 1745101) (lf 1024121) (lf 13624369291)) (node (lf 102814874558611) (lf 14027399313) (lf 100065759117336) (lf 102814874558611)) (node (lf 1450155) (lf 139103322218709) (lf 113261912113206) (lf 1450155)) (node (lf 35737953558553) (lf 59380809154602) (lf 16241279077) (lf 35737953558553))) (node (node (lf 2951695242168969052172) (lf 7047159881) (lf 3211559) (lf 2951695242168969052172)) (node (lf 18143888220177) (lf 7852433491) (lf 102265050841116) (lf 18143888220177)) (node (lf 25841342136334) (lf 1843297) (lf 128655343566906) (lf 25841342136334)) (node (lf 32989308600346) (lf 16980484301) (lf 32989308600346) (lf 32989308600346))) (node (node (lf 46731190542357) (lf 927853687049044106) (lf 3309923) (lf 46731190542357)) (node (lf 811043) (lf 14564384979) (lf 1597470) (lf 811043)) (node (lf 12953460881) (lf 128658297348290) (lf 15033172035) (lf 12953460881)) (node (lf 16980091067) (lf 134706483585203) (lf 16980091067) (lf 16980091067))))) (node (node (node (node (lf 1138823) (lf 16980091037) (lf 133605831098546) (lf 1138823)) (node (lf 1237015) (lf 14832738507) (lf 3309933) (lf 1237015)) (node (lf 30239724199943) (lf 1777753) (lf 15704342558) (lf 30239724199943)) (node (lf 63225610002451) (lf 893029) (lf 16241279043) (lf 63225610002451))) (node (node (lf 11208417415) (lf 811075) (lf 136905573990584) (lf 11208417415)) (node (lf 6789122479188201341064) (lf 44535523155985) (lf 117657408552976) (lf 6789122479188201341064)) (node (lf 32438747488267) (lf 6174687306) (lf 113261375242286) (lf 32438747488267)) (node (lf 30239925518358) (lf 1908841) (lf 128657222615126) (lf 30239925518358))) (node (node (lf 13758603405) (lf 56630687948871) (lf 794689) (lf 13758603405)) (node (lf 3394345040695296950284) (lf 7718215763) (lf 123155503644696) (lf 3394345040695296950284)) (node (lf 1450125) (lf 139103053717661) (lf 133053121708086) (lf 1450125)) (node (lf 136902151184567) (lf 129207784521898) (lf 136354877866086) (lf 136902151184567))) (node (node (lf 7674638256168252850316) (lf 15638143177) (lf 3178821) (lf 7674638256168252850316)) (node (lf 106113677893777) (lf 16443449557) (lf 123155772080156) (lf 106113677893777)) (node (lf 1450033) (lf 15101304993) (lf 113262583201856) (lf 1450033)) (node (lf 102816283967642) (lf 15839592624) (lf 102816283967642) (lf 102816283967642)))) (node (node (node (lf 1597579) (lf 4362575921) (lf 136905641320661) (lf 1597579)) (node (lf 47832447049751) (lf 15906513101) (lf 3187075) (lf 47832447049751)) (node (lf 100617059360903) (lf 66526426882073) (lf 12885426211) (lf 100617059360903)) (node (lf 133602945163411) (lf 57181517660230) (lf 16912449603) (lf 133602945163411))) (node (node (lf 109960827576454) (lf 1859779) (lf 139104664527037) (lf 109960827576454)) (node (lf 7969822190145161560200) (lf 14027448525) (lf 133050571571216) (lf 7969822190145161560200)) (node (lf 10994736874783047434250) (lf 1810525) (lf 128654538260526) (lf 10994736874783047434250)) (node (lf 100617327796375) (lf 136904835915977) (lf 15033213024) (lf 100617327796375))) (node (node (lf 43433863553039) (lf 98531217821732469624815622) (lf 3293443) (lf 43433863553039)) (node (lf 8117414155484147122316) (lf 102158438002440724053245970) (lf 133051108442136) (lf 8117414155484147122316)) (node (lf 1941645) (lf 1135030266232471708) (lf 12482797626) (lf 1941645)) (node (lf 136352328261814) (lf 15906726093) (lf 138554169589866) (lf 136352328261814))) (node (node (lf 12013707411) (lf 5302231115) (lf 3342661) (lf 12013707411)) (node (lf 123708011454609) (lf 9003002018649834406036) (lf 133051376877596) (lf 123708011454609)) (node (lf 1450159) (lf 1013430876934635680) (lf 128655746220096) (lf 1450159)) (node (lf 33539064504349) (lf 1990771) (lf 33539064504349) (lf 33539064504349)))) (node (node (node (lf 2617319431) (lf 106115288670369) (lf 138554908754132) (lf 2617319431)) (node (lf 118209782145171) (lf 1695823) (lf 85771570872336) (lf 118209782145171)) (node (lf 100067236438150) (lf 136903762043081) (lf 15704342563) (lf 100067236438150)) (node (lf 133053122240658) (lf 128108608643271) (lf 126457662455886) (lf 133053122240658))) (node (node (lf 10403045515) (lf 1745091) (lf 139104597278908) (lf 10403045515)) (node (lf 3959660571) (lf 15101206733) (lf 10200793112) (lf 3959660571)) (node (lf 12550758539) (lf 6241755165) (lf 102266795671606) (lf 12550758539)) (node (lf 100617260679318) (lf 58830516477995) (lf 136354475212896) (lf 100617260679318))) (node (node (lf 96216999387275) (lf 8486430125394151096454) (lf 3195173) (lf 96216999387275)) (node (lf 35736342749201) (lf 1089987672217763986) (lf 10469269532) (lf 35736342749201)) (node (lf 26391433527334) (lf 1843407) (lf 123157785346106) (lf 26391433527334)) (node (lf 33539064487979) (lf 16980484301) (lf 33539064487979) (lf 33539064487979))) (node (node (lf 12013756563) (lf 58829174300683) (lf 3244381) (lf 12013756563)) (node (lf 319523) (lf 48384350765078) (lf 12214255646) (lf 319523)) (node (lf 12953460881) (lf 106994141352965631956762658) (lf 13826023502) (lf 12953460881)) (node (lf 106115557187741) (lf 63228495937586) (lf 106115557187741) (lf 106115557187741)))) (node (node (node (lf 11208302727) (lf 106115221553312) (lf 136905641238745) (lf 11208302727)) (node (lf 3246771085906328846344) (lf 43435675926542) (lf 102264245534736) (lf 3246771085906328846344)) (node (lf 3288670247) (lf 136904298930377) (lf 100067235512366) (lf 3288670247)) (node (lf 252231819058266134) (lf 127558852821190) (lf 138552290541646) (lf 252231819058266134))) (node (node (lf 13624500363) (lf 116561924391106) (lf 1024097) (lf 13624500363)) (node (lf 102814874558603) (lf 15101206673) (lf 102264782405656) (lf 102814874558603)) (node (lf 1548459) (lf 123709890928797) (lf 117659958689846) (lf 1548459)) (node (lf 66524816023607) (lf 58830449360938) (lf 16643981413) (lf 66524816023607))) (node (node (lf 2951695242168969052168) (lf 14027399367) (lf 3326251) (lf 2951695242168969052168)) (node (lf 53330676293649) (lf 14564368595) (lf 105563585773596) (lf 53330676293649)) (node (lf 96768768688294) (lf 6510321753) (lf 133053390143546) (lf 96768768688294)) (node (lf 32438948806682) (lf 15906709713) (lf 32438948806682) (lf 32438948806682))) (node (node (lf 117108525703317) (lf 1053955576127045770) (lf 3342691) (lf 117108525703317)) (node (lf 434217) (lf 14564384967) (lf 13825064990) (lf 434217)) (node (lf 1466419) (lf 133056343859394) (lf 15033983072) (lf 1466419)) (node (lf 139100906021021) (lf 133605898215603) (lf 139100906021021) (lf 139100906021021))))) (node (node (node (node (lf 1204359) (lf 1135012671898730652) (lf 2007157) (lf 1204359)) (node (lf 30238650343447) (lf 15906480331) (lf 3342701) (lf 30238650343447)) (node (lf 56628540203047) (lf 48934106603545) (lf 16241279006) (lf 56628540203047)) (node (lf 92487031301390908245950482) (lf 958565) (lf 16241942642) (lf 92487031301390908245950482))) (node (node (lf 13356032135) (lf 1630403) (lf 136904768684216) (lf 13356032135)) (node (lf 7969822190145161576596) (lf 44535523123217) (lf 123154966773776) (lf 7969822190145161576596)) (node (lf 58827831894059) (lf 6174687258) (lf 117659421818926) (lf 58827831894059)) (node (lf 101717107957927) (lf 13282196222757233557544) (lf 133055269191766) (lf 101717107957927))) (node (node (lf 1171471) (lf 47834057990151) (lf 1729450434685042752) (lf 1171471)) (node (lf 121506840682651) (lf 7718232147) (lf 10201374744) (lf 121506840682651)) (node (lf 1941681) (lf 139103053652125) (lf 136351656640566) (lf 1941681)) (node (lf 136901614297241) (lf 1941613) (lf 138553901154406) (lf 136901614297241))) (node (node (lf 7674638256168252833928) (lf 15638012041) (lf 3195205) (lf 7674638256168252833928)) (node (lf 123708011454621) (lf 14564368533) (lf 10469810204) (lf 123708011454621)) (node (lf 26941189333009) (lf 15101272273) (lf 117660629778496) (lf 26941189333009)) (node (lf 1548349) (lf 15839396016) (lf 1548349) (lf 1548349)))) (node (node (node (lf 1597587) (lf 292766964886405152) (lf 139104664576213) (lf 1597587)) (node (lf 100615582834835) (lf 15906611405) (lf 3219847) (lf 100615582834835)) (node (lf 127005875364007) (lf 136903762043093) (lf 1597475) (lf 127005875364007)) (node (lf 133603213598867) (lf 57181517660198) (lf 16913031292) (lf 133603213598867))) (node (node (lf 109961364447366) (lf 11953940565911115726914) (lf 139104127525053) (lf 109961364447366)) (node (lf 1269787) (lf 14027448521) (lf 136349106503696) (lf 1269787)) (node (lf 12550791339) (lf 8389402717) (lf 133052584837166) (lf 12550791339)) (node (lf 101167352135846) (lf 16712016073) (lf 126458870415456) (lf 101167352135846))) (node (node (lf 43432789794827) (lf 127008023060679) (lf 3350935) (lf 43432789794827)) (node (lf 8117414157133615890572) (lf 133605092925651) (lf 136349643374616) (lf 8117414157133615890572)) (node (lf 1062952877965000844) (lf 1135030266232406172) (lf 13087752250) (lf 1062952877965000844)) (node (lf 136351858475160) (lf 1941739) (lf 136355683172466) (lf 136351858475160))) (node (node (lf 10403111059) (lf 58829174317131) (lf 3162439) (lf 10403111059)) (node (lf 1008894837687255184) (lf 1761367) (lf 136349911810076) (lf 1008894837687255184)) (node (lf 106114751783057) (lf 1859683) (lf 133053792796736) (lf 106114751783057)) (node (lf 68723570860061) (lf 63779392733266) (lf 68723570860061) (lf 68723570860061)))) (node (node (node (lf 1543626759) (lf 106115490054320) (lf 138555110105300) (lf 1543626759)) (node (lf 118209782145159) (lf 43985767317574) (lf 9663922192) (lf 118209782145159)) (node (lf 126456052433063) (lf 136903762043033) (lf 16241279011) (lf 126456052433063)) (node (lf 133053390676114) (lf 128108608643239) (lf 128656685744206) (lf 133053390676114))) (node (node (lf 11476787339) (lf 1679561) (lf 139104060407996) (lf 11476787339)) (node (lf 2080595979) (lf 14027432081) (lf 10200834072) (lf 2080595979)) (node (lf 15772115115) (lf 8389369885) (lf 105565330604086) (lf 15772115115)) (node (lf 1515577) (lf 59380809351242) (lf 138553498501216) (lf 1515577))) (node (node (lf 927820697673220230) (lf 1646665) (lf 3309861) (lf 927820697673220230)) (node (lf 53328528793617) (lf 5973385299) (lf 95667980976156) (lf 53328528793617)) (node (lf 26391433527310) (lf 1761487) (lf 12483076154) (lf 26391433527310)) (node (lf 32989308665898) (lf 2072813) (lf 32989308665898) (lf 32989308665898))) (node (node (lf 14161240211) (lf 7181262859) (lf 3318163) (lf 14161240211)) (node (lf 352291) (lf 48384350666774) (lf 12482723870) (lf 352291)) (node (lf 1581233) (lf 106994141370980030466244642) (lf 14362001475) (lf 1581233)) (node (lf 139101174472891) (lf 134706483716307) (lf 139101174472891) (lf 139101174472891)))) (node (node (node (lf 10134610055) (lf 581699) (lf 136905641238713) (lf 10134610055)) (node (lf 101715631349911) (lf 14027448523) (lf 105562780467216) (lf 101715631349911)) (node (lf 7046766631) (lf 136904298930329) (lf 102266258800686) (lf 7046766631)) (node (lf 30790016974886) (lf 127558852821158) (lf 123159664394326) (lf 30790016974886))) (node (node (lf 15944059559947) (lf 1630279) (lf 1024065) (lf 15944059559947)) (node (lf 85772310036618) (lf 8265082710607389065360) (lf 105563317338136) (lf 85772310036618)) (node (lf 1400973) (lf 139103322218701) (lf 123157516910646) (lf 1400973)) (node (lf 31339772715033) (lf 129758144512202) (lf 16912449637) (lf 31339772715033))) (node (node (lf 114909770817679) (lf 15638012103) (lf 3162419) (lf 114909770817679)) (node (lf 88521223381137) (lf 14832804051) (lf 10469531676) (lf 88521223381137)) (node (lf 96768768688270) (lf 436899747296051232) (lf 136351925076026) (lf 96768768688270)) (node (lf 103366643826858) (lf 15906709681) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 85772108734610) (lf 1679437) (lf 3211625) (lf 85772108734610)) (node (lf 1315106070263562274) (lf 14430134471) (lf 14362001438) (lf 1315106070263562274)) (node (lf 32439284441139) (lf 133056612294850) (lf 1597541) (lf 32439284441139)) (node (lf 12953559197) (lf 134156727894226) (lf 12953559197) (lf 12953559197))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x55a2eac2610479 0x41c1c945d78092 0x8a411683be8bb3 0x177608381548bb7) (w 0x55a2efc18b03bd 0x13cc27b85e1824e 0x36406a84a68bc7 0x3660c7801081ab)) (q (w 0x61c229848d08bd 0x5b41f2418781fe 0x4f40a0843288bf 0x38407185688bcb) (w 0x17a61e583e28bcf 0x109a2f5c3a907c9 0x102c20145ed862e 0x15cc0fa85608bdf))) (q (q (w 0x80c0fe854a8be3 0xebc21042038be2 0xd14205823d0be3 0x158c2b8856f068e) (w 0x111427c45f38ae6 0x38c07085010beb 0x152c22285548bef 0x17ee21f85b68bf3)) (q (w 0x8722fec57d0021 0x180610c85ff8286 0x180e19f833b0479 0x80421b81470435) (w 0x181e087815c8c0b 0xeda304c17d03b1 0x57a305c381070a 0x5ac10d41318262)))) (q (q (q (w 0x14f40de85a88c1b 0x71c0d841bd8ace 0x1846232822e8c1f 0x1162309c2010435) (w 0x58a227c0ff089e 0x102c2124459806a 0x77a30bc31f0c2b 0x18660f982170276)) (q (w 0x186e0f0803903bd 0xf0230ec171042d 0x10ec285461f86f2 0x10fc21d85708c43) (w 0x13e422185088c47 0x189e1d485c68c4b 0x1082314c2c7064d 0xea4281462b8816))) (q (q (w 0x18be1d485a28c5b 0x18c621e843b0b69 0x18ce28084410a11 0x15c62b484410ae1) (w 0x15c422284430b69 0x14fc22085468ae3 0x18de0bb821a8c6b 0x3ac30046398402)) (q (w 0x18f614d85248c77 0xe8a31fc2c70b85 0x572320c227045a 0x19161f386438282) (w 0x116609c845903c5 0x1712323c0b309c9 0x332324c5af0882 0xf8a325c347040a))))) (q (q (q (q (w 0x98c1d8464d87b2 0x6c2327c3e707ca 0xfa2047c08f0312 0xdfa328c26104ca) (w 0x194e006803b0786 0x195627283370b6d 0x195e09e814b0785 0xfc232cc18303b1)) (q (w 0x5f41f8465b8306 0x197e093815a8cbb 0x7960f0813d03c9 0x114c330c48d0891) (w 0x4a4229c0ff0006 0x199604381a28cc7 0x11240014667898a 0x60c0eb44498896))) (q (q (w 0x19a60be81a08897 0x19ae2af81270a61 0x56a336c2af0479 0xf2c1e0466f820e) (w 0x19ce20383f08ce3 0x10d20cfc183033d 0x10c233ac40703ce 0x41c0ac46778796)) (q (w 0x19ee04381a08cf3 0x57a33ec1830341 0x76233fc13d0286 0x101c219468183ce) (w 0x1a161d583e28d07 0x11ce232848d08e5 0xf8a343c2e30479 0xac41f343b18762)))) (q (q (q (w 0x1a2e18e823c8d13 0x1082346c2df0479 0x1340ab468f882a 0x1a4e083838e8d23) (w 0xeda34ac18307e5 0x4640da469786de 0xc33084648d33 0x6042294465845e)) (q (w 0x73c10c466182fe 0x1a7615c823c8d37 0x6d234fc36f0801 0xb9421846a18316) (w 0x1a9620584308d47 0x1a9e21e84450ae5 0xd361a6823b069d 0xffa1a7c2a30531))) (q (q (w 0xa4403146a985d2 0x62c20246ab8516 0x9b413984648d5b 0x98c12e83a08d5f) (w 0x1ace05881da8d63 0x86235ac3a907d1 0x2e419446b781c2 0xb2416184648d73)) (q (w 0x1a2e18c868a88cb 0xca234ec2b50d39 0xf8a35dc2710166 0x1afe1f486bd828e) (w 0x8f2360c2710779 0x1b0e32883e507b2 0x19c032801b005d 0x1960c584008037)))))) (q (q (q (q (q (w 0xa72362c17b0439 0xa62363c4990096 0x1b2e02586c98552 0x1b3621d83cb0a65) (w 0x135a367c24505ed 0x11b411746d183fa 0x1b4e1ee842088db 0xe3236ac33709ad)) (q (w 0x91414b46d786de 0x1b6e07582188db3 0x46236ec305084d 0x1b7e0d781b1004a) (w 0x12e4370c08905ed 0xc9a371c305063e 0x91417946e58172 0x11a6234822e8dcf))) (q (q (w 0xe741cf802704a5 0x1bae05c81da8dd3 0x772376c3a90841 0x71c0d946ef8172) (w 0x11ae235822e8de3 0xe9a379c41707fd 0x47e1c68393023e 0x195a37ac2b50761)) (q (w 0x1a9421986f7850a 0x4ec1f346f98816 0x1be421e85328df7 0x14a41e78523047a) (w 0x5dc21f85208dfb 0x14cc37e82b507ce 0x148c11e83cf0df2 0x2cc368851e8df3)))) (q (q (q (w 0x110429846d18172 0x1be41d8869d0a52 0xa6a37cc523079e 0x11cc11746fd8096) (w 0x1bfe04681a088e7 0xca2380c2450719 0x7fc03f4703816a 0xdac176821b00da)) (q (w 0x5dc0e483e706c6 0x14a4290868b084a 0x8ec291843d087e 0x1482382c40d0806) (w 0xcec29484450402 0x1c1429986a50866 0x1c1637c83cf081a 0xf041df803d04f5))) (q (q (w 0x1c2619d84308e0f 0x14cc294870b881e 0x1c14298843b0882 0x10c237cc3cf0df2) (w 0x148c13d47058c06 0x1c3611d8355007a 0x1bcc387c3a907c5 0x8f41428283086e)) (q (w 0x1c3609e85230e1a 0x10f4298840b0a65 0xefc38685290882 0x1be41bc861f07fe) (w 0x2cc19346f9879e 0x6c401281ae8e1b 0x1c4e0e284248e23 0x20a1bec22d06f9))))) (q (q (q (q (w 0x8ac169471580da 0x94e113825285a7 0x9ea16ac22b05a9 0x89c12a427b8452) (w 0x9f6114827c84ab 0x932096c0f70259 0xe0c1d3424d843e 0xe1e1c384088707)) (q (w 0xb321d3c3850791 0x3d408542cd8446 0x42e07d837481eb 0xdda1b9c0fb06e5) (w 0x11432540fb81f6 0xdd63168632808b 0x198a0c3c0f9030d 0x88435740f781ee))) (q (q (w 0xf26111846486ef 0x3fa001c44d0005 0x115c07f440988aa 0x8be233822e81ff) (w 0x11e2223c491088d 0x1234237444d891a 0x1026247840888ab 0x11a2117c48f045d)) (q (w 0x11dc00144578916 0x119623b846a8007 0x1172228c46308a1 0x118c230445d88c6) (w 0x42e112810a88c3 0x3ea1b9c22506e5 0xe0408540fb844a 0x8961c083728217)))) (q (q (q (w 0xdea07dc38101f5 0x8b40084373845a 0x119e2c0801088c7 0x42234c5830021) (w 0xe4329446b8942 0x91404582f888df 0x71429284b90a3a 0x148421283550392)) (q (w 0xb0421d843f0a62 0x14ac167852705ba 0x8f417087050a66 0x11de29183cf0df2) (w 0xc141d284210de9 0x10041b782f3071a 0x1be423b82c1079e 0x34414e44798a56))) (q (q (w 0xefc135832b05f2 0xb041e7847907ee 0x8ec169807909e6 0x149412286f908ee) (w 0x14ac1a9852706aa 0x147404682f881a3 0x105c09e843688ef 0xe8c08a81b1083e)) (q (w 0x1cc03c82530802 0x8ec14282d3000e 0xd4c1aa86e904f6 0xde430f83bf007a) (w 0x148c1e786f901a2 0x11e613886d881a3 0x1002245c1a90321 0x12361ff82d300f2))))))) (q (q (q (q (q (q (w 0xf9a247c2710649 0x1cc34c4491851e 0xe405f4073800e 0x2e40ec44a183c2) (w 0x18b6138832a8b03 0xf541d8464b8172 0x198e16f86a88ca7 0x1a6620082e10809)) (q (w 0xcb41a086bb09ad 0x1aa627983550a4a 0x1034299843b0a61 0x1b4419546af881e) (w 0x1b6621d8533086a 0x6dc0e286ff0a39 0x14cc1eb87088a3b 0x109428e8521087e))) (q (q (w 0xb0416e86d90a62 0x1a640be86af07fe 0x148c1bd823d0cc6 0xd54292827109e6) (w 0x34429683530a4e 0x344354852c8a3b 0x1bca36cc51d0d53 0x1bd611d84190ca6)) (q (w 0xdb2363c0ed0d8d 0x10fc29086c70dc6 0x1bd4298840b0a66 0x13cc291837b07fe) (w 0x914068852d04e2 0xd4c29383550a4a 0x1b6428e82b50a56 0x1e4039847686f7)))) (q (q (q (w 0x8ec1bd82c105a6 0x149427982450a3a 0x14ac1a983550a4e 0xdee20686ec80e7) (w 0x1aea23bc1ff0435 0x1af435a451d866e 0xf1c34b46bd8752 0x1a5e1d483e30dd2)) (q (w 0x1a7a36cc3db086d 0x147c0ec83b702fa 0x14c228fc1e703ee 0xcec299843b06f6) (w 0xc641bd469f85c6 0x1ba621d85310dc7 0x13cc13886d10a3d 0xf1c29683550a4a))) (q (q (w 0x14c422185210e0a 0x1a7c21a80d10dc6 0x8f437485330d5e 0x1aa428fc0730a46) (w 0x1aa610084368d3f 0x110c299852107aa 0x1a7e34f851f0876 0x9c434f86970a61)) (q (w 0x148c1a983550a4a 0xad403980d10a5a 0xb2c1bb40d18a3e 0x13cc163870c8597) (w 0x1a5e0db82188a3f 0xc9a34fc3710e01 0xf3c1f346af816a 0xc3404482f48da3))))) (q (q (q (q (w 0x13cc37ac2c70dd3 0x4237cc0eb0972 0x7cc31b470d8042 0xdbc20383ee8e2f) (w 0x1c6e23284808e33 0x1802373c2c70dcd 0xf3c1f2471d838a 0x2cc19b83268e3f)) (q (w 0x1c8e0a183e68e43 0xf02166c4730599 0x8f2239c3cf026e 0x10da1a2c345068e) (w 0xa14392c3e70286 0xf3c38383bf0506 0x121e22784868e4f 0xe72351c2e30d45))) (q (q (w 0x86a394c24f0756 0x93c1ce472b82f6 0xf9c13183e48e5b 0xbdc00b829c8e5f) (w 0xde41df4017848e 0x103c16783fe8e63 0xe8c12f839e8e67 0x1cd60fb81e284bf)) (q (w 0xde439882850e0d 0x98413285e88e0f 0x1ce605e81e28e6f 0x78a39dc1370785) (w 0x1cfe0f9873d826e 0xa623a0c18b035d 0x71410b474384e2 0xe7401381148e8b)))) (q (q (q (w 0xebc11e4027873e 0xc54187823c8e8f 0x1cb61d6872c8e93 0x1d2e190831b0479) (w 0x1a3a3a6c1c90439 0xa2c2ea474f85d2 0xebc34745d585c6 0xf341f147518472)) (q (w 0xf4432b84368ea7 0x1d5e0e484268eab 0x1d660f180750329 0x6240da475b83be) (w 0xb841cc83028ebb 0x24c21384250366 0x148c39342e1838e 0x1d7e34e85e88e4f))) (q (q (w 0x1d4a162c2c50595 0xa8c1f342cb8d3a 0x62c09b81de8ea7 0x1d8e0a584348ec3) (w 0x1d960a18145019d 0x10ca3b3c18b03c1 0x1d8c352476987ae 0x1db60f982168ed7)) (q (w 0xe323b7c4070845 0xea408c477186e2 0x1dd6208823c8ee7 0xf9a3bbc3d10865) (w 0xd2a3bcc3cf02f2 0x7dc0ef477b8472 0x1a1e14286868efb 0xb3e167840d07fd)))))) (q (q (q (q (q (w 0x8f2336c2ad0cd9 0x1a8e1e587370d46 0x86a39bc17707cd 0x5dc1f3877f8296) (w 0x1a36142868c8f03 0x8143c1c3d7086d 0x1e1e16382f48f0b 0x1e1a3c4c0d903c1)) (q (w 0x5f40d7478b8112 0x1e3e1eb83e28f1b 0x10dc21a83d50ee9 0x1dd629183af0402) (w 0x148439bc3d70e6d 0x1e4621e8533088a 0xa2c21982e90479 0x98c1ee87750402))) (q (q (w 0x5dc1f247758a46 0x1e443bac77507ae 0x110429884450a42 0x1e46294843d0a66) (w 0x1e4e21885d50841 0x14b23cac2450df9 0xcc41af47978d76 0x39c28f84d68f33)) (q (w 0x1e6e1d4839c8a3f 0x18f629282450c79 0xf54218841d07c5 0x12e43c5852e8f3b) (w 0xc1418e831f01a2 0x1e4427983530a4e 0x14cc30285208f3f 0x1e86298843b0886)))) (q (q (q (w 0x1e441b083690f3e 0x1264025863c8f23 0x14941b682a3057a 0x18f61d4852b09e6) (w 0x18f407386d50a3d 0xea41d780730a5e 0xd5421f85210f22 0x10f429483530a4e)) (q (w 0xf941b5877e8a3f 0x105231ec17707d2 0x1e0236ac42505d2 0x18f428f836306ca) (w 0x10f421f85290a42 0x1dd439b451f8a66 0x1c9c3b8852c8c7b 0x1cc1be82450a5e))) (q (q (w 0xe941d483af0a56 0xd4c29383550a4a 0x18f429084450a52 0x1a743c740738a3e) (w 0x14a403984210822 0x147c31e8521088a 0x14aa039c7910a46 0xc3406886cf0756)) (q (w 0x1be425c852f0112 0x1494221852101d6 0x13cc1a9852706aa 0x1cc29884410a52) (w 0x148421d85330c72 0x12e603985310886 0xe8228fc0730f41 0x9a4295802b003a))))) (q (q (q (q (w 0x14bc11f824501a2 0x3ac07686f90d8e 0x14b4138851f06d6 0x14cc3c886a90d9a) (w 0x149422185210876 0x13cc1a9852706aa 0x1cc29884410a52 0x1e5c26b402b8972)) (q (w 0xcb41b183430bd2 0x149427984b90056 0x10ec294853306aa 0xae03985310882) (w 0x1052039c165042d 0xdbc1c7426985ca 0x135e09181568973 0xcf61a0833d0479))) (q (q (w 0x57a140c281074d 0x52c1f3434182da 0xb9416e83fe89e7 0x5ce0b9815e85cb) (w 0x58a16ec2dd05a5 0x1a2a28fc1610276 0xf9a165c3190596 0xa1c13d452382da)) (q (w 0x11da292c3c50782 0x99c00d452982ea 0x51c21b401b80ce 0x1d40ef40678286) (w 0xa3c1d8452b83c6 0x14be13883288a5b 0xe8a298c1270771 0x1d3c21045338202)))) (q (q (q (w 0x1aa60b6864e8c7b 0x42363c283057d 0x64420246cd80e2 0x1c9e08781b28df3) (w 0xe8a39bc14107c9 0xacc253474f822a 0x5041df477582d2 0xa3c1a5477f878a)) (q (w 0x1e4621a84330f1f 0x1db23cbc1070721 0xdc41c7479f82ee 0x8401183a28f43) (w 0x1e36080878c8047 0xe7a3d1c1070b5d 0x5f40eb47a58752 0x1ea61cc81188f4f))) (q (q (w 0x1c2620587090919 0xfc2229c03f08a5 0x102c03247ab86e2 0x1eb61d783e280cb) (w 0x6441e881fb0865 0x102c20083ff00f2 0xf0414383c48f5f 0x1340298496850f)) (q (w 0x13f402484a28f63 0x1e8c29f44a38f62 0x1ec604682f48f47 0x15a427c80d7093d) (w 0x1ed61e783c08f67 0x100403c84730321 0x14c27c47b787fe 0xd438647b98aca)))))))) (q (q (q (q (q (q (q (w 0x78c295815f02ba 0xfca3ddc12f0e1b 0xb7c16a43f3858e 0x10cc174841285ab) (w 0x1a6420b4413886e 0x43c35447bd8802 0xfba3dfc14b02ba 0x69c0e647c1858e)) (q (w 0x1f0e12f8252839b 0x1f162b582450acd 0x10c23e3c23f0745 0xf5c35447638ec6) (w 0xcbc19884f08f93 0x1f3634e83e88f97 0x1f3e2aa833109b5 0x10ca086c10d0369))) (q (q (w 0x9b41e441b58816 0x1f2c32a47d184e6 0xee61b783b88cab 0x1b3400f802502c1) (w 0xa2c301834a8d9b 0x17943e5c2e9068a 0x1f4e09e8141086e 0x5723eac23b057d)) (q (w 0x85a3ebc141028e 0xa2c1a547d983ee 0x10cc3e584368fb7 0x1c8e1eb87228f97) (w 0xae428081770be9 0x5722fac3d70e5e 0x10443124397872e 0x804301869d0862)))) (q (q (q (w 0x13ec1eb85f50f96 0x1f7622285008c4b 0x1f2c10084f90c4a 0x17d627d83d70bea) (w 0xfd2312c26b0cad 0xaec11e47df858e 0x181e09186068577 0xde439881410789)) (q (w 0x1cc62fa83e6878b 0x174a3f0c1c50ed9 0x18c631885b70882 0x17ee35385fb0ad1) (w 0x10e2353c3090f31 0x109a3ccc345040a 0x1e40cb47e3838a 0x9c42e647e587f6))) (q (q (w 0x1fa610082168fcf 0xdc0ae47eb82d6 0x6bc0388196806f 0x4f43df47ed8366) (w 0xde01b81608f7f 0x1fbe15882bd0945 0x140236dc1c90db5 0x35606a849701ba)) (q (w 0x7bc06ec0b103b1 0xdfe116837e892f 0x1eca16ac07705a9 0x8a434347b381aa) (w 0x1a36115868c8d0f 0x432157c2af0f59 0x88c166410d812e 0x34e06986a6859b))))) (q (q (q (q (w 0x9ea170c30f05c1 0xf61df83c1007a 0x12c2353c1cf042d 0x6c23f8c59d0552) (w 0xa0c13d409b8136 0x65c00381188fe7 0x167412285c68feb 0x7e00f81b28fef)) (q (w 0x1012162c2c507dd 0x4ec30f407780ee 0x1fe61d484228c3f 0xe8a3fdc2c70655) (w 0x1e1c2cf47c38f86 0xf5c39847fd8b66 0x1ffe1b583e68e63 0x1872400c06f017d))) (q (q (w 0xc3c389480383e6 0xacc15880ee900b 0x1f860bb87e0900f 0x85a1a7c26b069d) (w 0x24c0d8480982ee 0xf9c20787da9017 0x20361eb84128fb7 0x2fa407c14103bd)) (q (w 0xcdc2774811800e 0x78c01d80be9027 0x7e40f1452b8a56 0x205e072821a902b) (w 0x62c3a080250361 0x197632e81de804b 0x1e1a3a0c30306b1 0x9441d04819861a)))) (q (q (q (w 0xb8c212481b86e6 0xebc213481d8822 0x7e010801e903f 0x9861318261084d) (w 0x105240fc81f0479 0x50c01b48218316 0x209604a81b09047 0x109a413c24509f9)) (q (w 0x9a414c42304d2 0x41c29d482b8752 0xdc429845958b2a 0x1dbe1d2876e905b) (w 0x13aa417c2011011 0x75c0ec81270162 0x108e20584229063 0xe0a419c1270775))) (q (q (w 0x9c42c9471b8e36 0x20de1d78704906b 0x67a41cc2710d71 0x7dc219483b820e) (w 0xf9420f8768907b 0xf5c1008177105e 0x23404384c2907f 0x14d409385429083)) (q (w 0x211622085549087 0x211e05a80b909a5 0x210425d80890a79 0x150c3a1853a8977) (w 0x151c08385c49083 0x212e09385d69093 0x914426c0530539 0x214604681a2909f)))))) (q (q (q (q (q (w 0xa72429c1370ce1 0x1b743fe4855848a 0x1a5616386948dbb 0x69e0ef81a702b9) (w 0x8b411582350de5 0x21660c5840290af 0x19f242dc2450535 0x1f5a42ec53d0976)) (q (w 0xd542c847d7821e 0x218604880a690bf 0x10923e1c0230f85 0xaf41f34863863e) (w 0x219e33683e690cb 0x9e61e682790785 0x1c3a434c43f0acd 0x1a74291486b87b2))) (q (q (w 0x21b62c084fe8a47 0x21be202869905a5 0x1a72438c0e70c19 0x46a439c6b50dc6) (w 0x57443988758042 0x10ec2d4817102be 0x10f42cf81db0246 0x167a439c0b90af2)) (q (w 0x7bc271843d10e2 0x21c627f887303ce 0x154a23bc0e108ed 0x86a438c86910e2) (w 0x5ac23b48738cfe 0x21740db861c88ef 0x79c0f784e308ee 0x14f40c184ff10da)))) (q (q (q (w 0x21a443885530b4e 0x21c621d85a890bb 0xd120b7c16f102d 0x205e1eb84370e5e) (w 0x16ac0b682050af2 0x52c218487790ba 0xf9a43cc85d0b56 0x21e4207842d0d3a)) (q (w 0x21e62bc885d0b56 0x21ee2b384450b3d 0x21e4217872f0c05 0x21742d5816d10f6) (w 0x102c3b4442f8af2 0x16ac2b384430b52 0xe1a217c42f10ba 0xf5c2d542db85b6))) (q (q (w 0x21742d5843710ba 0x138c0f580dc870f 0x60c27f856710ee 0x154c29e842f0b4e) (w 0x10be205876a81bb 0x1d4036814d0199 0x10dc1fc87e50df2 0x1f320a6c193086a)) (q (w 0x185c0de476b875e 0x102c21a41bd836e 0x86407584c28c2f 0x16aa43bc1b70382) (w 0x217406e83870402 0x16a4220859e870f 0x21e41b2861290f3 0x21742d5838702e2))))) (q (q (q (q (w 0x21742d5883f01ba 0xf440da40dd81ba 0x184e43485aa870f 0x1f32419c2711065) (w 0x168c2bc862f0dc6 0xe4c12c838290bb 0xa3c11e4259871e 0x19461f386510707)) (q (w 0x68a434c01b07d5 0x12ec0d048798976 0x187c1ef802690fb 0x10f42cf461f86f2) (w 0xb2c213487f8b56 0x21c643885aa9103 0x56c0b2810710b9 0x217a441c53d02ae))) (q (q (w 0x13fc441885f80a6 0x120c07d82589107 0x59c42e844f08fa 0x14442d0815902ca) (w 0x1982241c41907da 0x221609281050206 0x120c25282bd0da1 0x5fc442815902ca)) (q (w 0x14f428885a10aee 0x5fe2c081270b4a 0x2172241c6db0975 0x69408385a30c3e) (w 0x5fc0f381d50906 0x49c2d284ff0a7a 0x184c43f88711106 0x217c06e85270aa6)))) (q (q (q (w 0x37443f84ff0a4e 0x75621d85aa82ff 0x14f424186970cf9 0x79c0f784e301ce) (w 0x60c2d580b903b2 0x14f40ea85a90b4e 0x154c43f817f09fe 0x14c0ad417f8c26)) (q (w 0x7be14f83e683ab 0xfd2241c4110cd9 0x122411283f105b6 0xb6e1bc87ae844b) (w 0x6421f8c4410b51 0x20fc1f8407980f2 0xfc643d859f02fe 0xf9a112c47d0449))) (q (q (w 0x12ec27f43f58796 0x16a4221856688fb 0xfd4385869c8913 0x16062bc81770796) (w 0x13fa2d1c2e30ca1 0x16042d281270dd6 0x187e29e81830b4e 0x14f22c0c5810b4d)) (q (w 0x3ac31b469790f2 0x1b6c34b84fe8db7 0x9dc35c469783ce 0x16842bb832d0cc2) (w 0x40c3c184ff0a22 0x16042d28697020a 0x14f40c1861f03ce 0x187e10086da8b03))))))) (q (q (q (q (q (q (w 0x154c2c081c10986 0x5fc06e85270a7a 0x160624485a907e2 0x1a5e27f887d0a79) (w 0x21dc43681e70db6 0x14f42a9886d03ce 0x160424485a907e2 0x1b6e05c86588b03)) (q (w 0x19c4219836f0ce5 0x48c09385a50796 0x138a339c1e703ba 0x79c0f586170686) (w 0x10841eb88368f5f 0x20de2058579063e 0x12ec0ed88850345 0x14442d08577106e))) (q (q (w 0x1ebc27f80b90a7a 0x6ec0de84c28a23 0x7620dec5670a7a 0x2e43d781bd0a22) (w 0x1b6a0dec4ff0ace 0x60c27f80b90ce6 0x154c0de85a70a7a 0xfc40bf80dd0a4e)) (q (w 0x72443140dd8b02 0xfc60f38658837b 0x5fc2c0883f01b9 0x4ec0a383c281bb) (w 0xfa41ec874682ff 0xadc15d44c387ce 0x1b32288c4c30577 0x43c39381af006e)))) (q (q (q (w 0x19ce39787ca8b03 0x63416946cd87ce 0xd12169c3ff05ca 0x1854211861704ca) (w 0xb961a2834a84cb 0xfd4397813d0f95 0xe9e24383a68db7 0x71c1d68321084d)) (q (w 0x1c9e1828614890f 0x1c141b982b90d09 0x1c262bc840b0e12 0x1d7a3a3c3430f05) (w 0x1c143858709075e 0x17c2382c5790816 0x1c26218860306c2 0xf5c38484110a45))) (q (q (w 0x1224309887b0af2 0x56408087ec8a47 0xf9c1f18165083e 0x1c1438484110d3a) (w 0x184c24480dd0af2 0x1644291852700a6 0xf5c43d84ff06aa 0x5c436f44898c26)) (q (w 0x2a227fc1c50752 0x4e439c4523803a 0x1c160a081e28a4f 0x88c17c47098296) (w 0x5840154223843e 0x1ce60b485d68e17 0xf0a3afc379050d 0x9142ec43d387a6))))) (q (q (q (q (w 0x52c0a185ea8bb3 0x15409c81728f5f 0x4e60bc851080ab 0x20de29b81b70dfd) (w 0xe7a42ec70f0b5d 0x1e7a1cfc7f907f2 0x218e318885f8392 0x17ea436c1c30f3d)) (q (w 0xea41cf486390c6 0x21c60e48630873f 0x21de06480c703c1 0x12d20b9c12f02e5) (w 0x12d617784bb0116 0x2ec06386170329 0x50421b419583fa 0x21f620586ec90f3))) (q (q (w 0x1e3e30b878f0369 0x21dc43cc87903bd 0xf5c1f3487f83fa 0xacc443c1791107) (w 0x222e0fd861a9113 0x1fe435a86410905 0x40408381650ad6 0x12441b81a502ae)) (q (w 0x111429b849f011a 0x15a439c84a68907 0x6540f181230906 0x7f42fb80df02fa) (w 0x1b6411e419590c6 0x109c20883af068a 0x19b43ce4483884a 0xc8418d874b068a)))) (q (q (q (w 0x11142b183218906 0x15f41904739838e 0x7f40ca81c70e72 0xe7c2b5419590c6) (w 0xb1c08081070ade 0x1bfc0db8327034a 0xc86059817d011a 0x218c0ca888901e1)) (q (w 0xb1c2f7856e832b 0x2cc193839f8582 0x111427c84dd0662 0x10440308510906f) (w 0x1862be84250152 0xc1418d878f0ff9 0x2fc037806b00c2 0x1861ab81e10c36))) (q (q (w 0x214408383d710b9 0x14040468061036e 0x14fa030c1fb0566 0x2fc030806f0c1e) (w 0x20dc0fd81e10c36 0x218c0ca887f01e2 0x1861ab887b0056 0xfd2035c3cb0b95)) (q (w 0x7ec407406f82f2 0x2fe0fd87608153 0x56a0cac4d703bd 0x1842b844d7808e) (w 0x14460a0875880c3 0x1c12307c1fb0e79 0x19cc261470583f6 0x78c3b4813b0822)))))) (q (q (q (q (q (w 0x1e0a382c1fb0e0a 0x13424f473d83f6 0xa2c15f47598aca 0x142a15fc72f07ce) (w 0x954181432f865e 0x15b41e5873a8f07 0x13414c826b04e2 0x11142b2849f0552)) (q (w 0x1862fd802b00c2 0xf5c21b80c70e09 0x18407881fd0afa 0x1aea030c5710bf6) (w 0xadc1a5473b8662 0xf5c39e82e907ce 0x7ec15bc1790ed2 0x1862fd806101be))) (q (q (w 0xb8403e85230231 0x71c04981b3062e 0x2ee05d80108233 0x1c3a291c32d0e79) (w 0xf2c1e185af053e 0x5642d88123020e 0x5a4024884b0bae 0x17e4222853f094e)) (q (w 0x17dc030802b0bf6 0x1c9c3d845f781e2 0x100c42882c1036e 0x16cc0be88850816) (w 0x7ac32c81d903b6 0x14fc27286470aaa 0x11142d685130af6 0x1f74244802b0bf6)))) (q (q (q (w 0xd6403085f701be 0x1c9e12287968bef 0x5322fbc5f70ae1 0xc9c163839f0be6) (w 0x10f4220830506ba 0x99405185f2829b 0x5343c3856f0c2e 0x81421e84410ac6)) (q (w 0x3c427c80b9011a 0x17ec2a585370ad2 0x1842fb84890ae2 0x20dc1988320829b) (w 0x15c4190c4f909ba 0x14dc0a680df0bf6 0x122401585f70ad2 0xf2c21b414d80c2))) (q (q (w 0x40430a87ec86bb 0x16c413c81590e96 0x1242eb884b0246 0x9e60b4857d038e) (w 0x17ec0158889094e 0x11142b880610bf2 0x2843b98426873f 0x71c0d881af0e22)) (q (w 0x5341cf83588143 0x1ce20d7c4450a02 0x17ec2b480f10d02 0x7720d8c0b90ae2) (w 0xacc037856d024e 0x152c01580b90362 0x2840be85fb00c2 0xd640a68571035e))))) (q (q (q (q (w 0xfd439786c680df 0x13e20a6c3cb0786 0x892037c1af00de 0xb6c0f485b3089e) (w 0x40c44285af03b2 0x144c2d6853f020e 0x10642db85b10af6 0x40c04986f08207)) (q (w 0x56421f85710202 0x2e40b4884b02ae 0x128c2228555094e 0x1bc1ab80610056) (w 0xf0c1a78886835f 0x6c61ab859307ae 0x48c09385b10bf6 0x191c02981eb03b6))) (q (q (w 0x11142aa859309ca 0x18401581af01be 0x6be3ee806f06ae 0x17ec102817f102d) (w 0xa6413582710ada 0x15a424f80f10552 0x7a61ab85650ac6 0x5e432b867307e9)) (q (w 0x15b413585fb0796 0x137419886bb0d72 0x15943dc81e901be 0x15a42b1854b09f2) (w 0xac0378357035e 0x148c193406180c2 0x21bc30d846280df 0x216206fc18b004a)))) (q (q (q (w 0x6be205861505ba 0xe72054c5110151 0x1d6a0f4c22d044e 0x1e3a112c2db026e) (w 0x205216dc6150636 0x204205ec0bd026a 0x62c4454135800a 0x294173871485bb)) (q (w 0x4fc06540a58156 0x292065c1f903c6 0x24438881b3003a 0x1cbc36383e68123) (w 0xb9e3a5881e814b 0x8e403e802d0159 0x2182016c74b05ce 0x1d2c173802d00fa))) (q (q (w 0x6b4055402d838e 0x8f424382670dbe 0x1d2c21384250822 0xd1c36c40ad838e) (w 0x9943f641ad840a 0x71c10281ad015a 0x99633585ca815b 0xe1a133c2b31105)) (q (w 0x1412a42e783f6 0xada12ac27b0606 0x1ea418142b7902e 0x6cc05587e5003a) (w 0x71c2f6880b084a 0x205a198c093062e 0x88414e434f840a 0x5f40ca421f843e))))))))) (q (q (q (q (q (q (q (q (w 0x129a0cac08d0342 0x65402481a19112 0x14fc2fd820d0416 0x167c1ac81e70056) (w 0xab43ce4195888a 0x71c241802d068e 0xfcc1eb8682805b 0x2442fe861b02fa)) (q (w 0x16cc2fd8889005a 0x6540e3808f01be 0xd640f3857d00c2 0x37e222859f0b6a) (w 0x16bc1d484230db9 0x83c0ac81b7020e 0x167c04681690092 0xac1ac85fb0342))) (q (q (w 0x111429f80df0b6a 0xb60fe802c81bf 0xb1c016864700dd 0x17ec0d785b31112) (w 0x167c2be806106b2 0x11142da81c7011e 0x22241ac402d81be 0xb601680d50bf6)) (q (w 0x1be30d87110021 0x562016c4430059 0x12442585d70206 0x2e444484a702d2) (w 0xac21f85710b6e 0x356222802d0aaa 0x16dc2b8857d0159 0x11140168061087e)))) (q (q (q (w 0x6dc16d40ad81aa 0x16cc44281a30ae2 0x16dc32c81d903b6 0x16b4015808d087e) (w 0x2e42cf857b0a26 0x1394016855503d6 0x155206fc445015a 0x15c401581a104f2)) (q (w 0x14fc21f85b70207 0x37e222802d01be 0x3540568103040d 0xb6222802d01be) (w 0x2b622b84710555 0x3560eb878d02b5 0x1f2a016c02d06b1 0x1c3c0fd80df8d62))) (q (q (w 0x56408081070b5e 0x14c2be857107ae 0x14fc2aa83570b26 0x15f40fd82b68207) (w 0x40c0b28169094e 0x1554015802d0bf6 0x20844054103888a 0xc5c0e38119084a)) (q (w 0x6cc00e87728233 0x71c055c5ed0156 0x6560498571062e 0x40e030802d0206) (w 0x4640d980910ee5 0x24604981c70bda 0x41c2d780df0e1d 0x15c41eb81590202))))) (q (q (q (q (w 0xd5c2c980530afa 0x6c40a640df8a7e 0x17842d88143027a 0xd5c2c9805301be) (w 0x40c0158061032a 0x37e2fd8445005a 0x15f41eb8673110d 0x40e0b484a702ca)) (q (w 0xa6408cc8350b61 0x4f415181b1032b 0x5a42538103110e 0x164c02985fb01be) (w 0xac222802d06ae 0x37e09d85ea805b 0x40e006800f08cd 0x1f618d807d014d))) (q (q (w 0x1f7a0b4c3cd0e1d 0x52c1f241a18306 0x6c636b803c835f 0x10020d9c13d0781) (w 0xb9203cc3ff00f2 0x10cc21b872f05d2 0x8b4114877e83d7 0xefc1428436840f)) (q (w 0x1f72105c1b3007a 0x102c03c402d805a 0x102c3d78768841b 0xf2c3c985e8841f) (w 0x80c26e42218752 0x8960fd82248407 0x127a13cc3170c55 0xa8c15483e702f2)))) (q (q (q (w 0x15a413883d70532 0x15b42fd87b90aca 0x8340fd876882f3 0x6dc3b7420d8816) (w 0xdc4428838f07de 0x41c106856f058e 0x5e429b83570ace 0x15ac27c856d06e6)) (q (w 0x17ba0bcc5710bf6 0x195c34680b90c12 0x1a942a583af03ce 0xdf41738279070e) (w 0xf2c27c83590416 0x14840bc85710bf6 0x4ec1fa420d805a 0xf2c33883bf053e))) (q (q (w 0x1a941a2832084f3 0xabc2b3827906fa 0x5e41e5820d06ae 0x14842b485fb0ae2) (w 0x5e601685370ac6 0x196a106c1010f8d 0x884203882b06de 0x884112854a8443)) (q (w 0x83c2b7882b06fe 0x14dc0bc85fb0ae2 0x1b7a0bcc02d0ac6 0x24c055420f838e) (w 0xd64055c1c7062e 0x88603081790ae2 0x1f7a112c1270ddd 0x159c2b582ab86e2)))))) (q (q (q (q (q (w 0x83c0be80610156 0xade01681790ae2 0x15bc30a840b05a5 0x71c2b68373056e) (w 0x15c410780610156 0x2ae01681790bf6 0x1a1c40e817f0ca1 0xabc35286150baa)) (q (w 0x2ac13c83cb06fa 0x17ec2b881c70442 0x2ae0bc802d0ac6 0x29c04781ad0105) (w 0xc5c0498331047a 0xd6424381c705c2 0x2ac016856300c2 0x244198408382f2))) (q (q (w 0x5e4030808306b2 0x19b41ea870e80c3 0x1fe421384110e96 0x71c2b185fb0752) (w 0x1d2c33681688107 0x71c1d484270636 0xb40418060811f 0xb62b880ab02f2)) (q (w 0x195a030c3d10415 0x2a4209408383de 0x2032049c1f70123 0x7cc0f040a98402) (w 0x3842ff86b68157 0x8fc299815a82d3 0x173441f85ca82f3 0x7be41f85ce83c3)))) (q (q (q (w 0x166c33581d50c65 0x110431a81070b96 0xac016883f0c92 0x82e09386b283ab) (w 0x10dc1f3828b03d5 0x5e437e420f87ae 0x19ac25786330552 0xac25184410b36)) (q (w 0x10a422081e1107e 0x9bc0b383a682f3 0x14c41de815703da 0x12bc31980b103b6) (w 0x16f428c84ef0cd6 0xac251855f0b36 0x3a40bc836f107e 0x11040f0863901c2))) (q (q (w 0x5e6214802d03aa 0x5dc1eb82bf0e79 0x5e40eac71701d2 0x5dc3a64179805a) (w 0xc0417d80a68443 0x13c439d850a814f 0x16742e6822101c2 0x5e4016843d0c62)) (q (w 0x15442f0859682f3 0x9be38b802c8443 0x178213cc74d0c61 0x5940bd84a7009a) (w 0x9e62aa863904f2 0x114c33082750061 0x7b40c08167020a 0x76c0ee815702b6))))) (q (q (q (q (w 0x129c28084a30162 0x16b407080e909ca 0x49c2c9857b0a26 0xac016855504f2) (w 0x5e429f85b10b26 0x9d2137c26f04eb 0x16da0eac02d03aa 0x139428081d50a3a)) (q (w 0x164c2d8826f01c2 0x1fa20bcc02d02f2 0x5dc01681790386 0x3a436241d5805a) (w 0x28409387a684df 0x10f431881e10ac2 0x87410b81e70882 0x5e40e181d50056))) (q (q (w 0x2860168177005a 0x5e206ac12701a9 0x286050802d10da 0x3540f380730bc1) (w 0x9bc253804d00e7 0x21b42aa40d58386 0x16c4016802b01aa 0x2860bc80a10b26)) (q (w 0x195a06ac6010059 0x5dc10b83cf014a 0xb406a80e90142 0x85436d814c814b) (w 0x81c1e5863901d2 0x2940e480a10c62 0xacc27940a1805a 0x13c4105850a814b)))) (q (q (q (w 0x38421e85610b9a 0x79c016802b043a 0x356016820110e2 0x155428081270dd5) (w 0xac0f380d50b62 0xab41f340d58286 0x11042c583d703d6 0x3540bcc177107e)) (q (w 0xc20eac0a1005a 0x414001845304ee 0x56c0f680ff0302 0x212c0ed8167044a) (w 0x3a427284a70092 0x18e409380b901c2 0x16c429f85550a02 0x7542d685130af6))) (q (q (w 0x85a001c02d0056 0xc074c17710e2 0xfd2001c0d5005a 0x10cc174866d02ee) (w 0x81c1e58201086e 0x5dc1e7808281ab 0x20e050802d0006 0xb400180d501d1)) (q (w 0x282001c0830142 0xc01681f702f2 0xf5c20788668107 0x15f40bb80930ed2) (w 0xc0fb883f0106 0xa041c0a1005a 0x20c318802d10be 0xb40e1882e8007))))))) (q (q (q (q (q (q (w 0x70c0b440838006 0x7640f388088127 0x173404786df02fa 0x218c059856100e6) (w 0x12c4024809309e2 0x18c42c7850b04de 0xc0e180a1087a 0x16c2047c083005a)) (q (w 0x5dc03987450cae 0xca413588630aaa 0x129c02486470caa 0x140404981c304de) (w 0x20c015808f0c62 0x1cc2001c02d0006 0x5d4077402d82ee 0x10da039c2170432))) (q (q (w 0xc242d540838fb6 0x201c1f3408f89a2 0x2860f987608127 0xd2206ac0b90ac1) (w 0x39429440e98516 0x158409385cc81ff 0x59e1008776820b 0x1fb20b4c3a90fc5)) (q (w 0x86a0bac6df0fea 0x18da0bcc177035e 0x66c25a418183fe 0x2a641f80a883ab) (w 0xe9a0f5c2390ed5 0x8c40f541ed870a 0x81e11c87d483d7 0x82e26887f70dc1)))) (q (q (q (w 0x209c28142198a16 0x9de11583fe84eb 0x216a13cc0b509e1 0x88c2bb42ad8546) (w 0xade09d821a8447 0x16aa15fc1f70bbe 0xb4e18682198432 0x187216dc1ff0c19)) (q (w 0x198c37942e183fe 0x116c00080f485cb 0x3d607c8409030e 0x3d41c083850a61) (w 0x76c0ad8199023a 0x2e409385e1044a 0x3e62f1850481eb 0x3d208ec0b50a5d))) (q (q (w 0x62441240f580a6 0x6260c68824830f 0x6662b6862d0ac9 0xb9e2b287c505e5) (w 0x1582184c6530479 0x4f43384321887a 0xd663e285648663 0x15ac2a5882d0add)) (q (w 0x1d403b43818ada 0x1de331834880eb 0x4c20b1c12f02c5 0x204066413182d6) (w 0x6341688404819b 0x7560ea847c831b 0x109a1c2c1cb0849 0x3c37c43878396))))) (q (q (q (q (w 0x16721cfc22d0456 0x136a1d3c5cd0a5e 0xef62a8855b0d76 0x4c401543f389ee) (w 0x1402098c0470fde 0x16c441a84098d72 0x109e13886ca8847 0x8e611b82390691)) (q (w 0x1912227c3530bf5 0xa3c03b4453821e 0x124203bc70706f2 0xdec074445b8516) (w 0x5dc22d40e98d7a 0x14bc2d844678692 0xcb421e842288e3 0xa2c296447d86a6))) (q (q (w 0x1b4407f82068907 0xd340bb845b0692 0x11f61a9847d089e 0x121e142817f08b5) (w 0x124600380710f05 0x3941f5874d0035 0xa44147828b02f6 0x39619683a68037)) (q (w 0x18c2148c4910321 0x54c12c43eb86a6 0x10409680fd00b6 0x3ec0ee81d903e2) (w 0x1184226848100d2 0x11941bb845108ba 0x9b416b846d0c22 0x1ae4372835f04e6)))) (q (q (q (w 0x1bf402582490486 0x163428d87f10962 0x10605c859d0b7e 0xba420187130521) (w 0x35c020405b85be 0x16c1a4801b0962 0x3941d980770b8e 0x113c10483eb0832)) (q (w 0x11f42db850b0172 0xd4c1a680c30472 0x1060e983ed065a 0x122a061c2d10321) (w 0x71c40540d780e2 0xffc061840081cb 0x1b9427e40c38e26 0x9c4196840881fb))) (q (q (w 0x168a096c5930b62 0xc8c00185d502da 0x10417183610472 0xdcc20e83fe82a7) (w 0xbec2ea86bd07c6 0xb8c1b08349051e 0x168a0a9c1530082 0x1a1c0a985d502fe)) (q (w 0x10602083610472 0x1c0a0a9c847064d 0x7762d884e5106a 0x15c20f8c6bb0a01) (w 0xf2c397424386a6 0xa3c399834a8493 0x1dea12cc70706f2 0xebc3014237846e)))))) (q (q (q (q (q (w 0xebc1a242738842 0xc0406b85ee8523 0x1e440a1845a81af 0x21f41b987330696) (w 0x108414883530816 0xc0602082430816 0x195c142868d04a9 0x8dc12c83cb036a)) (q (w 0x35c180829106a6 0x90c20586150842 0x78212ac04103a6 0x1104319859b1072) (w 0x49c36042918846 0x164c220859a8603 0x99422085b0864f 0xd7e0e9802b024e))) (q (q (w 0xa46214832d0521 0xdde020825506a6 0x922148c2910081 0xddc201c34502ee) (w 0xa461a9829086ef 0xf2c1d882010f95 0x8dc020829104b2 0x1021d8c25506a6)) (q (w 0xdde1d8825506ee 0x8f416f80d70605 0xdcc14783ad072a 0x30c1008167036a) (w 0xddc20586150842 0x30e02081d304aa 0x15c406bc3110c05 0x120a0b3c0410186)))) (q (q (q (w 0x7720e9c23704b2 0x104061832d01ae 0x35c1a1812c81af 0xcfc35140d78082) (w 0x1a8c1a381d2825b 0x10406180d7025a 0xc0b885a281af 0xa2c11b832302ce)) (q (w 0xd6c06182e30696 0xa440b340d781ae 0x35c1a386a2825b 0x35e0618041025a) (w 0xdcc1ff82c102a5 0x104205832d0e1e 0xb8c1a5828f0516 0xd1406180d70626))) (q (q (w 0x30c06b83150082 0x1e4437b834a825b 0x104096840b05c6 0xd1406180d70626) (w 0x10406180d7062a 0x8d41a983488083 0x14bc2c140c38466 0x2e4061842b077e)) (q (w 0x8a42ba83ff09f6 0xcb4020822d0456 0x174c22185728083 0x1aec27b40d78c46) (w 0x173435d850a825b 0x13da0a9c59d09e2 0xcb409641678e42 0x10426d855b0aa2))))) (q (q (q (q (w 0x15840b384da825b 0x138439084fc82cf 0x8a61a9834c83a7 0x8ce25481070935) (w 0xc8a12cc04d0cdd 0xa4611c82e30d7a 0x31c064812f03c5 0x127421385548193)) (q (w 0x3242a8855b09ee 0xc4629387888193 0x25e08980970d41 0x177c3b380390175) (w 0xd2414582908073 0x3a607482e3062e 0xd4c07f80c905b5 0x10ec2b040c98082))) (q (q (w 0x44e020855f0082 0x1db40638767039d 0xd4c00181770302 0x113c064811303ea) (w 0xd4c07440c98452 0x164c21e859c81d3 0x198c1a984668227 0x113c06480e906e6)) (q (w 0x94408883a28193 0x149c05d831081d3 0x158421d855e8177 0xb7c17488588523) (w 0xba6174838485bf 0xfac1a4874900b5 0xd4c06480770472 0x964015405b889e)))) (q (q (q (w 0x116c00d8171093a 0xa3c14283c30246 0x15442ac853500b6 0x1dc1f582290082) (w 0x6e22780c906a6 0x6c39f80c70301 0x6e0648229089e 0x16e2b0843d0aa9)) (q (w 0x16c0c581f500dd 0x6c22781c50312 0x8a402083eb06a6 0x1041a985f88037) (w 0x1554220855e80df 0x326020835300ef 0x7d600d806f107e 0xd1c1a287490be1))) (q (q (w 0x137435d856c8453 0x3a41d5881a8473 0x2ee0fe80bb0222 0x1992088c6670a01) (w 0x17042658259820e 0x12843be42858a0a 0xb441fd828f83ee 0x44422084ce8623)) (q (w 0x18cc31a81070cf6 0x4463ec81b70c92 0xd4c0fb81cf00e5 0x1ce00d81f50486) (w 0xc0fb81710f75 0x6c0fa824300e6 0x2ec3e4407386a6 0x6c0fa8073068a)))))))) (q (q (q (q (q (q (q (w 0xfe40a0883c8177 0x1ca406388770e6a 0x5f40bb8110818f 0xac34d8877018e) (w 0x1cc1a283530176 0x6c0fa824303ee 0x38416d80028177 0xd4c12180730176)) (q (w 0x2ec20180728177 0xba2039c01b0486 0x7ec3c840bb85c6 0x2ee1a9840b0176) (w 0x4bc0da81470e19 0xd4c05d800303f6 0x20fc00d807303ea 0x102c114801b00e6))) (q (q (w 0x1da039c01b00e6 0x6c020812d0686 0x7440c4801080ef 0x25c0b680031116) (w 0xb7c0c5845b0612 0x8dc1a5828b06a6 0x1dc16f801b06a6 0xc0e8401180e6)) (q (w 0x7f401c810d004a 0x1dc0c580110686 0x152a008c0730036 0x96020855f0886) (w 0x9400d80bf00e5 0xc8c18140118022 0x1d740e183730736 0xc440c38095031a)))) (q (q (q (w 0x62c3c88237051e 0xafa012c1f705be 0x441a9802510ee 0x1cc064818b0036) (w 0x1cc00880c90142 0x25c16e84628023 0x102c42c82d100ca 0x9405f8372804b)) (q (w 0x20fc037402580ca 0x6c0398011004a 0xd4c220857c8023 0x30c1ff840b0b16) (w 0x46008822d0456 0x174200dc82308b1 0x1eb2012c43d107e 0x1c9201cc1eb028e))) (q (q (w 0xe42c3860307ae 0xdfc10a88808083 0x170c1d4839d07d2 0x161c37086cf047e) (w 0x133404483550b32 0x10fc2b7850701d6 0x1c82032c0410ba2 0xe82037c5d105e2)) (q (w 0x4041d4875104a6 0xa408f80190b86 0x14743e880fb0026 0x174428b85bb0832) (w 0xbe417785990096 0x184423f844d0112 0xa7414d82a5045e 0xc14185830700de))))) (q (q (q (q (w 0x12b402585850b76 0x13341aa859901da 0x10fc2b7850701d6 0x4e03280410ba2) (w 0x4c00cc3530b4d 0xc7c37084cc8027 0x4043214029860a 0x1e5c0d183e70056)) (q (w 0xe942a284bb02ee 0x18f40db81c50392 0x914014836d0daa 0xd5400c82ef0b32) (w 0x1042e8843f0ade 0xea40bc40198a0e 0x10fc2b780190b86 0x4e00980410ba2))) (q (q (w 0x4c27680e70301 0x1042e8843f0ade 0x174420887628027 0x1a740c0856f087e) (w 0x6615c8587067a 0x10442c386d30f31 0x39c2b7843f0ba2 0x1a7418c82b90032)) (q (w 0x58c01540198b0e 0x1340af802a8053 0x9c409e8299008e 0x108436983e10872) (w 0x180c20886770b92 0xae415183550b32 0x1a7418c82bd095a 0x1722020c0130b0e)))) (q (q (q (w 0x2cc297837d0782 0x1ebc0a5813d066e 0x13b41aa85990a0e 0x1042e880130032) (w 0x5dc1b5821a8033 0x174421f856f0032 0x9da009c0130082 0xf5411e8019845a)) (q (w 0x15aa020c6a50816 0x862032c359071a 0xc4c1828065087e 0xdbc18e8041063e) (w 0xf8c1d2835502ee 0x1a2c1ec83e70e1e 0x19600c83ff0d3a 0x1be25d81d509e9))) (q (q (w 0xbd429e86790c5d 0x13fc06884a300de 0xc4c182817b02e2 0x1ce0b2831f063a) (w 0xb9a03bc7f705e5 0x1cc3098077087e 0xb2c1aa83cd07ce 0x1a74189830506e6)) (q (w 0x1a74345886b0d16 0x6418e804107fa 0x14da032c0650582 0x1342039c549087e) (w 0x15aa03bc4bf087e 0x123204ac5c7087e 0x1a72032c31300ca 0x10fc2b14097845a)))))) (q (q (q (q (q (w 0xcdc38140a18b1e 0x2fe1b386be8177 0x2fa05dc2710175 0xf2032c065083a) (w 0x5dc26140bf879e 0x85a063c69d0187 0x1afc1f3841f0296 0x107c10e40c982ee)) (q (w 0x3460bb836b02f2 0x31e06380190192 0x1a74064c0410141 0x322070c0c70572) (w 0x17c402040c98462 0x193411e40418816 0x1a4c03940fb8072 0x130c0b6802b0dbe))) (q (q (w 0x43604a836f07f2 0x78c07c884f0441 0x128c135827d0076 0x514143802b0526) (w 0x59409d814302da 0x43409c83d90986 0xe941d4841f012a 0x104309835501f6)) (q (w 0x3841a98039047a 0x32603280c70192 0x3862ce843f0ac9 0xe9407cc36f0e01) (w 0x1bb4210848d012a 0x3841a986130192 0x1941aa80c70082 0x142c21f84f88083)))) (q (q (q (w 0x1cc0e3807680cb 0xbe4039c08d0112 0x3e41ff82c100ca 0x184c0708095048a) (w 0x150c28e853a80ef 0x31e37f84d90a92 0x140c13a879709e9 0x1c340158697018e)) (q (w 0xdcc200807902fa 0x39c1f38141079e 0x6f438982150422 0x1b8c1b6842f00ee) (w 0x10940db8421074a 0xc641aa8353081a 0xcaa03bc041046a 0x215427e40c78172))) (q (q (w 0xb040b380c70a06 0x2c098807f05da 0xdcc1e1826b04f6 0x86c03c80dd027a) (w 0x8ec1b587170302 0x1b8c0de871306aa 0x1a9421083e106a6 0xc6420680770da6)) (q (w 0x404385407f8082 0x216c1c880470fde 0x38404a82450546 0xf84352807f0c26) (w 0xe941a980770da6 0x1b8c18c842106aa 0x1060098041081a 0x1de1a880f90cc5))))) (q (q (q (q (w 0x3840a9843f0471 0xcb403b848700ca 0x19630980e1012a 0x10841f1840d0705) (w 0xe941d4806480ef 0xd8401c833d00ee 0x4c1a9835506c6 0xa5a032c0a10082)) (q (w 0xe4301407784d6 0x6419d848d012e 0xc4c13940398816 0xe620580190072) (w 0xdcc1e7836307cd 0x1940bb86e30cc6 0x1fe02080130072 0xd9403f818106a1))) (q (q (w 0xe4032817708b6 0x13ea009c0130082 0xa642ca40398dfe 0x5a40ba404182b6) (w 0x15c0b0407f838a 0x1bb201bc11b006e 0xfa4146868b01a2 0x2561d485eb03d2)) (q (w 0x4f40a087ff0435 0x46c010815f012f 0x25c0ae4095812a 0xf7401e4095812a) (w 0x21d40af4097856a 0x32609980c782ba 0xf94158837d012d 0xf3c04bc3e70bd6)))) (q (q (q (w 0x167416381d281a3 0xb1c17c40e18b22 0x1b9207dc24501f3 0xc1403f410d866e) (w 0xb1c17c82f300de 0x43203fc15107da 0x9142ac84e90c7e 0xfb403f82750fee)) (q (w 0xb1c07e407f907e 0x16742708551066e 0x37203fc83f00fe 0x5443cf807f02ea) (w 0x65c04d407f87da 0x19fc00f80570016 0x5c430e8803012a 0x3ac073807f0056))) (q (q (w 0x1aba00fc3ed01da 0x142c27b82c7066e 0x7a03fc83f09a6 0x714009816906aa) (w 0xe7204dc369003f 0xc1411f86ed0e32 0x26c037878705f2 0xb1c07582ef0752)) (q (w 0x1c8427440fd8026 0xbbc07087f7048a 0xbe41aa80e1858e 0x1fc41f82c701fa) (w 0x134207ec0e70026 0x3f404484b30e42 0x3ac073807f058e 0x37203fc83f0026))))))) (q (q (q (q (q (q (w 0x7e03f8353003e 0x7c189809b01b9 0xa142a1401f80fe 0x56c020859504e2) (w 0x1fe3cf801e8083 0x24c25187530081 0x48c0a081370bd6 0x854108875b036e)) (q (w 0x3b4073802b00fe 0x4c1f6801f0fc2 0x5c404a404181d6 0x7e00f87e10082) (w 0x1bb2020c0530535 0x942e7407f8822 0x11bc13d40258882 0xf419f8436812b))) (q (q (w 0x83417c409b86aa 0x5b40ba40fd834a 0xf9c38783e3083e 0xac3ac85e0821b) (w 0x1f2c397816502da 0x10442b1810d0576 0x152c2b885fb0866 0x72c0b680028223)) (q (w 0x158c3e5872f04c2 0x6e40df81ec823f 0x20ec1c0812d897e 0x121c0b6802b0006) (w 0x1eb42b5823d04fe 0x14dc08f83e70e1e 0x15bc28685630852 0x17ec2198411086e)))) (q (q (q (w 0x15b2098c54b0ae2 0x434208866d0222 0x17ec2b884330262 0xc0c2b341118ac6) (w 0xc940d582c1058e 0x5fc1be826b0742 0x98409d81110ce2 0x9742ea872f04c6)) (q (w 0x158c098810d0f96 0xcb42b884330ade 0x17ec0da85fb086e 0x2540bf410d8ae2) (w 0x19b4397860f10a6 0x6d42b187cb0516 0x2562198411086e 0x254387837d10a5))) (q (q (w 0x4ec32e4095836a 0xf9c387856b06e2 0x10cc20381b50ade 0x17ec08680950ada) (w 0x6a43a040958ae2 0x4ec38281df05aa 0x19b42ea872f04c2 0x43404a87cb04ba)) (q (w 0x104421b81b50ac6 0x2562b885fb0866 0x152c41d812d1059 0x1d6c01580030ada) (w 0x9fc09d816d090e 0x1c3c3d6856b047a 0x25429b811f07ce 0x10cc21b856f0822))))) (q (q (q (q (w 0x17ec2148571036a 0x15b204ac50d0ac6 0x15bc0a681830f56 0x104420582bb0cda) (w 0x158c2fd8571080e 0x72c0638002821b 0x43421885d5084a 0x50c09e85630336)) (q (w 0x1ebc2b581fb0a96 0x4362fd80950ae2 0x15941be83310471 0x34c2b3835704aa) (w 0x10940e384bf09f2 0x158c218832d0baa 0x1ebc0fd854b0546 0x81426e85710ad2))) (q (q (w 0x43429b85fb012a 0x4043d0856c81a7 0x19b42b787ed029a 0x1044205841f0576) (w 0xe94086853701a6 0x7ec3d783e50ad6 0x158c04a813d0286 0x25439185710bf6)) (q (w 0x1c8c21940958bf6 0x7c42c940d38bf6 0x1f042cf410d86ae 0x16c41968371021a) (w 0x6b4143843709ca 0xdf42d9813b0286 0x101c208840b047a 0x1c3c3d685af01a6)))) (q (q (q (w 0x15f42fd857107ce 0x212a069c095088a 0xd042d8802b0eea 0xa842808657094e) (w 0xf0a086c29f0566 0x164c12281dd00ee 0x11142d7859f0546 0x7ec2f285f9021a)) (q (w 0xd2c3e5807f0822 0xa2c2fd8571046e 0x254222857d0baa 0x9ac192407781a6) (w 0xb1c24785b10786 0x1e4c20585b30276 0xabc39782630b26 0x11e42c9407f8afa))) (q (q (w 0x1044338866d0b62 0x1dc352843106fa 0x1ebc10287d30b5e 0x167c03f87cb0546) (w 0x11142be85fb0ae2 0x16c203bc0d3012a 0x5341d282450ee2 0x1ebc09e83e50b5e)) (q (w 0xaec33685930286 0x10dc21885b30822 0x15c403b832d0d4a 0x167c069857d0bf6) (w 0xb1203bc095088a 0xa642d780150716 0x404358805d0082 0xa8c28985ad02b2)))))) (q (q (w 0x1f2c01582570096 0x101c0b2814302da 0x164c253840b0b66 0xaec3d985010cda) (w 0x34c2b885fb0822 0x5604a84450afa 0x1f2c36386570329 0x140402580150e5e)) (w 0xaec33684a70b26 0x34c151857d0822 0x25422285710bf6 0x2b))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15033811097),(8,133605495595214),(9,16711950450),(10,134706013929664),(11,396364601266618375),(12,16376553667),(13,102816082608267),(15,136904298733729),(17,127008760782983),(18,133053859905633),(19,1044962122311057582),(20,102815478431790),(21,1425454),(22,16980123678),(27,69520835506151446830776454),(28,878249759851601970),(30,1062978719843991756),(34,1139523416203935892),(42,102816082436235),(45,138553499009082),(48,139103993348302),(50,1135044010396090482),(51,16980345009),(53,1139547061072363626),(55,117659959230487),(57,76171513979063184482623511),(58,133605830647955),(59,129757406216384),(60,1099011914909302966),(62,75263491412736369298186390),(65,626471715551034407628729352348),(71,9298122867041077305433),(72,9335169527058145960118),(73,8707795544681603104920),(74,129757406036032),(75,9187568549575324868784),(77,9335115480016877265084),(80,16913031360),(82,113812138492049),(83,7933050312382290796692),(84,16980525249),(85,106115422896282),(86,247617025176164643819313709072),(93,563008782595481629),(94,12550643851),(95,129207784554700),(97,1121512869408030913),(99,1035927981665935530),(100,1058472368484516015),(101,842261101785858196),(102,544757697290689817830759743628),(104,1121529363894640816),(105,129757406167232),(106,1135009369000501275),(107,16913465536),(108,8965991420966902775942),(110,117660227911766),(111,136905037242539),(112,623991300635220682864666927135),(114,1121514516997619865),(116,1040455773166362759),(122,282282671486233001853951795231),(123,2170465435547780508135207559380998),(124,63227757641750),(125,517970587835555862),(126,69823804402924402805981206),(127,12953297041),(129,126456924520550),(130,9298212957725321977899),(133,194621209362531),(137,138553499172942),(140,1053965471932219467),(142,481935742965604381),(154,10470252679),(156,136903426326673),(183,869298093920854161),(185,102816082436238),(186,8929260061856649109678),(188,15570837664),(191,15772238001),(192,12953321629),(204,8634004073577928196122),(207,517946396499173414),(208,517967839056322615),(211,56826413437437686773571754),(215,15570804912),(216,71335294254831445201444934),(217,129758144512189),(230,1116998273120755879),(240,1053948423999258730),(242,12550815898),(244,15571148995),(247,1139543759584690290),(257,7084400972808057208860),(259,1008923428546789520),(261,623991300635202673414027010079),(263,1139533864047706288),(271,5302149134),(273,14361845782),(274,481917599077490719),(281,8486322008206566809616),(283,123160135016604),(284,70729244699792235894931487),(292,139103993143472),(294,12027736550504451858438),(298,601705660214190348888006197307),(300,3800281511003024515097),(303,127008761258150),(306,9150639005139001606187),(307,139102113890449),(308,138554908754137),(311,106115221364881),(316,1134992876326314011),(320,200119438647377),(323,129207784546474),(328,138555109621818),(341,517972787932618802),(342,941308952808382478),(347,106115489947808),(349,116562259886225),(357,9187537022178238865602),(358,282280555275775397087943393298),(359,1121529913046393045),(361,5111736737223424314317511305388057),(365,106114617442461),(368,106115221545117),(370,9298276039463033086162),(371,569517103203547606995585089600),(384,481939041500487727),(400,138550948143162),(403,136354475917390),(407,138544975421470),(414,1013431425616593053),(416,11745443982),(423,139101241475229),(428,8486466157489234174016),(430,139103993299132),(431,9150639026029722034219),(441,15705358563),(442,128108137857054),(445,1121529913381945557),(446,16242229475),(447,16242262243),(451,9187523502581048852632),(459,8597223194668955984042),(463,133603750527158),(467,9298212968720438624282),(476,124801818386474),(478,70729761343769473827946527),(482,133606435250378),(484,247614305056154502556540813318),(489,129206375235754),(501,16913465559),(504,851243555451494426),(505,8634004070284359598138),(506,139103993200816),(521,1139547061408858300),(529,8634085146068742012987),(535,139104933011676),(547,1819522427232452672),(548,14351864145614343323654),(549,517946946456313898),(550,3187043),(553,1040445875414237359),(554,3187015),(555,14647165200672710262850),(559,15839592623),(562,14942313105852063088706),(564,1053922586415644778),(565,657604719695413264),(568,8634085085595333943322),(569,15772434619),(571,106114617417881),(580,117660630597718),(587,562982392370028573),(604,124801549918246),(619,78618235846694),(654,563008782595252253),(655,11745411214),(658,1058470171071824010),(661,914334090999971996),(663,58830046748698),(696,16644833472),(704,8523269561548874842287),(746,121510599205058),(747,216198623455862801),(748,3800470679781707800623),(749,15839617219),(750,463901001410535466),(751,1094478076094898346),(754,16980541611),(755,725165861937872960),(757,136905037242544),(762,16980254750),(764,123158188736570),(765,16913268928),(768,12953518240),(769,1139534415615557826),(770,139102986444960),(771,1040432131049119787),(773,7181475914),(776,14315123807345938333762),(779,1139547611231649980),(780,106115422945458),(781,103366643826827),(782,106115490054319),(783,139103321989273),(784,16912424990),(786,15772131403),(787,1135044010932404326),(788,63228093325338),(792,16913465568),(793,16644833310),(794,136354475720758),(796,16980123808),(797,123708011643033),(798,9298280542513307295960),(799,1089997560506671187),(800,15503745190),(804,136354878718054),(805,481930245407465503),(807,136355281420464),(810,138553498763357),(811,15772238013),(812,517946946456313882),(815,481917598876090382),(818,252231818252902425),(820,98410049232918),(824,139103993348266),(826,139102985822269),(829,252231819058208793),(830,517946396499173398),(831,12685009038),(834,129757875929289),(836,129757473267888),(839,9298280542513307254996),(840,355810761995796497),(841,468430992672481327),(842,522480784532529207),(844,133605831123122),(846,123709286916290),(847,4243233079294843084879),(848,1094477526070509718),(851,9150454358654328373400),(852,136355281420463),(853,8154384215269987958920),(854,1094498968359362743),(858,136904701509808),(861,481935742965375005),(862,16711999696),(864,58830449401898),(865,1044954424790237360),(867,8265082710607321956496),(868,436892599530430478),(870,1139540461117472944),(871,463919145969901590),(874,9298280542512569057464),(879,1035929081647349934),(880,396364600662286361),(882,50583038287903),(883,517970587902730319),(884,544983389170819097),(886,136905574113496),(889,9298276039463033012434),(890,544998782669152281),(892,8966135548799832473746),(893,15839396011),(894,360331405596811281),(895,391843957598208031),(899,73450951463264434129584322),(900,15906332826),(902,7158183480145401471146),(903,136905037242576),(906,116560246309013),(907,12953542816),(909,297137347420983308888509530152),(910,136902151168160),(911,15772483760),(912,68724979916829),(913,16980246717),(914,139104060408016),(915,3837386685927263756335),(916,127008761372873),(917,106115489857681),(918,1121523315976626377),(919,15839338672),(921,1139544311555875029),(923,15570698411),(925,481938491744444445),(926,16980345019),(929,58829241442318),(930,1121502422705299632),(931,139103321948317),(932,1121515618656944322),(933,1121515617918664857),(935,8523413684433464967302),(936,1135044011537137865),(938,139103993299146),(939,1121523865061171353),(941,1089974476467519658),(943,1094503917571121322),(945,16980541660),(946,990889235539271828),(948,16980541628),(950,106115422945456),(956,15772287121),(959,15772434634),(960,13960224928),(962,16980344989),(965,517962341497954329),(970,3800421136337515831313),(973,136904701657286),(975,12953542840),(977,8486511180284925698087),(978,136904701657254),(982,136905037054153),(983,16711999677),(986,15772434602),(987,1099011915513610422),(989,873801694353686703),(990,1135043461848514738),(991,1116996623719071919),(992,63779392733271),(993,8523413693231168536719),(994,8486466149785069477952),(996,139104865796271),(997,9335115465721481019580),(998,1044958822836748464),(999,1008908581582118970),(1000,247614305056168015007240699910),(1003,130307631538351),(1011,1135035757279961163),(1013,139101174431919),(1016,9298086833846011830353),(1017,114912791191690),(1019,9298194954321929101383),(1020,136905574113464),(1021,63227757674522),(1023,129757473013921),(1024,85772310077578),(1025,106115422945455),(1026,9187577545228230860983),(1033,1116978477884440669),(1036,544998782669103126),(1044,1135044011537268920),(1045,1121523315976356014),(1047,16980123832),(1048,70727916101855220691492895),(1049,486447588930183215),(1050,1008919573410086987),(1052,481935742965604383),(1055,16980582593),(1056,8634004068080235757582),(1057,8633913996085943459883),(1058,123157785550906),(1059,10469466139),(1060,9150620988537844391975),(1062,355825057190502431),(1067,138555110088899),(1069,463918595744325646),(1074,129757473013905),(1076,71334297995519290030301324),(1081,869291496851112078),(1083,995398333932773533),(1084,1139531664621789362),(1089,16980246704)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1640060,get4 s1640060 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1640060 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x164c1be867108e1 0x1dc05a835704aa 0xcb42ea85f909ca 0x17940fd87af040a) (w 0x34c00a84330862 0x15c404a84450afa 0x14c01440158bf6 0xf5c2fd4029808e)) (q (w 0x60c37f4015802a 0x8fc1ce87c48083 0x2e4059820280bb 0x541b3888280ef) (w 0x1fc1ef872480ff 0x1fe00a836706c2 0x1941d482c705cd 0xd4c2b3807f01ae))) (q (q (w 0x1fe00a830506aa 0xb1c0cc86250655 0x1c8c34e840f0ade 0x158c21b843100ee) (w 0xd541a9856709f2 0x8e203bc429002a 0x13e41aa85650362 0xeac2b58359002a)) (q (w 0xcb41a18603067e 0x541aa835300ee 0x2561eb83a50ac6 0xd642b380f900c9) (w 0xd5404a80d70752 0x1052069c01506a6 0x12fc21285e700fa 0x34c042808900e6)))) (q (q (q (w 0xd4c2b384f906b6 0x35c03283ed00fe 0x137203fc015012a 0x194163807f0e42) (w 0x13e404a857301ae 0x1fe00a83530ace 0x35c03283370c51 0x541a985670ae6)) (q (w 0xf8c1b18076812b 0xbe203bc07f002a 0x15bc1bf82c700ba 0xd542b283530ace) (w 0x1da02ec07f002a 0x137404a807787ae 0xf941b58764812b 0x18f417583cf07c6))) (q (q (w 0x17416584210d1e 0x1941f6882900e6 0x158c04a807701ae 0x541a9856709f2) (w 0x4ec1f2405d80fe 0x1fc0fc870903c6 0x137405c854b015e 0x17627c805d0166)) (q (w 0x5203bc2710ff5 0xf2203fc2050e8e 0xcd40ed832b0256 0xa7429782470482) (w 0x25613880b30096 0xb1c1b783ff0b9d 0x34e19583b70582 0x14bc135817f0b95))))) (q (q (q (q (w 0x5b40158053053a 0x1cbc34285c5048a 0x10dc196860306c6 0xd4c2d4858b07ae) (w 0xd54221859b0a12 0x4361b1872281f3 0x103c1b787c10b9d 0x4342188407007a)) (q (w 0xad41a985a906aa 0x4362c587230d3a 0x43414c82710b95 0xa8c15e84af0096) (w 0xd542cd85090e46 0x10b413880d28223 0x3e408883c700d6 0x16a4284859b0166))) (q (q (w 0x110c1aa835309de 0x160c04a846a81a7 0x143c2bf85750a9e 0x1224004800d001e) (w 0x10c4208823d0bea 0xaf415a82b9012e 0x1c8c0fd814306c6 0x4c1f6835506a6)) (q (w 0x5402e807f01a6 0x125204ac14b03ce 0xa8c15e84e90f2a 0x138427187230f5e) (w 0xd541a9809509a6 0x5402e807f01a6 0x40c34f8468812b 0x3c2bc85750136)))) (q (q (q (w 0xdf41d28009001a 0x1eb438783e30c06 0xd541a9843706c6 0x4c04a83d707da) (w 0x1fc02e801501a6 0xea416586ec801f 0xc14039842480ff 0x171c07086e705f2)) (q (w 0x142c1aa859d00fe 0x35c03282c70142 0x5400783530b56 0x1dfa03fc05d087e) (w 0x1fc20383ef06de 0xcac13582710b9a 0x19416383550b3a 0x3c1a985ab01ae))) (q (q (w 0x1fe02e843f002a 0x38c03e869d06d9 0x214039808909a2 0xcf41a985ab0a16) (w 0x35c03283ed0ea2 0x3c050805d087e 0x189c1ce4073802a 0x8fc12287f706de)) (q (w 0x167403982f907de 0x35c03282c706aa 0x5400783530b56 0x9a403f805d087e) (w 0x35c03283ed080e 0x134203ec015001e 0x216182831f0f16 0x1cc04ac7f705f1)))))) (q (q (q (q (q (w 0x1fc03e80850dda 0x194163850b06aa 0x3c1a985ab01ae 0x1f602e843f002a) (w 0xb1c1aa86ed0129 0x25203fc3530b56 0xdac0654095887e 0x105417580950d7a)) (q (w 0xfb41aa807300fe 0x16ac06b8065058e 0x2cc27880af06a6 0x142c03e80b90ac2) (w 0x3c02e843f002a 0x16ac06b8065010a 0x17421f800f0a16 0xd02007c01506a6))) (q (q (w 0xcaa00ac16d0e6e 0xea40f4405d8166 0xbd43e8829880cb 0x12c37e82470482) (w 0x1f6025829880e7 0x1f2a03fc5db0b05 0xf2042c3cb0bb6 0x1eea01ec3bf0506)) (q (w 0x7cc386409582da 0xf841cb409782e2 0x2863e783bc8137 0x37a04bc12f012d) (w 0x252057c1df0282 0x3ac00140cb8f5e 0xcec1d587cc81a7 0x7c38b40d78c06)))) (q (q (q (w 0x10f42d4859f01bf 0x73a070c00f0876 0x25438b882f01a6 0x20fc06e81f70af2) (w 0x3842d540d3801e 0x1422069c0dd01a6 0x1dc2a140dd8c42 0x141a070c5450a76)) (q (w 0x1de27e850500ee 0x1b02071c83f0a91 0x1134224810b0252 0x40e300800e81f3) (w 0x312088c3790a49 0x272062c07b05b2 0x1ec06282d700b2 0x173419b84ea80b3))) (q (q (w 0x3c054863080f7 0x3161eb864e813b 0x5ac09781f3034d 0x4c2e7411f9006) (w 0x92404241298876 0xf2c03f408587ea 0x23c10585aa80ff 0x23e14a85b70a16)) (q (w 0x3a095c32f0a01 0x62c054412d8f3e 0x1e7c0e286308263 0x51630c81318262) (w 0x40426b414d838a 0x4d401786a10d56 0x8dc1a5880101de 0x104c21b840f10ee))))) (q (q (q (q (w 0x504091861b0866 0x2ac15b81c30276 0x51409881f303be 0xac0a68631029a) (w 0xd5c008402f823e 0x5ac100820e8023 0x2ae31884410b16 0x19fc0a582a107cd)) (q (w 0x173208fc16b0e8a 0xa6432b81db076a 0x17c36380b1071e 0x142c2e383a50546) (w 0xf941f3856109e2 0x47c089843d0e5e 0x5740238101021e 0x79c09e814b0cfe))) (q (q (w 0x1d143f582e1043a 0x5ac01780ab038a 0x216c072859e8157 0xa8402f859301de) (w 0x5f41f380470546 0x139428085af092e 0x16040a5867f0b6e 0x1d143f582e1043a)) (q (w 0x15542be816b038a 0x1da202fc02f0156 0x8041a783d70106 0x17c041c631013a) (w 0x17e0b580ab0afa 0x1b7c0be84970a01 0x16dc0ff87af09ca 0x15540bb882f042e)))) (q (q (q (w 0x2760e2805f005e 0x16742068805011d 0x3bc04981750272 0x163c0ff814b0f5e) (w 0xc0bb882f042e 0x17c04e8103087a 0x20a017c1c5005e 0x15f4017805f82ee)) (q (w 0x11042c5805e8107 0x2112017c02f0106 0x44a041c26506be 0x142a047c327107e) (w 0xc6c0e54093887a 0x4e4206837b0ff2 0xac0b9849a813b 0x2ae02380530096))) (q (q (w 0x12ba058c1290ba1 0x166a072c4a70882 0xdac38e80ef8876 0x47e01783550b3a) (w 0xf9c0a5874501dd 0xbc1aa859d023e 0xf5c06b8436823f 0x47c41f8201018a)) (q (w 0x5dc01783550aea 0x134437a85aa81af 0x94007411f8ba6 0x4a6017800e804b) (w 0x3a00fc01f001d 0x194065408f811e 0x196032809c8197 0x162048c1fb0121))))))) (q (q (q (q (q (q (w 0x17c007405981b6 0x2760fd843480bf 0x10ec26882d30b55 0xb406e40db81d6) (w 0x13bc28e85ca805b 0xf3c06d81318ba6 0x39c06b82950fae 0x5c41f38353005a)) (q (w 0x158209ac02f06d6 0x173405888330bbe 0x52c098843b023e 0xf9c1e38141079e) (w 0xdac09a802b02ee 0x39c07580d706a6 0x1b92098c02d005e 0x16a4409855f058e))) (q (q (w 0x119209ac11f0876 0x12ba09cc3350666 0xeda0a2c4b10876 0x11ec242810b0502) (w 0x1f4152805908ca 0x1d0c19a860b015a 0x2cc10f82710d76 0x2b60fb85de80b3)) (q (w 0x494015817708a5 0xc409180ad0ab6 0x1cc15283c9007e 0x12ac2e485c10fa2) (w 0x91c02c85150b72 0x1b841618241048a 0x35c18680890dd2 0x181a02cc0b30852)))) (q (q (q (w 0x3e4018802b02ee 0xf2430884c9007e 0xa9c12282470592 0xa7419583350666) (w 0x124c13886bb00fa 0x16425b84cb098e 0xc606b80b3043e 0x154c3e482250055)) (q (w 0x9341c483730d5a 0xb3422a800100d2 0xccc15382c10c22 0x1f414e832b066a) (w 0x169c2d282710d76 0x87c01884a50b42 0x4c41b5835b0166 0xbc01680eb01da))) (q (q (w 0xce4297400181ae 0xf2422b80b708ea 0x1cc00b8241054a 0x22413882c30dc2) (w 0x12cc27586e9061a 0x135427384e3092a 0xd6c06b800109be 0xbc07680e701d6)) (q (w 0x60988429005a 0xa6413583650ea9 0x5e098802f01ae 0xf2c1098365086d) (w 0x4c401782a307ea 0xbc1a98001002e 0xfb405481308003 0xa9c09c40018002))))) (q (q (q (q (w 0x2cc138852f00fa 0xd940868436802f 0x111c00b806b0b96 0x16242de84ef095e) (w 0xd6c06b82090002 0xb401780ed01ce 0x312000c1310852 0x12640b88161021e)) (q (w 0x402380530096 0x35c076802d0262 0x5ac4394001805e 0x5240a58868802f) (w 0x5ec395821d0386 0xb6000802f057a 0xc6278811d0b99 0x10ec27780bb0b95))) (q (q (w 0x1efc10d40318062 0x37201fc00102ee 0x10ec2774047826a 0xc2025c0b504f2) (w 0x2c413583c500f6 0x374023807d01ea 0x193c1c481450522 0xa8c01f802b06a6)) (q (w 0x86c0e1814b0f02 0x18e438b81770c02 0xbc06b819b0302 0x1f2000c02d0002) (w 0x2016c295106a 0x52c3ff40318e3a 0xc40bb80010e8a 0xbe0078001805e)))) (q (q (q (w 0x164c280802d094d 0xaec02b402d8b62 0xfe1a981288063 0x1954211843d074d) (w 0x1954023c3f30172 0x13dc423852e80b3 0x195402c84fd0a0a 0x24c217863280b3)) (q (w 0x1a61a985010022 0xa1c1e6803d0df5 0x1ce049850080d7 0x1ccc1a982cf0c61) (w 0xd5c023806880f7 0x4439e404786a6 0x1074181406987d6 0x89c0f480190113))) (q (q (w 0x2241ff40938456 0xbec1fd84248113 0x1d3c04b81cb0112 0x62c04c8093073a) (w 0x25c1c340a9831e 0x2a417e83a9004e 0x62c04c80690126 0x32c0014027831e)) (q (w 0x1eea034c353004e 0x1bcc0fd8437028e 0x1c5407881cd014e 0x2f400d8055012e) (w 0xc03d8011001a 0x1cf442b400d86a6 0x9c008800d01b2 0x1db42b4400d80d2)))))) (q (q (q (q (q (w 0x5640db81bb02ca 0x13140298087033a 0x6e28085930a7e 0x404043817d0349) (w 0x10c03140278746 0x1cec24d84d90087 0x21042a182a30552 0x56c0b281230222)) (q (w 0x14ec055853b02b2 0x4040c58357004e 0x10c24940278746 0xa6436484b30546) (w 0x44426582710e76 0x5640ad81650246 0x1401384c100a6 0x40400d801d0046))) (q (q (w 0xc01582510746 0x5f40c5800d01d2 0xe741ba835706a6 0xe241a9800d04a2) (w 0x101417f879a800b 0x6e0fd8878801b 0x100400d800d082d 0x1603d8011000a)) (q (w 0x341a9822b00bd 0x4a40c8400d880a 0xd4c002800d05a2 0x8e044839c803b) (w 0x57401588310141 0x79c09e81430bea 0xf6c21b806b0e46 0x97c11e817d008a)))) (q (q (q (w 0x441a98357073e 0x1be4036807500f6 0x740068005005e 0x1c8c018867e804f) (w 0x8f41ea8437022a 0x441ab80270e52 0x2c003839f00f6 0x1400e802f0df2)) (q (w 0xe641ec845e804f 0x8f401187a5022a 0x1c401386f30e5a 0xbc1cf86f9000e) (w 0x1ec002800d003a 0xd5c03580be800b 0x7601a80c0801b 0x341a9835700b1))) (q (q (w 0x9e33f80948047 0x5420f861d001d 0x19fc0138079082e 0x45c08d80090042) (w 0x2601f800500f6 0x85a00ac0750039 0x7240b5815d027a 0x354297401d8006)) (q (w 0x10f4047850b0b9a 0xe7c06182a3005a 0x8c07f8357001a 0x1ec01f8079082e) (w 0x964268402186a6 0x6dc21e85c70a92 0x5dc1518217005a 0x14010812b0186))))) (q (q (q (q (w 0xd5c00681ff073e 0x105c00e802301fe 0x2403d803f00f2 0x1c066402186a6) (w 0x57401b8015027e 0x84015851f02d6 0xd5c00e80ff03fe 0x24002801106a6)) (q (w 0x1ec01f8079082e 0x2c02b40158046 0x540074007800e 0x1f9c21e81188017) (w 0xa414c4015811e 0xfa420f8018803b 0x1cc00e82a30186 0x18c40bb879f002a))) (q (q (w 0xd4c1ab800f011e 0x2c004800d00f6 0x102c03380c48013 0x24002801100f2) (w 0x44004873d005e 0x20407980ce800b 0xfe404e83ea8013 0x252005c011000a)) (q (w 0x22006c005045a 0xa0c144852b0ef2 0x10943a4830f07a6 0x1fca004c3530396) (w 0x53c1f383c30066 0xd5c0048177079e 0x78c0c5818f045a 0x341a980030016)))) (q (q (q (w 0x26008800507f2 0xc3c0e581770d85 0xdcc37687f90752 0x2c00680030012) (w 0xfe40c5822d06a6 0x17ac3184009800a 0x4dc0a0813b06e6 0xfe404e83530012)) (q (w 0x3a004c011000a 0x26004800b83e6 0x195c01d87f307cd 0x4dc0ef81430296) (w 0x3600481e506ae 0xc09d86c3070d 0x19406581df040e 0xd5c3d783a90d7a))) (q (q (w 0xdcc004822d06a6 0x2ba00cc005001a 0xdcc004801903e6 0xd4c3188005001a) (w 0x2600880090036 0x22006c2a30d79 0x11c004c3530252 0x12c200cc3530caa)) (q (w 0x5421e87f100fa 0x7fc0b78073011e 0x561a983570032 0x73a00cc3790191) (w 0x11dc170802d001a 0x3600081ff02de 0x155400686550845 0x5ac00c8373002a)))))))) (q (q (q (q (q (q (q (w 0x4002835306ae 0xc042d8400d8012 0x44a00ac5930aaa 0x173200cc1270d82) (w 0x541908019087a 0x1a4c2a4401586de 0x1e8c1c740198b8e 0xe9400c843d0b5e)) (q (w 0x41e7817707ca 0xac00a837906a6 0xdbc1a98357001a 0xc0a004c009000a) (w 0x73c051824f013e 0x103c1b98217047a 0xf441ed814707ee 0x181421b84350c2e))) (q (q (w 0x4400080090402 0x160078005045a 0x34a004c74b0ead 0x34a006c4890002) (w 0x3ac302401186a6 0x2cc42384da802b 0xd9431c800e8033 0x187c03780fc8037)) (q (w 0xd4c00682c70002 0xdbc0d0401d8306 0x141c1a9800d003a 0x7600084f509ee) (w 0x741be806100ed 0x3c1a9800d06aa 0x1a9a00ec4f7108e 0x10dc00ac015028e)))) (q (q (q (w 0x743b1840b0402 0x7600780010036 0x6c21b80010029 0x3c100800f0816) (w 0x166a00ac01b0ec6 0x130441f80410382 0xd542a885990a76 0x3c0008353001a)) (q (w 0x3a010c015003a 0xaac00640238c3e 0x192a013c18306a6 0x1441e440298c7e) (w 0x17419a830b009e 0x9c441c82f7053a 0x13342dd851709da 0x5400e8245004e))) (q (q (w 0x3c000806f001a 0x9e011802106a6 0x147c01582711099 0xa43e183a3047e) (w 0x740068355004e 0xdfc011802106a6 0x9142e04027802a 0x60c16380fd05f2)) (q (w 0x1bc00680270b92 0x841a9800f0002 0x38400a837f0046 0x41a9800d06aa) (w 0x5400e8019001e 0xcac1358754804f 0x1a52014c545058e 0xd72016c6590cea))))) (q (q (q (q (w 0x3c00d80270402 0x9c43aa855a804f 0x136c163805d04d6 0x6c013802f8aba) (w 0xd4c00a801d001a 0xba013c0230042 0x3400a801d0036 0x86011802106a6)) (q (w 0x13340d181c103dd 0x7400c801b005a 0x4037800d002a 0x4040118353001e) (w 0x382010c021004e 0x6400a80210052 0xd540078001003a 0x361a9800d0036))) (q (q (w 0x1cf4006801b0f09 0x4241c9400d8036 0xa3435a40158496 0xdc42ac40198bd6) (w 0x10f40f0401b8ab6 0x31a00ec00f0882 0x3405840218f5e 0x1c6a011c0250b66)) (q (w 0x96090825b0836 0x1344220883f099d 0x7dc3dd4027887a 0x77c0be80388053) (w 0x429c81b7025e 0x406982170052 0x1312014c17103ee 0xa40014027804e)))) (q (q (q (w 0x20fc0e74029801a 0xa60008029105e 0x18ea016c83f0105 0x742d8800f0392) (w 0x165c03780fa805f 0x41a9835501a6 0x170400e85b1001e 0xfb41bf802f1056)) (q (w 0x3c00081510026 0x412017c01d0b62 0xbc132843b001a 0xc600e85b102a2) (w 0xce00e800d0b61 0x173421d80df0b95 0x16c400780310066 0x10f40824031803a))) (q (q (w 0x544007802d0aaa 0x162a016c031024e 0x77a019c58f0876 0x3bc2ce40358cd2) (w 0xe638b800e806f 0x6fc0c2801501ed 0x22c0d181a50372 0x41c093854d0aae)) (q (w 0xdb402682ac802b 0xd5436a849d0aa2 0x12f40e4831f04de 0x4c1f6800f002a) (w 0x4409385590522 0xfb41bf882b0036 0xe442182910026 0x5440078001001a)))))) (q (q (q (q (q (w 0xb2008c031024e 0xa42008c0110072 0x49c016801f001a 0x171a00ac0110062) (w 0x131200dc5af087a 0x10ec26740398006 0x3c31880eb09a2 0xfe21e84a68077)) (q (w 0xd2020c12d0029 0x3c02081b70422 0x560088123002a 0x152201ac03f0961) (w 0x7c2a3843b001a 0x38a01fc00f0002 0xfc29f8635087a 0x134201fc00f0002))) (q (q (w 0x10f401c40038006 0x143ad40038006 0xd4c00181f70073 0x5404680d3010e) (w 0x5440918011007e 0x12f2001c00f0002 0x21c001802d01d6 0x4401f800f002a)) (q (w 0xe2001c031024e 0x3c01481f70002 0x4400f84f701ba 0xc0918031024e) (w 0x4400186328023 0x9e013800e802b 0xc00a883f00e5 0x16c2001c011001e)))) (q (q (q (w 0x10f42a44011803a 0x5600780010a7e 0x55a00ec177001d 0x10ec2a3402982ca) (w 0x175c0a2402d8a92 0xee2018c01f01ba 0x2440c94039878e 0x18ca01fc00f0002)) (q (w 0xfc00280d30dfe 0x5f4000883f0c6a 0x740078217036e 0x19ec0164005801a) (w 0x3c00080dd0076 0x19ec00a403f803e 0x18c40e4802700e6 0x86c10b81b7007e))) (q (q (w 0x1400e817d001e 0xfb40f98192800b 0x1400780010026 0x7cc0eb8290807f) (w 0x79c0be8003001e 0xb201fc03f000a 0xfa016c00f0002 0x804007403f801a)) (q (w 0x292021c0050083 0x124089803502f6 0xd6007807300a6 0x11601f80050086) (w 0x197c08387af0035 0x12023c0150c62 0x11c02d404d8016 0x140228043009a))))) (q (q (q (q (w 0x9a002c03f0022 0x85c0db81c90cca 0x18c400a810700e6 0x5942ee403f801e) (w 0xfe00a8003007e 0x20ac0bb803907c9 0xe600780010752 0xfc083803502b5)) (q (w 0x4431880390036 0xd600a81510006 0xb422587bd0045 0xe241b980050006) (w 0x2ec344853a800b 0x15240ff814b09b2 0x14009802f0896 0x79c01a80030002))) (q (q (w 0x1a7c2a84005801e 0xd4c1d280d306aa 0x156c0078001035e 0xd400282910026) (w 0x1712002c00f03e6 0x1502017c5c70876 0xdfc41585590896 0x3c000801307da)) (q (w 0x1400581e70006 0x76a002c151006a 0x140ff82910096 0x79c001800f0016) (w 0x3ac00f81ce800b 0x3c000821b042e 0x140a002c005006a 0xc00281650bae)))) (q (q (q (w 0x4c1f6837f1056 0x5440078001006a 0xfb41bf882b0466 0x54400080350026) (w 0x2e007800502f6 0x2c08385d709e9 0x140bd81650466 0xfb41bf882b0006)) (q (w 0x3c00080350026 0x140b2815502a2 0x594348400b8006 0x140bd81450006) (w 0xda002c00b001e 0xd4005800506aa 0x17a005c00d000b 0x40408386490c82))) (q (q (w 0xc072804902b6 0x20fc31980010c6a 0xd6005800f000a 0x1401a817b04cd) (w 0x2e005808f001e 0xd62be84410b15 0xeea01cc0530c65 0x44005800304e2)) (q (w 0xe400180288023 0x3c002883f0016 0x10400883c70d9a 0x3c002883f006a) (w 0x85c07581ce8007 0x2e00780010436 0xe002800d0005 0x3c001817701a1))))))) (q (q (q (q (q (w 0x157a002c01307da 0xdbc29588190342 0x1d7c14383c30046 0x59410980310246) (w 0xb400183cd07ce 0xdac07380ed0076 0x3c000835301a6 0xde405f4011801a)) (q (w 0x1c8427740138006 0xa6163811f1032 0x461aa80110025 0x212436780250345) (w 0x1c8419482c304da 0x16f427788130166 0xb400780010ba6 0xbc39380db005e))) (q (q (w 0x88c01480230022 0x1bc069803b01ce 0xb4007800106a6 0x3406e8355006e) (w 0x73c0814011800a 0x44012c00f0002 0x1fc0194011800a 0xd9c3c040298766)) (q (w 0xc6007801101d6 0x8c0d087170521 0xad401e801306de 0xd4c069803106da) (w 0x3ac016800106aa 0x340018011001e 0x3c07587168027 0x8c1f8800a8063)))) (q (q (q (w 0xac419e87070096 0x4c0bb83e70e5e 0xa44001802d0052 0x34008800f0062) (w 0xdb2009c003079e 0xa8c1b7802305ca 0x176416082c7060a 0x14c17c82f710b6)) (q (w 0xdc06e8245011a 0xd54069802d005e 0x40098353001a 0x14007801101d6) (w 0x15f421e858e800b 0xdf40d982168023 0x8f42068177079e 0xc1d783a9083e))) (q (q (w 0x3c002883f0022 0x3c0bb871e8027 0x4e00180130053 0x107c1418657042d) (w 0x3c0bb80290186 0x4400180130476 0x4e002800f107e 0xc10b813d0f69)) (q (w 0xe9425c800f02ee 0x17ac00d81070052 0x5400183cf02ee 0xbe002800f107e) (w 0x1edc02d819f0045 0xbc0db84b908e6 0x17ac1d2801b020e 0x4c0bb83cf0052))))) (q (q (q (q (w 0x3c000883f002a 0x212009c0050006 0x18c4007804102ee 0xe00280130006) (w 0xac0b880350d99 0x341eb800f0006 0x16020800f107e 0x5c4318814b0015)) (q (w 0x3c001802b000a 0xac0b887ff0017 0x14318800f0006 0x1a64011400d804a) (w 0x1c0ec81910306 0x211c04d82b10d3a 0x1aa400b878110ca 0x2c16d813d02f2))) (q (q (w 0x1c5c10d829103ce 0x18c4000800d01d6 0x3c0b8802d0066 0x1e001802b000a) (w 0x4005c0210435 0xac00e8007001e 0x7c039400d8006 0x360038005001a)) (q (w 0xac0b88001018d 0x85a009c00f0006 0x21c0d181b70f5e 0xea400c8009004e) (w 0x40400680070026 0xc015817102ba 0x140088015001e 0x2400f800a8013)))) (q (q (q (w 0xc015800102e2 0x86a004c007001e 0x3c0b88009027a 0x1e2005c0030056) (w 0xf9420f812f0002 0x17ac1b9813d0c3a 0x1c00781710282 0x24001802b0266)) (q (w 0x4bc33e805a8003 0x7240138087036e 0xac004813d0c3a 0x7c00a800f0006) (w 0xe00280070016 0x1cc00180010045 0x1c005801f000a 0x0))) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h45 h64 h79 h84 h86 h90 h95 h109 h119 h120 h123 h125 h128 h143
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u61 := (R u64 (R u63 Z3232 63) 64)
  have u59 := (R u64 (R u63 Z3233 63) 64)
  have u55 := (R u64 (R u63 Z3234 63) 64)
  have u47 := (R u64 (R u63 Z3235 63) 64)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u2 := Z3893
  have u66 := Z3894
  have u131 := (R Z3343 u209 209)
  have u133 := (R Z3363 u207 207)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s1640060 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u86 Z1541 86),(R (R Z2960 u123 123) u125 125),(R u1 Z9 1)⟩,⟨(R (R Z509 u66 66) u90 90),(R u34 Z1917 34),Z3799,(R (R Z509 u66 66) u90 90)⟩,⟨Z917,(R u111 Z2209 111),(R Z3972 u79 79),Z917⟩,⟨Z1247,(R u34 (R u18 Z2551 18) 34),Z4092,Z1247⟩⟩,⟨⟨(R u65 Z126 65),(R u34 (R u1 Z1666 1) 34),(R (R Z3118 u123 123) u128 128),(R u65 Z126 65)⟩,⟨Z598,(R u111 Z1993 111),Z3905,Z598⟩,⟨(R u18 Z985 18),Z2269,Z4019,(R u18 Z985 18)⟩,⟨(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R Z2645 u119 119) u123 123),Z4116,(R (R (R Z1364 u31 31) u59 59) u155 155)⟩⟩,⟨⟨(R (R Z272 u2 2) u22 22),Z1751,(R u64 (R u63 Z3270 63) 64),(R (R Z272 u2 2) u22 22)⟩,⟨(R (R Z670 u79 79) u109 109),Z2064,Z3928,(R (R Z670 u79 79) u109 109)⟩,⟨(R u86 (R u82 Z1109 82) 86),Z2370,Z4044,(R u86 (R u82 Z1109 82) 86)⟩,⟨Z1404,(R (R Z2748 u119 119) u125 125),Z4153,Z1404⟩⟩,⟨⟨Z396,(R u98 Z1836 98),Z3604,Z396⟩,⟨Z815,(R u98 Z2151 98),Z3949,Z815⟩,⟨(R (R Z1180 u95 95) u119 119),(R u111 Z2462 111),Z4064,(R (R Z1180 u95 95) u119 119)⟩,⟨(R (R Z1496 u95 95) u125 125),(R u120 Z2904 120),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1606,Z2991,(R u65 Z27 65)⟩,⟨Z519,(R u98 Z1938 98),Z3849,Z519⟩,⟨Z937,Z2230,(R Z3979 u79 79),Z937⟩,⟨Z1273,Z2594,Z4099,Z1273⟩⟩,⟨⟨Z146,(R u98 (R u65 Z1692 65) 98),Z3177,Z146⟩,⟨Z615,Z2020,Z3912,Z615⟩,⟨Z1039,(R (R (R (R u45 Z2300 45) u47 47) u61 61) u173 173),Z4025,Z1039⟩,⟨Z1370,(R u120 Z2678 120),Z4122,Z1370⟩⟩,⟨⟨Z308,Z1765,Z3317,Z308⟩,⟨Z713,(R u45 Z2077 45),Z3934,Z713⟩,⟨(R u86 (R u82 Z1119 82) 86),(R Z2376 u109 109),Z4049,(R u86 (R u82 Z1119 82) 86)⟩,⟨Z1439,(R (R Z2779 u22 22) u56 56),Z4159,Z1439⟩⟩,⟨⟨(R u1 Z426 1),Z1850,Z3635,(R u1 Z426 1)⟩,⟨Z820,(R u98 Z2160 98),Z3955,Z820⟩,⟨Z1190,(R u111 Z2468 111),Z4070,Z1190⟩,⟨Z1501,(R (R u120 (R Z2910 u119 119) 120) u128 128),Z1501,Z1501⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1644,Z3003,(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z546,(R u98 Z1949 98),Z3891,Z546⟩,⟨Z962,Z2254,Z3995,Z962⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R (R Z2619 u55 55) u59 59) u179 179),Z4103,(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨(R Z218 u133 133),(R u98 Z1730 98),(R (R Z3224 u125 125) u128 128),(R Z218 u133 133)⟩,⟨Z621,(R u120 Z2045 120),Z3917,Z621⟩,⟨(R u86 Z1052 86),(R u45 Z2333 45),Z4032,(R u86 Z1052 86)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2697 u84 84) u114 114),Z4136,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z318,Z1792,Z3380,Z318⟩,⟨Z735,Z2106,Z3939,Z735⟩,⟨Z1129,(R Z2380 u109 109),Z4053,Z1129⟩,⟨(R (R Z1446 u84 84) u90 90),(R u86 Z2788 86),Z4166,(R (R Z1446 u84 84) u90 90)⟩⟩,⟨⟨(R u65 Z446 65),(R u45 Z1866 45),Z3691,(R u65 Z446 65)⟩,⟨(R Z827 u79 79),Z2172,Z3960,(R Z827 u79 79)⟩,⟨(R u120 Z1217 120),Z2499,Z4077,(R u120 Z1217 120)⟩,⟨(R Z1526 u22 22),(R (R (R Z2934 u59 59) u61 61) u185 185),(R Z1526 u22 22),(R Z1526 u22 22)⟩⟩⟩,⟨⟨⟨(R Z113 u131 131),(R (R Z1655 u95 95) u128 128),Z3071,(R Z113 u131 131)⟩,⟨(R Z559 u79 79),(R (R (R Z1982 u47 47) u55 55) u167 167),Z3900,(R Z559 u79 79)⟩,⟨(R (R Z966 u81 81) u84 84),Z2261,Z4013,(R (R Z966 u81 81) u84 84)⟩,⟨(R u18 Z1293 18),Z2630,Z4111,(R u18 Z1293 18)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1736 98),(R Z3229 u128 128),(R u65 Z237 65)⟩,⟨(R u45 Z634 45),(R u120 Z2054 120),Z3922,(R u45 Z634 45)⟩,⟨Z1063,Z2355,Z4037,Z1063⟩,⟨Z1397,(R (R (R Z2722 u55 55) u61 61) u181 181),Z4143,Z1397⟩⟩,⟨⟨Z366,(R u34 Z1802 34),Z3496,Z366⟩,⟨Z787,(R u34 Z2122 34),Z3944,Z787⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),(R u111 (R (R Z2430 u79 79) u109 109) 111),Z4059,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩,⟨(R (R (R Z1470 u31 31) u61 61) u157 157),(R u120 (R u86 Z2795 86) 120),(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R (R Z1470 u31 31) u61 61) u157 157)⟩⟩,⟨⟨(R u65 Z452 65),Z1881,Z3765,(R u65 Z452 65)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R Z2196 u47 47) u59 59) u171 171),(R Z3966 u79 79),(R u18 (R u1 Z838 1) 18)⟩,⟨(R u120 (R u86 Z1224 86) 120),Z2525,Z4082,(R u120 (R u86 Z1224 86) 120)⟩,⟨(R u86 Z1534 86),Z2947,(R u86 Z1534 86),(R u86 Z1534 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1542,(R (R Z2961 u123 123) u125 125),(R (R u1 Z18 1) u2 2)⟩,⟨(R (R Z510 u66 66) u90 90),(R u98 Z1932 98),Z3800,(R (R Z510 u66 66) u90 90)⟩,⟨Z922,(R Z2220 u123 123),(R Z3975 u79 79),Z922⟩,⟨Z1248,(R u34 (R u18 Z2557 18) 34),Z4094,Z1248⟩⟩,⟨⟨(R u65 Z127 65),(R u34 (R u1 Z1668 1) 34),(R (R Z3119 u123 123) u128 128),(R u65 Z127 65)⟩,⟨Z610,Z2011,Z3906,Z610⟩,⟨Z1023,Z2275,Z4021,Z1023⟩,⟨(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R Z2646 u119 119) u123 123),Z4118,(R (R (R Z1366 u31 31) u59 59) u155 155)⟩⟩,⟨⟨(R u86 Z287 86),Z1752,(R u64 (R u63 Z3271 63) 64),(R u86 Z287 86)⟩,⟨Z671,(R u45 Z2065 45),Z3929,Z671⟩,⟨(R u86 (R u82 Z1113 82) 86),Z2371,Z4045,(R u86 (R u82 Z1113 82) 86)⟩,⟨Z1426,(R (R Z2750 u119 119) u125 125),Z4155,Z1426⟩⟩,⟨⟨Z402,(R u98 Z1837 98),Z3613,Z402⟩,⟨Z816,(R u98 Z2154 98),Z3950,Z816⟩,⟨(R (R Z1181 u95 95) u119 119),(R u111 Z2463 111),Z4066,(R (R Z1181 u95 95) u119 119)⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R u120 (R Z2906 u119 119) 120) u128 128),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u64 Z1619 64),Z2992,(R u65 Z28 65)⟩,⟨Z522,(R u98 Z1942 98),Z3854,Z522⟩,⟨Z941,Z2232,(R Z3980 u79 79),Z941⟩,⟨Z1274,Z2610,Z4100,Z1274⟩⟩,⟨⟨(R (R Z188 u66 66) u84 84),(R u98 (R u65 Z1694 65) 98),Z3220,(R (R Z188 u66 66) u84 84)⟩,⟨Z616,(R Z2037 u56 56),Z3913,Z616⟩,⟨Z1043,(R (R (R (R u45 Z2302 45) u47 47) u61 61) u173 173),Z4028,Z1043⟩,⟨Z1375,(R u120 Z2679 120),Z4123,Z1375⟩⟩,⟨⟨Z309,Z1766,Z3318,Z309⟩,⟨Z718,(R u45 Z2083 45),Z3935,Z718⟩,⟨(R u86 (R u82 Z1120 82) 86),(R Z2377 u109 109),Z4050,(R u86 (R u82 Z1120 82) 86)⟩,⟨(R (R Z1441 u84 84) u90 90),(R u120 Z2781 120),Z4160,(R (R Z1441 u84 84) u90 90)⟩⟩,⟨⟨(R u65 Z437 65),Z1852,Z3639,(R u65 Z437 65)⟩,⟨Z822,(R u98 Z2163 98),Z3956,Z822⟩,⟨(R u86 Z1210 86),(R u111 Z2470 111),Z4073,(R u86 Z1210 86)⟩,⟨Z1503,(R (R u120 Z2911 120) u128 128),Z1503,Z1503⟩⟩⟩,⟨⟨⟨Z88,Z1646,(R (R Z3015 u90 90) u114 114),Z88⟩,⟨Z548,Z1955,Z3895,Z548⟩,⟨Z963,Z2255,Z3999,Z963⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R (R Z2620 u55 55) u59 59) u179 179),Z4105,(R (R Z1283 u81 81) u90 90)⟩⟩,⟨⟨(R u65 Z225 65),(R u98 Z1731 98),(R (R Z3225 u125 125) u128 128),(R u65 Z225 65)⟩,⟨(R u45 Z622 45),(R u120 Z2047 120),Z3918,(R u45 Z622 45)⟩,⟨(R u86 Z1053 86),(R u45 Z2336 45),Z4033,(R u86 Z1053 86)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2700,Z4138,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z320,Z1794,Z3488,Z320⟩,⟨Z778,(R Z2112 u109 109),(R Z3940 u79 79),Z778⟩,⟨Z1130,(R u127 (R u111 Z2414 111) 127),Z4054,Z1130⟩,⟨Z1447,(R u86 Z2789 86),Z4167,Z1447⟩⟩,⟨⟨(R u65 Z447 65),(R u45 Z1867 45),Z3697,(R u65 Z447 65)⟩,⟨(R Z828 u79 79),(R (R (R Z2191 u47 47) u59 59) u171 171),(R Z3963 u79 79),(R Z828 u79 79)⟩,⟨(R u120 Z1218 120),Z2511,Z4078,(R u120 Z1218 120)⟩,⟨(R u86 Z1528 86),(R (R (R Z2935 u59 59) u61 61) u185 185),(R u86 Z1528 86),(R u86 Z1528 86)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1656 u95 95) u128 128),Z3091,(R u65 Z115 65)⟩,⟨(R Z560 u79 79),(R (R (R Z1983 u47 47) u55 55) u167 167),Z3901,(R Z560 u79 79)⟩,⟨(R (R Z967 u81 81) u84 84),Z2265,Z4015,(R (R Z967 u81 81) u84 84)⟩,⟨Z1341,Z2636,Z4112,Z1341⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1739 98),(R u64 (R u63 Z3265 63) 64),(R u65 Z238 65)⟩,⟨Z650,(R u120 Z2056 120),Z3923,Z650⟩,⟨(R u86 (R u82 Z1103 82) 86),Z2367,Z4038,(R u86 (R u82 Z1103 82) 86)⟩,⟨Z1400,(R (R (R Z2724 u55 55) u61 61) u181 181),Z4147,Z1400⟩⟩,⟨⟨(R Z377 u136 136),(R u34 Z1813 34),Z3500,(R Z377 u136 136)⟩,⟨Z788,(R u34 Z2125 34),Z3945,Z788⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),Z2435,Z4060,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩,⟨(R (R (R Z1471 u31 31) u61 61) u157 157),(R u86 Z2799 86),(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R (R Z1471 u31 31) u61 61) u157 157)⟩⟩,⟨⟨Z472,(R Z1900 u109 109),Z3773,Z472⟩,⟨(R u18 (R u1 Z840 1) 18),(R u111 Z2197 111),(R Z3968 u79 79),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u120 Z1228 120),(R (R Z2537 u81 81) u114 114),Z4085,(R u120 Z1228 120)⟩,⟨(R u86 Z1535 86),Z2948,(R u86 Z1535 86),(R u86 Z1535 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u86 Z1546 86),(R (R Z2964 u123 123) u125 125),(R u65 Z24 65)⟩,⟨Z512,(R u98 Z1936 98),Z3816,Z512⟩,⟨Z934,Z2223,(R Z3976 u79 79),Z934⟩,⟨Z1251,(R u34 (R u18 Z2560 18) 34),Z4097,Z1251⟩⟩,⟨⟨(R u65 Z128 65),(R u34 (R u1 Z1669 1) 34),(R (R Z3120 u123 123) u128 128),(R u65 Z128 65)⟩,⟨Z612,Z2015,Z3907,Z612⟩,⟨Z1037,(R (R (R (R u45 Z2297 45) u47 47) u61 61) u173 173),Z4022,Z1037⟩,⟨(R (R (R Z1367 u31 31) u59 59) u155 155),Z2647,Z4119,(R (R (R Z1367 u31 31) u59 59) u155 155)⟩⟩,⟨⟨(R u86 Z293 86),Z1763,(R u64 (R u63 Z3274 63) 64),(R u86 Z293 86)⟩,⟨(R Z693 u142 142),(R u45 Z2070 45),Z3931,(R Z693 u142 142)⟩,⟨(R u86 (R u82 Z1114 82) 86),Z2374,Z4047,(R u86 (R u82 Z1114 82) 86)⟩,⟨Z1427,(R (R Z2752 u119 119) u125 125),Z4156,Z1427⟩⟩,⟨⟨Z403,(R u98 Z1839 98),Z3632,Z403⟩,⟨Z817,(R u98 Z2157 98),Z3952,Z817⟩,⟨Z1182,(R u111 Z2465 111),Z4067,Z1182⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R u120 (R Z2907 u119 119) 120) u128 128),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u64 Z1621 64),Z2994,(R u65 Z30 65)⟩,⟨Z531,(R u98 Z1943 98),Z3866,Z531⟩,⟨Z960,Z2233,Z3987,Z960⟩,⟨Z1277,(R (R (R Z2615 u55 55) u59 59) u179 179),Z4101,Z1277⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u98 (R u65 Z1695 65) 98),Z3221,(R (R Z190 u66 66) u84 84)⟩,⟨Z617,(R u120 Z2040 120),Z3915,Z617⟩,⟨(R Z1046 u22 22),Z2329,Z4029,(R Z1046 u22 22)⟩,⟨Z1381,Z2681,Z4133,Z1381⟩⟩,⟨⟨Z310,Z1770,Z3325,Z310⟩,⟨Z722,Z2088,Z3937,Z722⟩,⟨(R u86 (R u82 Z1121 82) 86),(R Z2378 u109 109),Z4051,(R u86 (R u82 Z1121 82) 86)⟩,⟨(R (R Z1442 u84 84) u90 90),(R u120 Z2782 120),Z4161,(R (R Z1442 u84 84) u90 90)⟩⟩,⟨⟨(R u65 Z440 65),(R u45 Z1854 45),Z3641,(R u65 Z440 65)⟩,⟨Z823,Z2166,Z3958,Z823⟩,⟨(R u120 (R u86 Z1212 86) 120),(R Z2487 u128 128),Z4074,(R u120 (R u86 Z1212 86) 120)⟩,⟨Z1506,Z2912,Z1506,Z1506⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1649,(R (R Z3016 u90 90) u114 114),(R u1 Z91 1)⟩,⟨Z554,Z1958,Z3896,Z554⟩,⟨(R (R Z964 u81 81) u84 84),Z2257,Z4007,(R (R Z964 u81 81) u84 84)⟩,⟨(R (R Z1285 u81 81) u90 90),Z2623,Z4108,(R (R Z1285 u81 81) u90 90)⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1732 98),(R (R Z3226 u125 125) u128 128),(R u65 Z231 65)⟩,⟨(R u45 Z628 45),(R u120 Z2051 120),(R Z3919 u79 79),(R u45 Z628 45)⟩,⟨(R u86 Z1057 86),(R u45 Z2338 45),Z4034,(R u86 Z1057 86)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2719,Z4139,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z329,Z1795,Z3489,Z329⟩,⟨Z785,(R Z2115 u109 109),Z3941,Z785⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),(R u127 (R u111 Z2416 111) 127),Z4056,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩,⟨Z1452,(R u120 Z2793 120),Z1452,Z1452⟩⟩,⟨⟨(R u65 Z449 65),Z1868,Z3745,(R u65 Z449 65)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R Z2193 u47 47) u59 59) u171 171),(R Z3964 u79 79),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u86 Z1222 86),Z2512,Z4080,(R u86 Z1222 86)⟩,⟨Z1529,(R (R (R Z2938 u59 59) u61 61) u185 185),Z1529,Z1529⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1657 u95 95) u128 128),Z3111,(R u65 Z117 65)⟩,⟨(R Z587 u140 140),(R (R (R Z1984 u47 47) u55 55) u167 167),Z3902,(R Z587 u140 140)⟩,⟨(R u18 Z971 18),Z2266,Z4017,(R u18 Z971 18)⟩,⟨(R (R Z1362 u31 31) u155 155),(R (R Z2641 u119 119) u123 123),Z4113,(R (R Z1362 u31 31) u155 155)⟩⟩,⟨⟨(R u65 Z239 65),(R (R u98 (R Z1745 u66 66) 98) u114 114),(R u64 (R u63 Z3267 63) 64),(R u65 Z239 65)⟩,⟨Z652,(R u120 Z2057 120),Z3924,Z652⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2368,Z4039,(R u86 (R u82 Z1107 82) 86)⟩,⟨Z1401,(R (R (R Z2726 u55 55) u61 61) u181 181),Z4149,Z1401⟩⟩,⟨⟨(R Z378 u136 136),(R u98 Z1826 98),Z3525,(R Z378 u136 136)⟩,⟨Z797,(R u98 Z2145 98),Z3946,Z797⟩,⟨(R (R Z1177 u95 95) u119 119),(R u64 Z2447 64),Z4062,(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R (R Z1473 u31 31) u61 61) u157 157),(R u120 Z2897 120),(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R (R Z1473 u31 31) u61 61) u157 157)⟩⟩,⟨⟨Z498,(R Z1904 u109 109),Z3774,Z498⟩,⟨(R u18 Z891 18),(R u111 Z2201 111),(R Z3969 u79 79),(R u18 Z891 18)⟩,⟨Z1235,(R (R Z2538 u81 81) u114 114),Z4086,Z1235⟩,⟨Z1536,Z2958,Z1536,Z1536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1549 u90 90),Z2965,(R u65 Z25 65)⟩,⟨Z518,(R u98 Z1937 98),Z3817,Z518⟩,⟨Z935,Z2227,(R Z3978 u79 79),Z935⟩,⟨Z1259,(R u34 (R u18 Z2561 18) 34),Z4098,Z1259⟩⟩,⟨⟨(R u65 Z130 65),(R u98 (R u65 Z1689 65) 98),(R (R Z3122 u123 123) u128 128),(R u65 Z130 65)⟩,⟨Z614,Z2018,Z3909,Z614⟩,⟨Z1038,(R (R (R (R u45 Z2299 45) u47 47) u61 61) u173 173),Z4023,Z1038⟩,⟨Z1369,(R Z2673 u56 56),Z4121,Z1369⟩⟩,⟨⟨Z300,Z1764,(R u64 (R Z3290 u56 56) 64),Z300⟩,⟨Z701,(R u45 Z2076 45),Z3932,Z701⟩,⟨(R u86 (R u82 Z1115 82) 86),Z2375,Z4048,(R u86 (R u82 Z1115 82) 86)⟩,⟨Z1430,Z2753,Z4157,Z1430⟩⟩,⟨⟨Z405,(R u98 Z1841 98),Z3633,Z405⟩,⟨Z819,(R u98 Z2158 98),Z3953,Z819⟩,⟨Z1188,(R u111 Z2466 111),Z4068,Z1188⟩,⟨Z1500,(R (R u120 (R Z2909 u119 119) 120) u128 128),Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1627 u31 31) u160 160),Z2997,(R u65 Z32 65)⟩,⟨Z541,(R u98 Z1948 98),Z3868,Z541⟩,⟨Z961,Z2252,Z3990,Z961⟩,⟨Z1280,(R (R (R Z2616 u55 55) u59 59) u179 179),Z4102,Z1280⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R u34 (R Z1729 u2 2) 34),Z3223,(R (R Z191 u66 66) u84 84)⟩,⟨Z618,(R u120 Z2043 120),Z3916,Z618⟩,⟨(R u86 Z1051 86),(R u45 Z2332 45),Z4031,(R u86 Z1051 86)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u120 Z2690 120),Z4135,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z315,Z1780,Z3328,Z315⟩,⟨Z723,Z2093,Z3938,Z723⟩,⟨(R u86 Z1126 86),(R Z2379 u109 109),Z4052,(R u86 Z1126 86)⟩,⟨(R (R Z1444 u84 84) u90 90),(R u120 (R u86 Z2783 86) 120),Z4165,(R (R Z1444 u84 84) u90 90)⟩⟩,⟨⟨(R u65 Z443 65),Z1855,Z3642,(R u65 Z443 65)⟩,⟨(R Z825 u79 79),Z2170,Z3959,(R Z825 u79 79)⟩,⟨Z1216,Z2488,Z4076,Z1216⟩,⟨Z1510,(R (R (R Z2933 u59 59) u61 61) u185 185),Z1510,Z1510⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1654 u95 95) u128 128),(R (R Z3017 u90 90) u114 114),(R u1 Z99 1)⟩,⟨Z558,(R (R (R Z1979 u47 47) u55 55) u167 167),(R Z3897 u79 79),Z558⟩,⟨(R (R Z965 u81 81) u84 84),Z2259,Z4011,(R (R Z965 u81 81) u84 84)⟩,⟨(R (R Z1286 u81 81) u90 90),Z2624,Z4109,(R (R Z1286 u81 81) u90 90)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1735 98),(R (R Z3227 u125 125) u128 128),(R u65 Z232 65)⟩,⟨(R u45 Z633 45),(R u120 Z2053 120),Z3920,(R u45 Z633 45)⟩,⟨(R u86 Z1058 86),(R u45 Z2339 45),Z4035,(R u86 Z1058 86)⟩,⟨Z1394,(R (R (R Z2721 u55 55) u61 61) u181 181),Z4140,Z1394⟩⟩,⟨⟨(R Z348 u79 79),Z1799,Z3495,(R Z348 u79 79)⟩,⟨Z786,(R u34 Z2119 34),Z3943,Z786⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),(R u127 (R u111 Z2425 111) 127),Z4057,(R (R (R Z1153 u31 31) u55 55) u151 151)⟩,⟨(R (R (R Z1469 u31 31) u61 61) u157 157),(R u120 (R u86 Z2794 86) 120),(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R (R Z1469 u31 31) u61 61) u157 157)⟩⟩,⟨⟨(R u65 Z450 65),(R u45 Z1872 45),Z3756,(R u65 Z450 65)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R Z2195 u47 47) u59 59) u171 171),(R Z3965 u79 79),(R u18 (R u1 Z836 1) 18)⟩,⟨(R u120 (R u86 Z1223 86) 120),Z2513,Z4081,(R u120 (R u86 Z1223 86) 120)⟩,⟨Z1530,Z2946,Z1530,Z1530⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u34 (R u1 Z1663 1) 34),Z3112,(R u65 Z125 65)⟩,⟨Z597,(R u111 Z1986 111),Z3903,Z597⟩,⟨(R u18 Z974 18),Z2268,Z4018,(R u18 Z974 18)⟩,⟨(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R Z2642 u119 119) u123 123),Z4115,(R (R (R Z1363 u31 31) u59 59) u155 155)⟩⟩,⟨⟨Z249,Z1746,(R u64 (R u63 Z3268 63) 64),Z249⟩,⟨(R (R Z666 u79 79) u109 109),Z2059,Z3925,(R (R Z666 u79 79) u109 109)⟩,⟨(R u86 (R u82 Z1108 82) 86),Z2369,Z4041,(R u86 (R u82 Z1108 82) 86)⟩,⟨Z1402,(R (R Z2747 u119 119) u125 125),Z4151,Z1402⟩⟩,⟨⟨Z388,(R u98 Z1828 98),Z3553,Z388⟩,⟨Z814,(R u98 Z2148 98),Z3947,Z814⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2457 u47 47) u176 176),Z4063,(R (R Z1179 u95 95) u119 119)⟩,⟨(R (R Z1495 u95 95) u125 125),(R u120 Z2898 120),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R (R Z506 u66 66) u90 90),Z1905,Z3794,(R (R Z506 u66 66) u90 90)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R u111 Z2207 111),(R Z3970 u79 79),(R (R u18 (R Z900 u2 2) 18) u22 22)⟩,⟨Z1236,(R (R Z2539 u81 81) u114 114),Z4089,Z1236⟩,⟨(R u86 Z1540 86),(R (R Z2959 u123 123) u125 125),(R u86 Z1540 86),(R u86 Z1540 86)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
