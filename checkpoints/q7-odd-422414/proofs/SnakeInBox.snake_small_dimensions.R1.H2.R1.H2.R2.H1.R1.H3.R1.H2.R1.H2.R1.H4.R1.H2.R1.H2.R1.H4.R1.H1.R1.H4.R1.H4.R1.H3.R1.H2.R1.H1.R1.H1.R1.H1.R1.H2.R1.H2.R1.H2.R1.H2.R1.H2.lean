import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s1968179 : Store4 := (node (node (node (node (node (lf 155655) (lf 12953526425) (lf 136355885498580) (lf 155655)) (node (lf 14161436819) (lf 116561924391106) (lf 3244397) (lf 14161436819)) (node (lf 53328528777241) (lf 7852433429) (lf 12214255651) (lf 53328528777241)) (node (lf 35737416622125) (lf 893029) (lf 16241279054) (lf 35737416622125))) (node (node (lf 11208417415) (lf 1548349) (lf 136905574121688) (lf 11208417415)) (node (lf 12282159239) (lf 15638143177) (lf 9664225296) (lf 12282159239)) (node (lf 1368103) (lf 1630359) (lf 128654538260526) (lf 1368103)) (node (lf 12550856883) (lf 16712016073) (lf 12550856883) (lf 12550856883))) (node (node (lf 13624369291) (lf 4228341815) (lf 3326211) (lf 13624369291)) (node (lf 2080612379) (lf 7315496973) (lf 10201333784) (lf 2080612379)) (node (lf 1400875) (lf 1117012018828214424) (lf 13087752250) (lf 1400875)) (node (lf 2007225) (lf 7449960551) (lf 2007225) (lf 2007225))) (node (node (lf 88520417992841) (lf 106115490054304) (lf 3350935) (lf 88520417992841)) (node (lf 8117414157133615939732) (lf 53331750395921) (lf 133051376877596) (lf 8117414157133615939732)) (node (lf 7315365933) (lf 14832795804) (lf 136352327729216) (lf 7315365933)) (node (lf 101167352037526) (lf 531488535422451762) (lf 101167352037526) (lf 101167352037526)))) (node (node (node (lf 1204359) (lf 1531963) (lf 7986896999) (lf 1204359)) (node (lf 10537345173) (lf 15503777927) (lf 3342709) (lf 10537345173)) (node (lf 53330676293657) (lf 14832836821) (lf 15435874339) (lf 53330676293657)) (node (lf 35737416605713) (lf 128108608643239) (lf 15704342624) (lf 35737416605713))) (node (node (lf 9740205152083657170950) (lf 4094124077) (lf 7852499005) (lf 9740205152083657170950)) (node (lf 3246879176145877778452) (lf 7181295691) (lf 126453501706256) (lf 3246879176145877778452)) (node (lf 88859811120682653817520134) (lf 53332287332377) (lf 105565330604086) (lf 88859811120682653817520134)) (node (lf 16308986035) (lf 495454789460115498) (lf 16308986035) (lf 16308986035))) (node (node (lf 112710479126669) (lf 4228309023) (lf 3178773) (lf 112710479126669)) (node (lf 3959676955) (lf 13758980237) (lf 10469228572) (lf 3959676955)) (node (lf 102816082649227) (lf 1810525) (lf 126456320278586) (lf 102816082649227)) (node (lf 1098981675520901268) (lf 7449927727) (lf 1098981675520901268) (lf 1098981675520901268))) (node (node (lf 7674638256168252850312) (lf 680003) (lf 3260741) (lf 7674638256168252850312)) (node (lf 1318945) (lf 14027399313) (lf 12214255646) (lf 1318945)) (node (lf 61026184060971) (lf 53332488683552) (lf 1597536) (lf 61026184060971)) (node (lf 66524816023607) (lf 134156727894226) (lf 66524816023607) (lf 66524816023607)))) (node (node (node (lf 1597587) (lf 279255615845777434) (lf 66528440393817) (lf 1597587)) (node (lf 30238650343447) (lf 7047028745) (lf 83572547584016) (lf 30238650343447)) (node (lf 106113677893777) (lf 9003002018649834406036) (lf 102266258800686) (lf 106113677893777)) (node (lf 11879702673) (lf 127558852821158) (lf 16241279077) (lf 11879702673))) (node (node (lf 109961364447366) (lf 12953559227) (lf 7248511036) (lf 109961364447366)) (node (lf 6789122479188201341064) (lf 112163810721930) (lf 85772107743256) (lf 6789122479188201341064)) (node (lf 127005875298439) (lf 12691900403601361141784) (lf 12214599734) (lf 127005875298439)) (node (lf 133602945163411) (lf 1062978719843958954) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 43433863553039) (lf 292768064666533936) (lf 3195173) (lf 43433863553039)) (node (lf 102265051635858) (lf 14832738445) (lf 105563585773596) (lf 102265051635858)) (node (lf 102266259726474) (lf 6510321693) (lf 12885450816) (lf 102266259726474)) (node (lf 4353710855362368127014) (lf 15839592624) (lf 4353710855362368127014) (lf 4353710855362368127014))) (node (node (lf 5570256915) (lf 1728707) (lf 3211601) (lf 5570256915)) (node (lf 53328528793629) (lf 12470512450370236071954) (lf 1597470) (lf 53328528793629)) (node (lf 4058562945784431820814) (lf 106993846205060452603936802) (lf 16241279043) (lf 4058562945784431820814)) (node (lf 66524816023577) (lf 2007157) (lf 66524816023577) (lf 66524816023577)))) (node (node (node (lf 11208302727) (lf 103366643826858) (lf 545000433883349048) (lf 11208302727)) (node (lf 100615582834823) (lf 13490512009) (lf 95667175669776) (lf 100615582834823)) (node (lf 319523) (lf 1777815) (lf 11677581358) (lf 319523)) (node (lf 63225878470707) (lf 13282128667113555558440) (lf 136354877866086) (lf 63225878470707))) (node (node (lf 10403045515) (lf 4362592315) (lf 7919747134) (lf 10403045515)) (node (lf 7969822190145161576584) (lf 6241787981) (lf 102264782405656) (lf 7969822190145161576584)) (node (lf 3288670247) (lf 14564270233) (lf 133053121708086) (lf 3288670247)) (node (lf 1466517) (lf 7315742797) (lf 1466517) (lf 1466517))) (node (node (lf 79174434898054) (lf 106115557171361) (lf 3211559) (lf 79174434898054)) (node (lf 3394471143134332141588) (lf 1712209) (lf 10469769244) (lf 3394471143134332141588)) (node (lf 4094009387) (lf 6510321741) (lf 12885729344) (lf 4094009387)) (node (lf 101717107859607) (lf 1990771) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 12013723795) (lf 1745091) (lf 3318163) (lf 12013723795)) (node (lf 35736342749201) (lf 1089987672217763986) (lf 15435874334) (lf 35736342749201)) (node (lf 96768768688270) (lf 133056343859394) (lf 786510) (lf 96768768688270)) (node (lf 16711622839) (lf 136905641320661) (lf 16711622839) (lf 16711622839))))) (node (node (node (node (lf 155659) (lf 16711688377) (lf 8121147507) (lf 155659)) (node (lf 1220629) (lf 56630151028807) (lf 3309933) (lf 1220629)) (node (lf 53328528777233) (lf 14564368595) (lf 12482723875) (lf 53328528777233)) (node (lf 35737416622121) (lf 958565) (lf 16643981390) (lf 35737416622121))) (node (node (lf 13356032135) (lf 35738222026797) (lf 136905574121656) (lf 13356032135)) (node (lf 819738705199775878) (lf 15638012041) (lf 9664315408) (lf 819738705199775878)) (node (lf 30239724216359) (lf 118761350283414) (lf 133052584837166) (lf 30239724216359)) (node (lf 12282388627) (lf 136355080093896) (lf 12282388627) (lf 12282388627))) (node (node (lf 13624500363) (lf 4228341807) (lf 3350935) (lf 13624500363)) (node (lf 3959660571) (lf 14027432139) (lf 126454038577176) (lf 3959660571)) (node (lf 32438747504683) (lf 6174687306) (lf 12482887738) (lf 32438747504683)) (node (lf 1548437) (lf 7449960527) (lf 1548437) (lf 1548437))) (node (node (lf 6493974569610265067656) (lf 106115489988768) (lf 3178821) (lf 6493974569610265067656)) (node (lf 8117414157133615939724) (lf 53331750363153) (lf 136349911810076) (lf 8117414157133615939724)) (node (lf 7315234829) (lf 14832730268) (lf 639043) (lf 7315234829)) (node (lf 100617260679318) (lf 134706483716307) (lf 100617260679318) (lf 100617260679318)))) (node (node (node (lf 1597575) (lf 279256166205636650) (lf 7986896951) (lf 1597575)) (node (lf 117108525703317) (lf 1035937878814244998) (lf 3252619) (lf 117108525703317)) (node (lf 53330676293649) (lf 16443449557) (lf 16241279011) (lf 53330676293649)) (node (lf 35737416572945) (lf 128108608413863) (lf 16241279072) (lf 35737416572945))) (node (node (lf 84122371432583) (lf 4094124061) (lf 7785513052) (lf 84122371432583)) (node (lf 3246879176145877778440) (lf 7181262859) (lf 128652524994576) (lf 3246879176145877778440)) (node (lf 100617059360903) (lf 66526963769417) (lf 12214362166) (lf 100617059360903)) (node (lf 16308920467) (lf 130307900334251) (lf 16308920467) (lf 16308920467))) (node (node (lf 1171471) (lf 4228243487) (lf 3277077) (lf 1171471)) (node (lf 102814874558611) (lf 14832771277) (lf 10469269532) (lf 102814874558611)) (node (lf 129205167055019) (lf 6510321749) (lf 128655343566906) (lf 129205167055019)) (node (lf 1499191) (lf 7449731119) (lf 1499191) (lf 1499191))) (node (node (lf 7674638256168252833928) (lf 811075) (lf 3293509) (lf 7674638256168252833928)) (node (lf 18144022470681) (lf 114912656949392) (lf 12482723870) (lf 18144022470681)) (node (lf 61026184060967) (lf 53332488618016) (lf 15435874371) (lf 61026184060967)) (node (lf 66524279136281) (lf 134156727894194) (lf 66524279136281) (lf 66524279136281)))) (node (node (node (lf 106662426919046) (lf 103916399648939) (lf 66528440393785) (lf 106662426919046)) (node (lf 30238650327047) (lf 14027399367) (lf 85771570872336) (lf 30238650327047)) (node (lf 106113677861009) (lf 1777875) (lf 105564793733166) (lf 106113677861009)) (node (lf 12953460881) (lf 127558852591782) (lf 16643981413) (lf 12953460881))) (node (node (lf 10403029131) (lf 106115557187741) (lf 974959) (lf 10403029131)) (node (lf 7969714099905612644488) (lf 1679437) (lf 10200793112) (lf 7969714099905612644488)) (node (lf 100067236438150) (lf 16711885013) (lf 12214640694) (lf 100067236438150)) (node (lf 133603213598867) (lf 129758144315562) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 43433863667727) (lf 292768064666533920) (lf 3227941) (lf 43433863667727)) (node (lf 102265051635850) (lf 61028331806795) (lf 10469531676) (lf 102265051635850)) (node (lf 128654538793098) (lf 761885) (lf 13087801408) (lf 128654538793098)) (node (lf 4353710855362368126998) (lf 15839396016) (lf 4353710855362368126998) (lf 4353710855362368126998))) (node (node (lf 5570453523) (lf 1859779) (lf 3162451) (lf 5570453523)) (node (lf 18144022437905) (lf 16309199059) (lf 639006) (lf 18144022437905)) (node (lf 4058562945234340462606) (lf 106994141370980030466244642) (lf 16241942642) (lf 4058562945234340462606)) (node (lf 11511308765289750265880) (lf 8121131123) (lf 11511308765289750265880) (lf 11511308765289750265880)))) (node (node (node (lf 10134610055) (lf 103366643826842) (lf 545000433883217976) (lf 10134610055)) (node (lf 10268893319) (lf 14564335817) (lf 100065222246416) (lf 10268893319)) (node (lf 417827) (lf 14564253847) (lf 11677728814) (lf 417827)) (node (lf 11289668611578869858322) (lf 16712016103) (lf 133056611369066) (lf 11289668611578869858322))) (node (node (lf 11476787339) (lf 4362592311) (lf 3162371) (lf 11476787339)) (node (lf 7969822190145161560200) (lf 7315529805) (lf 105563317338136) (lf 7969822190145161560200)) (node (lf 3825541159) (lf 16711884953) (lf 136351656640566) (lf 3825541159)) (node (lf 2007219) (lf 13429720636300764741676) (lf 2007219) (lf 2007219))) (node (node (lf 1187857) (lf 106115557105825) (lf 3162419) (lf 1187857)) (node (lf 3394471143134332141580) (lf 53331750412365) (lf 10469810204) (lf 3394471143134332141580)) (node (lf 7315234859) (lf 53332555702301) (lf 126456722931776) (lf 7315234859)) (node (lf 100617327796375) (lf 65428794531923) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 14161207443) (lf 1679561) (lf 3162467) (lf 14161207443)) (node (lf 53328528793617) (lf 5973385299) (lf 15704342558) (lf 53328528793617)) (node (lf 96768768655502) (lf 133056612294850) (lf 827470) (lf 96768768655502)) (node (lf 106115288719513) (lf 16712114419) (lf 106115288719513) (lf 106115288719513))))) (node (node (node (node (lf 9518817198302440800262) (lf 16711622809) (lf 8121147495) (lf 9518817198302440800262)) (node (lf 1243039678521843730) (lf 56630151012359) (lf 3285391) (lf 1243039678521843730)) (node (lf 53330676293661) (lf 14832804051) (lf 639011) (lf 53330676293661)) (node (lf 26941189333009) (lf 1892455) (lf 827488) (lf 26941189333009))) (node (node (lf 7305658333200028598407) (lf 35738222026781) (lf 136905573990584) (lf 7305658333200028598407)) (node (lf 1253401) (lf 1663051) (lf 9664462864) (lf 1253401)) (node (lf 30239724199943) (lf 1777753) (lf 136351119769646) (lf 30239724199943)) (node (lf 16308953267) (lf 1925227) (lf 16308953267) (lf 16308953267))) (node (node (lf 9887797121271134789642) (lf 4228341791) (lf 3227913) (lf 9887797121271134789642)) (node (lf 2080595987) (lf 14832738507) (lf 133051108442136) (lf 2080595987)) (node (lf 32438747488267) (lf 6174687258) (lf 12483035194) (lf 32438747488267)) (node (lf 2007229) (lf 7449960495) (lf 2007229) (lf 2007229))) (node (node (lf 7674638247921714299016) (lf 106115221553312) (lf 3195205) (lf 7674638247921714299016)) (node (lf 8117414155484147122316) (lf 12396576851988690042896) (lf 286750) (lf 8117414155484147122316)) (node (lf 1433647) (lf 53332555800657) (lf 1597518) (lf 1433647)) (node (lf 1515577) (lf 134706483716275) (lf 1515577) (lf 1515577)))) (node (node (node (lf 1204363) (lf 279256166205636634) (lf 7986798647) (lf 1204363)) (node (lf 17044108140563) (lf 5973352521) (lf 3187075) (lf 17044108140563)) (node (lf 88521223381137) (lf 16443482325) (lf 16643981347) (lf 88521223381137)) (node (lf 106114751783057) (lf 127008828350631) (lf 16643981408) (lf 106114751783057))) (node (node (lf 110511187435657) (lf 4362575917) (lf 7785513020) (lf 110511187435657)) (node (lf 88520954929289) (lf 99740291179273090748661770) (lf 133050571571216) (lf 88520954929289)) (node (lf 127005875364007) (lf 53332287234073) (lf 13087719478) (lf 127005875364007)) (node (lf 102816619585683) (lf 129758144512202) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 25840603766799) (lf 1581121) (lf 3326229) (lf 25840603766799)) (node (lf 102814874558603) (lf 15906513101) (lf 100066027552796) (lf 102814874558603)) (node (lf 129204361715851) (lf 6510321741) (lf 133053390143546) (lf 129204361715851)) (node (lf 65424767508531) (lf 15906709681) (lf 65424767508531) (lf 65424767508531))) (node (node (lf 1204243) (lf 1630403) (lf 3342661) (lf 1204243)) (node (lf 18144022470673) (lf 1728595) (lf 12885426206) (lf 18144022470673)) (node (lf 4058562945784431853606) (lf 53332220182560) (lf 15436636262) (lf 4058562945784431853606)) (node (lf 35737953443865) (lf 134156727763122) (lf 35737953443865) (lf 35737953443865)))) (node (node (node (lf 2617319431) (lf 102816351084699) (lf 66528440164409) (lf 2617319431)) (node (lf 100615582834835) (lf 14564270279) (lf 9663922192) (lf 100615582834835)) (node (lf 88521156264080) (lf 14564352199) (lf 11677491246) (lf 88521156264080)) (node (lf 1466419) (lf 127008761233574) (lf 128658296356966) (lf 1466419))) (node (node (lf 11476770955) (lf 12685107357) (lf 974911) (lf 11476770955)) (node (lf 7969822190145161576596) (lf 5436448843) (lf 95667712540696) (lf 7969822190145161576596)) (node (lf 126455515504774) (lf 14564368537) (lf 126456051843126) (lf 126455515504774)) (node (lf 1515699) (lf 129207784521898) (lf 1515699) (lf 1515699))) (node (node (lf 96216999387275) (lf 292768064666468384) (lf 3309861) (lf 96216999387275)) (node (lf 102264984453258) (lf 495439944778072078) (lf 13087506460) (lf 102264984453258)) (node (lf 128655344099466) (lf 6510321749) (lf 12885540928) (lf 128655344099466)) (node (lf 4353710855362368028694) (lf 15570960560) (lf 4353710855362368028694) (lf 4353710855362368028694))) (node (node (lf 10403094675) (lf 11953940565911115726914) (lf 3277139) (lf 10403094675)) (node (lf 35736342749209) (lf 14295916691) (lf 786462) (lf 35736342749209)) (node (lf 97318524510375) (lf 133606435250403) (lf 16643981379) (lf 97318524510375)) (node (lf 12953526455) (lf 8121131093) (lf 12953526455) (lf 12953526455)))) (node (node (node (lf 11208351879) (lf 103366643761306) (lf 545000433077911608) (lf 11208351879)) (node (lf 12282175639) (lf 15638077641) (lf 102264245534736) (lf 12282175639)) (node (lf 811043) (lf 1728711) (lf 11677769774) (lf 811043)) (node (lf 11289920813158002606098) (lf 15638257865) (lf 136355146301546) (lf 11289920813158002606098))) (node (node (lf 13624270987) (lf 4362592303) (lf 3187075) (lf 13624270987)) (node (lf 1269787) (lf 5436448781) (lf 13087473688) (lf 1269787)) (node (lf 2751782921) (lf 136903762026649) (lf 105565599039546) (lf 2751782921)) (node (lf 1548473) (lf 15906726093) (lf 1548473) (lf 1548473))) (node (node (lf 2951695242168969052172) (lf 106115288670369) (lf 3326259) (lf 2951695242168969052172)) (node (lf 121508719763613) (lf 53331750412361) (lf 126454307012636) (lf 121508719763613)) (node (lf 4094042157) (lf 6510321693) (lf 128655746220096) (lf 4094042157)) (node (lf 101167352135846) (lf 64329148424243) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 12013756563) (lf 1745097) (lf 3342691) (lf 12013756563)) (node (lf 53330676293663) (lf 7852433491) (lf 16241279006) (lf 53330676293663)) (node (lf 96218677297294) (lf 827491) (lf 15435874382) (lf 96218677297294)) (node (lf 136902151184567) (lf 16443662549) (lf 136902151184567) (lf 136902151184567))))) (node (node (node (node (lf 1138823) (lf 136902151184537) (lf 8121147447) (lf 1138823)) (node (lf 10268876947) (lf 15503794375) (lf 3309941) (lf 10268876947)) (node (lf 53328528744465) (lf 16443416787) (lf 786467) (lf 53328528744465)) (node (lf 35737416622097) (lf 4353927053985891008550) (lf 15435874400) (lf 35737416622097))) (node (node (lf 22541666164743) (lf 4362575931) (lf 136904768684216) (lf 22541666164743)) (node (lf 2066179465188917542920) (lf 5302231115) (lf 9664503824) (lf 2066179465188917542920)) (node (lf 56628540203047) (lf 66526963769429) (lf 102266795671606) (lf 56628540203047)) (node (lf 12550824083) (lf 495455339820105770) (lf 12550824083) (lf 12550824083))) (node (node (lf 86321394720907) (lf 4228309039) (lf 3244301) (lf 86321394720907)) (node (lf 2080595979) (lf 15906480331) (lf 136349643374616) (lf 2080595979)) (node (lf 58827831894059) (lf 6174621722) (lf 12483076154) (lf 58827831894059)) (node (lf 2007189) (lf 7449927759) (lf 2007189) (lf 2007189))) (node (node (lf 7674638256168252850316) (lf 614467) (lf 3227973) (lf 7674638256168252850316)) (node (lf 8117414157133615890572) (lf 14027432081) (lf 11677319198) (lf 8117414157133615890572)) (node (lf 26941189349391) (lf 53332488683600) (lf 786499) (lf 26941189349391)) (node (lf 35737953558553) (lf 133605898215603) (lf 35737953558553) (lf 35737953558553)))) (node (node (node (lf 1597579) (lf 279256166205571098) (lf 2039929) (lf 1597579)) (node (lf 17044108140551) (lf 5973286921) (lf 3219847) (lf 17044108140551)) (node (lf 106113677893785) (lf 16443416725) (lf 100067235512366) (lf 106113677893785)) (node (lf 12953460911) (lf 127558852821190) (lf 15435874405) (lf 12953460911))) (node (node (lf 109960827576454) (lf 4362575901) (lf 7785381948) (lf 109960827576454)) (node (lf 119307817394325) (lf 129206375243915) (lf 136349106503696) (lf 119307817394325)) (node (lf 127005338427527) (lf 66526963769369) (lf 12214452278) (lf 127005338427527)) (node (lf 133603213631667) (lf 129758144512170) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 43432789811215) (lf 35738222010417) (lf 3178789) (lf 43432789811215)) (node (lf 85772310036618) (lf 15906611405) (lf 102265050841116) (lf 85772310036618)) (node (lf 129205167022219) (lf 794717) (lf 136351925076026) (lf 129205167022219)) (node (lf 65424767508519) (lf 15839592656) (lf 65424767508519) (lf 65424767508519))) (node (node (lf 3422724115) (lf 1663171) (lf 3162443) (lf 3422724115)) (node (lf 35736342749213) (lf 7718215763) (lf 548894) (lf 35736342749213)) (node (lf 4058562945784431853582) (lf 1859683) (lf 15705071722) (lf 4058562945784431853582)) (node (lf 66524816023593) (lf 133605831098546) (lf 66524816023593) (lf 66524816023593)))) (node (node (node (lf 9597689991) (lf 846779546229620890) (lf 66528305946681) (lf 9597689991)) (node (lf 10268893331) (lf 15638012103) (lf 9663963152) (lf 10268893331)) (node (lf 105563922071696) (lf 1777863) (lf 13087653934) (lf 105563922071696)) (node (lf 32439284424723) (lf 1908841) (lf 133056342933606) (lf 32439284424723))) (node (node (lf 13624254603) (lf 12953559197) (lf 909375) (lf 13624254603)) (node (lf 7969822186296669536392) (lf 6241755211) (lf 100065759117336) (lf 7969822186296669536392)) (node (lf 126456052375686) (lf 16711885001) (lf 128655075131446) (lf 126456052375686)) (node (lf 1548467) (lf 1941613) (lf 1548467) (lf 1548467))) (node (node (lf 96216999387271) (lf 292768064398032928) (lf 3326245) (lf 96216999387271)) (node (lf 1286173) (lf 495439944778039310) (lf 10469621788) (lf 1286173)) (node (lf 1053944579064422538) (lf 53332555767837) (lf 12885688384) (lf 1053944579064422538)) (node (lf 101717107957911) (lf 129757943038128) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 10403111059) (lf 1679555) (lf 3277145) (lf 10403111059)) (node (lf 53328528793625) (lf 16309182611) (lf 827422) (lf 53328528793625)) (node (lf 96768768688294) (lf 128658297348290) (lf 16644595832) (lf 96768768688294)) (node (lf 12416639129) (lf 13724918087124272316500) (lf 12416639129) (lf 12416639129)))) (node (node (node (lf 13355835527) (lf 102816283967642) (lf 136905641238745) (lf 13355835527)) (node (lf 12282159251) (lf 14027399305) (lf 105562780467216) (lf 12282159251)) (node (lf 1315106069726691362) (lf 1728663) (lf 126455514972206) (lf 1315106069726691362)) (node (lf 11289920815357025861650) (lf 136904835915977) (lf 136355683172466) (lf 11289920815357025861650))) (node (node (lf 11476885643) (lf 4362592287) (lf 3293443) (lf 11476885643)) (node (lf 32437673631771) (lf 6241755149) (lf 10201186328) (lf 32437673631771)) (node (lf 7046832169) (lf 136903761928345) (lf 12482797626) (lf 7046832169)) (node (lf 1515669) (lf 15906717900) (lf 1515669) (lf 1515669))) (node (node (lf 2951695242168969052168) (lf 106115490054320) (lf 3211577) (lf 2951695242168969052168)) (node (lf 6936696433977169445004) (lf 53331750412305) (lf 128653330300956) (lf 6936696433977169445004)) (node (lf 7315267629) (lf 14832795852) (lf 133053792796736) (lf 7315267629)) (node (lf 101167352135830) (lf 65428660052019) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 14161240211) (lf 1745101) (lf 3211625) (lf 14161240211)) (node (lf 35736342732825) (lf 7852466261) (lf 16643981342) (lf 35736342732825)) (node (lf 1450033) (lf 860261) (lf 15704342606) (lf 1450033)) (node (lf 136901614297241) (lf 16712114389) (lf 136901614297241) (lf 136901614297241))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x95a2d0c29b0501 0x3f412b45a3830e 0x161c19784c28b4b 0xdd41c745a78b32) (w 0xce619c82808b53 0x16ae11e823b0a1d 0x7422d6c0fd06d9 0x77a2d7c23b03d2)) (q (w 0x101c20c45b183ca 0x26409581e08b67 0x16de0d782188b6b 0x13b22dcc2430a25) (w 0x14d22ddc5290492 0x16622dec405080e 0x16f62de853b081a 0x12922dfc14702dd))) (q (q (w 0x144207cc0fd01f2 0x4a2e0c23d0472 0x123422d45c38366 0x47c0ce844f08b7) (w 0x171e11382508b8b 0x172607e822704a5 0xe422e5c39b07a1 0x156c1cd85cd825a)) (q (w 0x109a2e7c5130a52 0x8fc12a45d18676 0x175611c82548ba7 0x4a120c24109d5) (w 0x4a2ebc0cb019a 0x15a400945d98aa6 0x15062a080128bb7 0x5da19cc3350671)))) (q (q (q (w 0x3406845dd825a 0x65410640d181a6 0x160c203852e81a7 0x8e412284ec8bbf) (w 0x178e29680128bc3 0x10922f2c12d03c5 0x7a42c645e78676 0x11422f4c5310aae)) (q (w 0x117e08f845f091e 0x13fa2f5c46304e9 0x115a2f6c4e9080e 0x11b4221c11f0886) (w 0xe40be445784ea 0x17c611d84e88bdf 0x8622f9c3fb0849 0x176a2fac21b007e))) (q (q (w 0x144a2fbc51b0292 0x52c1d945f9848e 0x155c11d85308bf7 0x1584201855e8bfb) (w 0x14a420385608bff 0x14c4203858c8c03 0x18160c7825e8c07 0xfba303c375075d)) (q (w 0xe6c27c460986ea 0x18361cd851e8c17 0x183e27382450a21 0x183c125824309d5) (w 0x184e09683928c23 0x13ca30ac12d02f9 0x13ea30bc4f9078e 0x155230cc4f30786))))) (q (q (q (q (w 0x139a30dc5130796 0x144a30ec4ed047a 0x187630e823f0496 0x187e13682730729) (w 0x185a310c23f04ad 0x117c0f946238736 0x87222fc59303e7 0x4a2f7c1490bde)) (q (w 0x159400946258a2e 0x18a606084d88c4f 0xe8a315c24b02e1 0x18b61e983d1053a) (w 0x8c4317c1a10431 0x2540d681de8c63 0xa6c15083d48c67 0xa861a984d88537))) (q (q (w 0x83a31ac22f04a5 0x83231bc22b028e 0x6b410d46398332 0x18f6197841a8c77) (w 0x5ba31fc19907c1 0x6f410d464182fe 0x123421d4643836a 0x191608f8005089e)) (q (w 0x10ba323c3f309fd 0x10ec00246498456 0x7ac31e443b887a 0x18f60bf8254887b) (w 0x192e0f381e9098d 0x106a326c221085d 0x49c0b9464f83d6 0x194e1db84308ca3)))) (q (q (q (w 0x195601f80410769 0x195e01d803d0769 0x15da32cc1e904ad 0x5c232dc55303d2) (w 0x2440e9465d824e 0x952330c1eb0cbf 0x123423946638442 0x11ba231c46308e7)) (q (w 0xfc420c446f891a 0x199e0f585608ccb 0xf3a334c3090501 0xedc215466b8746) (w 0x10840e084268cdb 0x19c61f984188cdf 0x98a339c4bd0025 0x191233ac265037a))) (q (q (w 0x6bc0f14197832e 0x19de0d7821e8c8b 0xd8a33cc3530861 0xfa21b0c36104fe) (w 0x58c22b4363861a 0x10c40f783010582 0x94c06c80db085e 0xb06203843c82c7)) (q (w 0x77a21ec1af07dd 0x100c21c44578346 0x8bc06081628cf7 0xdd41f4416381de) (w 0x19fe16783be8cfb 0x982340c39b07a9 0x3241a34683821e 0x5fc1cb83d48d0b)))))) (q (q (q (q (q (w 0x1a1e0f88257083a 0x1a2615480c1068d 0xea233fc67f079d 0x71410c468b8552) (w 0xb7c1b6468d8376 0x1a46197841c8d1f 0x1ac03380170061 0x1a561a783468d27)) (q (w 0x10e234bc3cb0871 0x6ec1f74699880a 0x6941f5469b87d2 0x1a7e1fe83e88d3b) (w 0x64c13246a186ea 0x1a9616f82d48d47 0x92421c46a7809e 0x1aae0da84248d53))) (q (q (w 0x3dc356c34f06d1 0x1ac635583ec8d5f 0x19da359c35106d1 0xb741b64677829e) (w 0x1ade30884388d6b 0xfb235cc32f06d1 0x1a8a35dc1af07fa 0x12d424c85130402)) (q (w 0x3a407b80fb01fa 0x1afe1e384388d7b 0x1abc27346c18a3e 0xc9419e851b096a) (w 0x1abe1fc83ed0d56 0x1ada361c2330d05 0x14641e384050d76 0x1adc354850e8d6f)))) (q (q (q (w 0x14641e3840509ce 0x11b623682748d53 0x147c35786a90a49 0x1abe124850e8d53) (w 0x197a350c6a10d51 0x424129465f8492 0xb641b546a9844e 0x1aee10082648d6f)) (q (w 0xda2362c2270861 0x8409a46c7864a 0xa02364c1dd03be 0x145c35086cb877a) (w 0x1b3606483448d43 0xa02367c2a50685 0x1a8428b83bd05e6 0x1b4610184248d43))) (q (q (w 0xed2369c07b03bd 0xfec34e46d582a2 0x119e23382748d3b 0xe5236bc39b0841) (w 0xd3c1a146d98266 0x1b7605e83448db7 0x10e236fc34f06d5 0x32410846e1881a)) (q (w 0xfec0d283ec8dc7 0x11ae23582748dcb 0x1aaa373c0fd09cd 0xfec1f68369064a) (w 0x146c1a784e70d7a 0x118e23182748dd3 0x3ec28981930931 0x22c18846eb81fa))))) (q (q (q (q (w 0xeb402182b08623 0x1abc27346ed875e 0x19ac35e86b68d5f 0x1ba428d84e7069e) (w 0xdd434d46bd8d42 0xf3a35ec6bd0dd3 0x3041a246ef8736 0x1bce0f382568de3)) (q (w 0x1bd60ef802103b9 0xde237bc1fd0849 0x9c417c437984e6 0xac613782b085f3) (w 0xe62145c26d0515 0x99c156439986fe 0xfde1c183f6855b 0x6720cfc11b033d))) (q (q (w 0x46c0cd419d8236 0xeee1c083ba8337 0x4a2178c26905e1 0x4741b841198232) (w 0x47608e83728253 0x17121b8c2390b8d 0x143422f43738236 0x171611f85c888bf)) (q (w 0x1aa22e3c2490cc1 0x8fc0b145c98472 0x10fe21f800482c7 0x47a002c4410009) (w 0x114408f4441889e 0x1146229811e889f 0x9d208fc455023d 0x11a413a445388ca)))) (q (q (q (w 0x1156246847a84eb 0x114a227c48f089d 0x122c2224453891e 0x11462458450888b) (w 0x9d2232c48b08cd 0x11e421f4275890a 0x119e23c846a887f 0x1172226c4610899)) (q (w 0x1184002445d88c2 0x4a61358128800b 0x4a208ec26b0239 0xdf408e412986fa) (w 0x9ae1398376823b 0x4a230c2730025 0x15b4009446989e2 0x11e62b9801288d7))) (q (q (w 0x4a23dc4d50025 0x101c2d744858ade 0x90e12186368917 0x4a246c0fb0d1d) (w 0x77a247c0810512 0xaa41a144d58382 0x16be16783d28adb 0x17520a9c03f02a5)) (q (w 0x3241064637844e 0xd8e18283628cc3 0x1a3e1f5830707dd 0x94a354c3c30871) (w 0x8b422146f983e2 0x19e611586788df7 0x1b5a37ec6a90a41 0xd4c34443f987f2))))))) (q (q (q (q (q (q (w 0x1c0609881e08dff 0x982381c4070871 0xbb41f647058402 0x1c2611b87048e0f) (w 0x1c2e10d81530431 0x16c2386c39b0cfd 0x18f41ea45b1832a 0x284312470f8736)) (q (w 0xf741a24711813e 0x1c5620584388e27 0x1c5e21883b707a5 0x10ba38cc0c30689) (w 0xfcc1a9871b845e 0x1c7e00e80128e3b 0x120a390c2310e09 0x584241c3bb08ce))) (q (q (w 0x113c23f83988e47 0x11fe33d85248733 0x1bc2392c3ff0849 0x118c17846f186a6) (w 0x1b3e36783ac88c7 0x10e41a182d306cd 0xf4c37584e68e4f 0x1bae1b3836905b2)) (q (w 0x1b3a394c2ed0685 0x1b3e35e837505da 0x1a0a395c3c30cf5 0x1c14289472d8402) (w 0x5841dd46e78dce 0xeea0b0c42b085e 0xe741c743bb8902 0x3a41b54705850e)))) (q (q (q (w 0x1cc61b783e08e5f 0xfcc21782210dcd 0x1cce17683448dcf 0x582373c6e706d5) (w 0x147416d84650902 0x1b9a39ac3c30a2a 0xcac1f987350e5e 0xcbc25a847f064e)) (q (w 0x64c13146e78a4a 0x119417783428e5f 0xb7416d81610902 0xd9c1f983c305a6) (w 0x11fc29285150a3a 0x1c120b0c34f0dce 0x1c4178446586ea 0x1a8423286c088ff))) (q (q (w 0x120635485210a46 0xfac0e081c7016d 0xe540a880190352 0xbdc31282890136) (w 0xeb437686bd055e 0x147c303837508ca 0x14842408439078e 0x148c19285170d52)) (q (w 0x149419784b502c2 0x1b9e23286a08903 0xe5239ac1f703bd 0xbdc31282890262) (w 0xeb437686bd055e 0xabe28b837508ca 0x11d434a847f0685 0x147421583b904ea))))) (q (q (q (q (w 0xabc29082a90a2a 0x104428f850f0cda 0xcac2408405080e 0x14940b08523064e) (w 0x11d60c983d488cb 0x11fe1db82fd0855 0x58429186e90d81 0x1bf4232872705da)) (q (w 0xabe37382ae8903 0xd0c038847f08c5 0xb6c28a851d068e 0xaa4232836705ba) (w 0x101c28782af0a42 0x120429284050a3e 0x119437581610a46 0x5861ba83ac80e3))) (q (q (w 0x47a038c34f00e1 0x3f412941ef83de 0x11960f28252855f 0xdd40b082c50dd9) (w 0x87c0db821c88ff 0x1456066821c8903 0x13541f5451d829e 0x105e20b842e89ab)) (q (w 0x146a0b1c35302c5 0x6bc0ee407180e2 0x19b61ae836a8a4b 0x1afa373c6b70e1d) (w 0x97a35fc51f0812 0x64c1e946eb83fa 0xe3c01181328ddb 0x6d40f040238722)))) (q (q (q (w 0xc94212413383c6 0xcdc19982808e1f 0xcfc19e82808e4f 0xcfe1038264867b) (w 0x168239bc39b0cdd 0x78a2d0c3090596 0xb643404739835a 0xf1c39b851e8e77)) (q (w 0x1cfe39b80708e7b 0xffc3a0c1f90849 0x8d40d0821a8e87 0x147c20484388e8b) (w 0x148c038873d0e7e 0x1cfe085836a8e7b 0x11d23a3c39b0d81 0x41c289849905ce))) (q (q (w 0xcec25a86ad0212 0x1c428b839b0e4e 0x1b1a39ec73d064a 0x12d423a85130212) (w 0xb6416f84990676 0x12d60d081de8933 0xd9a3a4c14f0e22 0x1cf428d44998932)) (q (w 0x1b3a35fc5230d7e 0xc4c35e46cf8d42 0xa5418a86bc8e7b 0xcdc39e42958b52) (w 0x1b3a18ac6bf00e2 0x1b9219bc34f073e 0xa5c191439f863e 0x7e40ef46bd8d7a)))))) (q (q (q (q (q (w 0xe7e1cf86bd07ce 0x1af428886770e21 0xd1c17680bd0192 0x1d021f3c4e70686) (w 0xe7c1d6467787f6 0x1a821cfc3e7054a 0x143c1a7839f0742 0xc5419b851f081a)) (q (w 0x108219bc0710d7e 0x1c419b839f87f6 0xc5628d83150d7e 0xe141bb872907d1) (w 0xaa435f85170c1a 0x1c4290834f083e 0xc9424c8070866f 0x1b9a19bc337069e))) (q (q (w 0xc5419b43e7844e 0x32434a43378a36 0x1ca421e851109ce 0x147c206850f069e) (w 0x1afc28b839b06ee 0xe7c29082a900e2 0x146c19b80710d7e 0xc941b64315862a)) (q (w 0x26604c8700866f 0x1c21bbc1af0435 0x1b021cfc3150e8e 0x1bf418a86bf052a) (w 0xfb214ac315073e 0x12661fd839f8352 0x1b5a18ac3150871 0xf1c28f850f87f6)))) (q (q (q (w 0xa5403886bf062a 0x17ac23782ac80e3 0xab61cd8134852b 0x10920c5c18b0885) (w 0x11be1f88315840a 0x144621381ff0045 0x145e0dd81c50435 0xfda28fc3f3085d)) (q (w 0x19a2243c467090e 0xbfc2434521858a 0x6ac1f6460d8856 0x14461cd85108cd3) (w 0x1c428c46a186ea 0xc0e18182f880e3 0x77228cc5c30435 0x5fc12f45c3832a))) (q (q (w 0x1afe1ba83ea8d7b 0x1ee010807b0025 0x87a360c1f10a75 0xcbc35646cf8296) (w 0x1c061ba83b48dfb 0x1102388c05302dd 0x10fa220c1810306 0x47a21fc0c5018e)) (q (w 0x1882394c1810306 0x6240c5473d83e2 0x8dc131418988da 0x126c29484cd0326) (w 0x3a407d80fd01e2 0x14d20c5c6ad09d2 0xc9435647418736 0x1d2e02b817a8e8f))))) (q (q (q (q (w 0x8723a6c19102f1 0x61c31b474f8296 0x62e192818a8ea3 0xed41d782c70561) (w 0x1d560d9821a8ea7 0x10e23abc23704c1 0x1d40734759847e 0xa8c349407581c6)) (q (w 0xfec1f5406b80d6 0x1f410c46938352 0xb3c335407d843a 0x90e06182428cd7) (w 0x13223adc2a9068d 0x51c1d341038206 0x1d760908170874f 0x4a3afc1e704a5))) (q (q (w 0x524240476180f2 0x1d9609681e08ec7 0x1d9e00e801f0729 0x1b2a2e1c1210b85) (w 0xb1c1da47698536 0x14c24a42c7875e 0x134251476b80a2 0x14a23b5c76b09e6)) (q (w 0x13a22d5c5ab0bf2 0x127a2fcc24b048e 0x1db62ab84ed01f6 0x1dbe27980bf09ad) (w 0xc4c1f447718a86 0x1dcc35583ea8ee7 0x12b40c6855e8d57 0x90612084e88ee7)))) (q (q (q (w 0x7401c807d08d1 0x1dd610e817902ee 0x5e40bb80390e3d 0x92412285268e3f) (w 0x1aba3bcc2410eef 0x1f438f45f98bf2 0x8fc2f846af843a 0x7041f545bb8b76)) (q (w 0x8040fb85ba8be3 0x1df61ae851e8ef7 0xf441ea82cd077d 0x1e0616f836a8eff) (w 0x16e429e478386ba 0x6d40de82188b73 0x138c19784b08f0b 0x16e62e085b88f0f))) (q (q (w 0x17062a28351099d 0x14c23c4c12b03c5 0x16023c5c51b048e 0x924234478d87e6) (w 0x52c3a9478f8bc6 0x1e4e0a583b48f23 0xa82383c3f10e0d 0x92429842a1869e)) (q (w 0x98c2dd479589ea 0x1e660a5877e8f2f 0x1e5e3cb82310b75 0x1d563aa807f07d9) (w 0x16ec2fc818f0f2d 0x1e663cc81768f2f 0x1e6e00d802102f5 0x7840ee87618ec2)))))))) (q (q (q (q (q (q (q (w 0xa3c00a80288f3b 0xa3e13f82ea8053 0x714346803f0435 0xec0aa42eb8376) (w 0xb4059479f82f6 0x1e8e3b5816e8f43 0x86c01f8755019d 0x18142fc47a58432)) (q (w 0x10e23d3c1a1036a 0xf2c27947a98bda 0x132411080e48f57 0x10c247869a8f5b) (w 0x11a2247c37509e2 0xfbc14487af85ee 0x123e1ba8043091e 0x10ac21683530f59))) (q (q (w 0xbcc1f483f1061e 0xd8c15880370082 0xb1c1db82870502 0xdd4278848f075e) (w 0x106179869e806f 0x58427886cb06ea 0x5fc0324037806e 0x10b60b9816d0ed6)) (q (w 0xa0201bc287006d 0x1a3c143c3bd073a 0x5340b086d9034a 0xdd427880070086) (w 0x542003c0370b52 0x2040d48469025e 0xa1a247c3e907d6 0xe54278848f07fa)))) (q (q (q (w 0x1c01b85a906ea 0xb243d5842c8d1f 0x13c41ce82810586 0x1b642fc87670032) (w 0x50409085a909ce 0x1ec0ef868f02c2 0x70427883fd0d36 0xe54003848f0376)) (q (w 0x1eba164c375006e 0xe5434d82c9025e 0x1e003803706ea 0x16a42788041050d) (w 0xdd400383af006e 0xde08486f2800f 0x1de2020c77b0169 0x7f421342c98412))) (q (q (w 0x123e19784b2885b 0x772347c3510e31 0x1934302469f8376 0x5da326c3f1069e) (w 0x193427a403b8076 0xcbc27f86f703fa 0xb24259832509ea 0x82430882450bc2)) (q (w 0x70c04e80408c9b 0x106192877b04c2 0x77c04081a505f1 0x1dec13e82990646) (w 0x13b402080ad064a 0x91410482410472 0x4ac01742998c9a 0x1dec056829903c2))))) (q (q (q (q (w 0x13b430880410226 0x824120864d0472 0x6e405b4041848a 0x1812056c32503be) (w 0x2b214cc6f7038a 0x19343bd8041013a 0x10610482450482 0x182a01dc03b02f5)) (q (w 0x2b627485ed081a 0x90627c800709f9 0x1dfc211830b0ed1 0x7d412f430b884e) (w 0x19360d3821a8c17 0x3e424a810b09e9 0x42e0a5868c81f3 0x832365c0f10d65))) (q (q (w 0x722379c22b017e 0x10bc041819507e2 0x20e11580d9041a 0xdea06cc3c50b7d) (w 0x9c403d437b84e6 0x1c663cb877680f7 0x1c223b3c0f90ed9 0x9bc2904709821e)) (q (w 0xa609e80288a43 0x118a09ec0a10f11 0xe0c243446384d2 0xa5613382948707) (w 0xda243c23d02dd 0x8e41f340378476 0xf9e0d987548473 0x1e9a1d3c3c5074d)))) (q (q (q (w 0xf0c3454755836e 0x1be608486f88ed3 0x147a3a4c14b0e91 0xb7c26b476d86a6) (w 0x10435947778926 0x1e7e3cf81768f13 0x7940fe841d09fd 0x10421a823704be)) (q (w 0x1e2426483970592 0x8dc3054041848a 0x19d407480408f13 0xefa020c2d907aa) (w 0x10427a43bf84f6 0x77a020c5e1048a 0x1e9e0fa825f036e 0x1eae2f081f50591))) (q (q (w 0xe8a3d6c01b03c1 0x19b427a43bf877e 0x99407487890992 0x178402082c90f56) (w 0x8243084041848a 0xb2601f871e848b 0xeb4021c04302a1 0x10c0b04151875e)) (q (w 0x7d413040438c0e 0xebe1cd842282c3 0x1eae21181bb03bd 0x104122818f0bc1) (w 0x91611886048083 0x10427585e183ea 0x10412284ea8f5f 0x1dd60a587748f63)))))) (q (q (q (q (q (w 0x1dfc27f83970d21 0x12cc0f284350406 0x13ac12c87750ef6 0x1ebc3ca818f0082) (w 0x7d413247758f62 0x13ac3ba818f0f2e 0x96410d47758082 0x1e403b8779048a)) (q (w 0x1dec1224797813e 0x9940fa87188f5f 0xa8c0184719831e 0xa0419986f68063) (w 0x19414e82e70746 0x53401a877f0062 0x1e6c08a805502f2 0x63c01d812d001e))) (q (q (w 0x15040e28237013a 0x18140c7879b0082 0x1dd438c879703ea 0xc60fa86050462) (w 0x126c29887830999 0x28c089810f0a5e 0x63c3cd87970062 0x1dd438c80e90492)) (q (w 0x1963d787788063 0xe5c3ca84350d21 0x14ec0f284b70f32 0x1814032818f0406) (w 0x1dd412487790462 0x63c1df862c8147 0x5e40a5818f0efe 0x80c051812f003a)))) (q (q (q (w 0x1de41188605031e 0x80c348853a8147 0xe5c124843503ca 0x12dc3bc8531048a) (w 0x1dfc3ba824900ca 0xe410e4065831e 0x1f201cc2310ef2 0x5e203ec78f0462)) (q (w 0x1940a5818f0072 0x1940a5807d0ef2 0x1e9a01cc7790146 0xe40188065831e) (w 0xe603b821a8063 0x53c3a4824b08d1 0x17e40fa86110c62 0x18c40a9821a80fb))) (q (q (w 0x774010807d0462 0x17e40fa81df0072 0xc430887550462 0x1f604e81de8063) (w 0x1aba051c1af0be1 0xc42dd414f8296 0x23e047800482a7 0x85a125c0550e99)) (q (w 0x187210bc2350342 0x444131429d8062 0xe8e09584688667 0x79421a86470835) (w 0x17c62dd81f909fe 0x13fc2f8832f09e9 0x16ec3bd84b303f2 0x18c611082188be3))))) (q (q (q (q (w 0x9ac05185f109f9 0x187402084eb0296 0x1dc09e84688147 0x524051812d03c6) (w 0x10427582190436 0x13ac0de81a10c3a 0xe4a051c0310082 0x54a2f8c26b0512)) (q (w 0x3c23440a38146 0xe6c21346918016 0x1d260d081528e33 0x7723a6c01d0f59) (w 0x10427587558342 0x108a3bac1530146 0x10427580a30d1a 0xa76095829c8ef3))) (q (q (w 0x28c14e80a103c1 0x1dd4156829d82a6 0x12d427547798ef2 0x1e3e0a980a30082) (w 0x104275871f043d 0x33410b46918d22 0x85c35984c8842f 0x13d4348819101f2)) (q (w 0x13b4192804109d6 0x1de43c781db0062 0x1dd40a9829d08d2 0x10434684ea81f3) (w 0x3e605180f9084a 0x76e0ef8077043d 0x10427580f9035a 0x76a07cc1530146)))) (q (q (q (w 0x13ac0a981ad0146 0xe8c30e41db8082 0x1042758233019a 0x1ccc1f6421782a6) (w 0xa7428f84fc853b 0x3e427f83530d1a 0x85c26480bd0442 0x104275821f03b6)) (q (w 0x1d24051815303ba 0x13ac317804109d6 0x11a207cc1530082 0x7740ef802100ee) (w 0x104275803f042a 0x1de07c81530146 0x54a0edc12b0ea9 0x1dc02084eb0c76))) (q (q (w 0x1dc0ed846880ef 0x18740a481530146 0x1de07c804109d6 0x54c051812b03b9) (w 0x3e403b82130c3a 0x1dfa0edc04109d6 0x27c0ef4215877e 0x87e09681dc842f)) (q (w 0x84c0ed821708d1 0x5240a980a300ee 0x10427580f90c3a 0x1c1c21740778062) (w 0x2b421c40a3868a 0x76e00384fa81f3 0x1b5a109c6c7084d 0xe6c18c84270382))))))) (q (q (q (q (q (q (w 0xe8e1cd8022853b 0x83a1dfc3f30e35 0x183c038462f8082 0x18ee02080d88c1f) (w 0x91e02082470a4d 0x5da348c2a90d09 0x1502383c1210282 0x10342cb47498076)) (q (w 0x66420581d28eeb 0x151435c84b883a7 0x30c06484c88ef3 0x3cc07b84a48f1f) (w 0x1e66020816e8f2f 0x1361e28147009a 0x5b23cdc0410419 0x3d412947a78282))) (q (q (w 0x26c00947ad83ce 0x8fc27a47af812e 0xf2c2bc47b18aae 0x10e43dac51b0f67) (w 0x4a3d8c7b10f6f 0x840e282eb0072 0x6ec0e081dd03be 0x100c374858a8043)) (q (w 0x51c2c4829d0b1a 0x15e427a805302e6 0x146c3da87b1063e 0x77c0ee81210d92) (w 0x151402081c10376 0x18aa010c5690042 0x15e43d8c3cb00a6 0x8412f817f09ea)))) (q (q (q (w 0x774090851b038a 0x1632010c1c10376 0x102c203858b07f6 0x1ed61e484388a37) (w 0x14c428d878b0f6d 0x1ecc21c40218042 0x1e2e11f80768a37 0x6741fb845d0911)) (q (w 0xda41f8870e833b 0xf142bf43f7885e 0x9c434d445d8796 0x6bc1f6448984e6) (w 0x1ede1aa84668f67 0xd561ac835508d9 0x1ad23dcc2ff0705 0xd643db46b58656))) (q (q (w 0x1eee193846686b3 0x5e23dec1410421 0x1f0632b87bf829a 0xda23e1c2e30905) (w 0x110c1aa87c5882e 0x94a3e3c2530d6a 0x104c12947c58f8a 0x5fc31b47c9885e)) (q (w 0x1f3602084388f97 0x1f3e113804104a5 0x11b21ddc4510775 0x1043304451856a) (w 0x1f460cc82270cc3 0x8323e9c02d0501 0xa3423147d5839a 0x1f661c4877e8faf))))) (q (q (q (q (w 0xad417d828d0705 0xd14217836b06d2 0x4da1c1c34f0d2a 0x10343e6401d803a) (w 0x1f760c786748fb7 0x1982368c3fb0da1 0xa4c1ea4661832a 0xcf41fc82808527)) (q (w 0xcf634082e705d2 0xcca379c0410de5 0x6d43024333831a 0xa7c1ea47df836e) (w 0x10431c429f8546 0x18e63ea82528547 0x5b23dac40d0f69 0x5b60208371039e))) (q (q (w 0xf4c14d82cf0501 0x10c1e680228537 0x48c0cb404386ea 0x4960a18145024a) (w 0x9821b3c32b06cd 0xc2414d47d58406 0x1f8606482a28537 0x28e1a780c90145)) (q (w 0x1f123f1c34f0a3d 0x6043e347e5869e 0x1f9607e87e48f8f 0x10406480d30145) (w 0xb7416d87b881a7 0x1ee61b58369085e 0x1d940ee803b0ec1 0x7bc12b4761825a)))) (q (q (q (w 0x1e7601d879c83df 0xf523d3c1210f4d 0x772174c39d05d2 0x121a1cec1b7037a) (w 0xc2c1e8448780a2 0xe6c0c786c88617 0x7a412943d183fa 0x166c1e185808fcf)) (q (w 0x1fae0c386588fd3 0x1fb6005812b0f39 0xda228ac1490a29 0x10a620d82530852) (w 0x86a3f7c2d90e2d 0x17a431a47f1846a 0x17f62ab84d90bfa 0x10923f9c1870ba5))) (q (q (w 0x6ec21247f58e8e 0x1fc60d487f08fef 0xfda3fcc34f085d 0x8bc26b47fb845e) (w 0xb9623882e48ffb 0x1e30c80070c2d 0x13e2238c14b0901 0xe6c2be46e78dce)) (q (w 0x20063c0849a8fff 0xeba401c61b0871 0xf242be48058376 0x2bc0e448078796) (w 0xf0c3ac40af884a 0x192c36084b69013 0x192c33384ba8d83 0x199e22e84388c97)))))) (q (q (q (q (q (w 0xf2432e480b80e2 0x20360ac816e8cbb 0x121a3e2c22f0f89 0x1fac2514487830e) (w 0x203e29787eb8b06 0x1ffa408c6a909f5 0x155425181870cba 0x1d623ffc76b0a5e)) (q (w 0x126c2548813881a 0xf2c1b582df0736 0xf2c07c85ab00e2 0xd3c2d580710ffe) (w 0x157a40ac0e90ba2 0x14a421c840b07f6 0x10943ff83cb102a 0xcec2d580710ba2))) (q (q (w 0x6a405747ff840a 0x162c11a82050042 0x14c41e584390816 0x16ac03887ff0af2) (w 0x103437340af822e 0x13a4264822f0872 0xa2c19146e78796 0x33c004809700fe)) (q (w 0xe6c17585170fff 0xcec2e884250742 0x2be057810d040a 0x145e29787eb0aa9) (w 0x196419384670e51 0x125c25384af0d5a 0xb7c16e82db0942 0x10e224bc80106d6)))) (q (q (q (w 0xd3c24b44a78c02 0x125e28b83cb094e 0x15e429884070d2d 0x3a424b85178b1a) (w 0x135c0f48634892f 0x196629785550b06 0x8bc21c840b0f71 0x1c0c1e5857509c6)) (q (w 0x1f1429d47b98796 0xf2c25387b9099a 0x17f432cc2a10cb2 0x3a40578497021a) (w 0x1a22057c5ab00e2 0xd5c236449786a2 0x1f9c27f435786b6 0x68403e435b89d2))) (q (q (w 0xe2c17c83228bfb 0x1ee61ba84d48717 0x32c00947eb835e 0x20560fb85fc9003) (w 0x135a40bc0e90dbd 0xa842bc85830f8a 0x16040d787348f8b 0x1cd60d087349033)) (q (w 0x1fca057c815015d 0x1fce2528545044e 0x5a610781690ba9 0x84a40dc2270192) (w 0x110c2a483570736 0x1884091812703ca 0x151c29f85030c56 0x10e411381688247))))) (q (q (q (q (w 0x1fcc27a41278192 0xd5e0ca879a8427 0x18ae2be833d0b01 0x5a211cc23909f1) (w 0x1d740f04169844a 0x127416f88168ebb 0x18fc2c047f38a86 0x1b5c350836f07e2)) (q (w 0xf24297857d0746 0xcec21983cb08ba 0x102c11383828c7f 0x128406487590707) (w 0x103c31f87510936 0x7fc3fb807c8943 0x183c19d84a10c7f 0xa422284468943))) (q (q (w 0x5c41b582bf008a 0x5140a1805f00ba 0x61c16f8799091a 0x101c3ac40298796) (w 0xa424d84af008b 0xa63b5880f0796 0x78202ec5b91035 0x168c02fc12103ca)) (q (w 0x95a15fc18702e2 0x34a02fc17100be 0x19ec2568445844e 0x27402e82bf095e) (w 0x2943f984a10052 0x183c3b585b901d2 0x84c08b80d7015e 0xa6057860f01d2)))) (q (q (q (w 0x5bc12a81590245 0x1a04370854880bb 0xdac16c805d02fe 0x149c0ff87fa80bb) (w 0x58c2a7405d80ba 0x17041b582dd00ba 0x150c26783cb00a6 0x176281853f0a8e)) (q (w 0x8942ea8167041d 0x48e029876f09ae 0x1cc15e83df0fad 0x8341b5836905f6) (w 0xd44347875901b6 0x15ec3b784d7044a 0xab401580b681b7 0x56603e81e10372))) (q (q (w 0x103c26983830999 0x734299837282c7 0x1cc0c0818307be 0x1a3c2ea8253041a) (w 0x1d6431f8163044a 0x183c19d881b0192 0x135c0b480da82c7 0x133420384e281b7)) (q (w 0xda415387ba82cf 0x1ad41ac86b50d0a 0x138c0b7c72902d3 0x84e26984db0996) (w 0x8340f2819500f9 0x84c11282bd84a6 0xf2c32c809d00be 0x48c0b180c901b6))))))))) (q (q (q (q (q (q (q (q (w 0x16e430780e900ba 0x176014810d015e 0x7940e6807d0a61 0x8340ca843904a6) (w 0x136431483cb044a 0x43402e85450af2 0x16e430780e90052 0x1d443074029815e)) (q (w 0xa4074849509d6 0xd44373405d815e 0x1742091c4c901b7 0x48c04e81ff02b2) (w 0xd6a091c4f30676 0x1e3c1128123057a 0x13ac02e810d0992 0x183c074802909ea))) (q (q (w 0x1b7a014c0af0b72 0x3a424f805d85be 0x1c02091c5550aae 0x118c2ad80730f7a) (w 0x103c33d84050bfe 0xbec13a84770662 0x10e41b5836905ba 0xd4406485510ab2)) (q (w 0x1a142ae82a5054e 0x13441a8868f0d12 0x155430d8123021a 0xa42ab853d09da) (w 0x29407480af0b72 0xe6c3a384268053 0x48e29981f2815f 0x1c8a0acc22f04a9)))) (q (q (q (w 0x58e215842f0576 0xe3a0e6c785084d 0x17ca0f9c27304da 0x6a4385421383ca) (w 0x18840b581d4844b 0x7ba0b5c0fd047e 0x1bec1aa41ef8e52 0xaf611f8696854f)) (q (w 0x15f41cd82050ba1 0xafe03883cb0792 0xc9c1a3845106d5 0x1ca421f84290656) (w 0x3f411f834f0df6 0x5ac04983278306 0x14bc0f4825304ae 0x158c21980fd047e))) (q (q (w 0xf2c2c1857b0a0a 0x18cc04c862682d7 0x1f1428e825703ca 0xf2c1e4857d08ba) (w 0x8fc07e866300e2 0x40cd83e08133 0x116c1f9824f064e 0x1154094842f0882)) (q (w 0xd3c2c0844107e6 0x72c04e80990fd6 0x15f415f858302d6 0x11742b185050af6) (w 0x10cc1e583c9078a 0x266104823f00e2 0x14bc20582130b01 0x8fc3ac82570676))))) (q (q (q (q (w 0x18aa094c09901fa 0x1d642b2840d0816 0x4a40bf81870946 0x26411f80710a5e) (w 0x77c0dc80b48253 0xa4094809d03fe 0x73c3d841298676 0x3f411f816b84ae)) (q (w 0x48c09d87b08337 0x8fc052822d04ae 0x1d640cd850101fa 0x1c407e823f04aa) (w 0x9cc19e413b847e 0x15b41dd41cf8a22 0xb74236860d05f6 0xd3c1b4836b05b6))) (q (q (w 0x163c2b5860c8427 0xb741e98681076e 0xda41b582d905b6 0x5fc07e840d0816) (w 0x14d2127c759069e 0x84c204836b0e76 0x14ac2808533069e 0x93c29985010df6)) (q (w 0x60c0c0817f01fa 0x7941fb424f8eb2 0x8fc1a7824f04a6 0x264094813b01fa) (w 0x4d2094c23f00e2 0x640d7830f0716 0x174421280b9016a 0x7fc0f081df0c66)))) (q (q (q (w 0xa419d8129013a 0x4d60cd87588253 0x110c3ac840b0425 0x14342c9857501fa) (w 0x4ee0c181810b06 0x1c42c18099026a 0x4a6094853b047e 0x4d607e823f00bd)) (q (w 0x11b41db82ff0855 0xb6416d82dd07a6 0xd3c37d836b06d2 0x4a640a81288427) (w 0x93e2db87a70c89 0x206215fc4030b01 0x14bc3ac809d0806 0x1054356430f808a))) (q (q (w 0x3f411f82570eb2 0x2640228128864f 0x5fc07e821286b3 0x140429982138306) (w 0xc3c19383590a56 0x8fc03880990252 0x3f411f87e6864f 0xda416d87b686b3)) (q (w 0x1d6435a84150b5a 0x14cc157872901fa 0x3f4280852b0ba6 0x4a4187832706b2) (w 0x205411f80710132 0xf2c40d85428133 0x4a607e823f00e2 0x32411386390eb1)))))) (q (q (q (q (q (w 0x3f411f85430a5e 0x3f4250849c861f 0x15240e7854c864f 0x61c1938227039f) (w 0x66c206840b02fe 0xc9e19d823f00e2 0x1d6419382270a4d 0xc9e04c8129061e)) (q (w 0x26419382270a9d 0x73e0e7849c864f 0x61c0e780c90c71 0x66c206840b02fe) (w 0x73e07e823f00e2 0x6040c1812304a5 0x48e11f85010ba6 0x66c09d833b039d))) (q (q (w 0x29419387590246 0x264094830f01fa 0x18fa091c23f00e2 0x69403e413b8676) (w 0x117c129419b83ee 0x17c0c08183044e 0x4ec2a7858300a6 0x4a409181cb013a)) (q (w 0x3f411f8071014a 0x89c2a1405f8132 0xf2c0228526814b 0x14ac0b481ee808b) (w 0x1d6420385330a02 0x2941e580450446 0xaba022c0fd047e 0x29611f852f03d2)))) (q (q (q (w 0x14ac293816f0ba5 0x1d6420385330a02 0x3f402280a50796 0x4d2022c23f00e2) (w 0x150c02983cb013a 0x14fc2a385430426 0x8fc03880450a06 0x11604c805f044e)) (q (w 0x17c022823f0fc9 0x17d437a8012808b 0x33406585da80bf 0x2960fb86c88133) (w 0x1292091c23f024d 0x15a40bf8187067a 0x82c2e18172824f 0x8fc0b587588253))) (q (q (w 0xaf42bc41358796 0x1ebc144832282d3 0xf8c10d85f50132 0x15a4210802307ca) (w 0x102c2c5839b0676 0x8d429884070b1a 0x4d407784d902d2 0x15e4029865d0b0e)) (q (w 0x114298823f00e2 0x161c093858a8047 0x101c206840b0b1a 0xf2c01184390133) (w 0x14c411f80710af2 0x8e0228545008a 0x2e40f080190559 0x27419d81ff0ba2))))) (q (q (q (q (w 0x151440a8022824f 0x843554023808a 0x17a41b8413586ea 0xa8c09a858a82d3) (w 0x14c432e858702d2 0x14c11380d90b12 0x1c401180c90af2 0x1ee209ac045047e)) (q (w 0x100c106858b032a 0x16343ac84050b0e 0x16241e5809d0276 0x15e4029822701b2) (w 0x4d411f80710192 0x1d62011c023008a 0x66c2c540998132 0x14c409d858d0cf6))) (q (q (w 0x15e41e580230132 0x8e022823f00e2 0x10e2022c6990b0d 0x174204cc3cb047a) (w 0x2642f68205015a 0x264279413589e6 0x103420582408133 0x5ae16e836682d3)) (q (w 0x13fc201824f09f9 0x13ac11e8099024e 0x4d4279809d0796 0xa6014802309ce) (w 0x5fc21c80ad0efd 0x2b40b48438815b 0x13a427983cb047a 0x139c01484eb102a)))) (q (q (q (w 0x8d426b40298046 0x14bc0f48582815b 0x8c04c84e6824f 0x132408280da8133) (w 0x13cc04c85ed046a 0x8c273823d09d6 0x1cd427540298052 0xa60148023013a)) (q (w 0x36e27f840509f1 0x5fc0c3833d0929 0x13e427e814702da 0x5a4206840b09f6) (w 0x13c421984e90bda 0x100c0cd84fc826b 0x4d409d813509fe 0x8c27380290132))) (q (q (w 0x10e2011c02309ea 0x1ed42ad40298b56 0x8c28985ab0a52 0x26419d85108133) (w 0xf142d584a7026b 0x10ba0b6c0230a26 0x14f41f883e50c62 0xea40a081470dae)) (q (w 0xaa41b783c50676 0xf142ab84a7069e 0x16ac0b6837b0aaa 0x8c289855d0132) (w 0xa630d802882db 0x4d41ba855f0816 0x8c294816d0132 0x26430080288133))))))) (q (q (q (q (q (q (w 0x26609d80298046 0x4d62aa861d0e55 0x158409a819b0abd 0x8c014855d0132) (w 0x26433d8560826b 0x144c2ad83c90abe 0x694052413b8046 0x29630e80290276)) (q (w 0x1b8a09dc0f109a1 0x17fc401416d828e 0x1a5204cc0230132 0x3243de8701054a) (w 0x1fac26a853d032a 0x2641ba809d09da 0x4d405280290aae 0x3342ec40238046))) (q (q (w 0x8e30e80228053 0x13a204cc2a30959 0x4d627e80a58816 0x5be20584090a69) (w 0x5be0b787750a71 0x1d042e841cf9016 0x8cc39641ef840e 0x102c0f7853a8417)) (q (w 0x73c1c2880b0806 0x190412f41cf8046 0x14c064862f0442 0x101c2cf84fd040e) (w 0x8c2a681471016 0x160429c807108ba 0x13f20f7c1cf0b36 0x7bc10584e1092e)))) (q (q (q (w 0x8c0e785810b36 0x14c438a858a839f 0x73e038845d039e 0x7be333866d02cd) (w 0x82e07880fb0925 0x84e0db81c507d5 0x153c2ce824309c5 0xc7c18980b48447)) (q (w 0x7140e183ed0483 0x8c0e78261036e 0x1dda121c0230402 0x1094192836d0d66) (w 0x44c08780e907f6 0x8c12181cf040e 0x10443248526840f 0xd741118369080e))) (q (q (w 0x81c0f786670eee 0x90c074810f0226 0x8920f7c0710046 0x7bc0e780230462) (w 0x136437f84f4839f 0x15e42c48243021e 0x1d720e7c023039e 0x44c35141ef813a)) (q (w 0x88e0db807c840f 0x8c0e781fb04be 0x82c08184948487 0x1dac22e81ee8207) (w 0x81c121817f00e2 0x73e01181cf03f6 0x7be2a1805309d5 0x362094c1470251))))) (q (q (q (q (w 0x36609482210d7a 0x4a60118031039d 0x73e24e8783099d 0x126a121c1350871) (w 0x30416f849d0132 0x90c21c81670cda 0x8842f3824107da 0x70c0db81c50206)) (q (w 0x9842fc82070e12 0x10c2be40998046 0x1bcc0cc865d0b02 0x150c29784f309ae) (w 0x262021c17f00e2 0x99438480430796 0x17e403882070ed6 0x5c204cc0230252))) (q (q (w 0x2fc107820d024a 0x13d41e5870909b2 0x159c2bc85310a8a 0x1dac04c85850a0e) (w 0x8842fc8071040e 0x8c132817f04c2 0x59c3f7866c8133 0x7142f382a10872)) (q (w 0x43c074822104b6 0x5a60b484e8840f 0x90e24d8407095d 0x1ddc16f822b07ee) (w 0xa8421c81cf06d6 0x3a4103825f0086 0x43c08980710ed6 0x8c09485f90132)))) (q (q (q (w 0xaec0ad87c28087 0x83c1b5836905fe 0x8ac1ae842f0862 0x15ec26b87710946) (w 0x10c1e585430ac6 0x43c0748129074a 0x17e403880990226 0xa141c340438046)) (q (w 0x4741ba8587081a 0x65c221847d0426 0x5c40bf818504be 0x5140a181250b16) (w 0x8ac107820d0546 0x159c2838585074a 0x129426c85450a62 0x13d405f85790796))) (q (q (w 0x1dac021854509b2 0x4a404c810f0226 0x80401185f900e2 0x101c2a740438046) (w 0x44c39040998a4e 0xe843ff821a821f 0x8c40dd82eb0736 0x1b0c2f385d10676)) (q (w 0x13cc2f68696823b 0x19b416f8242824b 0x50e1e5843902ce 0xc1f9847305e1) (w 0xbec14a81630bd6 0xb8c34a834506d2 0x128c33680c105c2 0x158c2bd858309ae)))))) (q (q (q (q (q (w 0xa8428b81250286 0x474118826101d2 0x10c08783a50d86 0x8c2fc80710252) (w 0x1362001c0230402 0x7ec111404381da 0x135a087c0230006 0xf2c2a184f30de6)) (q (w 0x654090876b02e2 0x183c04e807d03c2 0x98408986830c22 0x7ec087825f02fe) (w 0x7ec2fe80230006 0x13fa001c0230006 0x19d2011c4f90d32 0x33a087c1930226))) (q (q (w 0x28a08ec21b0bea 0x28e379822b032a 0x49607e80f70975 0x42607e81090965) (w 0x4a607b80f10961 0x4a425981010991 0x97c0c981148203 0xcbc2c1412984c2)) (q (w 0xcbc2a74143897e 0x12bc1978490828b 0xda41b5814305be 0x5c633c878682b7) (w 0x1bb20a2c1450971 0x56c1b583b705b2 0x594001814502e2 0x56a0b8c3690542)))) (q (q (q (w 0x594001815b869e 0x10b40dd83d0830b 0x65e35683250dee 0x1a740d283750d91) (w 0x4440cb8184839f 0x7d412f826101d2 0x59400181f50252 0x616088872e8253)) (q (w 0x65e0ef83190ded 0x81e09481b7038a 0x4a411b834f02e1 0x7d40948231040e) (w 0x5c411b810082e3 0x4a609481650006 0x41e07d81070965 0x41c24a80f70921))) (q (q (w 0x5c61ba854a820f 0x81e27681250d59 0x8360b280030252 0x6ec0ef829d0d91) (w 0xcbc2b0820f884a 0x4a425d820d064a 0x81a106c1650006 0xc09484bb065e)) (q (w 0x8340fc856102ca 0xb2c1af42078252 0x1524202854e841b 0x27c05084608427) (w 0x100c20285968447 0x93e204859e8487 0x96e2c082df0959 0xa162a786f309c5))))) (q (q (q (q (w 0x90e121824f0b31 0x1602127c2bf0b05 0x82a14ac57d0812 0x25422b420b8e12) (w 0xa960db86c8812b 0x153a156c6710989 0x10410842bb8ef2 0xaf60fc87aa8423)) (q (w 0x1eb201cc0790071 0xe0424140798476 0xafe1e584868477 0x36211ec23d04a1) (w 0x10404140d9878a 0x94603b835a8107 0x5b20e9c04103a5 0x8fc157416d8082))) (q (q (w 0xabe078866c847f 0x362170c4350f91 0x9f414740d98082 0x150c02886a4851f) (w 0x9c41f442e3893a 0xbfe115876c85e3 0x183a142c28509fd 0x187c3b0430f8462)) (q (w 0x8543164327825a 0x161c1e38578842b 0xa7e14f802e867b 0x40c252804309e9) (w 0x1f7418781608087 0xc3e07584d882c3 0x1d5a1acc3f307c1 0x408c435b83ea)))) (q (q (q (w 0x46c227837308b2 0xdf41c083a68003 0x5cc0ae81390002 0x51c31d816d0c5e) (w 0x15f2000c0c9078a 0x7643a441198786 0x1d6a08dc0a1013e 0x10400040c38186)) (q (w 0x6b410b400180a6 0x104022858c8273 0x5760d88216808b 0x19ca0b6c0550f7d) (w 0x13b20ecc5d903e2 0x1be2084c1250212 0x1e2c29e435d844e 0x122400943678082))) (q (q (w 0x12ec3bd807c86e3 0x32c0144373865e 0xa627680f109a2 0x1ce209dc13b09d9) (w 0x3f4264437d813e 0x11a2082c13b020a 0x3f4279413b81fa 0x3f427c43818aaa)) (q (w 0x4ec2ec43838ab6 0xa4065813a870f 0x3f427f4029820a 0xe2e113842e8277) (w 0xe962a483c70a85 0x1652040c0810da5 0xf1c2bf41198232 0x10e208cc1190782)))))))) (q (q (q (q (q (q (q (w 0x1d6c279436786ce 0x33401443a789f6 0xd8c1af4029820a 0x94c2d8879a8753) (w 0x89c11784ce8777 0xf1631b85428783 0x74a14bc2970515 0x8bc3af41d383ca)) (q (w 0xf461ff86d68793 0xf7e05981bf0171 0x14a21f0c4070a6d 0x30c2aa43e38c96) (w 0x30e29e84d10aba 0x1b321f2c81109e5 0xa3c10643f785da 0x13fc1ae84b2851f))) (q (q (w 0xd7602084f509da 0x13cc2bf804d0945 0x13043cb84f4809b 0x89c1284107820e) (w 0xe042bc425189da 0x162407e855c8703 0x108634284ec8823 0x1cfa214c41109f5)) (q (w 0x3ac276442d85be 0x12c221fc4d10976 0xf842ce444181ea 0x111e07a855287c3) (w 0x1252227c2ed0de1 0xaa41a382bf0192 0x51e1548421028e 0x51c2ae87510955)))) (q (q (q (w 0x9ec13e835e828f 0xafe30086a884f7 0x108616787cb07a5 0x132228c35f0596) (w 0x51c2aa84a3030e 0xf0c2ae41478ece 0xb842c141878aaa 0x1f34222860285c3)) (q (w 0x1d9c0208251094e 0x156c370852888ab 0x5fc3b380410c6e 0xd8c1af82cf07a6) (w 0xa3c22a870d04d6 0x4b43e5879e88ab 0xd7a22bc7670412 0x115c13583630842))) (q (q (w 0x51c307828f0ece 0x51e22a82090692 0x108627686910ab9 0xd240a384578aaa) (w 0x11662228578828f 0xf0c22fc4450b11 0x1166003818708b2 0x5fc38b4147828e)) (q (w 0x11ce11383490c6e 0xfe41f6866104a1 0xb2c1af8305061a 0x1142239c22708e6) (w 0x11cc228c26b06c6 0x18dc0c187c688e7 0x13bc27284f309fe 0x89c02084f509ee))))) (q (q (q (q (w 0xb84000845e88fb 0x89c1ec847d0246 0xb86096879e8003 0x1c34000860f0322) (w 0xe140e582090692 0xc8c00f801288bf 0x4b40eb817b0076 0x6c430781910ec2)) (q (w 0xc341fc83ed0002 0x117c165835f060a 0x72c1048349070a 0x60a3847308a2) (w 0x7e1b48417047d 0x61a4800108ad 0x1ea207cc0f90cfd 0x3e4165835f07f2))) (q (q (w 0x6c400940f98082 0xec0d8c1e300ae 0x3e404e812d02f6 0x1ca411e40f98322) (w 0x5ac20983f508ce 0xee436b84ff0d52 0x1c4217843107e2 0x139427d810901f2)) (q (w 0xd2427a84f709de 0x41c081470082 0x1a4420840f9844e 0x644001416b8692) (w 0xb2c16783d303af 0x424135836306be 0x51c0b584f501f2 0xd2421080010702)))) (q (q (q (w 0x622c80010702 0x11fc1ba82cf0751 0x51e1ab83ec81f3 0x9420b5c3490ca5) (w 0x5a211ec35d0336 0x10411e84390cee 0xc141868146847b 0x1f2c1e982cb06be)) (q (w 0x8f40b580c9044e 0x8a0a3c2270002 0x11bc3fc40238082 0x13d4084802309ea) (w 0x51c113800101f2 0x163433b853082d7 0x1f342c38405081a 0x3e40a3816b01fa))) (q (q (w 0x19dc29441478002 0x1f34202840d0ac2 0x51c00080f90ab6 0x5ae18686b0828f) (w 0x156a11ec2cb0b5d 0x111411fc555078e 0x3e40a38617067a 0x1041f240018002)) (q (w 0x183c0c782e0828f 0x51c2f682518252 0x51c06d820909ea 0x1c341fc820c81b7) (w 0x436880da828f 0x8363ad858881b7 0xd5e06482e18af2 0x14ba1aec0410e05)))))) (q (q (q (q (q (w 0xd5c2c1835d04a2 0x126a1aec3490412 0x19d20c2c237030a 0x8de25781930222) (w 0x8dc20382510309 0xd5c1ae87810f9a 0x9461b082090692 0x6141abc12902c1)) (q (w 0x3ec3e68237080e 0xd2412880e905c2 0x1a6a11bc0c906c2 0xd2411b826b07ee) (w 0x3241a482e0846f 0x63c026807084a3 0x136020817f0326 0x14c2df42e1847a))) (q (q (w 0x64c0c784ab00e2 0x1e0411e804102fe 0x9461a4825105c2 0x13407b833f097d) (w 0x41a026c0e90af2 0xd7c11e81930416 0x134106826b06c6 0x9ac1b1835f04a2)) (q (w 0x36c0648237028e 0x19aa026c0010692 0x3e401140db8596 0x8e00086d1009a) (w 0x58406e81f50c09 0x82e1b081290c1e 0x11410585bd0f99 0x13407c80010412)))) (q (q (q (w 0x82e3ed8530808b 0x13407c85870cee 0x1f6c297420d808a 0x183a11bc57d0cee) (w 0x126c09481fd0c0a 0x37408884a9081a 0x9460c9867481bb 0xd5c0c2840d0952)) (q (w 0xd243c080dd030b 0x3ec0c240dd8412 0x8dc3e680dd01d2 0xd840118045041a) (w 0x8e02680f90002 0x11611e825d0be5 0xc1418687df07d9 0x1360c7823d06be))) (q (q (w 0x61622e80dd8c1e 0x61407c880701b9 0x61606d835e81bb 0x4441eb833f00d5) (w 0xb4416782cb0326 0x406e802280d7 0xc140b540018412 0x3763c084aa8047)) (q (w 0xbec16d82dd08c5 0x15f4206852e82d7 0x8de0778440841b 0x14c212ec10906d1) (w 0x177c21c42d18dc2 0x836106843885c3 0x6440cd845908a9 0xd0400185a10536))))) (q (q (q (q (w 0xcfe000830904f6 0x1c2419f80f901b5 0xd7c13d83610682 0xfa219fc0010612) (w 0x1c341e7826b083e 0xd7c16783130b42 0xd5e19f80010612 0x97419e820b0b0d)) (q (w 0xf3c20f83ed034a 0xcec2d083250692 0xc4c1ab80f9067e 0x4184835f059e) (w 0x183c40387a28417 0x1ac14d817f031e 0x50410582090082 0xcfc1ab80f90766))) (q (q (w 0xd7c2d08521059e 0x4184836104f6 0x136407784f48003 0x1622105c1050aae) (w 0xba212ec5790786 0x1541c3433f8322 0x9dc13c835e86af 0x200a000c00104ef)) (q (w 0x3fc264435d8c02 0x3fe21f82370966 0xd02028c0510ca1 0x8de13d83090e1a) (w 0x86a1a0c5150a31 0x46c0d843a98352 0x4b43b0817b0076 0x101c404411b8322)))) (q (q (q (w 0x51c11e87268363 0x46c29381b10a9e 0x13ac353849d0322 0xaa41e185450a7a) (w 0x46e00085430a96 0x15e42c486030d51 0xf5e3c084948773 0x1a9c21c82a907c1)) (q (w 0x12bc0d8849a87eb 0xb841eb83f50956 0x6c62dd84a70772 0xa2404d87330645) (w 0x2f406680cb0c4e 0x2b41d443d78692 0x35c0ad83d707eb 0xf0c06e43d786c2))) (q (q (w 0x3743a383d681bb 0x46c1a481b104ba 0xdc40a4878481bb 0x4f40f18525013e) (w 0x46c06e81af025a 0x1d2a06ec28f0e1a 0x8d41a041af825e 0x6c60c881af0bae)) (q (w 0x3761b0811b01ba 0x46c06e81b10ecd 0xc15d40dd86c2 0x46e00080dd0692) (w 0x46c38685a1028d 0x1c422e82e08237 0x8841d441b18c3a 0xf843ad80bd003e))))))) (q (q (q (q (q (q (w 0xda2147c3490872 0x5ae1a182d502d6 0x1d6c062828f0b26 0x14c21c83e10552) (w 0x11741ec81b10f52 0x46c30e80710772 0x18741ae834901ba 0x28432241b181ba)) (q (w 0xfc400428f8262 0x8d416ac5b706ee 0xd840d8828f851e 0xb2c11b411b8236) (w 0x51c184833b06be 0x13aa08dc11b028f 0x14f42a281b181fa 0xb862d583b8846f))) (q (q (w 0x3f427d85ed0d51 0xc2415f855c8613 0x46c1c085ab05c2 0x46c11b828f01ba) (w 0x3760a3800106c2 0x9ac1b1827b0309 0x10b424e411b81ba 0xd7c2a2823d0322)) (q (w 0x41a485430a7a 0x1a4c06e826b06c6 0x61608d80dd04d6 0x3f43ad80c502d5) (w 0xaa42a284eb03de 0x152c2a3853d0c1e 0x41ec83490a86 0x1a4c0c280dd0232)))) (q (q (q (w 0x37606e826b0236 0x4a429382470e05 0x374026860f0a8a 0x42a1854b0786) (w 0x89208dc0010a9e 0x374026811b0466 0x1ac171411b86c2 0xf0c154854506be)) (q (w 0x1a4c2a1854b0c1e 0x46c0a3826b06c6 0x3741b08001009a 0xa24097839481bb) (w 0x145440083408237 0x3340658626825f 0x51e0a48012819b 0x3e41d2821306cd))) (q (q (w 0x1340b5c00101ba 0x4a41238438809b 0x5ac07c85450426 0x150c026860f0796) (w 0x17ea026c0dd0002 0xe7a0b5c2cf058a 0x36c1af8305061a 0x37407c827b009a)) (q (w 0x10e43888168809b 0x14f440984ea81b7 0x6161d285490a4e 0xd7c0f7c3050931) (w 0x8320b5c16b0427 0x161a106c80702a6 0x50406d422585a2 0xb1411e83b302fe))))) (q (q (q (q (w 0x8340f7835f059e 0x126206dc80702a6 0x36c03841ef8626 0x3e40c2815302d6) (w 0x36e00080dd009a 0x1341af87270045 0x1274028860e8047 0x50411e806b031e)) (q (w 0x8c16782c50766 0x150c1d285490a4e 0x3e402683610002 0x606d815301ba) (w 0x7bc10980450fa9 0xd8406d80010466 0xc4c3724001809a 0x6000804d0cee))) (q (q (w 0x1632011c0fb0f01 0x3f427440458276 0x804302404d8a62 0x613b800080a3) (w 0x167a035c78d0b05 0x14ea06dc4070816 0x37606d85390806 0x3e62c183c30b39)) (q (w 0x4ee1a382d306d5 0x78c09e809f0025 0x6843c281de82d7 0x7be1018724830b) (w 0x912106c27305e1 0x740bc42138406 0xcec38c401d82ee 0x8140e5816f01b6)))) (q (q (q (w 0xcb4153423781b6 0x1e416c836b0b5a 0xe6c0bf818307aa 0x142c2b885910c42) (w 0x79c0e5816f01b6 0x162c11b84c501ea 0x1c9c1e88280848f 0x6442e583d5059a)) (q (w 0x36c2b9839b067e 0x10d409a824700e2 0x1382123c1cb02de 0x3d419b427781ca) (w 0x11b213dc237098a 0x1cda144c329065a 0x162c123825b04f6 0x72c09a816f01b6))) (q (q (w 0x162c02e8580848f 0x17611b84c501e6 0xb9c140872703dd 0x12b40c9847505d2) (w 0x36c2b9839b00ba 0x91c2af81cb02de 0x109202ec1cb026a 0xbe206dc1f90d3e)) (q (w 0x68c10b4135860e 0x1bea0f7c01302df 0x164412b825503da 0xdaa10bc4350a16) (w 0x91e16d8237869a 0x13142c0821708da 0x4a42af80fd0006 0x14e42b8859102ca)))))) (q (q (q (q (q (w 0x9ee27e858b00ba 0x11b423b82170661 0x103c2b8859104ea 0xacc3a18280842f) (w 0x79421383a1042e 0xc9421a857304ae 0x162c07e805d0a72 0x7f414c421789fa)) (q (w 0x14e419282170abe 0x10d413d807100ba 0x7ec2d2855e842f 0x1054262809d03c2) (w 0x90c2cf812d065e 0x1c427e858b042e 0x17429c843504f6 0x90c0fa876083f7))) (q (q (w 0x4a4038818f0ae6 0x10d42c5805d0a72 0x1f7c0cb42178abe 0x1c40c786eb038a) (w 0x7f421a858b0252 0x17429c855f042e 0xadc0c481fa832f 0xdb41b582830652)) (q (w 0x27426286a505ae 0x10cc28585710b22 0x65c2c5805d0a72 0xc9424641898b2e) (w 0x6240ef81bb084a 0x12b43b3825b0b02 0x162c009824b09fa 0x15cc3b08197049a)))) (q (q (q (w 0x14e40bc804b0256 0x17429c816f00ba 0x39435984e08097 0x10941928727047a) (w 0x15cc0db81bb0372 0x7ee2c5819701fa 0x10bc11e835104ed 0x71c1ff8281044e)) (q (w 0x10941d083f1038a 0x15342b98319084e 0x7ec0ef858b032e 0x52401a803f09fa) (w 0x4ac2b9816f0026 0xd6025805d0a72 0x1d3401fc09f08f1 0xd40bd803b03c2))) (q (q (w 0x77201ac05d0a72 0x28401f404b900a 0x1c6418d8612807f 0x5be02e85390736) (w 0x12b412d804f0311 0xd42c0816f0322 0x162c0cb84fd01fa 0x153431b8196809f)) (q (w 0x13f407e817f0342 0xd40ef858b032e 0x7e402e8539009e 0x188201ac05d0a72) (w 0x14e404e84fd0212 0x65c126858b00ba 0x5be0968132809f 0x17429c80350486))))) (q (q (w 0x77607e84fc8313 0x1314084817f0e79 0xfc04e803b09fa 0x90c2cf812d0312) (w 0x162c02e8539006a 0x12a01ac197049a 0x7742c5403f83f2 0xca413d404b832e)) (w 0xd4291858b065a 0x313 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1990877),(1,1425561),(2,15089733908562725388294),(3,16308363294),(14,1035927981665935530),(15,36573585126059736060657695),(16,16443097184),(17,436899746691670033),(20,7084391982655930638369),(24,1581119),(26,133052651987058),(27,436884901674221593),(28,103366643605651),(29,96768768655499),(31,136904701304998),(32,516155),(33,10470162465),(34,136347495440417),(37,133048893849633),(38,100059920646177),(39,8928904240647748649008),(40,106115489980569),(46,133048893849655),(47,58639839069355527435075730),(50,106115154436246),(53,136355683147854),(56,11677450286),(58,8117414157133615882380),(59,516126),(60,292766964819157017),(61,116009685147786),(62,101167352135833),(64,116010826260627),(65,56826302338070299785011226),(71,1012654900665982928595003260938),(74,101167351931027),(76,1116994974384054330),(81,1094428039724654621),(82,100063545024542),(86,103916398821404),(87,1121523313157087264),(97,8633941019889576411200),(102,842259452384034894),(104,12483526811),(105,1094428039791992863),(108,58337460022442542435262478),(109,136903694672038),(110,136355683680375),(124,136355146301551),(127,105563586494497),(128,85772108308513),(129,85771571437601),(130,105563586043937),(131,10201727009),(132,105563317608481),(133,134705946517679),(135,12953264273),(140,15705358447),(141,127008761045127),(142,846779546229506194),(143,1819509227992186914),(145,4353724367809980661791),(146,864774697848676383),(147,1116992768381034553),(148,106115153797167),(151,73449401725068867697614982),(153,12282282134),(154,134706416476306),(156,102816686727315),(157,4095614084110212136986),(158,100617260753031),(161,1116976276981882958),(162,9150422813660022513722),(163,7158178969948368552070),(167,8670843516337842946223),(168,1062978719843827886),(169,1491007),(172,292768063861030941),(173,1116976280136065056),(174,133603012305043),(176,106115154313262),(177,287234129338191203542279716930),(179,1116992773615968284),(180,129204831051806),(181,7158160957199395111050),(182,1058442681200550027),(183,127005875363990),(184,8966158076143817539642),(194,102816619511958),(195,128655746261056),(196,8928760122709215936537),(197,119309226221622),(203,133048893849664),(205,16308953241),(206,36272091640008663909163026),(207,1378164162030886930),(215,1040428282691068039),(216,837722861367410721),(230,1121523865061122218),(231,9187573052621773529262),(233,833229156942012438),(235,11879522449),(236,58034047809302028981575737),(237,133606165790750),(238,1089933788496535585),(247,873799495061684358),(249,15571148995),(259,100611824025647),(261,12886179873),(262,16376553667),(263,1121515066820583598),(264,32438948806682),(265,136902151200943),(266,136355147202736),(271,1040432681274720431),(273,124806851911818),(274,1035927977236103230),(283,53331683287072),(284,616524970751602267147177558046),(285,32947139672586426409041964),(286,14832738480),(287,126456723005504),(288,950360687183601812),(289,136355684073591),(290,106115422945455),(291,53331616178208),(295,136355683164238),(296,12953321617),(302,15704383584),(309,15705358563),(314,14794739153262386675778),(322,1116994972639232050),(323,8744815164959368052930),(324,123314123386405014953541657),(325,126457260597382),(329,127556839334064),(330,133056342974542),(331,128108541304966),(333,995414828620726448),(334,16711999639),(335,96766688043142),(336,1278045),(337,517946946456313882),(338,1035931830493569198),(342,73145620441883905851064344),(343,53331682910237),(344,13691871370),(349,9150422813659686715424),(350,136904768413846),(352,544999333096251417),(355,129207784546474),(356,7158129430351393734795),(362,73449401725068868234485894),(370,14462612188244159823888),(373,16443203723),(383,66528171483165),(385,133055471313042),(389,1121523863584702640),(391,702614320642777113),(392,73752592536779443454320793),(394,136905573990553),(403,1040432681274704047),(409,869298093920854161),(412,119310703411353),(414,15435948128),(426,15052993577442286829634),(427,475421870977296535680889659425),(428,545000433816191026),(429,106115154313373),(441,475424290009419273973805875263),(444,16242229475),(445,16242262243),(446,102816619479187),(448,12885540897),(449,1035933474257379361),(451,7084207325725359611937),(453,63777848959035),(460,31738066351074600693334050),(462,12685074598),(465,1121523315976356014),(466,126456320352314),(467,128649034711066),(471,136905574113464),(476,1117021362662932542),(477,453131391495040714955578146842),(479,544998783004975133),(480,102265050898493),(482,837712416006864928),(484,2398355982997856165913),(495,972865490711134344),(496,1117021362663121002),(497,9150449851754151936057),(498,128650779803678),(499,1099011912359174291),(506,1094477524123631644),(507,116004651229215),(520,1053947873034772511),(532,128655746220065),(541,14351864145614343323654),(542,1094498968359362743),(545,1842027226129039394),(546,1094428040127537183),(547,878307482668359705),(550,3350805),(551,14160224285),(553,14499591248083033849922),(557,3186995),(558,15704383535),(560,124804368777350),(562,833201669352685600),(563,14942313105852063088706),(564,80273610948638),(565,1035908187906162790),(568,129205167055002),(573,702641815480746012),(576,12550750362),(578,1053922586415644778),(580,1990851),(581,544971292731129894),(583,684613670324084766),(588,136905506832571),(602,102816686727318),(618,1094498966547349654),(647,136905507004632),(650,846779546028187787),(653,64877628997679),(655,66528171753532),(672,837749804301860922),(720,121510599205058),(723,1117019161626460249),(724,1094503917638443206),(726,436897547735801887),(729,544999333566021687),(730,828762948495417479),(733,12886392895),(734,136354878374007),(738,436884901942722591),(739,4464643520833666670617),(740,436884901942722585),(741,136905037242544),(742,1044962122311065775),(743,75263971064079190686351406),(744,136904768422041),(745,292766964349403167),(747,873801142584434822),(748,864771402066083904),(749,80273610948704),(750,1040432131049119914),(751,136351656632398),(752,106115422937263),(753,819735405792378934),(754,1040432131183337622),(755,136905573728409),(756,1116998272918749241),(757,14315123807345938333762),(758,136351656632350),(759,846779546028261515),(760,1053969871388590215),(762,103366643826827),(763,6899852479376994861102),(767,1117025761380720704),(768,1116998272918937664),(769,136351656632416),(770,106115490054319),(771,1094504467595583658),(772,1094503917571162290),(773,106115490046128),(775,12483674158),(776,12483674175),(777,1044962120432017583),(778,1040432130981970062),(779,15435948062),(780,15704383518),(782,12886327359),(785,136904834932766),(786,783706608773414958),(787,80273610948686),(791,32989308600346),(794,292768064397901853),(795,35738087718944),(798,797172872333721632),(801,12550873242),(803,136347294523422),(806,103366643630227),(807,4464643554371321651225),(810,129207784136843),(811,129207784038539),(813,1116999922856960055),(815,4353683833214512390169),(818,1103448437078949944),(820,134156727763091),(823,16712007896),(824,545000433816240184),(825,684627416971264024),(826,12953452704),(827,136905506881719),(829,66528171900990),(830,1099011915513651410),(832,136904701509808),(835,515019630702589490791522238489),(837,495454789460156458),(838,16443203754),(839,53331817357341),(840,481935742965604383),(841,136905506963643),(843,64876488146991),(844,66527836299326),(845,16309305554),(854,6510280736),(855,7158183480145401471146),(856,1121530463943065810),(857,53332219789341),(859,114905475416096),(860,544988887400054809),(861,106114684551321),(863,1099011915513651378),(864,1116992773347090489),(866,59379802447931),(867,119303521927200),(868,1035929081647349934),(869,53332219781149),(870,50583038287903),(871,1058448728716075162),(872,136905506881729),(874,8670987639222433071242),(875,136905574113496),(876,8523413684433464967302),(877,6510231626),(878,10402627666),(879,6510215200),(882,136905506832567),(884,133606435250386),(887,136905037242576),(888,5503180829),(889,32438948716573),(890,101167352135815),(891,1121530462130938039),(893,15089887047995372142626),(894,66526963302425),(895,58829173940253),(897,66527835963447),(898,15503999177),(899,96768767647783),(900,12953297049),(901,1053945679448522926),(903,136905573728345),(905,526984384495378458),(906,63229301080119),(909,63777848959005),(910,66528171532317),(911,7158129430352400441490),(912,106115422748825),(915,136903761952962),(916,14905419607257471377442),(919,106115489857681),(920,1022381994384711730),(921,14160723994),(923,16711999704),(925,136904701247569),(928,1121524412534538294),(930,102816619405466),(931,14563418144),(935,1058449279075868826),(937,129207784259722),(938,102816686727334),(941,58830046748698),(944,8523269561548874842287),(945,102816082509963),(946,1040432681274695830),(947,12886081569),(948,58830449401898),(950,66528171491357),(953,8929021365024385925136),(957,12416393279),(958,544998783340478493),(959,15705374896),(960,436899746691678225),(962,12550873258),(963,9150287705671201398812),(964,106115154444445),(965,532543),(967,10469466139),(968,1058470169796796554),(969,1058470170803527855),(970,12214599743),(973,32989308665882),(974,7158165463547868733606),(976,65289410570967669760229521),(978,9003105586046356045980),(980,1116992770528493598),(983,106662896787594),(985,1099011913835569335),(992,1058470169058599051),(998,7919747131),(999,35738087784480),(1000,517949695235383327),(1001,7822338328239730204809),(1004,1053969321632858279),(1007,12953477295),(1008,517946946456313887),(1009,66528171794492),(1011,4464404833902378016800),(1012,133056611369071),(1014,828762948562706567),(1016,133603213418650),(1018,1121530459982667808),(1019,136903694680243),(1020,7785422908),(1022,85767141990461),(1027,15435948079),(1030,33247747710413410991972366)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1968179,get4 s1968179 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1968179 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xd429180530b01 0x1ca402741e189fa 0x162c1a58368809f 0x20342e941fb8096) (w 0x13c0f68729023e 0x65c219850b0b22 0x27426280350a46 0x12c0f0805d0a72)) (q (w 0x1602027c43509fa 0x7ec027846705ba 0x16441b683690572 0x13e025858b0ae2) (w 0x8dc2c582db0b01 0xa22025c04b0b16 0x60c0c0804b0886 0x274262804f0312))) (q (q (w 0x14e428585710b22 0x148c0cb858b00ba 0xdb42c5404b806a 0x16442218354809f) (w 0x60c2c5850b0ae2 0x65c01a85230302 0x13c2c082dd06d2 0xc26241e18b16)) (q (w 0x164437d81ed03f7 0x95c12a80350a16 0x16441aa8197086a 0x160416e858b0ae2) (w 0xda40f0858b009e 0x1fdc0ef404f8b16 0x14e4121804b03f2 0x12e027832500ba)))) (q (q (q (w 0x17601a818903f5 0x1a042cf832f03f5 0xd42c5805d02fe 0x162a01ac04f0096) (w 0x77401a82d90dbe 0x10e401ac58b032e 0x13e34b85808097 0xb2202ec2cd0765)) (q (w 0x1e2c3434189801a 0x4c0fc8138832f 0x16ec2a9861d0256 0x155a0eec0410a7a) (w 0x6b40ee856106e6 0x154c30e812b0026 0x6b6020853d0b76 0x4ac00986430271))) (q (q (w 0x16ec020853d0aa6 0x1acc2ab41dd8c3a 0x32c3bd84d101fe 0x4c0d681dd0272) (w 0x4ac020853d0aa6 0x14f40a485bb0c3a 0x1342065c61d0082 0x8d42b0855f0efa)) (q (w 0xc7c21287b30442 0x1e1434682190632 0x14f40d080cb030a 0x17ba065c5bb0082) (w 0x5f400d85d9073a 0x32c1be861d030a 0x6e020853d0b76 0x6c0a481a102d5))))) (q (q (q (q (w 0x10429e85530196 0x6e2ab85bb0c3a 0x1342050c0a10bb1 0x81c2ab40cb8eda) (w 0x5f61cd81f281ff 0x8420d6c6c107c5 0x1e2c00d41dd8332 0x7ee093825683c3)) (q (w 0x10e20fec1270aa9 0x6dc1f6421783c2 0x8cc1994237838a 0x15c01580688497) (w 0x4fe09f839880d3 0x137a126c14b0039 0x7a429e425b86a6 0x30426f41e98a9e))) (q (q (w 0x496092855684ef 0x1f3213dc6030871 0x102401a42838816 0xa661248076851f) (w 0x2d2153c10d0f41 0xa6a030c0b700c2 0xa3c2c3429b8b42 0x3dc261428f8872)) (q (w 0x492159c4f90b0e 0x42426084f501ea 0x176161805c824b 0x4d618181350849) (w 0x1d9a15bc34f09e9 0x1892031c0e900c6 0x17d401c85db0252 0x8c40d086f503be)))) (q (q (q (w 0x160a01cc1f50bc2 0x3a408884af0f02 0x67215cc34f06b6 0x10bc03982fd07ba) (w 0xa14115834f0d1e 0x153c15c84e30396 0x3a40b040738072 0x7d43ef807c833b)) (q (w 0x1d8434c85a68457 0x4ec3c08491031a 0x12f425980c90286 0x7d40398369065e) (w 0x183c0ce822b0082 0xda2039c34f0072 0x5120cec34f033a 0x183c039819d0456))) (q (q (w 0x63c3c440738072 0xa3a0cec09d022a 0x15403d833d046e 0x2fc317814102f2) (w 0x1d843ce84d90442 0x6740c6811104be 0xe42a2804109ea 0x58203dc56903ea)) (q (w 0x1f7c0ef40bf82ca 0x1ee0fa80bf00f6 0x71418c86f700e5 0x1ec0b2818f04be) (w 0x362032c06503ea 0x4a4307407380a6 0x15e203dc0650072 0x151427a858900e6)))))) (q (q (q (q (q (w 0x19401c860f00f6 0xf34305407383ea 0x108c1bc82a502a2 0x2fe0fa81cf075e) (w 0x19401c851b0c1d 0x18442c5858d0806 0x19403d8021017e 0x1b2201cc0730072)) (q (w 0x8401c81a50d7e 0x1cc0fa806500f6 0x3a412881068073 0x1ce14c843880cb) (w 0x10e4018c03103c1 0x2fe38d84e280f7 0x4c23082710879 0x2560fb809481b3))) (q (q (w 0x752094c00f0311 0xdfc09f41618492 0x62603b83e4827f 0x5e2020c0410775) (w 0xe6c185419d8296 0x7d60908160839f 0x8ae02483390165 0x92627186ff0b39)) (q (w 0x94626e86f309f1 0x1c20e7c17d039d 0xc3c260428f8062 0x1ae427f42a58202) (w 0x1bf427f42b989ea 0xb0e35684f4857f 0xafc16183250ced 0xb0e25984f50202)))) (q (q (q (w 0x1de27480770791 0xb0c03b86d109d9 0x13d42648101057e 0x40435683250966) (w 0xf0c13b407789ea 0xa941b442778276 0x30409d42c380ee 0xb260968394858b)) (q (w 0x4c0a682870c0d 0xbcc08d82cf8b52 0x19f41ba82f7063a 0x32409d42d1841a) (w 0x1f7c0d48383074a 0xf2c03883c7000e 0x1b3c1d242d3886e 0x1aea16bc0bd0192))) (q (q (w 0xe0c15982dd831e 0xb4c16b813b01d2 0x1c1688587069e 0x10dc1e58071078e) (w 0x12a40e2872e85a7 0x4ec01180e90706 0xb861e38587000e 0xd3c17081bb05ad)) (q (w 0x1c41e380070b0e 0xb5e16984370796 0x122417b831d059d 0xdd408d83fd0dd2) (w 0x1c416982d7059f 0x152a169c4370796 0x9dc05e80c90fe2 0x19213bc3c30276))))) (q (q (q (q (w 0x3a420882d785ba 0xb4c12e834f04ee 0x10dc1e583c300e2 0xb5c1c04277800e) (w 0xfdc2a142d381d2 0x1ab216bc231046e 0xb5c02882dd8286 0x4640c7877f0736)) (q (w 0xd3c21b845d00e2 0x55436e864285af 0xbb41c481770076 0x7040da83ed07d6) (w 0x2f406083f482ab 0xbb433283ec85c3 0x10cc0d482e1068a 0x3e41cb8277000e))) (q (q (w 0x150a170c1190736 0xc9c09382e10f9e 0xd3c3bf839b02aa 0x46416982d70aaa) (w 0x15e421b845d00e2 0x7ea093c277000e 0x5ac08d85f10736 0x8642fa812f02ea)) (q (w 0x6a412a82210ffa 0x49c0bf86370a86 0x15e400382d70aaa 0x1c42b2811905a6) (w 0x49e13b843708ba 0xc9438486d10285 0x7ec362855483f7 0x1ab416c83d3076e)))) (q (q (q (w 0x15520fdc34f06d6 0x5fc0c782558c6e 0x28c26b82d303f6 0x9dc2bc80070a86) (w 0x155431e871e800f 0xfb4110823105ee 0x6a434686cf0432 0x9dc2b2843705a6)) (q (w 0x1e09380070296 0xc7c0f584d50a5d 0x160c0a1869b0836 0x10cc1f883fb0376) (w 0x201c1ba8003097e 0x49c21b800700e2 0x542051c2770af2 0xbcc0d485a9050e))) (q (q (w 0x28c33e83eb063a 0x201c1ba82770aca 0x49c21b800700e2 0x12cc15f84f4800f) (w 0x49e1e0801e8147 0x354068803301cd 0x2d4089802e8067 0x6cc1f7402f816e)) (q (w 0x7c12440d185ee 0x7642bb401f845e 0x3a4071820a82a3 0x11602285608367) (w 0xb0a0ecc1e90a4d 0x10342a441e98e1e 0xf142aa41fb8a4e 0x12cc0f385c8845f))))))) (q (q (q (q (q (q (w 0x13d427484eb09da 0x12fc113807883cf 0x1e629785430aaa 0x76a124c0070871) (w 0x8aa0edc4f30d16 0x8d409780e70056 0x43404480030002 0x1c3ca827a821b)) (q (w 0xe40f08248825f 0x70418f83ec8457 0x87e0d2821f0bca 0x15140ef81bd0e15) (w 0xfb43e78375063e 0x161c10f802107d6 0x13040f8822b080a 0x6940cd8557024a))) (q (q (w 0x862c6812f0072 0x10e4206850f0b0d 0xfb418986770a62 0x841fd8031000e) (w 0x108c1cd8224825f 0xc409781a5036a 0x86003802107f6 0x7040e2819304bd)) (q (w 0x98407483fb02b6 0xa097c1c1038a 0x714010812f0c0a 0x3dc0ad412f8382) (w 0x113c1f6421f898e 0x97c08881b509c6 0x34c2a7411184c6 0x64c08882210462)))) (q (q (q (w 0x1bf2069c4ff043e 0x54c381411181ee 0x44425b421f81a6 0x28a069c0d3043e) (w 0x1d1a069c0d300ca 0xc4c11b826101d2 0x4bc06982030da2 0x1e92069c0070042)) (q (w 0xf82088c1a90462 0x17b40b382d10dfe 0x54c12485bd0bbe 0xc38482010bce) (w 0x2da069c12f01a6 0x2ea097c313063e 0x2e205dc0b10632 0x6e41f68313063e))) (q (q (w 0x7a05cc0bb038e 0x16f4300816705a2 0x1c11784390bda 0x34c10581e10042) (w 0x70c08e401f8542 0x6a41f682f70482 0x5fc00185e7003e 0x2ee06981d7022e)) (q (w 0x10e4300815902cd 0x78400380bb07f6 0x2ee069817f0416 0xfb400f82f70239) (w 0x7040de81b5040a 0x7e001817f0176 0xa7c00c801702f5 0x7c00180b9002f))))) (q (q (q (q (w 0x2ca00cc0d3022e 0xfb4189831f002e 0x640e081b5037e 0x34c08b801f0006) (w 0x4c3ec803a802f 0x10e200cc26b035e 0x78400382d10b7a 0x19a201dc00301a6)) (q (w 0xec00c40b385ee 0x83400b801f0006 0x49c06140198166 0x4c09b81db02da) (w 0x5e40bd802b0282 0xc7c1428061025e 0x6a40dc81b50626 0x641f583e9032a))) (q (q (w 0x34c1058021000e 0x83400b801f0006 0x62200cc0b30542 0x5b406181270bda) (w 0xa14097802b0026 0x6540d481b9036a 0x641b783eb07d2 0xc069820b0042)) (q (w 0xa841068017003e 0x8142f340198166 0x49c05f40198032 0xee0f080c30f52) (w 0xc8c030838d02f5 0xbdc068809704d6 0x5c00f803b023a 0x7140e381c10376)))) (q (q (q (w 0xfec1508369064a 0x82c00c83f10006 0xee003802101a6 0x184015813702f5) (w 0xb3c0b687af016e 0xa841b483250076 0x640e081c70912 0x84001801f002e)) (q (w 0x59a00bc0d30416 0x1c10b86010c6a 0x34c0d6820b03c2 0x11942124019802e) (w 0x82c0f083ed0626 0x7e00c83fb01a6 0x8400f81b503d1 0x6415083fb002e))) (q (q (w 0xf040d4811c803f 0xfec059801f0442 0xc94358401f8032 0x134437886cb05da) (w 0x1dc00c801f07f6 0x5e0698021002e 0x101c30084450a9d 0x111429340198872)) (q (w 0xebc21c80190c02 0x6a4010800703c2 0x34c10b4019836a 0x1fd42de401f800e) (w 0x6d40dd8021003e 0x660dd80d30032 0x62019c03301c1 0x6dc0d5803301d2)))))) (q (q (q (q (q (w 0x400b81a90372 0x1ea42f381e68033 0x6ec0d481b50032 0x6606981e1000e) (w 0x1ea421c840d0471 0xee15b84e909d6 0x1da421c816909f5 0xe9a030c69306de)) (q (w 0x18405180030296 0x86c10c80bd0282 0x13b415b803b046a 0xf8201dc1e109e6) (w 0xd143ad82ed0c12 0x177c1a780618b7a 0x86c05e8021003e 0x2ce00c8017046a))) (q (q (w 0x2f41a787330931 0x6411a80b30436 0x5c2059c021002e 0x1b341a181fb0552) (w 0x177c18a8078816f 0xfb41768313016e 0x5c00c803b07d6 0x2cc003802101a6)) (q (w 0x3240304079803e 0x1e41fd85df0132 0x34c00b80190076 0x7c05980070042) (w 0x2e200fc021069e 0xff40e080490fa6 0x6411b83ed01ce 0x1224044876701d2)))) (q (q (q (w 0x5c069801f024a 0x6f401940198002 0xc7c17b8241021a 0x49404484890032) (w 0x5c00f80e90ece 0xb7200bc00101a6 0x1c4051817300a6 0x61416a81410256)) (q (w 0x4940f08021000e 0x19dc13880390336 0x6f40f181210626 0x5c0d2831f03be) (w 0x49422282ba800f 0xe418986770336 0x841a78021002e 0x158437e84ba8033))) (q (q (w 0x66c09280210032 0x5c18986770072 0x28a003c0070033 0xe4003801f824a) (w 0x5c18986770336 0x1dc08e8018800f 0xbdc0ef81bd000e 0x5c0cd81a5063e)) (q (w 0x66092815a800f 0x1e1c0a280c10105 0x8ea01dc2a106d2 0x10ac13482fb0452) (w 0xd143fc82470d22 0xda414681450286 0x39405e834f06d6 0x7c00c803b008e))))) (q (q (q (q (w 0x5740ef805f0446 0xfc40e081c70912 0x8dc1f686e507de 0x6940cd8125000e) (w 0x401080170072 0x41c38480428003 0x2542da8012800f 0x8c4131401783ee)) (q (w 0x13b411384ea8033 0x861e184de803f 0xee060878f099d 0x90a010c02109ad) (w 0x9bc1da40438002 0x1a02029c14b04e6 0x176202fc5cb059a 0x10e2030c0970136))) (q (q (w 0x3bc23d4077830e 0x1e0424940798bb2 0x25604e87648107 0x84204cc0010069) (w 0x8c402840a38282 0x10e40ad825c80a3 0x2cc0aa80dc8167 0xd3c1dc40b3842a)) (q (w 0xe402880310166 0x4543bf82330c0a 0x14610980e900a2 0x17dc1f386710b15) (w 0x2ce0b286030b1a 0x10e205bc6fd0559 0x2de01880b701f2 0x2cc04881f502ed)))) (q (q (q (w 0x2dc27a85310982 0x7040d7811101ba 0xe5c01c8203042a 0x144089824b01d2) (w 0x1dfc33a825903ca 0xa6429c4051848a 0x12c059c1e10072 0x2cc01a804e8097)) (q (w 0x63c02840358a46 0x1bbc0ba805c809f 0x1aea028c3bd00be 0x3ec262855f0ee6) (w 0xd407480f701fa 0x138411a854c80bb 0x1fa43a780c10192 0x12c01a80c90a9a))) (q (q (w 0x5d41c84035817a 0x2ce3a7821d06f6 0x17405bc34f0275 0x162c0258581006a) (w 0xc84309403589fa 0x5dc2f283b3079a 0x176430a803d025a 0x12e2f2809f0072)) (q (w 0x5342a9812d02d5 0x12e09e80390096 0x12a02ec1b5064d 0xf341d8409f834a) (w 0x46c0d18013007a 0x12c01c85530b9a 0x17fc1ac403d8c2a 0x654096803f0ac2)))))))) (q (q (q (q (q (q (q (w 0xe404f80350096 0x4ca01ec03d06de 0xf40a681a30142 0x174025812d0072) (w 0xf601c85130096 0xdec1c281cb0b9d 0x1da01fc039007a 0xf400d803f0bfe)) (q (w 0xd200dc0010072 0x6c2ad40018002 0x48c2a1403f81fe 0x195c158404b8d2e) (w 0x52c0ce8793058e 0x1de035841a80bb 0x100204fc48f09fd 0xf641bd40a187b2))) (q (q (w 0x2ee1ec83788173 0xa5205fc4890069 0xf6412740c387b2 0x34e1ec80dc81a3) (w 0x4d2035c3d900d5 0x36401a40dd87b2 0x2ce1ec80b2806b 0xa4a03bc3d900ed)) (q (w 0x366191828b052e 0x19ba072c39b0231 0xf0c2a540e78e82 0x35407140f98a86) (w 0x43c24d407580ea 0x133407584b701da 0x3bc27440d589d2 0x35626680d50a52)))) (q (q (q (w 0x352026c04d0a51 0x19d2026c04d0e12 0x3d429480d581d2 0x64c02684b709d2) (w 0x3d407985290936 0x13602684b709d2 0x1d9a010c3510041 0xe1c2b44007800e)) (q (w 0x1c52005c00b001e 0x40427a40e38532 0x3b60c5853081d7 0x53a00dc0ff0035) (w 0x8cc131405380a6 0x151411087e081df 0x3d61f985b281e7 0xedc07dc34f0855))) (q (q (w 0x406205800081ff 0x8a086c23500a5 0x99c36d4023869e 0xfa087c56704d2) (w 0x40400085290812 0x43c046808e807f 0x23e11a864c811b 0x12ca06cc29b01b1)) (q (w 0x111c25e41018572 0x23c0a3411189e2 0x19543b1408f843a 0x1d1426e41138f22) (w 0x4640898070822b 0x1c601880bb0796 0x4ec15987090705 0xd3c12884f90192))))) (q (q (q (q (w 0x14d403885490332 0x45e01887e680e3 0x75208ec03104ad 0xc412941238062) (w 0x4ae01881d0824f 0x12097c0310cf5 0x43c13a4005821e 0x4d608784668267)) (q (w 0x114a09bc10f0bd5 0x43c21d4153821e 0x566087816282ab 0x12a087c10f0511) (w 0xc434b404b8062 0x6e01c801a8063 0xb12075c2a501d5 0xd3408740f181e2))) (q (q (w 0x4da0adc5ad06d6 0x102403d413782aa 0x10e021807a82bb 0x4720b1c3c700f5) (w 0xd34389416583ca 0x554099819f018e 0x214224844b08b6 0xa4400a806f0602)) (q (w 0x48c07b80ab0152 0x24432f82c1083a 0x7ac25f4015865e 0x194092406f8b06) (w 0x15e02b835680cb 0x132054c1b10a79 0x4145801b0506 0x25c19a82f50646)))) (q (q (q (w 0x2ae084827d0012 0x28c1da838d02ed 0xbd419180010332 0x10a40848097066a) (w 0x32402687670322 0xa3c11384ed007a 0xf0c1e583830852 0x9fc00682b1078e)) (q (w 0x11c1c3403d8152 0x424074806700d2 0x19e3b38057020a 0x4a034c14b0db1) (w 0xa0c2a040bf817e 0x3dc1e1856481ef 0x55a07bc4850026 0x3fc2ed41058daa))) (q (q (w 0x5f42bb83f3075a 0x4c137846101ee 0x14b4164810481ef 0x9bc136846101ee) (w 0x49a05fc0bf0026 0x1f4110817d02a2 0x1e406786430436 0x68401c85d908d2)) (q (w 0x72203cc013017e 0x15a203ec08903ee 0x1f408886730dfa 0x9e40be85770142) (w 0x68403c82350072 0xd605f8013006a 0x5f42bb865b01e9 0x7cc1cb8001009e)))))) (q (q (q (q (q (w 0x9b423080690db2 0xd42f180bf0026 0x11ac0b186268027 0x102404c40358026) (w 0x44009846b006a 0x13b2008c16b027a 0x4e0bf803902ca 0x83a01ac03709d1)) (q (w 0x12cc08080350026 0x6440c9800309da 0xdac19282df092a 0x5fc27a84f306d2) (w 0x6d40084013856e 0x17740968327029a 0xde30b8619006b 0x13e02f87270dad))) (q (q (w 0x27c384838b09d9 0x191c17f841b0992 0x14c275804f09fe 0x13c40f281bd0382) (w 0x29427a834f0026 0x14c00f405f8002 0x1fe200fc22104be 0x188c18540698c8e)) (q (w 0x7e02f801f00d2 0x13e439d86df09e9 0x4c09784ff0812 0x7a02fc07b0002) (w 0x18641e5828f006e 0x13d4009805f0c2e 0x4e00084f109e6 0x74297814103b9)))) (q (q (q (w 0x1fb40f7401d8192 0x32409d8565003a 0xa3c3e08791074a 0x73c08c80bb100e) (w 0xe9200ec0130002 0x80c3c8823f0b8a 0x2ec403828f0f82 0x1a0200fc1e50232)) (q (w 0x4c00e801f0d6e 0x46200ec34f0002 0x1b1c39b84250216 0x63c2aa8165003f) (w 0x73201bc01d02fe 0xf3c1b483ab064a 0xaf41d1836b05b2 0xa3c403839b08ba))) (q (q (w 0xdc1478807053a 0x201c14740378276 0x86c0dd801f075e 0x2ca00fc643015a) (w 0x20c0728119046a 0xf2c14781910296 0x2f4060801f0902 0x740098001006e)) (q (w 0xde3638736803f 0x3240c7813b04a9 0xdc40383a5051e 0x740bf8013003e) (w 0xe3c02880b8803b 0x1cdc18b87270726 0x7e1cd817d0002 0xa3a00ec34f0039))))) (q (q (q (q (w 0x15e419e83cb003e 0x28c3a9401d803a 0xfcc21987310f82 0x4c064801d0b1a) (w 0xa8408685450332 0xcf401a85310002 0x9742bc83cb051e 0x89c3848556806f)) (q (w 0x66417f879b09b2 0x3240cc85c70982 0xd429880130002 0x13641df855680a3) (w 0x1514029810d0462 0x10cc000803700a2 0xa3c19e801d0b1a 0xde2bc825d0796))) (q (q (w 0x7c42f480950981 0x63c2ab811d03ca 0xf2c147803702fe 0x742c68579067a) (w 0x18dc05b8554806f 0x63c01b80130192 0x7f408e405182fe 0x7c408e405f8aaa)) (q (w 0x1e60cc85c680d3 0x160c034801b0a5e 0xc1e58807097e 0x40bf8051051e) (w 0x6e00e84330026 0x1e4297804b040d 0xc1e584bf0b06 0x8242198001051e)))) (q (q (q (w 0xdb416c81968097 0x160c21984bf0286 0x102028c0390aaa 0x1554028809d044e) (w 0x2dc01c801d006e 0x10600980c9006e 0x14624587070421 0x4c01b80c9016d)) (q (w 0x160c028855480d3 0x4da028c52f0332 0x4aa03cc2ef0656 0x97c0bb81e50242) (w 0xa8c10882210282 0x1a429780510332 0x6c02580410192 0x7421980130002))) (q (q (w 0x33410d401b806e 0x1e2020c0ad09ae 0xda41b582b50556 0x15ec0008347068a) (w 0xd4400e85830a0a 0xba025c06d006e 0x7940fe87af010e 0x1b2c0b083250286)) (q (w 0x5240a3804b0126 0xdc00e84330026 0x72c00d85430aca 0x45c065402f8242) (w 0xb92025c2210462 0xda415a832b02a6 0xd1402d82ef068e 0xbc0bd8059055e))))))) (q (q (q (q (q (q (w 0x1c1402586af0292 0x408d81130afe 0x160c2bd85650026 0x35c00d8543003a) (w 0x1552017c03706a2 0x14c1108231022e 0x160c000802f0172 0xbe00d8543003a)) (q (w 0x72c017824d0231 0x102017c01b0a86 0x46408d8147034e 0x2b402986af0172) (w 0x6c2a18565005e 0x69c0a3402f8002 0x464357821b0236 0x135c08682350172))) (q (q (w 0x42b280bd0182 0x5240d080108097 0x172008c5dd025a 0x44028c1190176) (w 0x4025802f0a5e 0x4600d85430026 0x7c4110825f0aa9 0x1ac03b87f903ca)) (q (w 0x4400184bf0286 0x7421980010b06 0x2f42384011806e 0xa841e5828f0276) (w 0xbe1e5828f021a 0x8d412d80f109bd 0x8409d404b8786 0x69c10d80bd0bae)))) (q (q (q (w 0x46c02586af028e 0x4c01780b90ade 0xf2c14783c3006e 0x402880010022) (w 0x8600883cb051e 0x153c0a2864f0971 0x47409f8418805f 0x106c195842f045a)) (q (w 0xbc384853d03b2 0x153c28183c70866 0xec2a783f30a4e 0x3e401a834f0276) (w 0xf2c1478021074a 0x7400980010022 0x1272008c01b006e 0xf2c14781910046))) (q (q (w 0x46c04740218a86 0x2e42b780830096 0x40c884810296 0xf2c14780f10786) (w 0x6c010813b017a 0x8e0088013006e 0xdc1e3800100e2 0xbc0118114805f)) (q (w 0xf1c09d80f1017a 0xdc00d80110042 0x1c7402040238026 0x8400081a1027a) (w 0x4c01b801b0022 0xe42aa801d0b06 0x50c0f880768043 0x40108003097e))))) (q (q (q (q (w 0x742c180370866 0x8601180390aaa 0x440bf818f00bd 0x46010801d0046) (w 0x50c03786cb0029 0x14bc0088003097e 0x15ec28285830042 0x7421980130046)) (q (w 0xdc1a7801b006e 0x56061807a8023 0x6e0088001003e 0x6c00ec0d100f5) (w 0x1a0200dc0110002 0xb640ad401f82fe 0x60c0c0801f0886 0x81c31b85050af6))) (q (q (w 0x30c20580d10a5e 0x4c00085430f9a 0x12fc14785790022 0x109200dc01b0006) (w 0x189c25a82eb0632 0x6c3aa81390262 0x44000801503f2 0x560088001003a)) (q (w 0x400a80e30a5d 0xc6406d40158022 0x76008807a8037 0x7e1cd829d0579) (w 0xd143ad83db02b1 0xca419686df06ca 0x400a801d0d5a 0x174c0af84308043)))) (q (q (q (w 0x29a011c6fb023e 0x21401181ed004e 0x3040468005089a 0xfc01080c7018a) (w 0xd94009801d0072 0x43c1968329026a 0x1ab400a86df05b6 0x142400f850c800b)) (q (w 0x742018409000a 0x102407340058002 0x102c00280ed01a6 0x1d92002c001003a) (w 0x2ba009c12d0036 0x163c201859303f2 0x102c00285330812 0x4a002c001003a))) (q (q (w 0x130a00dc00303fe 0x20406e401d82ba 0x174419d82970646 0xc04e81ff0b6a) (w 0x44000801f003a 0x44021401d800a 0x274001816f003a 0x8409784c68043)) (q (w 0x140088001003a 0x8607184b6803b 0x8142f383f101f5 0x1ea011c3d3076e) (w 0xc0c8802301a6 0x400880050042 0x1b7c16c82df0936 0x4071801d002a)))))) (q (q (q (q (q (w 0x7e400940058022 0x102420185870b1a 0x400880e30a62 0x4e008807b000a) (w 0x100c2c3801f0b19 0x4c14780310812 0x4400080e30a62 0x1ca002c005002a)) (q (w 0x15e40c6828f0796 0x9940e985448023 0x102c048801101de 0x13040838039009a) (w 0x13d4074812501d6 0x6407982628023 0x13d2009c4f501d2 0x1400985570fa2))) (q (q (w 0x97403d40158002 0x440018569029e 0x542a282350002 0x400280130416) (w 0x97401a833c8027 0x400280110006 0x4e009853100f6 0x161c298801b0b19)) (q (w 0x44204840b0806 0x1a00ac001000a 0x5400980030322 0x4600080050022) (w 0x1c840d380290435 0x44002800901d2 0x1240ba80628013 0x1e1418b8339004a)))) (q (q (q (w 0x26c01580b107be 0x82c1c3800b0112 0x3a4003872100ae 0x240018011000a) (w 0x1454390820a800f 0xc00280e9000e 0x6343848102800f 0x2e07482630013)) (q (w 0x4e04d802b07bd 0xc00581910ecd 0xa0200ac0050022 0x2d415381c10622) (w 0x12400cc07f0672 0x3a403a803301c2 0x82c0448767000e 0xc00580610aa6))) (q (q (w 0x2aa00dc0050022 0xa0200ec0a9007a 0xe1c3cd801d047a 0xe040748013054e) (w 0x82c04480150ece 0x1340cc80610192 0x2a40008553002e 0x6c00380030016)) (q (w 0xa6c002801101fa 0x2c07e85530036 0x5400280110006 0x13c28f8044802f) (w 0xbd4186809701b2 0x4c1af822708d2 0x3a4000829b047a 0x5400380a90ece))))) (q (q (q (w 0x2c00b84ed09e2 0xd2400280110006 0x12404b80188027 0x4c03a803301c2) (w 0x3a4044801709e2 0x2c3b3820b000e 0x1e00280110006 0xb2c016808b0501)) (q (w 0x19c03180df0366 0x3402380550252 0x1d9c00a8007001e 0x14074800b0416) (w 0x352003c0030022 0x112001c0030012 0x7140de85e70fc6 0x4400380030442))) (w 0x1403280050002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h45 h62 h64 h79 h90 h95 h107 h109 h119 h120 h123 h125 h126 h128 h143
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have u112 := (R u127 (R u111 (R u107 Z2414 107) 111) 127)
  have u103 := (R u127 (R u111 (R u107 Z2425 107) 111) 127)
  have u61 := (R u63 (R u62 (R u45 Z3127 45) 62) 63)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s1968179 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u90 Z1432 90),(R (R Z3012 u114 114) u126 126),(R u1 Z9 1)⟩,⟨(R u65 Z452 65),(R (R u98 (R Z1745 u66 66) 98) u114 114),Z3813,(R u65 Z452 65)⟩,⟨Z790,(R u34 Z2137 34),Z3983,Z790⟩,⟨Z1184,(R u34 (R u18 Z2560 18) 34),(R Z4111 u103 103),Z1184⟩⟩,⟨⟨(R u65 Z128 65),Z1500,(R (R Z3118 u123 123) u128 128),(R u65 Z128 65)⟩,⟨(R u107 Z558 107),(R u98 Z1839 98),Z3904,(R u107 Z558 107)⟩,⟨Z917,(R u111 (R u107 Z2214 107) 111),Z4029,Z917⟩,⟨(R u90 Z1262 90),(R u120 Z2690 120),(R u90 Z1262 90),(R u90 Z1262 90)⟩⟩,⟨⟨(R u65 Z238 65),(R u63 Z1566 63),Z3327,(R u65 Z238 65)⟩,⟨(R u45 Z622 45),(R u34 Z1924 34),(R Z3931 u112 112),(R u45 Z622 45)⟩,⟨Z1023,(R Z2275 u112 112),Z4052,Z1023⟩,⟨(R u90 (R u82 Z1329 82) 90),(R u63 Z2817 63),(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩⟩,⟨⟨Z384,(R (R Z1655 u95 95) u128 128),Z3613,Z384⟩,⟨Z720,Z2026,Z3958,Z720⟩,⟨(R u18 Z1094 18),(R (R (R Z2378 u109 109) u112 112) u126 126),Z4077,(R u18 Z1094 18)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2934 u61 61) u185 185),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1447,(R u63 Z3029 63),(R u65 Z25 65)⟩,⟨(R u90 Z497 90),(R u107 Z1792 107),Z3849,(R u90 Z497 90)⟩,⟨Z796,(R u98 Z2154 98),Z4005,Z796⟩,⟨Z1196,Z2624,(R Z4136 u112 112),Z1196⟩⟩,⟨⟨(R Z165 u2 2),(R u62 Z1509 62),(R u62 Z3196 62),(R Z165 u2 2)⟩,⟨(R Z588 u140 140),(R u45 Z1866 45),Z3912,(R Z588 u140 140)⟩,⟨Z941,Z2236,Z4035,Z941⟩,⟨(R u90 Z1268 90),(R (R Z2726 u61 61) u181 181),(R u90 Z1268 90),(R u90 Z1268 90)⟩⟩,⟨⟨Z288,(R u63 Z1572 63),Z3412,Z288⟩,⟨(R u45 Z634 45),(R u98 Z1938 98),(R Z3940 u79 79),(R u45 Z634 45)⟩,⟨Z1063,Z2329,Z4059,Z1063⟩,⟨(R u90 Z1337 90),(R u63 Z2824 63),(R u90 Z1337 90),(R u90 Z1337 90)⟩⟩,⟨⟨Z404,(R u34 (R u1 Z1668 1) 34),Z3637,Z404⟩,⟨Z777,(R u120 Z2056 120),(R Z3964 u79 79),Z777⟩,⟨Z1133,(R (R (R Z2458 u47 47) u64 64) u176 176),(R Z4086 u112 112),Z1133⟩,⟨Z1401,(R (R Z2959 u123 123) u125 125),Z1401,Z1401⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1473 u61 61) u157 157),Z3074,(R u65 Z32 65)⟩,⟨Z518,(R u34 Z1815 34),Z3895,Z518⟩,⟨Z817,Z2166,Z4018,Z817⟩,⟨(R u120 Z1218 120),(R (R Z2642 u119 119) u123 123),Z4147,(R u120 Z1218 120)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R u90 Z1527 90),(R (R (R u62 (R Z3201 u61 61) 62) u64 64) u190 190),(R (R Z191 u66 66) u84 84)⟩,⟨Z612,(R (R Z1900 u103 103) u109 109),Z3918,Z612⟩,⟨Z963,(R Z2247 u43 43),(R Z4041 u112 112),Z963⟩,⟨Z1277,(R Z2749 u119 119),Z1277,Z1277⟩⟩,⟨⟨Z310,(R (R Z1628 u64 64) u160 160),Z3489,Z310⟩,⟨(R (R Z667 u79 79) u109 109),(R u98 Z1949 98),Z3946,(R (R Z667 u79 79) u109 109)⟩,⟨(R (R Z1070 u81 81) u86 86),(R u45 Z2333 45),Z4065,(R (R Z1070 u81 81) u86 86)⟩,⟨(R Z1363 u155 155),(R (R u120 (R Z2907 u119 119) 120) u128 128),(R Z1363 u155 155),(R Z1363 u155 155)⟩⟩,⟨⟨(R u1 Z424 1),(R u98 (R u65 Z1694 65) 98),Z3690,(R u1 Z424 1)⟩,⟨Z781,(R Z2088 u43 43),(R Z3968 u79 79),Z781⟩,⟨(R Z1154 u151 151),Z2511,Z4097,(R Z1154 u151 151)⟩,⟨Z1413,Z2965,Z1413,Z1413⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1495 u95 95) u125 125),(R (R Z3093 u64 64) u188 188),(R u65 Z117 65)⟩,⟨Z546,(R u98 Z1829 98),Z3900,Z546⟩,⟨(R u18 (R u1 Z833 1) 18),(R u111 (R u107 Z2203 107) 111),(R Z4022 u103 103),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1248,(R Z2670 u56 56),Z4156,Z1248⟩⟩,⟨⟨(R u65 Z231 65),(R u63 Z1557 63),(R (R (R u63 (R (R Z3247 u47 47) u61 61) 63) u64 64) u191 191),(R u65 Z231 65)⟩,⟨Z616,(R u34 Z1916 34),Z3924,Z616⟩,⟨(R u18 Z971 18),(R u107 Z2258 107),Z4047,(R u18 Z971 18)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R u62 Z2761 62),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1644,Z3500,(R (R Z348 u79 79) u103 103)⟩,⟨(R Z694 u142 142),Z2011,(R Z3952 u112 112),(R Z694 u142 142)⟩,⟨(R u18 Z1081 18),(R u62 Z2343 62),Z4071,(R u18 Z1081 18)⟩,⟨Z1375,Z2912,Z1375,Z1375⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1732 98),Z3756,(R u65 Z446 65)⟩,⟨Z785,(R Z2115 u109 109),(R Z3975 u79 79),Z785⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2538 u81 81) u114 114),(R (R Z4105 u103 103) u112 112),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u90 Z1424 90),Z2994,(R u90 Z1424 90),(R u90 Z1424 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u90 Z1433 90),(R u63 Z3019 63),(R u1 Z12 1)⟩,⟨Z459,Z1752,Z3816,Z459⟩,⟨Z792,(R u98 Z2145 98),Z3985,Z792⟩,⟨Z1187,(R u34 (R u18 Z2561 18) 34),(R Z4112 u103 103),Z1187⟩⟩,⟨⟨(R u65 Z130 65),Z1502,(R (R Z3119 u123 123) u128 128),(R u65 Z130 65)⟩,⟨(R Z559 u79 79),(R u98 Z1841 98),(R Z3906 u103 103),(R Z559 u79 79)⟩,⟨Z922,(R (R u107 Z2220 107) u123 123),Z4031,Z922⟩,⟨(R u90 Z1264 90),(R (R Z2697 u84 84) u114 114),(R u90 Z1264 90),(R u90 Z1264 90)⟩⟩,⟨⟨(R u65 Z239 65),(R u63 Z1568 63),Z3328,(R u65 Z239 65)⟩,⟨(R u45 Z628 45),(R u98 Z1932 98),Z3934,(R u45 Z628 45)⟩,⟨Z1025,(R (R (R (R u45 Z2297 45) u47 47) u61 61) u173 173),(R Z4053 u103 103),Z1025⟩,⟨(R u90 (R u82 Z1331 82) 90),(R u63 Z2820 63),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩⟩,⟨⟨Z400,(R (R Z1656 u95 95) u128 128),Z3632,Z400⟩,⟨Z721,Z2029,Z3959,Z721⟩,⟨(R u18 Z1095 18),(R (R (R Z2379 u109 109) u112 112) u126 126),(R Z4079 u103 103),(R u18 Z1095 18)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2946,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1469 u61 61) u157 157),(R u63 Z3031 63),(R u65 Z27 65)⟩,⟨Z498,(R Z1795 u103 103),Z3854,Z498⟩,⟨Z797,(R u98 Z2157 98),Z4011,Z797⟩,⟨Z1199,Z2630,(R Z4138 u112 112),Z1199⟩⟩,⟨⟨Z172,(R u62 Z1510 62),(R (R (R u62 (R Z3198 u61 61) 62) u64 64) u190 190),Z172⟩,⟨(R Z590 u140 140),(R u45 Z1872 45),Z3913,(R Z590 u140 140)⟩,⟨Z960,Z2240,Z4036,Z960⟩,⟨(R u90 Z1271 90),Z2733,(R u90 Z1271 90),(R u90 Z1271 90)⟩⟩,⟨⟨Z300,(R u63 Z1573 63),Z3417,Z300⟩,⟨Z650,(R u98 Z1942 98),Z3941,Z650⟩,⟨Z1064,(R u45 Z2330 45),Z4060,Z1064⟩,⟨Z1341,(R u63 Z2826 63),Z1341,Z1341⟩⟩,⟨⟨Z405,(R u34 (R u1 Z1669 1) 34),Z3639,Z405⟩,⟨Z778,(R (R Z2059 u103 103) u112 112),(R Z3965 u79 79),Z778⟩,⟨Z1136,(R (R (R Z2459 u47 47) u64 64) u176 176),Z4091,Z1136⟩,⟨Z1404,(R (R Z2960 u123 123) u125 125),Z1404,Z1404⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1478,Z3075,(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z529,(R u98 Z1826 98),Z3896,Z529⟩,⟨Z820,(R u111 (R u107 Z2197 107) 111),Z4019,Z820⟩,⟨(R u120 Z1228 120),(R (R Z2645 u119 119) u123 123),Z4149,(R u120 Z1228 120)⟩⟩,⟨⟨(R u65 Z225 65),Z1529,(R u63 Z3241 63),(R u65 Z225 65)⟩,⟨Z613,Z1905,(R Z3919 u79 79),Z613⟩,⟨(R (R Z964 u81 81) u84 84),(R u107 Z2252 107),Z4042,(R (R Z964 u81 81) u84 84)⟩,⟨Z1280,(R (R Z2750 u119 119) u125 125),Z1280,Z1280⟩⟩,⟨⟨Z320,(R (R Z1629 u64 64) u160 160),Z3491,Z320⟩,⟨(R (R Z668 u79 79) u109 109),Z1961,Z3947,(R (R Z668 u79 79) u109 109)⟩,⟨(R (R Z1072 u81 81) u86 86),(R u62 (R u45 Z2339 45) 62),Z4066,(R (R Z1072 u81 81) u86 86)⟩,⟨(R Z1364 u155 155),(R (R u120 (R Z2909 u119 119) 120) u128 128),(R Z1364 u155 155),(R Z1364 u155 155)⟩⟩,⟨⟨(R u1 Z426 1),(R u98 (R u65 Z1695 65) 98),Z3697,(R u1 Z426 1)⟩,⟨Z782,(R u107 Z2093 107),(R (R Z3969 u79 79) u103 103),Z782⟩,⟨(R Z1155 u151 151),Z2513,Z4098,(R Z1155 u151 151)⟩,⟨(R Z1418 u26 26),(R u62 Z2966 62),(R Z1418 u26 26),(R Z1418 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1496 u95 95) u125 125),(R (R Z3094 u64 64) u188 188),(R u65 Z125 65)⟩,⟨(R u107 Z547 107),(R u98 Z1836 98),Z3901,(R u107 Z547 107)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u107 Z2205 107),(R Z4025 u112 112),(R u18 (R u1 Z838 1) 18)⟩,⟨(R Z1256 u26 26),(R u120 Z2678 120),Z4159,(R Z1256 u26 26)⟩⟩,⟨⟨(R u65 Z232 65),(R u63 Z1560 63),Z3317,(R u65 Z232 65)⟩,⟨Z617,(R u34 Z1917 34),Z3925,Z617⟩,⟨(R u18 Z972 18),(R u107 Z2259 107),Z4048,(R u18 Z972 18)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R Z2776 u56 56),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩⟩,⟨⟨Z353,Z1646,Z3553,Z353⟩,⟨(R Z695 u142 142),Z2013,Z3953,(R Z695 u142 142)⟩,⟨(R u18 Z1083 18),Z2344,Z4073,(R u18 Z1083 18)⟩,⟨Z1381,Z2915,Z1381,Z1381⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1735 98),Z3765,(R u65 Z447 65)⟩,⟨Z786,(R u34 Z2119 34),(R Z3976 u79 79),Z786⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2539 u81 81) u114 114),(R Z4106 u103 103),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1426,(R u90 Z2995 90),Z1426,Z1426⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u90 Z1436 90),(R u63 Z3023 63),(R (R u1 Z18 1) u2 2)⟩,⟨(R (R Z484 u2 2) u26 26),Z1765,Z3823,(R (R Z484 u2 2) u26 26)⟩,⟨Z793,(R u98 Z2148 98),(R Z3993 u103 103),Z793⟩,⟨Z1188,Z2594,(R Z4133 u112 112),Z1188⟩⟩,⟨⟨Z139,Z1503,(R (R Z3120 u123 123) u128 128),Z139⟩,⟨Z565,Z1852,(R Z3909 u112 112),Z565⟩,⟨Z934,Z2223,Z4032,Z934⟩,⟨(R u90 Z1265 90),Z2700,(R u90 Z1265 90),(R u90 Z1265 90)⟩⟩,⟨⟨(R Z272 u2 2),(R u63 Z1569 63),Z3353,(R Z272 u2 2)⟩,⟨(R u45 Z631 45),(R u98 Z1936 98),Z3937,(R u45 Z631 45)⟩,⟨Z1037,(R (R (R (R u45 Z2299 45) u47 47) u61 61) u173 173),(R Z4056 u112 112),Z1037⟩,⟨(R u90 (R u82 Z1332 82) 90),(R u63 Z2821 63),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩⟩,⟨⟨Z402,(R (R Z1657 u95 95) u128 128),Z3633,Z402⟩,⟨Z722,(R Z2034 u56 56),(R Z3961 u79 79),Z722⟩,⟨Z1129,Z2446,(R Z4080 u103 103),Z1129⟩,⟨Z1394,Z2947,Z1394,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1470 u61 61) u157 157),(R u63 Z3036 63),(R u65 Z28 65)⟩,⟨Z513,(R u34 Z1810 34),Z3866,Z513⟩,⟨Z814,(R u98 Z2160 98),Z4013,Z814⟩,⟨Z1216,Z2636,(R Z4139 u112 112),Z1216⟩⟩,⟨⟨Z185,(R u62 Z1515 62),(R (R (R u62 (R Z3199 u61 61) 62) u64 64) u190 190),Z185⟩,⟨Z596,Z1875,Z3915,Z596⟩,⟨Z961,Z2241,Z4037,Z961⟩,⟨Z1273,(R (R Z2747 u119 119) u125 125),Z1273,Z1273⟩⟩,⟨⟨Z308,Z1606,Z3420,Z308⟩,⟨Z652,(R u98 Z1943 98),Z3944,Z652⟩,⟨Z1065,(R u45 Z2331 45),Z4062,Z1065⟩,⟨Z1345,(R u120 Z2898 120),Z1345,Z1345⟩⟩,⟨⟨Z406,(R u98 (R u65 Z1689 65) 98),Z3641,Z406⟩,⟨Z779,Z2064,(R Z3966 u79 79),Z779⟩,⟨(R Z1151 u151 151),(R (R (R Z2460 u47 47) u64 64) u176 176),Z4092,(R Z1151 u151 151)⟩,⟨Z1411,(R (R Z2961 u123 123) u125 125),Z1411,Z1411⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1490,Z3081,(R u1 Z91 1)⟩,⟨Z541,(R u98 Z1827 98),(R Z3897 u79 79),Z541⟩,⟨(R (R Z825 u79 79) u112 112),(R u107 Z2198 107),Z4020,(R (R Z825 u79 79) u112 112)⟩,⟨Z1235,(R (R Z2646 u119 119) u123 123),Z4153,Z1235⟩⟩,⟨⟨(R u65 Z226 65),(R u90 Z1532 90),(R u63 Z3243 63),(R u65 Z226 65)⟩,⟨Z614,(R u34 Z1906 34),Z3922,Z614⟩,⟨(R (R Z966 u81 81) u84 84),(R u107 Z2253 107),Z4044,(R (R Z966 u81 81) u84 84)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R (R Z2752 u119 119) u125 125),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩⟩,⟨⟨Z329,(R (R Z1630 u64 64) u160 160),Z3495,Z329⟩,⟨(R (R Z670 u79 79) u109 109),(R (R Z1982 u47 47) u167 167),Z3948,(R (R Z670 u79 79) u109 109)⟩,⟨(R (R Z1074 u81 81) u86 86),(R u62 Z2341 62),(R Z4067 u103 103),(R (R Z1074 u81 81) u86 86)⟩,⟨(R Z1366 u155 155),(R (R u120 (R Z2910 u119 119) 120) u128 128),(R Z1366 u155 155),(R Z1366 u155 155)⟩⟩,⟨⟨(R u65 Z437 65),(R u34 (R Z1729 u2 2) 34),Z3703,(R u65 Z437 65)⟩,⟨Z783,(R u107 Z2094 107),(R (R Z3972 u79 79) u112 112),Z783⟩,⟨Z1156,Z2525,Z4099,Z1156⟩,⟨(R u90 Z1421 90),(R u62 Z2977 62),(R u90 Z1421 90),(R u90 Z1421 90)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1497 u95 95) u125 125),(R (R Z3096 u64 64) u188 188),(R u65 Z126 65)⟩,⟨(R u107 Z548 107),(R u98 Z1837 98),Z3902,(R u107 Z548 107)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u111 (R u107 Z2207 107) 111),Z4026,(R u18 (R u1 Z840 1) 18)⟩,⟨(R Z1259 u26 26),(R u120 Z2679 120),Z4160,(R Z1259 u26 26)⟩⟩,⟨⟨(R u65 Z233 65),(R u63 Z1562 63),Z3318,(R u65 Z233 65)⟩,⟨Z618,(R u34 Z1918 34),Z3927,Z618⟩,⟨(R u18 Z973 18),Z2265,Z4050,(R u18 Z973 18)⟩,⟨(R u90 (R u82 Z1325 82) 90),(R u120 Z2782 120),(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩⟩,⟨⟨(R Z377 u136 136),Z1649,Z3561,(R Z377 u136 136)⟩,⟨Z713,Z2016,Z3955,Z713⟩,⟨(R u18 Z1087 18),(R u62 Z2345 62),Z4074,(R u18 Z1087 18)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2922,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1736 98),Z3774,(R u65 Z449 65)⟩,⟨Z787,(R u34 Z2125 34),(R Z3978 u79 79),Z787⟩,⟨(R (R Z1181 u95 95) u119 119),(R u34 (R u18 Z2551 18) 34),(R Z4108 u103 103),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1427,(R u90 Z3001 90),Z1427,Z1427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1439,(R u63 Z3025 63),(R u65 Z24 65)⟩,⟨(R u90 Z488 90),(R u107 Z1780 107),Z3848,(R u90 Z488 90)⟩,⟨Z795,(R u98 Z2151 98),(R Z3999 u112 112),Z795⟩,⟨Z1190,(R Z2620 u179 179),(R Z4135 u112 112),Z1190⟩⟩,⟨⟨Z149,(R u62 Z1504 62),(R (R Z3122 u123 123) u128 128),Z149⟩,⟨(R Z586 u140 140),(R u45 Z1854 45),Z3910,(R Z586 u140 140)⟩,⟨Z935,Z2235,Z4034,Z935⟩,⟨(R u90 Z1267 90),(R (R Z2722 u61 61) u181 181),(R u90 Z1267 90),(R u90 Z1267 90)⟩⟩,⟨⟨Z275,(R u63 Z1571 63),Z3375,Z275⟩,⟨(R u45 Z633 45),(R u98 Z1937 98),Z3938,(R u45 Z633 45)⟩,⟨Z1038,(R (R (R (R u45 Z2300 45) u47 47) u61 61) u173 173),Z4057,Z1038⟩,⟨(R u90 (R u82 Z1334 82) 90),(R u63 Z2823 63),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩⟩,⟨⟨Z403,(R u34 (R u1 Z1666 1) 34),Z3635,Z403⟩,⟨Z723,(R u120 Z2053 120),(R Z3963 u79 79),Z723⟩,⟨Z1132,(R (R (R Z2456 u47 47) u64 64) u176 176),(R Z4085 u112 112),Z1132⟩,⟨Z1400,Z2958,Z1400,Z1400⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1471 u61 61) u157 157),Z3071,(R u65 Z30 65)⟩,⟨Z517,(R u34 Z1814 34),Z3868,Z517⟩,⟨Z815,(R u98 Z2163 98),Z4017,Z815⟩,⟨(R u120 Z1217 120),(R (R Z2641 u119 119) u123 123),Z4141,(R u120 Z1217 120)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u62 Z1516 62),(R (R (R u62 (R Z3200 u61 61) 62) u64 64) u190 190),(R (R Z190 u66 66) u84 84)⟩,⟨Z604,Z1888,Z3916,Z604⟩,⟨Z962,Z2242,(R Z4038 u103 103),Z962⟩,⟨Z1274,(R (R Z2748 u119 119) u125 125),Z1274,Z1274⟩⟩,⟨⟨Z309,Z1617,Z3488,Z309⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z1948 98),Z3945,(R (R Z666 u79 79) u109 109)⟩,⟨Z1069,(R u62 (R u45 Z2332 45) 62),Z4063,Z1069⟩,⟨Z1350,(R (R u120 (R Z2906 u119 119) 120) u128 128),Z1350,Z1350⟩⟩,⟨⟨(R u1 Z414 1),(R u98 (R u65 Z1692 65) 98),Z3661,(R u1 Z414 1)⟩,⟨Z780,(R u45 Z2070 45),(R Z3967 u79 79),Z780⟩,⟨(R Z1153 u151 151),Z2488,Z4094,(R Z1153 u151 151)⟩,⟨Z1412,(R (R Z2964 u123 123) u125 125),Z1412,Z1412⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1494 u95 95),Z3087,(R u65 Z115 65)⟩,⟨(R u107 Z542 107),(R u98 Z1828 98),Z3898,(R u107 Z542 107)⟩,⟨(R (R Z827 u79 79) u112 112),(R u111 (R u107 Z2201 107) 111),Z4021,(R (R Z827 u79 79) u112 112)⟩,⟨Z1247,Z2647,Z4155,Z1247⟩⟩,⟨⟨(R u65 Z227 65),(R u90 Z1538 90),(R u63 Z3245 63),(R u65 Z227 65)⟩,⟨Z615,(R u34 Z1910 34),Z3923,Z615⟩,⟨(R (R Z967 u81 81) u84 84),(R u107 Z2257 107),Z4045,(R (R Z967 u81 81) u84 84)⟩,⟨(R u90 (R u82 Z1319 82) 90),Z2753,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩⟩,⟨⟨Z332,(R (R Z1631 u64 64) u160 160),Z3496,Z332⟩,⟨Z671,(R (R Z1983 u47 47) u167 167),(R Z3949 u103 103),Z671⟩,⟨(R Z1075 u81 81),Z2342,(R Z4070 u112 112),(R Z1075 u81 81)⟩,⟨Z1370,(R (R u120 Z2911 120) u128 128),Z1370,Z1370⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1731 98),Z3729,(R u65 Z443 65)⟩,⟨Z784,(R u107 Z2106 107),(R Z3973 u79 79),Z784⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2537 u81 81) u114 114),Z4100,(R (R Z1177 u95 95) u119 119)⟩,⟨(R u90 Z1423 90),(R Z2989 u26 26),(R u90 Z1423 90),(R u90 Z1423 90)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1499 u95 95) u125 125),Z3111,(R u65 Z127 65)⟩,⟨(R u107 Z554 107),(R u98 Z1838 98),Z3903,(R u107 Z554 107)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),(R u111 (R u107 Z2209 107) 111),Z4028,(R (R u18 (R Z900 u2 2) 18) u26 26)⟩,⟨(R Z1260 u26 26),Z2681,Z4165,(R Z1260 u26 26)⟩⟩,⟨⟨(R u65 Z237 65),(R u63 Z1563 63),Z3325,(R u65 Z237 65)⟩,⟨Z621,(R u34 Z1923 34),(R Z3928 u103 103),Z621⟩,⟨(R u18 Z983 18),Z2269,Z4051,(R u18 Z983 18)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R (R Z2804 u86 86) u114 114) u126 126),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩⟩,⟨⟨(R Z378 u136 136),(R (R Z1654 u95 95) u128 128),Z3582,(R Z378 u136 136)⟩,⟨Z718,Z2020,Z3956,Z718⟩,⟨(R u18 Z1089 18),(R (R (R Z2376 u109 109) u112 112) u126 126),Z4076,(R u18 Z1089 18)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2928,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1739 98),Z3794,(R u65 Z450 65)⟩,⟨Z789,(R u34 Z2131 34),(R Z3979 u79 79),Z789⟩,⟨Z1182,(R u34 (R u18 Z2557 18) 34),(R Z4109 u103 103),Z1182⟩,⟨Z1430,(R u90 Z3007 90),Z1430,Z1430⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
