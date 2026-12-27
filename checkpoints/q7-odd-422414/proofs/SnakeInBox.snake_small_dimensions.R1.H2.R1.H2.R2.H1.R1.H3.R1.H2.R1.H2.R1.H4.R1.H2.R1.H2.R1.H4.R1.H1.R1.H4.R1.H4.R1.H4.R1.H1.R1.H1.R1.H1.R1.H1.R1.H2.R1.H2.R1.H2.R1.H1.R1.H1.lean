import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 101167352135830) (lf 6241853521) (lf 3228003)) (node (lf 14161436819) (lf 127008023044231) (lf 131407546245323) (lf 138548129792016)) (node (lf 1269911) (lf 114912656949392) (lf 134156727763122) (lf 1269911)) (node (lf 15906218155) (lf 8120901717) (lf 3449251) (lf 15906218155))) (node (node (lf 13356032135) (lf 833265998702641304) (lf 1892455) (lf 3506539)) (node (lf 14429659287) (lf 14564270217) (lf 68727060930605) (lf 131951865233436)) (node (lf 1482925) (lf 133605361377491) (lf 139104933028021) (lf 1482925)) (node (lf 132503030800529) (lf 1794139) (lf 3309875) (lf 132503030800529))) (node (node (lf 11476885643) (lf 33539064504349) (lf 1044962122311188646) (lf 3506547)) (node (lf 1269787) (lf 128656552321162) (lf 16175194347) (lf 1753174)) (node (lf 7046766631) (lf 16443416787) (lf 136904768684216) (lf 7046766631)) (node (lf 102816619585683) (lf 999920078253867210) (lf 3195205) (lf 102816619585683))) (node (node (lf 11879456911) (lf 4228341815) (lf 136904835915945) (lf 3408255)) (node (lf 14698111123) (lf 5033746447) (lf 1085498367919587504) (lf 138553095848026)) (node (lf 58827831877675) (lf 119311441748167) (lf 1056831) (lf 58827831877675)) (node (lf 12416622741) (lf 105181121517887267174711324) (lf 3490135) (lf 12416622741)))) (node (node (node (lf 9799024774) (lf 31339772813337) (lf 193522637176912) (lf 3359079)) (node (lf 954862087519248530) (lf 5436416071) (lf 131407411962027) (lf 117657945423896)) (node (lf 1826967) (lf 63227623530515) (lf 68727597867123) (lf 1826967)) (node (lf 15906349229) (lf 8120901657) (lf 3383707) (lf 15906349229))) (node (node (lf 900812294115631238) (lf 11584834534455804051498) (lf 1612345848116297798) (lf 3342701)) (node (lf 14429642899) (lf 6107537483) (lf 132507057873101) (lf 1490998)) (node (lf 6912548903) (lf 1089990970954121427) (lf 1135043461982617780) (lf 6912548903)) (node (lf 32439284441139) (lf 1558296054712647754) (lf 3473719) (lf 32439284441139))) (node (node (lf 95117487743115) (lf 68723570860061) (lf 66528037642343) (lf 3252619)) (node (lf 50029725442059) (lf 7315497035) (lf 1974385) (lf 1966192)) (node (lf 12416524455) (lf 14564368533) (lf 14020102025498824900700) (lf 12416524455)) (node (lf 837769598330101906) (lf 1810525) (lf 3342661) (lf 837769598330101906))) (node (node (lf 3422740499) (lf 1679561) (lf 136904835670185) (lf 3539327)) (node (lf 120409073868947) (lf 183623408467982) (lf 1990771) (lf 136354877866086)) (node (lf 58827831861259) (lf 118211661586583) (lf 8658067577) (lf 58827831861259)) (node (lf 1499191) (lf 121510733389981) (lf 3440987) (lf 1499191)))) (node (node (node (lf 4764852231) (lf 66524279136281) (lf 63229100089443) (lf 3506535)) (node (lf 47830433718279) (lf 7047159881) (lf 1071986469458493610) (lf 131951596797976)) (node (lf 1286297) (lf 63228026183699) (lf 13724936101522781667380) (lf 1286297)) (node (lf 1360121175547920422) (lf 119311441666201) (lf 3326245) (lf 1360121175547920422))) (node (node (lf 5033287691) (lf 103916399648939) (lf 131407277777123) (lf 3457393)) (node (lf 14429905047) (lf 7181262859) (lf 130307900154029) (lf 136351656640566)) (node (lf 56628540137479) (lf 1089990970954113170) (lf 13872528070709319761976) (lf 56628540137479)) (node (lf 32439284424723) (lf 122610379350227) (lf 3391803) (lf 32439284424723))) (node (node (lf 1140973575) (lf 139100906021045) (lf 66528037642281) (lf 3187075)) (node (lf 10404224881745549475850) (lf 14027432139) (lf 13577380161131920359472) (lf 119861129461846)) (node (lf 15637815465) (lf 1761367) (lf 139104664527069) (lf 15637815465)) (node (lf 1482805) (lf 6241869853) (lf 3440975) (lf 1482805))) (node (node (lf 5570453523) (lf 1630279) (lf 1925227) (lf 1179664)) (node (lf 51131384569883) (lf 663625) (lf 1666395641519816754) (lf 136355548954736)) (node (lf 102266125508746) (lf 999917878962077846) (lf 1056889) (lf 102266125508746)) (node (lf 11437260579666835947542) (lf 1135028616763703500) (lf 3318163) (lf 11437260579666835947542)))) (node (node (node (lf 11208351879) (lf 136901614297257) (lf 133606435250403) (lf 3359083)) (node (lf 10268893331) (lf 13490512009) (lf 68727060930667) (lf 1277980)) (node (lf 434217) (lf 133605092925651) (lf 136905641320629) (lf 434217)) (node (lf 1450033) (lf 977398781112287384) (lf 3457327) (lf 1450033))) (node (node (lf 11476770955) (lf 103366643826842) (lf 131407143526567) (lf 3359091)) (node (lf 14563877015) (lf 120410282221707) (lf 139104127393965) (lf 126456320278586)) (node (lf 100066833784966) (lf 7852466261) (lf 136904835801273) (lf 100066833784966)) (node (lf 11289668611578937106450) (lf 121510733439131) (lf 3522875) (lf 11289668611578937106450))) (node (node (lf 9731956875) (lf 139100905971869) (lf 136905372803303) (lf 3416479)) (node (lf 14698127515) (lf 15906513101) (lf 132507192074449) (lf 136353804124246)) (node (lf 8560118009301034123400) (lf 1540279456911474710) (lf 139104597409980) (lf 8560118009301034123400)) (node (lf 12685058227) (lf 8389369941) (lf 3359063) (lf 12685058227))) (node (node (lf 12013723795) (lf 5839052807) (lf 1630362445917470762) (lf 128652524994576)) (node (lf 12684861581) (lf 7583965257) (lf 134706483585203) (lf 12684861581)) (node (lf 7315267629) (lf 5973401673) (lf 3227907) (lf 7315267629)) (node (lf 101717107957911) (lf 1135028616360984732) (lf 3473761) (lf 101717107957911))))) (node (node (node (node (lf 1138823) (lf 101167352037526) (lf 1585337443753328720) (lf 3260771)) (node (lf 7748434236364146507923) (lf 117661167575174) (lf 131407546245291) (lf 85772107743256)) (node (lf 1269903) (lf 1728595) (lf 1099011914909499570) (lf 1269903)) (node (lf 12685025453) (lf 5973385241) (lf 3482023) (lf 12685025453))) (node (node (lf 7305658333200028598407) (lf 1116994424628740264) (lf 57731273482311) (lf 3539307)) (node (lf 100615582834823) (lf 15638012041) (lf 13429788191944845393964) (lf 136349911810076)) (node (lf 12081004712) (lf 120410953375891) (lf 1135043461982863540) (lf 12081004712)) (node (lf 97318323159184) (lf 51133398278219) (lf 3359031) (lf 97318323159184))) (node (node (lf 13624369291) (lf 68723570860085) (lf 1071984270166769830) (lf 3539315)) (node (lf 32437539397651) (lf 1679437) (lf 16175194343) (lf 1785946)) (node (lf 7046832169) (lf 14295916693) (lf 1121530463204868280) (lf 7046832169)) (node (lf 133603213631667) (lf 999920078253867162) (lf 3227973) (lf 133603213631667))) (node (node (lf 14026940559) (lf 516155) (lf 128108608430249) (lf 3441023)) (node (lf 12550627467) (lf 183623811153990) (lf 1085498367919390896) (lf 128658296356966)) (node (lf 3959775243) (lf 119311441748119) (lf 25636634686) (lf 3959775243)) (node (lf 16443187381) (lf 139103053766869) (lf 3539287) (lf 16443187381)))) (node (node (node (lf 1105927) (lf 66524279136309) (lf 193522637144144) (lf 3408231)) (node (lf 954862087519273109) (lf 5973286983) (lf 131407411765419) (lf 119856968712216)) (node (lf 1826959) (lf 63228026216531) (lf 66528306159701) (lf 1826959)) (node (lf 8707709976289488486540) (lf 136903762043093) (lf 3244315) (lf 8707709976289488486540))) (node (node (lf 900812294652502150) (lf 11584834534455804051482) (lf 1612345848116297766) (lf 3285391)) (node (lf 118209782145171) (lf 7181279307) (lf 132507057873069) (lf 117659958689846)) (node (lf 3691307015) (lf 981902380739747986) (lf 2039929) (lf 3691307015)) (node (lf 63225610018867) (lf 1558296054712647706) (lf 3506487) (lf 63225610018867))) (node (node (lf 95118293049483) (lf 68723570810909) (lf 62129454243913) (lf 3375481)) (node (lf 50031738724379) (lf 6241787981) (lf 62129722695729) (lf 1982578)) (node (lf 11342766217) (lf 16443482325) (lf 14020102025498824900668) (lf 11342766217)) (node (lf 1089973376620331187) (lf 6241869909) (lf 3162443) (lf 1089973376620331187))) (node (node (lf 5570224147) (lf 1745097) (lf 1080992019110232232) (lf 83572547584016)) (node (lf 120409073868939) (lf 1712209) (lf 64329148424243) (lf 138553901154406)) (node (lf 102815948431499) (lf 999917878962176198) (lf 8658067569) (lf 102815948431499)) (node (lf 34638441930803) (lf 139103053766813) (lf 3473755) (lf 34638441930803)))) (node (node (node (lf 4764917767) (lf 101717107974297) (lf 194620672491619) (lf 3211625)) (node (lf 47832447000599) (lf 14027399367) (lf 1062978719843958954) (lf 136349643374616)) (node (lf 1286289) (lf 12470512451469814947858) (lf 13724936103172250435636) (lf 1286289)) (node (lf 1360121175547920398) (lf 136903762043033) (lf 3359023) (lf 1360121175547920398))) (node (node (lf 2885902347) (lf 103916399648923) (lf 128108608643271) (lf 3482023)) (node (lf 118209782145159) (lf 58829979607051) (lf 139104396091597) (lf 138550679928886)) (node (lf 100616656707719) (lf 1744981) (lf 136905641238745) (lf 100616656707719)) (node (lf 63225878470707) (lf 122610379350219) (lf 3440955) (lf 63225878470707))) (node (node (lf 139279) (lf 103916399599773) (lf 13282160193960348811304) (lf 3219847)) (node (lf 10537361555) (lf 14832738507) (lf 132507192107241) (lf 126458199326806)) (node (lf 12416524425) (lf 48934106587207) (lf 139104664395965) (lf 12416524425)) (node (lf 7852171315) (lf 51133398294557) (lf 3457359) (lf 7852171315))) (node (node (lf 12013707411) (lf 5839069255) (lf 59930565173323) (lf 117657408552976)) (node (lf 10478164998020038606868) (lf 925777) (lf 1666395641519685682) (lf 138554572243056)) (node (lf 128655344107691) (lf 999917328870719638) (lf 1056881) (lf 128655344107691)) (node (lf 11437260579666835849238) (lf 995415378645057692) (lf 3375457) (lf 11437260579666835849238)))) (node (node (node (lf 13355835527) (lf 136901614297241) (lf 15705358563) (lf 3391851)) (node (lf 100615582834835) (lf 14564335817) (lf 62129722712141) (lf 117658213859356)) (node (lf 160532187676712) (lf 118211795902611) (lf 139104664576213) (lf 160532187676712)) (node (lf 7583703085) (lf 1117012018962530456) (lf 3506479) (lf 7583703085))) (node (node (lf 13624254603) (lf 103366643761306) (lf 131407143297191) (lf 3391859)) (node (lf 119307280507017) (lf 129207314768011) (lf 1080994218401956012) (lf 128655343566906)) (node (lf 126456052383911) (lf 7852499029) (lf 136905574121688) (lf 126456052383911)) (node (lf 102816619602099) (lf 121510733373595) (lf 3350935) (lf 102816619602099))) (node (node (lf 9731956871) (lf 139100905906333) (lf 132506789404873) (lf 3441021)) (node (lf 102814874558603) (lf 15906611405) (lf 132507192074417) (lf 126458467762266)) (node (lf 1400875) (lf 1540279456911376406) (lf 139104597278908) (lf 1400875)) (node (lf 12148170901) (lf 6241820701) (lf 3408215) (lf 12148170901))) (node (node (lf 14161207443) (lf 6912794631) (lf 1630362445917274154) (lf 131951059927056)) (node (lf 14832607389) (lf 7583965201) (lf 133605898215603) (lf 14832607389)) (node (lf 11879686315) (lf 8120901719) (lf 3293443) (lf 11879686315)) (node (lf 101717107859607) (lf 14967070935) (lf 3490145) (lf 101717107859607))))) (node (node (node (node (lf 1204359) (lf 100617260679318) (lf 193520221225040) (lf 3309923)) (node (lf 15944596496403) (lf 126457260597382) (lf 130307900334251) (lf 100065759117336)) (node (lf 1826971) (lf 50033618231379) (lf 133605831098546) (lf 1826971)) (node (lf 15906250925) (lf 8120901705) (lf 3514795) (lf 15906250925))) (node (node (lf 110512261177481) (lf 1116994424494424216) (lf 57731273252903) (lf 3178861)) (node (lf 118209782161559) (lf 8560262142083443769480) (lf 13429788193594314162220) (lf 138548935098396)) (node (lf 1368103) (lf 133605092909203) (lf 1117027414004367540) (lf 1368103)) (node (lf 131953275011240) (lf 51133398278171) (lf 3408183) (lf 131953275011240))) (node (node (lf 13624500363) (lf 33539064438813) (lf 1071983720075411622) (lf 3277173)) (node (lf 50029725442067) (lf 5436448843) (lf 16040943847) (lf 1884262)) (node (lf 7046897705) (lf 14832836821) (lf 2072701) (lf 7046897705)) (node (lf 133602945163411) (lf 999920078253801626) (lf 3260741) (lf 133602945163411))) (node (node (lf 7674638247921714299016) (lf 516151) (lf 136905372803273) (lf 3473791)) (node (lf 14698111115) (lf 183623811153934) (lf 1085498367650955440) (lf 131956831289446)) (node (lf 7181131819) (lf 122610110881943) (lf 1958111) (lf 7181131819)) (node (lf 12685058197) (lf 121510733455517) (lf 3359067) (lf 12685058197)))) (node (node (node (lf 1543626759) (lf 31339772715033) (lf 1585337443753328720) (lf 3424615)) (node (lf 1237015) (lf 7047028807) (lf 1071986469458690250) (lf 126454038577176)) (node (lf 14966546575) (lf 50033618214931) (lf 68727329415253) (lf 14966546575)) (node (lf 4228259855) (lf 119311441764505) (lf 3522845) (lf 4228259855))) (node (node (lf 1138699) (lf 11584834534455803985946) (lf 1612345848116068390) (lf 3375473)) (node (lf 12282159239) (lf 7181393995) (lf 139104127639757) (lf 119858981978166)) (node (lf 6912663591) (lf 1089988771796639890) (lf 13872528070710125199448) (lf 6912663591)) (node (lf 63225878454323) (lf 1558296054712582170) (lf 3522871) (lf 63225878454323))) (node (node (lf 918828891648401546) (lf 68723570745373) (lf 66527500754985) (lf 3424633)) (node (lf 50031738707987) (lf 7315529805) (lf 13577380161132188991568) (lf 2031736)) (node (lf 15637749927) (lf 14832803989) (lf 14020102025498824769596) (lf 15637749927)) (node (lf 1089971177462849682) (lf 6241869901) (lf 3359055) (lf 1089971177462849682))) (node (node (lf 3422773267) (lf 1745101) (lf 1117020816129196200) (lf 85771570872336)) (node (lf 8043618171440365453450) (lf 663629) (lf 63228563054643) (lf 131957099724906)) (node (lf 129205167038635) (lf 999917878962176150) (lf 1056893) (lf 129205167038635)) (node (lf 31339772796951) (lf 139103053717661) (lf 3490139) (lf 31339772796951)))) (node (node (node (lf 11208302727) (lf 136901614297269) (lf 194621209362531) (lf 3309929)) (node (lf 47832446984211) (lf 14564270279) (lf 1071985919098699946) (lf 138548666662936)) (node (lf 1253521) (lf 12470512453668838203410) (lf 139104933028083) (lf 1253521)) (node (lf 1360121175547887630) (lf 136903762026649) (lf 3408175) (lf 1360121175547887630))) (node (node (lf 5033385995) (lf 102816351084699) (lf 131407277777095) (lf 3506545)) (node (lf 7896026202252887867526) (lf 12175328519691929477130) (lf 139104396091565) (lf 1523770)) (node (lf 127005875314855) (lf 7852433491) (lf 136905641238713) (lf 127005875314855)) (node (lf 63225610002451) (lf 122610379350171) (lf 3473723) (lf 63225610002451))) (node (node (lf 122891) (lf 139100906021037) (lf 13282196222757367775272) (lf 3375485)) (node (lf 10537361547) (lf 15906480331) (lf 132507192107217) (lf 128657222615126)) (node (lf 15637881001) (lf 48934106488855) (lf 139104127525053) (lf 15637881001)) (node (lf 7852204085) (lf 51133398229021) (lf 3490127) (lf 7852204085))) (node (node (lf 14161191059) (lf 6912811079) (lf 59930564976683) (lf 119856431841296)) (node (lf 14832345243) (lf 663569) (lf 1666395090623021106) (lf 138555109113976)) (node (lf 128654404575370) (lf 1777753) (lf 3162371) (lf 128654404575370)) (node (lf 11437260579116744491030) (lf 1135028616763703452) (lf 3408225) (lf 11437260579116744491030)))) (node (node (node (lf 11208417415) (lf 136901614280857) (lf 16242229475) (lf 3441003)) (node (lf 10268893319) (lf 15638077641) (lf 68726792478765) (lf 119857237147676)) (node (lf 1417385) (lf 133605361361107) (lf 139104664576181) (lf 1417385)) (node (lf 7583703057) (lf 1117012018962432152) (lf 3522863) (lf 7583703057))) (node (node (lf 11476787339) (lf 102816283967642) (lf 1071984270166999238) (lf 3424627)) (node (lf 14564139161) (lf 128657491853515) (lf 1135037413930401964) (lf 131953878499386)) (node (lf 126455112851590) (lf 14564368595) (lf 136905574121656) (lf 126455112851590)) (node (lf 133602945179827) (lf 122610245066955) (lf 3547567) (lf 133602945179827))) (node (node (lf 79174434898054) (lf 851282596235411612) (lf 132506789404841) (lf 3359103)) (node (lf 120409073885339) (lf 14832738445) (lf 132507191877809) (lf 131956025983066)) (node (lf 3959791659) (lf 1540278906820018198) (lf 139104060407996) (lf 3959791659)) (node (lf 16443154611) (lf 8389369933) (lf 3424599) (lf 16443154611))) (node (node (lf 12013756563) (lf 127008023060679) (lf 1630361895557480490) (lf 133050571571216)) (node (lf 121508719730837) (lf 132505178579089) (lf 134156727894226) (lf 121508719730837)) (node (lf 12684992683) (lf 5973401625) (lf 3326211) (lf 12684992683)) (node (lf 100617327796375) (lf 1827035) (lf 3514795) (lf 100617327796375))))) (node (node (node (node (lf 1204363) (lf 1515577) (lf 193522637176920) (lf 3342691)) (node (lf 954862087250813074) (lf 1646665) (lf 130307900137643) (lf 1245208)) (node (lf 1237135) (lf 63228026200147) (lf 2007157) (lf 1237135)) (node (lf 12684992653) (lf 5973286937) (lf 3547567) (lf 12684992653))) (node (node (lf 900803498022609030) (lf 1531963) (lf 56631493189671) (lf 3244397)) (node (lf 12282159251) (lf 1663051) (lf 139104396091627) (lf 102266795671606)) (node (lf 3691323431) (lf 133605361344659) (lf 1135041812513849524) (lf 3691323431)) (node (lf 1466419) (lf 51133398212635) (lf 3424567) (lf 1466419))) (node (node (lf 7453250302387237781643) (lf 68723570860077) (lf 1908841) (lf 3309941)) (node (lf 32437539397643) (lf 6241755211) (lf 131957436268774) (lf 1917034)) (node (lf 11879653543) (lf 16443449557) (lf 68727329366077) (lf 11879653543)) (node (lf 133603213598867) (lf 999919527894007962) (lf 3293509) (lf 133603213598867))) (node (node (lf 1812127763) (lf 178126521466952) (lf 136905372803241) (lf 3506559)) (node (lf 14698373275) (lf 183623811121166) (lf 1085497268139327664) (lf 133056342933606)) (node (lf 7181000715) (lf 119311441649815) (lf 1949918) (lf 7181000715)) (node (lf 16443220149) (lf 139103053766861) (lf 3391835) (lf 16443220149)))) (node (node (node (lf 2617368583) (lf 66524279136297) (lf 1859683) (lf 3457383)) (node (lf 47830433718291) (lf 7047094345) (lf 1071986469458690218) (lf 128653061865496)) (node (lf 122056126677134) (lf 63227757748243) (lf 13724918087124272185396) (lf 122056126677134)) (node (lf 4228177935) (lf 136903762043081) (lf 3178789) (lf 4228177935))) (node (node (lf 1812062219) (lf 11584834533905444192282) (lf 1612345298024710182) (lf 3408241)) (node (lf 14429642887) (lf 6107521035) (lf 139104127639725) (lf 126456051843126)) (node (lf 6912532487) (lf 1089990970819895442) (lf 13872528070710125068344) (lf 6912532487)) (node (lf 63225475784723) (lf 1558295504352788506) (lf 3359035) (lf 63225475784723))) (node (node (lf 1171471) (lf 103916399665309) (lf 66528037642313) (lf 3449251)) (node (lf 50031738707979) (lf 7315628109) (lf 13577380161132188794928) (lf 2064508)) (node (lf 12416589993) (lf 16443416725) (lf 14020102025498287898684) (lf 12416589993)) (node (lf 1089973376486105234) (lf 8389369947) (lf 3408207) (lf 1089973376486105234))) (node (node (lf 5570256915) (lf 14228750536) (lf 1117024664621220008) (lf 100065222246416)) (node (lf 1286173) (lf 7583965261) (lf 1666395641519816786) (lf 136355146301546)) (node (lf 129205167022219) (lf 972895731106496662) (lf 8658034801) (lf 129205167022219)) (node (lf 11437260579666835947558) (lf 139103053652125) (lf 3244381) (lf 11437260579666835947558)))) (node (node (node (lf 10134610055) (lf 101717107875993) (lf 194621209395299) (lf 3342697)) (node (lf 47832446984199) (lf 15638012103) (lf 1941613) (lf 102265050841116)) (node (lf 10470228112) (lf 120410953392339) (lf 136905641320661) (lf 10470228112)) (node (lf 1360121175145234446) (lf 136903761928345) (lf 3440943) (lf 1360121175145234446))) (node (node (lf 9597722763) (lf 103366643826858) (lf 131407143526599) (lf 3539313)) (node (lf 12416393367) (lf 129207314784459) (lf 132507057627309) (lf 119859250413626)) (node (lf 127005875298439) (lf 6241853525) (lf 136905641107641) (lf 127005875298439)) (node (lf 63225878437907) (lf 121510733439179) (lf 3506491) (lf 63225878437907))) (node (node (lf 122887) (lf 139100906021021) (lf 13282196226605859799080) (lf 3391869)) (node (lf 12550643867) (lf 14832771277) (lf 132507192107185) (lf 131955757547606)) (node (lf 15637749897) (lf 1540279456911474758) (lf 139104597410012) (lf 15637749897)) (node (lf 12416622771) (lf 68725718605853) (lf 3162451) (lf 12416622771))) (node (node (lf 10403111059) (lf 6912925767) (lf 1630362445917470794) (lf 126453501706256)) (node (lf 121508719730843) (lf 7583965201) (lf 134706483716307) (lf 121508719730843)) (node (lf 1417261) (lf 5973401685) (lf 3187075) (lf 1417261)) (node (lf 101717107957927) (lf 1135028616763637916) (lf 3440993) (lf 101717107957927)))) (node (node (node (lf 13355901063) (lf 136901614182553) (lf 16242262243) (lf 3457387)) (node (lf 12282175639) (lf 15638143177) (lf 68727060930637) (lf 128653330300956)) (node (lf 1482921) (lf 133604958691475) (lf 139104933028053) (lf 1482921)) (node (lf 132503030833297) (lf 1117012018828214424) (lf 3162419) (lf 132503030833297))) (node (node (lf 13624270987) (lf 1548349) (lf 1071984270166999206) (lf 3473779)) (node (lf 7969822186296669536392) (lf 119860459298954) (lf 1135039063399170220) (lf 133053390143546)) (node (lf 1384489) (lf 14832804051) (lf 136905573990584) (lf 1384489)) (node (lf 133603213615283) (lf 120410684874907) (lf 3178821) (lf 133603213615283))) (node (node (lf 44533509398543) (lf 1135011022027194524) (lf 136904835915977) (lf 3383707)) (node (lf 12550627475) (lf 15906480269) (lf 1085498367919587536) (lf 136354072559706)) (node (lf 7181017131) (lf 122610110882003) (lf 1139544861982818492) (lf 7181017131)) (node (lf 12685090997) (lf 8389369885) (lf 3473751) (lf 12685090997))) (node (node (lf 14161240211) (lf 118210990497927) (lf 131407546245347) (lf 136349106503696)) (node (lf 8117414155484147122316) (lf 132505178546321) (lf 134156727894194) (lf 8117414155484147122316)) (node (lf 11611234445) (lf 66526426882073) (lf 3350935) (lf 11611234445)) (node (lf 101167352135846) (lf 1827031) (lf 3539297) (lf 101167352135846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19c237bc32106d5 0xbcc17146f9833a 0x1bf614d826e8df7 0x1a32304c65f0c11) (w 0xe2434846ff8712 0x1bfc37446f18de2 0x1bfe327864c8dd3 0x10f2380c29b073d)) (q (w 0xe4413747038832 0x164e32f85928723 0x1934382c64f0bed 0x14bc384c40b0e0f) (w 0x1c36224852c8e17 0x1c3e2c4865d0ac5 0x1972388c65f0be5 0x158c2f987138cbe))) (q (q (w 0x16ba38bc40b0e2b 0xbec33b45af8cbe 0x160c30747198dca 0x192a38ec42f0e37) (w 0x1c7e2b187138e26 0x18b2390c2070401 0x1c9632e87238cbe 0x14ba393c56309a2)) (q (w 0x192431347298e0e 0x1cae13384a30b86 0x1232396c12d0321 0x164c316472f89ee) (w 0x1b741e886a08e63 0x1cd633385628e67 0x1cde2b185870cd1 0x102a39cc08d0401)))) (q (q (q (w 0x5940c9473b85f6 0x1cfe1bd87168e7b 0x1a241e881110d35 0x10241bd83890da2) (w 0x71c004469b8816 0x167e328859e8e83 0x14a23a1c0b1021d 0xa6c1b8474583c6)) (q (w 0x10ec1b847478526 0x75c0e447498ace 0x5f40c085588e97 0x1d3e25384de8e9b) (w 0x14023a8c3930a81 0x95c35a47538a2a 0x19642fa47558d9e 0x119429d47578cae))) (q (q (w 0x1d6e2fe85fa8eb3 0x17523aec6330ba5 0x1d7e2cd85d58bfa 0x17922d3c5810b4d) (w 0x1d8e2f987618cbe 0x1d962f685850b6d 0x1644133857f0b91 0x198e33185628ecf)) (q (w 0xe4239bc7370b59 0x160c2cc438d871a 0x1da607280088723 0x197c2d1476b81c2) (w 0x1db62c285aa8b47 0x17623b7c64f0bb9 0x1dc632585d98cbe 0x18de26885870c6d))))) (q (q (q (q (w 0x158c2cc86330cc9 0x16723b9c1950b33 0x1dbc2e847758b0e 0x1de61f3826e8eef) (w 0x1aae355837b0d61 0xd6c3bdc5d90be5 0x1dfe32c86568efb 0x16162c285fb0811)) (q (w 0x16423c0c5bf04cd 0x14fa2bfc11b0afe 0x10411b45918a2a 0xf411e47838472) (w 0x1e1e2c985f28f0b 0xdb23c4c0e7021d 0x37c004478b8646 0x13fa3c7c0e30f1b))) (q (q (w 0x197c2e647918a2a 0xb9c3cac5f30f27 0x179e32c85e68f2f 0x1e6e1d587998bb6) (w 0x14ea3cec60d0859 0x16043ce479f8a2a 0x1e862b886cc8f3b 0x7941a680fd0111)) (q (w 0x1b9c18586da81fb 0x1b0c18586ca83cb 0x1e8e224842c869b 0xdb20edc1db0111) (w 0xa74236431b8636 0x199a3d2c4e309c2 0x70410046678bfa 0xa7c27247a78136)))) (q (q (q (w 0x160c31847a98536 0x10c248841e8f57 0x5f40c484908f5b 0x186632f86188f5f) (w 0x18e23d8c64f0c79 0x53c0d146398cbe 0x4ee0a4813a8f67 0x196a3dac64b0a61)) (q (w 0x1606326854d0b02 0x193605780a90011 0x196e0eb81df0471 0x163c3dbc6510ae9) (w 0x59c3dcc11b0002 0x142c29747bb82be 0x1ef61c4852e8a17 0x65a3dfc6590c75))) (q (q (w 0x49421747c182ca 0x18ec32c860a8f87 0x15dc2ba80008c17 0x2b405380088aeb) (w 0x18be3bf862e8aef 0x16523e2c50909e5 0xcfc1fc47c78cb2 0x1f2e07383c28f93)) (q (w 0x1ef22c3c5870b71 0x4b421745b98422 0x160e2c185a88f7b 0x1f3601e803f0929) (w 0x103620687070a61 0x17323e7c4a7091d 0x141c2ab45cd8e46 0x1f4617d84d08e47)))))) (q (q (q (q (q (w 0x129c2ab47d38892 0x1de61f187788fab 0xd1c29247d78782 0x18ee3e3863a8fb3) (w 0x1c8e27784970e45 0x156a3e3c3b90475 0xf0a3edc3c90a0e 0x18cc30f47dd81d2)) (q (w 0x1f7e23e85b50c3f 0x1f862ae81e70aad 0x8aa2c1c5830c1d 0x196430d460f8366) (w 0xcb23f1c5a50c37 0x125c2ae47e58682 0x18f4327861c8fcf 0x1fa627784770c7b))) (q (q (w 0x137a3f5c5870451 0x1cc40c947ed88b6 0x1fbe09681ee8e63 0x175a3f8c34b0ab9) (w 0x1fce2df85d78ca2 0x103617d84490819 0x222e5c6510b95 0x1394364465181c2)) (q (w 0x1fde24c854e8feb 0x1b323fcc4470a75 0xd2404547fb8422 0xf1a041c08303c2) (w 0x1264267408b8642 0xd26327860c83c3 0xdca306c2490d31 0x9ba327c01d0042)))) (q (q (q (w 0x14ec36647fd868a 0xf0a3ffc5070a12 0x544236480185a6 0x9ba236c4df09c6) (w 0x1b02401c3470542 0x60c12e480586e6 0x20260d38204900f 0x1ad2405c11d0449)) (q (w 0xcfc137480d82ca 0x15040f18526901f 0x8e435a48118a76 0x20561bf852e9027) (w 0x205e36284110d8d 0x7ca391c72308ed 0x141c29d45838b06 0x206e0eb82209033))) (q (q (w 0x14ec29f815508d5 0x207e30f847a903b 0x4f22cec6370b39 0x208610086378292) (w 0x19542a74823840a 0x1edc2df45898b12 0x14a22dfc2670002 0x8123dbc55303ce)) (q (w 0x70c11e48258386 0x1d9e3b3811a904f 0x155a414c23f0ab9 0x14542ab482b868e) (w 0x154c0f3825e905b 0x96012826e905f 0xa0a418c56d0d9d 0x9b41fb4833852a))))) (q (q (q (q (w 0x17f431a43f587ea 0x18d6190836c87ef 0x20d61f382b70789 0xf0c41bc34b09f9) (w 0xe3c29d4839863a 0x55429f483b88d2 0xb74032483d8a76 0x2cc004483f85ae)) (q (w 0x20041e348418156 0x210e0e185049003 0x1c4e2b187130a5d 0x1c5420348458a12) (w 0xea42f38660908f 0x15b41e788498ac6 0xaa415785be9097 0xf0402182c08553))) (q (q (w 0x624091484d8786 0x77427c8524909f 0x214e073823890a3 0x16261d485890bc9) (w 0x179622385070a59 0x139242ac49908ed 0x1dec205485788b2 0xc142df477b86b6)) (q (w 0x111c2724305861a 0x7740f38236861b 0xe24384853090b3 0xc5c15f47098892) (w 0x1d8c203485b84de 0x17f4320485d8756 0x17ea42fc5ed09de 0x70c27f43f787ee)))) (q (q (q (w 0x112c17c84cc8bf7 0x112e179840885f3 0xb8a39bc73703e1 0x1782430c40b0f2a) (w 0x19942b1476d8eda 0x174e2e986330ccb 0x1c14203486385d2 0xbcc26645dd8bba)) (q (w 0x21961e888468e0b 0x10fa433c16f104d 0x102a434c13508ba 0xe24203486b85e2) (w 0x21be0a3813c90db 0x199e2b186670bc1 0x158a438c27706b6 0xf7c42348738cc2))) (q (q (w 0x21de0c0817090eb 0x198243cc3cf108d 0x19862b186570cb2 0x1724133487b8a92) (w 0x19642fa84068b93 0x1c4420146578cae 0x17f42f047118cba 0x21f60b787408bc3)) (q (w 0x158c11785870cd1 0x2206142836a90ff 0x1cda2d6c5bd0b59 0xdb2441c0930422) (w 0x2204442c36b003e 0x221e10c85409103 0x4f238fc71f0e19 0x22260ff8201003a))))))) (q (q (q (q (q (q (w 0x1022445c7630811 0x18c631886330bf2 0x158a319c27706ad 0x13042b347258e4a) (w 0x223e0a78202911b 0x22462fb876f06b1 0x1502449c07b0401 0x2256230843f0292)) (q (w 0x225e28c81bd09fd 0x99a44cc4c50acd 0x8414145c38b86 0x21ca44dc43d087e) (w 0x16c611685b10cb2 0x14ea32cc1e70471 0x14dc100489d88b2 0x197c2f98408913f))) (q (q (w 0x11aa32ec5630cba 0x6f4280465f829a 0x171c13348a18a32 0x1cae0bc872a8b8f) (w 0x10a4217814108ad 0x1c4638885628283 0x228e17287950811 0x1304452c3fd0acd)) (q (w 0x1fce3f98266914f 0x22023cbc7970815 0x17f42f648a98716 0x17f607583c68bdb) (w 0xafa455c4c108d9 0x22b6247848d008a 0x1bea457c27705c5 0x116426f48b184ee)))) (q (q (q (w 0x22d602e810e9167 0x76a45bc27105cd 0xfec04541db80e6 0x1ede1a587b68117) (w 0x16e2386c56f0e19 0x15cc39d45b98ae2 0x1c262b887088e77 0x2206c5730819)) (q (w 0x15f4000457b8af6 0x62bc80008afb 0x99a08dc58f0235 0x171413345798b82) (w 0x158e334856284cf 0x15e22c6c5bd0b19 0x192430045798ca6 0x632480008b1f))) (q (q (w 0x180a2dec6490b85 0x18ac13345c18c56 0x15ee2f8857a84cf 0x15f22e1c5f10b8d) (w 0xd04428457d8b76 0x17162b8869a8b77 0x21e22e3c0410f59 0xab445745f18ada)) (q (w 0x180e2f385ce8c03 0x13fa315c1f90e95 0x6410246498102 0x13f4324832a8ca7) (w 0x19a615683ae8c93 0x212234dc5e710e5 0xb6c27147ad855a 0x7fc056886e9093))))) (q (q (q (q (w 0x1040ba48518402 0x1403d882290df 0x8e40be817490f3 0x1fc45cc23d115f) (w 0x15ec2d048bb800e 0x22f615c83c48b43 0x12cc23648bf81ce 0x20de19f883688db)) (q (w 0x230627f83410a09 0x12ea461c4c30acd 0x8e2462c55b0312 0x1ec19548c781ae) (w 0x232e20785049193 0xb92466c1370405 0xf40ba48cf8ba6 0x234e181850091a3))) (q (q (w 0x1407648d5834e 0x69c18188ca91af 0x236606083ae9197 0x80246dc69b0759) (w 0xd6246ec1c5014e 0x22bc41348df8606 0xc941b948af8386 0x238e140837291c3)) (q (w 0x239627787b10ba1 0xea2473c3110551 0x17b41d548e98c06 0x2341ae48eb8c82) (w 0xab42c448ed84e2 0x17b430848ef8932 0xab413b84290752 0x23ce3ae82e891e3)))) (q (q (q (w 0x1ce247ac3410ab5 0x16042974739834e 0x23de13982a88b03 0x185a30ac5c30c29) (w 0x1efc27746178afa 0x11dc30f85de91f3 0xab413b841106ae 0x39c1e248fb8616)) (q (w 0x23fe03b800891fb 0x1d9a480c08f0551 0x155a250c4a1093e 0x231628f8767918a) (w 0x226a481c51f0aad 0xc0c1b6490588b2 0x21e60408878920f 0xea2484c7b10bd1))) (q (q (w 0x6c1b9485f90be 0xc4e3f983129217 0x130c486c3ff0acd 0x24461798710921f) (w 0x24320a2c14508a5 0x2841b6490d8982 0xfbc137491387fe 0x245e2ae891587da)) (q (w 0x20aa314c57f0c51 0x67c091482b868a 0x12642a449198342 0xdac03d832e9237) (w 0x116c21e491d86e2 0xdc222dc27d0986 0xa4c26f491f8142 0xa742704921852e)))))) (q (q (q (q (q (w 0x1314381492389c6 0xd6c00682e88e07 0x1064246492584f2 0x14c40ea8510924f) (w 0x146c18c84fc83ab 0x7560ea852c8a63 0x13fa494c0a506e1 0xff4426492b8a3a)) (q (w 0xb2c16382e2925b 0xc4006857c925f 0xc52498c2e705c6 0xc561ab835b00d6) (w 0xc52499c2d50581 0x51429747f38fe6 0x17bc1f041458a5a 0xff41e243e18b7a))) (q (q (w 0x24d617987168bdf 0x24de25482b70919 0xad249cc3fb0acd 0xad617382e30062) (w 0x1d3a49dc2f30815 0x2cc471474f8982 0x24f6191800891c7 0x133426882cf0e55)) (q (w 0xb1c23b472b8892 0x9f41b542cf859e 0x195e32b854c927f 0xf1248dc5091235) (w 0x250e07589418576 0x10fa0edc1db017d 0x5d24a2c445052e 0x101a4a3c23d04aa)))) (q (q (q (w 0x1cbc3ea48919122 0x22b2397c4c1094e 0x249e20c892705a6 0x7324a4c28106e1) (w 0x8f44a5c23b03b2 0x253e490836a929b 0x254614d829f0e9d 0x8f24a9c1a703e1)) (q (w 0x25444a747418e82 0x8ea4a7c4c1094e 0x22ea4aac16f01b6 0x255e19688bb8102) (w 0x13324acc16d0475 0x13ca177c2ef093e 0x256e0d3849f8606 0x1fc4aec2c10789))) (q (q (w 0x257e426832d000e 0x48a4b0c1c303fd 0xf94137496384aa 0x172c3c043e587d2) (w 0xdc215ac2c7056a 0x185422a427f84fe 0x10243ab854e858f 0x4e222ac3df0492)) (q (w 0x12cc2ab45cb8042 0xc0c15387228eaf 0x10f2391c3c3078a 0x73a2e5c43f0b96) (w 0x2596102820303ae 0xdc24b3c0ad026e 0x14fa4b4c27d071e 0x13c45b496b86ea))))) (q (q (q (q (w 0x9ba45bc10f06e2 0xe2c137496d88ca 0x2cc4a4496f871e 0x10f414a889a9293) (w 0xe5c1ca826e92e3 0xd1416b86fc92e7 0x9ac23288108dfb 0x25de0ef812292eb)) (q (w 0x740a481fb0271 0x14f24bcc3710882 0x15024bdc521042a 0x15724bcc27d12f2) (w 0x156a4bec4af04aa 0x7324bfc52104a2 0x8dc4c0c23b00fa 0x2616262841c9307))) (q (q (w 0x261e33187b109dd 0x2ac4c4c1c10409 0x263610a853e9317 0x263e12781bb0471) (w 0x22624c8c1e70a4d 0x864091499387fe 0x265e2308886932b 0x13844ccc14f0a81)) (q (w 0x266e25384c108ce 0x267612c825b0245 0x18ca473c30711cd 0xdd4423499f8616) (w 0x199e333899e9343 0x263244fc89f09fd 0x5b411b498d8a32 0x67c27349a38386)))) (q (q (q (w 0x6242ad49a5896e 0xb6c16a83c0934f 0x26ae1f3882c9353 0x1882466c0a31199) (w 0x26a44b749ad8eb6 0x9ba4d4c32107f6 0x70c11c49af85ae 0x26ce1af888c9363)) (q (w 0x26d628c81bf0a01 0x26a64b789a91355 0xfca4d5c7af0475 0x1454416855904ae) (w 0x26e625a8558936f 0x20b24ddc1df12c5 0x1de44dec26f0966 0x70c44449bf863a))) (q (q (w 0x5460a8846a9383 0x2072254c4a904dd 0x4f24e1c26b0a3e 0x15624e2c46708b2) (w 0x231413749c7895e 0x1de4481826e918b 0x272628385429207 0xf124e5c3f7099d)) (q (w 0x14242a649cd87ca 0x1c1e3838406939f 0x7c24e8c26b07e5 0x6409c44eb89d6) (w 0x170c323850e93a7 0x275e16987fc93ab 0xdb246fc08d11bd 0x13f24ecc3250156)))))))) (q (q (q (q (q (q (q (w 0xc941b649db8a2e 0x2544415826e93bb 0xb4c4074951894e 0x277e2e18646901f) (w 0xcba4f0c37b0815 0x86429e49e3867a 0x9b425d49e588c2 0x27a61fb84d093cf)) (q (w 0xd624f5c2fb0e76 0xe3448f49ed8616 0x27be1858356923f 0x14fa3b2c7650459) (w 0x14842ad49f18a42 0x155c37e853a93e7 0xab4474860093eb 0x27de2a8853a91d3))) (q (q (w 0x176a4fcc5d50c41 0x2c411048f991f2 0x27f6040832c93f7 0x149a4ffc57b0c8d) (w 0x272c39d4a01868e 0x79c29e49cb85f6 0x80c05381ce9407 0xf7c32b4a0583fe)) (q (w 0x27a64f4840a940f 0x13c418481eb0371 0x181c2cf841309de 0x7ae250857f0236) (w 0x1342209c561140d 0x14242c044a185e6 0x113c0f5459f8ac2 0x934125824908a2)))) (q (q (q (w 0x1524297852d0e1a 0x1584284854d1236 0x17d43bf85f30c72 0xeaa0f5c5f70dfe) (w 0x1ec004424b8196 0x2bc087424d803a 0x11461ef89ce889f 0x1aac1c480a10d09)) (q (w 0x9242a745498d62 0x1aae15683ac8a9f 0x8f2358c2f50811 0xe24423491b82de) (w 0x282e06e823a9413 0x13f2506c3d110b9 0x8ea507c347067a 0x10645074a1184ae))) (q (q (w 0x285619e832a9427 0x1e6a50bc1d90ab5 0x23223cdc9ef0616 0xab423e4a19867a) (w 0x101c3b183a89437 0xebc3cc83568ec7 0x28763ca82e48f33 0xe6e1cd826b0739)) (q (w 0x9ba0eac9df03a9 0x146427f439d853e 0xaac23d49df837e 0x8ec03e82368557) (w 0x28860c184e2943f 0x13ba511c7790785 0x2896217860b8c16 0x133a513c1dd0399))))) (q (q (q (q (w 0xdc2514c62d092e 0x64a126c36b049a 0x16740ca4a2b8eea 0x7840b287308b3b) (w 0x28b616883008e63 0x8f2517c1d904bd 0x278c1b84a3183fa 0x28d603c80089467)) (q (w 0xf1c1e2833f135d 0x13f40ee81c8935f 0x86c08b4a378a0a 0x152e24e854a9473) (w 0xdb451dc2950509 0xc842824a3d86e6 0x13f40ee8504947f 0x7242824a418642))) (q (q (w 0xe7a520c3211482 0x53409c4a43817a 0x12fa09cc43d088a 0x21dc24644bf85b6) (w 0xa7c2214877892a 0x291e0e78200948b 0x259409e811f0292 0x4bc09487b89493)) (q (w 0x156416d83f28253 0x13fc1198a4b8ab6 0x293e0d984f2949b 0x642528c7bf09e5) (w 0x6cc0f74a538eea 0x1f7e20887de94ab 0x295e14f829706e1 0x88243bc4c110ed)))) (q (q (q (w 0x296629f883d03be 0x28ea4c8c5531321 0x296e1b9836d0036 0xadc1e282db0925) (w 0x292400c896494bb 0x120c2dd855894bf 0x1112530c23b0472 0x43a531c0190036)) (q (w 0xf12532c0e100f6 0x8e2533c0d907d6 0xcfc1e24947928e 0x2d2534c5fd065a) (w 0x43a05ac003000e 0x2b451a4a6b8aee 0xcb2536c20303fe 0xc745114a6f867e))) (q (q (w 0x23d45114a7184de 0x10fa47ac26b07c6 0xe242c04a7388b2 0xbac18645818a12) (w 0x6a41218228861b 0x1ea4254424384c2 0x202609288088953 0x216062808501e5)) (q (w 0x137a079c5150bf5 0xe7429e4a7588ca 0x8c40e4439d8e96 0x156416981d90926) (w 0x124a53bc4ad0aae 0x155c2ac83b70462 0x1f1e2aa87c694f3 0x29ee24a85650789)))))) (q (q (q (q (q (w 0x120624083bd0acd 0x1f1c2ad823314f5 0x159c1d8855a8f8f 0x12043e384830462) (w 0x192429e874b14f2 0x29dc137896f053e 0x145427f84fd0102 0x9542ac4483941e)) (q (w 0x1d2c0eb8123095e 0x204241853f107a 0x120e28a84ff09fa 0xb5624782d50929) (w 0x1f1e1af83fd0c91 0x29de27e8a0f0ace 0x128253cc27705cd 0x16640cb44a19062))) (q (q (w 0x2bc04e83988b33 0x18b42504a7b853e 0x1b2437c81930b26 0x43c02d804f088e) (w 0x1aa22c9ca0f14f6 0x15942c98a7b84ca 0x56c11a887d14ee 0x11ac08f81c90906)) (q (w 0x13fc27e8081053e 0x1dce09687728b27 0x1d5453bc5f10d85 0x102a53ec22714f6) (w 0x15cc1798a1d943a 0x8ec53e825e94ff 0x4741ba848314ba 0x204235811f0392)))) (q (q (q (w 0x9bc16a856509fe 0x297627e8a0f053e 0x8c53ec0e30011 0x19241b183610206) (w 0x20408f81c9141e 0x1a821b0c4ff09fa 0xd82540c6f310ea 0x20408f81c901ce)) (q (w 0x55c32f84ff09fa 0xa7c2c9846b14ba 0x11ae53d87ee86c3 0x198a2c9c5731275) (w 0x164c37982650ada 0x11ac2d585a70eb6 0x81c35486c506ea 0x69c24183610a7a))) (q (q (w 0xf7c203436189fe 0x13f43e3889888d7 0x14f21b0c361141e 0x11a43d485ab829e) (w 0x277c0b6812304de 0x24dc1de839d092a 0x2234260835f0c92 0x13f40408a0f06c2)) (q (w 0x12ac247435f89fe 0x10c15f43618982 0x62424a80438476 0xb54137831d091e) (w 0x20f40eb812302da 0x13fc040853f0e96 0x19221cec4fd06be 0x12821dec4fd0902))))) (q (q (q (q (w 0x10a240c6c90df2 0xe7413583bd0642 0xb5424a848f0312 0x75c091874b02da) (w 0x2041af883d0a7e 0x882021c4ff09fa 0x207452b839d8142 0x1d2c0b68361098a)) (q (w 0x20f429f81d70246 0x14ec27f84fd0102 0xef6021856506be 0xba2250c2f305c9) (w 0x12ae25086e504ee 0x12063c9862d0901 0x120425584a10dad 0x274011804f00b6))) (q (q (w 0xa9c15d80090442 0x4ec04081d7088e 0x4ee2b987048047 0x624240c0e70475) (w 0xef432480230926 0x207413582970546 0x5b41b08043098a 0x14ec3a581d70246)) (q (w 0x120c1af853f107a 0x8e27f84fd0102 0x158a021c79d0ba1 0x222c1d6435f8fd6) (w 0x8e21dec56107a2 0x210c0e1830311b2 0x12ae073823c8943 0x1902301c60305c9)))) (q (q (q (w 0xdec42e46d78eb6 0x1c16071823a8dcb 0xee61dc833f065d 0xab40f085cd05c9) (w 0xd2c29245cd85ee 0x15842e6479d8ab2 0x13fc46087448b9b 0x18e432a84508e8b)) (q (w 0x158410281a709e2 0x1146284809f047e 0x12f23d2c7a50d91 0x1f1e27084e505b2) (w 0x43a3f5c21b14f5 0xef204cc09901be 0x1ad21dec2ad05ea 0x27c102488b84c6))) (q (q (w 0x19c417a85c491b3 0x43c08a83ff07fa 0x29761bd86c093bf 0xf7c3584a8387fe) (w 0x44408a86990ce2 0x104427886410eb6 0x1ad441286cb0a12 0x2a1604f856104c6)) (q (w 0x1a6427983d711d5 0x39c06b86cb0d86 0x244a475c0c1104a 0xc2c3608a87817a) (w 0x23ac36586c30606 0x2a2604f882501ce 0x1b3446c81a71509 0x23663628a7b0436))))))) (q (q (q (q (q (q (w 0x14ac2a281f70e89 0x1d12542c5090d96 0x1b2c542822303ae 0x11c420d85450a12) (w 0x2a1629588d90292 0x1a6433883bd0d85 0x44408a80c101ce 0x1b2c3b8899e9517)) (q (w 0x1d1436086c30a5e 0x15841ff83fd1506 0x28923b8c52b040e 0x217a512c2770616) (w 0x28ec4894a8d879e 0x2a3418183730c9e 0x1b142088a250d82 0xef2512c2ad024a))) (q (q (w 0x45434c86710196 0x1d143654a3b8222 0x27c2958a250e8b 0x236453d81f70ee2) (w 0x1b14238841b150a 0x1c1c2974a258a8a 0xf5c360837b0e0f 0x44405e86991226)) (q (w 0x222a546c2070ac2 0x27c0878a8f81ce 0x281e52e8a069523 0x1b0c54880190279) (w 0x29ec0fb8771144a 0x106c3628545150a 0x1dc646c814908e2 0x1dc63b887eb0d99)))) (q (q (q (w 0x9840eb81df1025 0x8e2111c6a90446 0x98c35a823d02fa 0x88c10981f70246) (w 0x1e3c44542238292 0x228a409ca7b026e 0x228e2b082f5055a 0x204c53d821b0445)) (q (w 0x2a3c36142238ee2 0x228a1dec0c1077a 0x43c1fe86c300a6 0xf7c08a8671077a) (w 0xcb21dec1110d32 0x17445d8949104a 0xf1c1e2833f14f6 0x70c45b832c91b3))) (q (q (w 0xf419f823d14f6 0x23641e383c5000e 0x1b0c15382630d6a 0x42c08188a305ca) (w 0x17cc3c983bd009e 0x19c41ef82f50812 0x45405b80bd0d32 0x1dc423885610222)) (q (w 0x2514141410b8446 0x277c54187288447 0x2a22141c561021e 0x14241418205034e) (w 0x98c35a88250d96 0x81c53d821b0d9a 0x10ac22487a48507 0x103c1d685eb0e36))))) (q (q (q (q (w 0x1b343d7848f054e 0xef636281890306 0x19c41b88a5d0819 0x13043648115017a) (w 0x1a641eb83bd0aca 0x35c36286c30042 0x30440980e70f1e 0x4940fb823d046e)) (q (w 0x86c36682070506 0x85c109812302da 0x1b1c53d82630d6a 0x1e3c11e42838216) (w 0x20121dec1f70032 0x1b0c00d83030616 0x434073878f11d6 0x8140d388250d96))) (q (q (w 0xdc41988a8c821b 0xf5c2cf83751506 0x8140e082070d86 0x8ec1298699047e) (w 0x20943658509021a 0xa0c1de821b0d9a 0x48c08586c702da 0x1ad453d82170426)) (q (w 0xdc4503433184c6 0x6c19883fd017a 0x94c34c823f0ac2 0x1b2c284810d0476) (w 0xef410d86cd104a 0x42c363816d0506 0x29ec10b82130246 0x1142198c2630d6a)))) (q (q (q (w 0x2401f8493081e 0x94c0c486990662 0x704284810d0476 0xef441282050d96) (w 0x48c366816d0506 0x84c10d82170d6a 0x42c3638a7b04c6 0x43608886988217)) (q (w 0x1b02141c4190889 0xef6362833184ee 0x29ea198c3ff0661 0x8da085c10b013e) (w 0x1e744be440d83be 0x8dc0e18255095e 0x1ad4091816d04aa 0x98c109821b042e))) (q (q (w 0x114608586cf14f6 0x192c20d87610941 0x1b0c2978813055a 0x70c1fe8a830472) (w 0xd2c29288250ace 0x15842ae85590a0e 0x27c22886c7040e 0x1b3c12a821b0d9a)) (q (w 0x84c10b81230216 0x1b1413884448943 0xc2c47d82ad0f32 0x159c1ff8a830d82) (w 0x7dc36186cb083e 0x8dc06080e70386 0x128424b81810476 0x1b1c08586cf04aa)))))) (q (q (q (q (q (w 0x48c10d86cd08a2 0x1b2a250c213042e 0x28ec361459f8a0a 0x128435a856707fa) (w 0x1b92250c4510d8e 0x260a372c5610616 0xcfc195472984aa 0xffc2ad85010ee3)) (q (w 0xf1c40082c08f33 0x12862508a7a8f3b 0x14923d2c1c114f5 0x1d340c087f18fe2) (w 0x73410d82170246 0x1b3c11d82390f4a 0x17b433447a58216 0x1b0418584f30c82))) (q (q (w 0x141c2dd87d91226 0x1b022ddc1a70d96 0xf241a289130dca 0x15641dc84b907e6) (w 0x1b3409185bb0ab6 0x1b3c0e6821b042e 0x1b2c22886c70216 0x5d225cc6c30182)) (q (w 0x6040ba45bb8e9a 0x1f662dd834b0aba 0x16ec3ec87eb0a49 0x37c06b84b9046e) (w 0x1b3c3d280e301ce 0x16ea25cc4510216 0x78c11c823701c6 0x42c36784b903ae)))) (q (q (q (w 0x85c53d44b988a2 0x12e40ef82550246 0x43a085c10b0d9e 0x29ec04f88af007a) (w 0x209c53d44b98aca 0x42c25084510972 0x42e22886c71516 0x222a228c9a70aad)) (q (w 0x5b445d410b8216 0x12bc24744a1847a 0x1e5e17a87968973 0x148a206c1d70819) (w 0xf4435245238fe2 0x18c426846a5879e 0x8405e824c8c63 0x37c11a8009040a))) (q (q (w 0x1e9604f83ff0082 0x28323ecc5611275 0x9b418047eb8ac2 0x1a8c1c486828fe3) (w 0x1b7c1c4868a900b 0x1e5e2b087969147 0x23661b6853709f9 0x98635a82610d51)) (q (w 0xb92475c3d10d2d 0x129c27049a78f26 0x281e15682e293bf 0x28ca512c2ad05c9) (w 0xdb251dc64f0042 0x23cc2f540838106 0x102a479c3a904e2 0x283434c4a5d85ea))))) (q (q (q (q (w 0xc0c1b883750d86 0x35c004864f0042 0x30407180e701be 0xffc2b081f7047a) (w 0x283653d80b11116 0x8640918253022d 0x1602541ca7b0216 0x1d5436586cd079e)) (q (w 0x158408b86870d86 0x8fc113810b040e 0x2402c85819506 0xcbc19e83710036) (w 0x43c0eb8989104a 0xffc102888b0466 0x22541ca7b0162 0x2a2602c8a8580b6))) (q (q (w 0x158433882f51439 0x1b5c2794a1d809e 0xdc41ba8a1c9517 0xa9c01f80090036) (w 0x2a0c08b80fb078a 0x814119810f1512 0x42c058898907fe 0x160250eca7b1116)) (q (w 0x6c004803f0bfa 0x43c5448a1d06e6 0x262441283ff0466 0x2c410281d71116) (w 0xbe4364458194f6 0x1b1c24984c1092e 0xeb415382ad11ce 0x17cc2fc87610f56)))) (q (q (q (w 0x1b141e887eb080e 0x158436186990d96 0x238c1ba8567083a 0xbe60058a7b06da) (w 0x1b1c36484c10929 0x13d4204841105e6 0x17a43b087b10be6 0x1b2c36283d10756)) (q (w 0x10742b086c30d32 0x9b419e885b1292 0xbe4181832f04d6 0x38c07380d70012) (w 0x20941ff87430182 0x8140d3888b1312 0xbe653d80b1141a 0x38c01b80ff022d))) (q (q (w 0xcfc1b8801b0012 0x2c41ff833d0686 0x2242dc32f1512 0x216c1b9801b0e0a) (w 0x26242c082f90902 0x42c4458a0d104a 0xbe653d80b107fe 0x216e01e801b0011)) (q (w 0x8d4004864f0409 0xdcc42d874301c6 0x172473c3ff0162 0x20c506c10f0226) (w 0x1400380df0382 0x20e05883ff11ce 0x1284473c65b0245 0x26240a48a7b0382))))))))) (q (q (q (q (q (q (q (q (w 0xbe404180b101be 0x1286085888b14f6 0xe3c0bf83e501fd 0x42c1128123022e) (w 0x2876262844287cb 0x1b3420385091515 0xfac2b086cb0d9e 0x9a402680ff0792)) (q (w 0x86408b8375073e 0x75c04383e5023a 0x8142c0832f034e 0xdc400c833d104a) (w 0xf4544885b0012 0xc0c05883ff021e 0x222c53d82f90106 0x159a026c4a10216))) (q (q (w 0x78c0ba84ff0912 0xf9608582250242 0x227c091816d0835 0xcf419783e5042a) (w 0x4dc0a4802106e2 0x39c11a8009040a 0x20c250804d01c6 0x42c53d80b105f2)) (q (w 0x8e2026c88b07fe 0x28d445a4083839a 0xf960b5823a85f3 0x1b82041c65b0105) (w 0x1286352869d07be 0x160634085090cf9 0x19f626084c30835 0x156242dc1cd0479)))) (q (q (q (w 0x9dc3bd48b58a2a 0x17762ee89ec9507 0x22a546c5611121 0xb6c25d4a8f807e) (w 0x234e28388d28977 0x156a548c5010d95 0x272a25dc5590976 0x1de41f949cb8712)) (q (w 0x2a4e1a5891505ae 0x8e23f8c26b0fe1 0x7740f388590082 0xd5c3bb82e290b3) (w 0x282e12b8a0a952b 0x15723f6c4c30fd9 0x1382549c5591526 0x233a54bc4590986))) (q (q (w 0x9442ac48cf855a 0xdf438b4a998a42 0x2a7625385589537 0xf0a54fc2ff04dd) (w 0x182c2144aa181ba 0x247400282848c17 0x9642ad4aa3865e 0x55414f846e954b)) (q (w 0x59423c446f8a72 0xa7c14a8702954f 0x2aae3af81949553 0x1c76208871d0cc9) (w 0x236e13180cb11b5 0x2ab61bd837d0d25 0x73a344c3890d11 0x13e60ee84f90102))))) (q (q (q (q (w 0x1802557c2770859 0x2396208830b11ca 0x2ac6343837d0d81 0x1a2655686890db1) (w 0x2ab61b582971101 0x12a2559c28506e1 0x15043e3853d068e 0x2ad63c787428953)) (q (w 0x15023e3c4670f8d 0x239a55bc36b052e 0x9cc16348e78292 0x2ae61368398858f) (w 0xd8c50c4abb84d2 0x26461a589909433 0x1bda1dcc07f0771 0x130449b46f787f6))) (q (q (w 0x22ce26188b2926f 0x299a3a1c3ff0e85 0xbf44d24a6787fa 0x7862b581e0934b) (w 0x273a532c3fd14c9 0x15ac3fb49cf8ad2 0x277e26089de8fef 0x2ada225c5730895)) (q (w 0x144b34ab7871e 0x247e1ff891e92cf 0xb1a3e3c11d0f8d 0x15bc38f42c784ee) (w 0x21162b488448e3f 0x272a488c5731221 0x2f408b49cb8ae2 0x22de1ff88b6957b)))) (q (q (q (w 0x2ad2177c56b05dd 0x13144934ab587fe 0x11562b68454924f 0x1cc23ccc3fd0f31) (w 0x15bc39547318ad6 0xbd402982e68e57 0x14a427f4abf84ee 0x5c48545299182)) (q (w 0x2b0618587ea9217 0x146028827905cd 0x10aa561c3c90785 0xc46b4ac58822) (w 0x2b1e17a868091af 0x19c2564c2f50cd9 0xb4415f4acb85ea 0x2ae655c8300959b))) (q (q (w 0x802567c1090acd 0x20451e4ad183b2 0x73c002813c95a7 0x2b5e00b820295ab) (w 0x2b662fa877f0fed 0x141256dc1090405 0xbd433d4add80fe 0x158420587d915bf)) (q (w 0x2b8606c86c28fb3 0xbcc541c5611505 0x2b961e8867495c7 0x192256fc2f315bd) (w 0x1de445e4ae7906e 0x1140b848bd94e2 0x13fa0b8c48f091a 0x116429e4a718872)))))) (q (q (q (q (q (w 0x140568a4695d3 0x291e5028147027a 0x14f4575c1dd0401 0x88e111844495db) (w 0x802373c2770dcd 0xffc51e4aef809a 0xae151802a95e3 0x8e2579c0770471)) (q (w 0x2941004af590de 0x2be625a855c95ef 0x2bee25a85231371 0x110257ec2f703c1) (w 0x2c061388aff888e 0x27064e0814712c1 0x149a581c1bb0245 0xc8444243418682))) (q (q (w 0x2b6656c844a960b 0x17f2583c75b0895 0x18bc0f04b098576 0x94c58141e18fee) (w 0x124a317c23d0476 0x101a3fbc491130a 0x70c11b41eb83d6 0x258400e8200930b)) (q (w 0x2c0c1004b0b8386 0x1562586c01d0266 0xa543fe4b0f8a46 0x27b23fec36d06e6) (w 0x279c2924b1186fe 0x2b5a292c4bb161e 0xa6c2a049e78032 0x6ec2934ad7853a)))) (q (q (q (w 0xbdc0f045278386 0x2c4e055820083c3 0x2c0a561c3031585 0x2c561008203026a) (w 0x15a62b48661139d 0x19861d588d30a99 0x234e29e8a010a81 0x8e24e7c2151329)) (q (w 0x19642fd4b1784a2 0x104022808a8cb3 0x2c66110853e8117 0xc0258dc8bb0a01) (w 0x2c7627084e50966 0x1044553863d09e1 0x64258fc1b30c7b 0x14f231dc4f10c76))) (q (q (w 0x1f8c0f74b218a2a 0x994208812d154e 0x130c2e547e38366 0xb2419a86149647) (w 0x13c4146814308ae 0x10ac217847d09ea 0x10440b287e30322 0x16a430f871b0722)) (q (w 0x6cc0f785a50f7e 0x1f3a22bc265025a 0x116459145a58982 0x185629a89b88b53) (w 0x19723e7c2d70601 0x15c450447e38ae2 0x2c8e2b887169413 0x1c5a52ac26314a9))))) (q (q (q (q (w 0x1d7c1724b2584c6 0x294c2b1475f8326 0x2ca6261843e964f 0xc8440087fd0785) (w 0xa6c37b4b2b87f6 0x15ac33246f78526 0x5b425c4b2d84c6 0x2cbe0ad81908973)) (q (w 0x7d2598cb0d0405 0x14843d04b338362 0x2bcc0044b359062 0x80400e81e710b2) (w 0x21660ee81e303fe 0x25aa527c30b149d 0xab4371496b8a0e 0x2cde17382e504ee))) (q (q (w 0x69259cc6f90d91 0x70c2804b3b829e 0x202e090880a967b 0x170a3b2c7650759) (w 0xf642e44b3f87b2 0xe144354b4187ba 0x2cfe1ee8b3e90d7 0x226e21e82931135)) (q (w 0x15fa5a1c15d0afd 0x10aa105c20f0416 0x187c23c457f825a 0x2d1e131870e968b) (w 0x2cb25a4c4471651 0xcaa5a5c499168a 0x1982195c5051182 0x19ca330c77f0bce)))) (q (q (q (w 0xf7c32e477f8fa6 0x23061e8824a8fa7 0x150219ac3350a25 0x87c259846712e6) (w 0x127e283849e969b 0x156a307c2630c1d 0xbcc3f14b4f8a2a 0x2d4e122811a96a3)) (q (w 0x1972384c2f30e11 0x2d5e1318b5587a2 0x83e107812703dd 0xd7e131816506bd) (w 0xcd6278833509e9 0x138a5acc0810391 0x11025adc4a70982 0x12425aeca1d083e))) (q (q (w 0x25b25afc17b030a 0x12de27184e5096e 0x8a24b6c2fd153d 0x77c2ac4a9f82ca) (w 0xcfc4644b6183c6 0x147428082010762 0x104427a43b1837a 0x2d8e4918a929193)) (q (w 0x1644590829f02a1 0x2d3c14f891482a3 0x24aa5b2c5911642 0xbfc3f64b67837a) (w 0x18a631484a496d3 0x11f248bcb69122d 0x7fa5b4c8730c36 0x13825b5c1d903be))))))) (q (q (q (q (q (q (w 0x29dc36744a98952 0x2dbe1fe8a7b16db 0x2dbc5b8c37b0d99 0x1b2c18587c496df) (w 0x101c2f986390d86 0x20c45b886cd0d9e 0x8040d381c30942 0x2dbe1fe810916de)) (q (w 0x1c5a5b9c5f10d59 0xc2c2794b7585ea 0x2dbe0888b6e96ef 0x17c25bcc17f01fd) (w 0x1b3c36186cd06f6 0x2dbe5b7810b07fa 0x8e411e817d04bd 0x2df61818b3c96f7))) (q (q (w 0x2dec046885906b2 0x8ea5bfc1c30402 0x12c42484b818302 0x2e0e13b87bc8963) (w 0x1a941ef83fd0d39 0x6240c18a968d3b 0x80405c898c8d4b 0x2e1610d81c316f6)) (q (w 0x8040f380b90a7d 0x2e610d8b7b0472 0x1c3a258c16d0961 0xbd420485f314f6) (w 0x19c4367869907be 0x2e1e08a81111062 0x3145c4c50d0551 0x1441d584f304e6)))) (q (q (q (w 0x1d8431c82e705ca 0xc2c02985f30f26 0xbd436581a70812 0x1a643618b850172) (w 0x4441fe81050d3a 0x1b3c5b788310ce2 0x13ca028c115170e 0xdec33f40b992d6)) (q (w 0x278234ec6b1080e 0x2782358c6a31592 0x1ac41ef86f5158e 0xbd433b496b8d3a) (w 0x2dbe1a5852693c3 0x1c5c5c2c37d0d0d 0x2e2e1e7865c970f 0xa7c1cc4b8d85ea))) (q (q (w 0x2e3e29f853d068a 0x1a1a5c8c3cf0bb9 0x2dcc35947fb8ff6 0x2e141fe8b6c96e7) (w 0x19aa5c9ca7b00a2 0xff4089868b171a 0x20c4028837d0d2a 0x2e5617a8674971b)) (q (w 0xff408985f10e2e 0x1c5a5cbcb8d1062 0x2e345cb8113158e 0x2e242794b8d9062) (w 0x4c139808f05ca 0x1e5c2ee87930c72 0x14c1e7830b0be6 0x1b0c3658a5d05ea))))) (q (q (q (q (w 0x1a1c367837d0ce2 0x20c45c683fd0226 0x1445c981c3034e 0x23de04888f68027) (w 0x13cc1d480c50a1a 0xc2c56085dd13de 0x176434c86c30d96 0x101c2f986390ec2)) (q (w 0x1a1c367850d908e 0x4c1fe84a1170a 0x70c0d3883100a2 0x2e4436540139726) (w 0x87429f4b898d86 0x14543244b8d8a42 0x2e4e04480be9723 0x1c1a2e5c1470b95))) (q (q (w 0x15642ae85070792 0x4840c089808e0f 0x1c0ba8a1e9303 0x260425d8521039a) (w 0x4b413b871c9303 0x2bd657a8236943f 0x2e024acc25512b1 0x12b44b94b8184aa)) (q (w 0xe5423086490836 0x48c10f883d1642 0x7320dfc515037e 0x12cc0038973171a) (w 0x2e0411d898102ea 0x1a6417a8b54872b 0x17fa4c0c6c30ce2 0x4444c04a5394a6)))) (q (q (q (w 0x12da4c0c11507fa 0x26e40bd851f16c6 0x159412a8b810476 0x48c1288394896f) (w 0x12dc0df8b4d094e 0xc2c5458404837f 0x1504365850706ea 0x87c2338b210a7a)) (q (w 0x69c0df8a990246 0x10120dfc4b706a2 0x6641ba81930f0e 0x2d3423384e10a82) (w 0x8f4091815b043e 0xf4425b81bf162e 0x1a6436482f500a6 0x4542b285730ce2))) (q (q (w 0x1443618111020a 0x95457c41bf9302 0x6fe1fe81be872b 0x1c5434e83d10d61) (w 0x19c41bd8b748d3b 0x6fc08a87a10d9a 0x1ac63ed8846837f 0xf2441447158e26)) (q (w 0x11424389328f0f 0x86c0518b30890f 0x1f6e17986c88147 0x2b7c59c8a530815) (w 0x15041ba8397163a 0x86c2b28147029a 0x294c2044829824a 0xf2425b8adf1672)))))) (q (q (q (q (q (w 0x20a45818b810aba 0x20a6092823b02b6 0x654499c0530ce1 0x102c2ff89b98eea) (w 0xe5c58e8adf1672 0x51c0a6854106ea 0x159441482550246 0x20a609281bb0436)) (q (w 0x27140a38b4d09c1 0x1b2425b80a30246 0x20a40dd85650ae6 0x42408a82010406) (w 0x6fc028821b020a 0x9ac3d48b92837f 0x2e045874829963a 0x294e11c81230386))) (q (q (w 0x1a763d0869d0d85 0x1a72529c25514a5 0xff40df8111022a 0x1b1c30086c4837f) (w 0x1f642f987930d86 0x2fc1ba869d95be 0x12dc0048015026e 0x15640b5834b0112)) (q (w 0x2e044ac823b0aba 0x80c1fe87a704aa 0x29ec08582010376 0x5bc16a89729517) (w 0xe5c58e869d0012 0x53420e854106ea 0x48c0518b15028e 0xff43d385651516)))) (q (q (q (w 0x8040dd81c30406 0x294a051ca7b0216 0x159441442d5823a 0x8ec0b785249053) (w 0x1b2445886c48a4b 0x12542f982a70f26 0x8c45b8869d0fb2 0x107400488290a4a)) (q (w 0x2c340a58147029a 0x28c16a8123162a 0x80410181c30376 0xff40828109022a) (w 0x42c53d87a70222 0x1462b28051037e 0x19d2051c2f30c61 0x1b22082c681079e))) (q (q (w 0x14436041bf8896 0x1ecc2a0405187fe 0x4b45558a7885ab 0x1a645ab86c28a4b) (w 0x1ad417a811107fa 0x293c48488c08c63 0x141c28a86cb0616 0x4b40218abe8d03)) (q (w 0x14ec36283bd088e 0x1e4c55f4043913a 0x101457485f30d8a 0x1a040218375017a) (w 0xff434c86c307a2 0x15cc36482f50222 0x19c431888310f42 0x14435a86a90d82))))) (q (q (q (q (w 0x222c4c04043822a 0xd4c202463180a2 0x17543ad88c105ce 0xf442ca859b0bce) (w 0x2d6c4918a2c86a7 0x1a062b284a70922 0x1a0434ec1650d8d 0x65c0ca815b0332)) (q (w 0x49417a805306a6 0x1a6436182030ce2 0x4441fe8109022a 0x1e842b9821b0d92) (w 0x10c35a86311062 0xffc028888b0d82 0x14622c85408087 0x70c58587830011))) (q (q (w 0x18c6585800886a7 0x48a1f2c25507c9 0x219c58b841b026a 0xf940e189610656) (w 0x48c5818b1687cb 0x1f6612889628f07 0xa12414c4670a81 0x9544d148b18006)) (q (w 0x42c580d09213 0x156c2428ae68003 0x4dc00440d18ab2 0x87c414458b8836) (w 0x26060968aae9053 0x14f23f3c7e708f5 0x157210fc21f08c2 0xbc438b4a4f87d6)))) (q (q (q (w 0x111c4c04a5386f2 0x334067857a9517 0x156c3aa8698819f 0x15ee2a283c907a2) (w 0x19c225cc5650971 0xbac17a84e3033e 0x12e40914aab8aca 0x1b041fd86c2955f)) (q (w 0xff43614ae7855a 0xece1d9855c95f3 0x80a58bc3d10d31 0x23b62b2844511da) (w 0xbcc36484b51555 0x27b439c84f49557 0x1ce6185876f0f62 0x13fa58ec37b0e25))) (q (q (w 0x2b22598c1d903ce 0x2d3638b8ac710ea 0x76e05281db15ed 0xec628e83b10ab5) (w 0x76a163c2c709a1 0x10445534af784d6 0x2d8e06b865a96ab 0xbd433f83890cd5)) (q (w 0x1fd25c0c4070812 0x1fd62b282eb05e6 0x2b224f8c21513e1 0x1c5a564c2f515ca) (w 0x1a1c1be81231556 0x2b961ff86c10086 0x2b9410a87150d99 0x1b04021868706fa)))))))) (q (q (q (q (q (q (q (w 0x1c564ce820707fe 0x1e6628a81c30f31 0x1c544cec8650d31 0x1b04021868706fa) (w 0x1c561ff83fd0d86 0x2b961ff8b870d81 0x27b42ad808d15d5 0x198c423876f0792)) (q (w 0x2aac09183b10d96 0xdf41fe86c315ca 0xec61ff86c10d0e 0x95434c8b570d69) (w 0x2672572caab04b6 0xec4572812304b2 0xdf41fe86c30e2a 0xffc36080430d0e))) (q (q (w 0xffc54d86c08763 0x209446f8b3c8e2b 0x5543fa871491bf 0xec40218687029e) (w 0x1fd40a68ada8e2b 0xbd436486710342 0x1c5438b899d85e6 0x10c343837d0762)) (q (w 0x1b2a1d8c3ff0d82 0x30406887159582 0x196c2068af50d32 0x89458181e316c6) (w 0xdf41fe86c31016 0x222c1ff86c10d0e 0x1b2c2838b7681a3 0x8ec0d381c30e9a)))) (q (q (q (w 0x1c5434c4a9b8472 0x30406f80d70f32 0x102c2f986391536 0x34410a81231556) (w 0x1a1c1be83fd0d86 0x222c1ff86c10086 0x2402068c88b1376 0x177428583a90122)) (q (w 0xa1c0e186cb0616 0x1b0c06b89150472 0xffc360837d07fa 0x1e6647b83a88e2b) (w 0xc2c2ee89ef018a 0xcfc59e86cb0dca 0x1c5434c83f30666 0x17643b086ff05b6))) (q (q (w 0x17cc2fb855b0af6 0x1c1c385840b0a0e 0x1b041be83fd0d86 0x10c343826307fe) (w 0x86436682071116 0x3440a781550fea 0xc0c0468a8c818b 0x27ba2bdcb3d104a)) (q (w 0xc2c2ee850b0f32 0x1bfc042857b0d96 0x17dc2c685d90ec2 0x102c28385ff0be6) (w 0x95c34c83d10e16 0x1b343fa80c5047e 0x8640a7814902aa 0xff4361820701a2))))) (q (q (q (q (w 0x1b04021868706fa 0x102a042c88b07fe 0x48c5558a9b0dae 0xff436180d7131e) (w 0x1b04021868706fa 0xd4a062c88b07fe 0x2a6c58a40d191ba 0x177436280c1011a)) (q (w 0x176431c899f1582 0x1a641e884070be6 0xdf41fe86c3018a 0xffc36080430d0e) (w 0x222c04280d10d96 0x23b2062c88b0fb2 0x267c20786c5026a 0x17cc2fb85d90e72))) (q (q (w 0x1e3c1f240d18616 0x1b2c46e8b0b0c62 0x3144ce840b01a2 0xdf41d8888b010a) (w 0xffc34386c30d82 0x1bd2042c04307fa 0x2b1a062c6950712 0xd4e2058407079e)) (q (w 0xd4c5c083cf0189 0x102417986f086a7 0xf3c48843b1880e 0x142e06b823a87cb) (w 0x15ee360837d0be1 0x222c1fe83ff0d86 0x10c04286870d9e 0x1b5e06b898e8b1b)))) (q (q (q (w 0x1fac060865b16fd 0x1682372cb3d0606 0x19c04881b90192 0x1b2c5c4850d1582) (w 0x101c2f985d90dca 0x216436b869914ee 0x89c0f4812303a2 0x1b3c1fe86c3079e)) (q (w 0x1a1c1ff86c106fa 0x4c11c40678086 0x1b1a009c0d704a6 0x1984355823f1346) (w 0x1b3c0e18b7b0182 0x17cc3b085f50242 0x69c0608b7a8123 0x244365850d1582))) (q (q (w 0x1b0c1e784070be2 0x1a1c1be86cf07fa 0x19c00986990242 0x10c2c683ff0d82) (w 0x5543fa4013810a 0x1e3c433841a80cf 0x2c2c1958631026a 0xffc1fe88dd12c2)) (q (w 0x53c03340918386 0x2443654067933a 0x1b041fe86c301a2 0x237c365409187fe) (w 0xe6c29785070ffe 0x8640a481550d9a 0x176437f8091040e 0x19c20185f30bee)))))) (q (q (q (q (q (w 0x1b0c36083cf06fa 0x4c2c683fd07fe 0x10c04286cf0d0e 0x19e50786488027) (w 0x164450784690731 0x122445740859642 0x130425381708123 0x34600b88248193)) (q (w 0x2a8411c88f513f9 0x28f20b8c0dd07d6 0x6e610183730042 0xd4c08288a314b9) (w 0x9b41cf41059702 0x25940108a4886a7 0xdb41b8839b90f2 0x19ec2c0870c8807))) (q (q (w 0x269a234c67f0e32 0x1ed2286c5f305ea 0xa541cf452f8e1e 0x14ba2c0c36d06e6) (w 0x23ac35b458d8892 0x7c1b388328b43 0x17de56f8b2286cf 0x18c60ce87250fa1)) (q (w 0x112417d819d09a1 0x222456a8a0489a3 0x19ee0ce89ea8c93 0x2a0233fc4110e45) (w 0x1b5e38785f31276 0xa12372c49910f5 0x5bc00446f195ee 0x279c0768a6a8deb)))) (q (q (q (w 0x80c190813d0006 0x1c1e46e80b10372 0x29b2386ca711149 0x1c7a38ac009026e) (w 0x39459547198a12 0x12f625e84e68e3f 0x2c12015c1570055 0x2c4577472587f6)) (q (w 0x1e6626188688e73 0x8b2115c2630455 0x98c117422d84c6 0x8a61318228845f) (w 0x2bb239ec2630e79 0x1e457947b5842a 0x19660dd86588fa3 0x2b42268c56f09a1))) (q (q (w 0x48457d47d983be 0x1cc613187308fd7 0x2c6a3b2c2630ec9 0x9943b941c7838e) (w 0x1fd6131887e8ee7 0x16c2385c5710e15 0x95c0b845b184c6 0x1ffe2b8886a82e3)) (q (w 0x2a7a107c265041d 0x15cc051485984c6 0x21a61328a1e8147 0x29e2292c2650a49) (w 0xfc534486b85ea 0x11a617d846890f7 0xcb419f826d12b9 0x28ec55a487f8f3a))))) (q (q (q (q (w 0x2226058810301ce 0x2376485801b1465 0x19ea0c0c1810245 0x161c11548df8892) (w 0x23b647c835691d7 0x1cf247ac00710f5 0x111c27348f780a6 0x24061818aa091f3)) (q (w 0xd6c4f682770db5 0x257617b8a789277 0x22398c2f70e61 0x8cc1e2498f8382) (w 0x8ac46a824a8467 0x1cc2115c5af0ec2 0xc841e04731833a 0x24fe49f826e91ab))) (q (q (w 0x1aaa483c375120d 0x5943fa499d8bda 0x18c622486309347 0x1dfe1bd877f0da5) (w 0x10ba4d3c3d10dbd 0xc0c13884f51012 0x2c4a404c36d06e2 0xf7c0f549bb8382)) (q (w 0x1bfc234871683d7 0xd1c2c044698cc6 0x27640e280ab0a02 0x2ac3c549eb864a) (w 0x1b5e08986d68f17 0x1b1436488df0ce1 0x1b2c0f5869891bf 0x237c08986c90d9e)))) (q (q (q (w 0x17de34485f683d7 0x1b2a4fec14b0279 0x17da38cc6cf0e32 0x17de34481eb0dae) (w 0x1b5e36287190d91 0x219c20d86590a51 0x208441247198386 0x38c38c4a1f8386)) (q (w 0x2444134a338012 0x1c43c80771086 0x17dc2b38a1f1466 0x17de15d84c68123) (w 0x28ce44589350d91 0x7aa048c6890122 0x208a0f5c6870712 0x1a1a51dc1c10156))) (q (q (w 0x7ac36b8a5d8712 0x70c058882283d7 0x2974519809103d6 0x24408a88de8123) (w 0x17141fb877e83d7 0xd0c56f84811226 0x22437c803d145e 0x2fc08a810f0222)) (q (w 0x4f44fe80e3023a 0x80410180090376 0x27c1ba810b0f4e 0x22604881eb0d92) (w 0x26221a1c11508d1 0x2421fbc7a70c6e 0xfda1a1c0890686 0x17dc2b343f78136))))))) (q (q (q (q (q (q (w 0x1b741e480db078a 0x21d42f888470d42 0xfdc1a180090de6 0x208a06dc0890122) (w 0x1424052836d12b6 0xdd436786cb0d82 0x21cc3df834386f6 0x22606d80890122)) (q (w 0x244044809f143d 0x22444586d68113 0x1b04052840281b7 0x24406d837506f6) (w 0x2044b240db8112 0x3342ba43f7840a 0x1e8c1d58781025e 0x1eac38d85ed05de))) (q (q (w 0x2cb401683cf0e6a 0x1ad400486c30892 0xe141c086c50d9e 0xdc4138830313b2) (w 0x222c052836d0642 0x7ac1ba837b0d82 0x1b24048808901b6 0x70441089888113)) (q (w 0x43c02c80090123 0x2c457186c081b7 0x1b1446f80db011a 0x27f437840db8f1e) (w 0xdc402682030222 0xe243608687014a 0x36e06d837506f6 0x17ec19585530789)))) (q (q (q (w 0x8e411e841b008a 0x9543c1412f90ce 0xf442ee41eb8476 0x98c06d86b485df) (w 0x70c09740db8d92 0x1a1c1c48934825f 0x1e3c02c810e8807 0x1e4c45b86c088d3)) (q (w 0x19ec316837506f6 0x45433882fb09a2 0x1b14224878f013e 0xe3407e80be85f7) (w 0x7ac0b5878281fb 0x36c17d840283d7 0x4be003812e85f7 0x45a1c6c4970abd))) (q (q (w 0x43c02c803d1422 0x8e22e2c0e30abf 0xbec364467b931e 0xbcc1de877a85f7) (w 0x1a2405886c1011a 0xf2444846d78162 0x1bc61e383c50606 0x294360837b1269)) (q (w 0x19c236bc0db0dae 0x43c02c86c50c62 0x100a318c0db0dae 0x29c087805d022a) (w 0x100e31880db0012 0x100426684730e55 0xe0422483af0756 0xc8452444cd870a))))) (q (q (q (q (w 0xc0c21484cd0d86 0x2941b8836d04e2 0xdec1c486c10d0e 0x17b41a4893506ea) (w 0x1c3c39a86630c5a 0x1c36284490a8a 0xdb436044cd8182 0x24d4318c37506f6)) (q (w 0x1334004807700fe 0x22406d82fb0806 0xc6428040898d92 0xbee0e0823c81b7) (w 0x211c201cb170d85 0x1b5e12b867a899b 0x19a636386690d85 0x1412044c0890d99))) (q (q (w 0xeaa3bfc1c5064e 0x1cd42f68847120e 0x1e8e09787188f07 0x1e4c3d3cabf0ce1) (w 0x101c04685f308d2 0x1b2c36283d105de 0xab454a48218d86 0x1b0418583bd05ea)) (q (w 0x1622448c1130ce2 0x8fc3aa82a7079e 0x123c4aa8495092e 0x123e11384c102de) (w 0x1a6424788910d8d 0x1b04185837b1042 0x123e20e86cb0d86 0x3fa2c4c09f022d)))) (q (q (q (w 0x123c044434f869e 0xcf4559448f8f46 0x296c3d1c32f04d6 0x1c3a180b1143e) (w 0xdec432448f891e 0x1a1a410c6c10d32 0x2421a1c3890686 0x22048c009014e)) (q (w 0xc2c46448659476 0x24624780909123 0x1b14365871d0d8d 0x27b4373835a891f) (w 0x1c373ca49011a 0x1b041bd87350bc2 0x1b3a45bc0911116 0x2c452448c98be2))) (q (q (w 0x24445b800711bf 0x1e8e3d18a3c916f 0x44434749078162 0xe8c492830492b7) (w 0x1b041ad83590512 0x43c02c87a6860b 0x2c8c1e68305011a 0x1cd42ea85e1108e)) (q (w 0xb4360837b1116 0x249406685be860b 0x69c3fa8a53055a 0x1ae437181650656) (w 0x106c0168007060a 0xf2c39a85e10baa 0x1b041bd8847079a 0xe9c3f340cd9116)))))) (q (q (q (q (q (w 0x5941af87f5047e 0x69c36383058792 0x1ad436780b11046 0x21cc30d85f1108e) (w 0x281a1d1c0911116 0x175435d87ad0802 0x44406244018e6a 0x1b8e4ad869e8d77)) (q (w 0x1cd42f688c10f5a 0xf3c35d84a08fcf 0xc1437146bb8fce 0x100446086bb0fce) (w 0xdc418181a704e2 0xe2405886311046 0x17b445b80cd06ea 0x222c439861b0e6a))) (q (q (w 0x22dc06683a30122 0x11b413740cd8122 0x13ec3e6810e860b 0x130405886311046) (w 0x17c41bd86c10112 0x24445b888b019a 0x17943a743a38d9e 0x1bfc1e482eb0faa)) (q (w 0x100633188471646 0x2c41b889210509 0x10041ba837b0d82 0x22426083a3094e) (w 0x33604880cd1116 0x2ac1d1c8791479 0x174089882088db 0x1b0437380a7021e)))) (q (q (q (w 0x33444587350bc2 0x11b400445e58122 0x18c2236c0cd0bca 0x1b0405883710736) (w 0x244236837506f6 0x71443c850488db 0x11b420d85e58012 0x5f43f546bb819a)) (q (w 0x2322371c0c90b4a 0xdec200837b1116 0x24404486c11116 0x2ac51e40918d76) (w 0x11b40048091064a 0xb4c15f4091819a 0x24604886c2819b 0x322236c88d0d8d))) (q (q (w 0x29a235dc5a502fa 0x120433d8045000e 0xc0c13b88ec8cf7 0x195c34c83c91542) (w 0x104433d823f0826 0x1b9e36086cb0d8e 0x261c34c83c91201 0x16123f3c875108e)) (q (w 0xf1417a86410792 0x69c01f867109e2 0x1ce43a180b108d2 0x10443f386e710ca) (w 0x161636586c50d8e 0x250c004805d14c9 0x1a641e48aa10226 0x19ec11f84130cae))))) (q (q (q (q (w 0x195e15d8a688827 0x14b4181842306ad 0xf2432585e11542 0x1c3c39a87e70d32) (w 0x1b042098875108e 0x130449c86cb0a12 0x1b1404880890b0a 0x80a209c6cb0a12)) (q (w 0x18fc085871b0f86 0x1b1c20884ef130e 0x9c4181888d0d8a 0x1a1c052837106da) (w 0xdd41bd83890d82 0x1b2c36785090826 0x1c32b44138112 0x8ec01e87428b0b))) (q (q (w 0xd243d888088caf 0xf8c39146e78822 0x176c012861f0f7e 0xbac0d080650bbe) (w 0xef4541811706b6 0xec087808d013e 0x1c534887b0572 0x1b0436586c50822)) (q (w 0x263c4a3402582e2 0x27f41f380fc82e3 0x80c2af823b078a 0x1d0c058803d007e) (w 0x1c0f58025009a 0x9644686c702e2 0x1ec430d867f0d8d 0x198c43984010792)))) (q (q (q (w 0x3f636286cb108e 0x2240488413004a 0x76c14c8284804b 0x444489831706e2) (w 0x1a1c36080a50216 0x1b9c331417186ea 0x1b04343846d014a 0x5c41ba86c50d96)) (q (w 0x244012837b0712 0x24f436040258112 0x108c36383570576 0xf1418189870822) (w 0x211c29683c90786 0x1ad45a3864b0a12 0x1b3c1a187350bc2 0x1b1433187b10d96))) (q (q (w 0x5c604880251116 0x285a14cc0811125 0x3f404841dd83ba 0x94445808902e2) (w 0xdd43c588de81fb 0x9407e837b0d82 0x1c6400440258122 0x17841de835681fb)) (q (w 0x222c360837b0e6a 0xc0c193832101fa 0x5c604880250786 0x8e419387b71679) (w 0xdb207ec1c301fa 0xdec36083210162 0x9415cc84706ea 0x222c0b883c90122)))))))))) (q (q (q (q (w 0x244012817101fa 0x251c045812e81fb 0x22e0e18827111a 0x2341e2803f021d) (w 0x1cd42f086c106b2 0xc0c045888b0642 0x1b041bd80090786 0x3f41e183270642)) (q (w 0x5c60448091004a 0x222c0b883c90571 0x9407e80890116 0x38c3c680258122) (w 0x2c4360408b804a 0xdec48386c08123 0x1b3c1ef869881fb 0x22c44584cc82e3))) (q (q (w 0xae406a80088573 0x1a5a07ec0fd004a 0x98c35f86b71582 0x28f215cc6c1099a) (w 0x34c15c807f00ee 0x1dc03f86310182 0x22e045802501fa 0x3f604587690049)) (q (w 0x9407e80070ca1 0x2d54365408b8116 0x3f636386c50d6a 0x29f215cc1df04b9) (w 0x22c012884300fe 0x268c34f43438836 0x10060d380d50b42 0x30420d80090656)))) (q (w 0x222c361884707a2 0x2c72209c6c106f6 0x1fc28185070e42 0x222c209807d00ee) (w 0x22c01286c10836 0x778686 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2139948428184489377798),(9,14966775936),(17,9187577560622870315190),(18,614087780911355069657749913721),(21,128103306305670),(33,1826969),(38,14429921343),(40,1121528813870317752),(51,9003105606939157668054),(59,41210814522699168048905047970214314105),(65,73146948904731627220058258),(66,626472924476808980763803721880),(68,74962256289212361784475776),(69,614091407984137475053012910201),(72,12282159190),(76,999901931882307726),(81,62129387044912),(90,963870386017198219),(92,111834825621627465345155122),(98,1135043455740772441),(100,9335137998015013798060),(102,121510666264714),(103,1824007880823758854),(104,8965959893569615552647),(109,1099011914171326642),(121,9335174031210079281335),(126,13356532709133836042348),(130,106394770402113081545195648),(133,12416393279),(134,1253404),(141,213308745809960),(148,3800263490556664102922),(151,5132051338104391258155297012924555),(156,8781690634857772138630),(157,202317723697256),(160,891425031574052344718489616454),(162,7627077366491404415415201427030088),(168,76473745663680668939780273),(184,16912711773),(192,130304208887976),(220,69521425950599285541626006),(223,23624286300),(227,1099011915446182035),(234,62476312257366017395436919340032163912),(237,534855084556336815274632355976),(238,139102986346675),(240,37783101309053561758679057),(242,8929260079443331440723),(245,9334894775043940892811),(261,1842038771873669164),(263,1396182408629731369),(271,1121530463137374361),(273,8781690634858845749382),(276,1414163272303001642),(277,8377239354492949303023205873852442),(278,1414163272302936090),(279,1414162721943142426),(281,67103500542403733152555187),(289,11585118260682304167978),(293,12765561280206010277917),(294,8191327264457341853834),(304,12483739711),(307,220457719136328),(319,8191327264457543041159),(321,8966189605742276296870),(332,116010826260627),(340,3357685765020355543046),(341,1630362445917298730),(346,6774587279018832520536410773061702),(348,851282596570955932),(355,500916914189722930056368819820648800321576),(359,1630361895557636173),(362,9187523502580042137744),(375,38689869388681037228515350),(380,8191160597732400382086),(381,842273747041992851),(386,626472622171621152805172674760),(390,1085498363892015185),(393,34457559077345613054541842),(394,846853145309220565352855535686),(397,8191327264458348347539),(405,8966135553199758000274),(408,14966120519),(410,921139219441970303187357696050),(416,1135041812513841332),(417,5030617007165425647591220321452153),(420,3449191),(422,133055537406035),(423,74054823978158554413744268),(425,1117012018358452376),(431,576519580202524722),(432,1085496717980573866),(435,14564253847),(454,1139544860908814445),(456,3481903),(458,1139543211641364653),(461,73148498539327906729353366),(462,7932933217693809836183),(465,69521425950584439852654726),(472,12987624852550709149788),(473,9335115473419337556156),(476,133055739748507),(478,15436791879),(496,37480131907821365445066780),(498,563012081935908926),(506,138553297944732),(507,8929174493463661822102),(512,38884340902570185110294727505173774362),(513,14631010397),(518,102816753819818),(549,23623245916),(551,999917325112164487),(552,139104597278893),(554,563009332418404381),(555,297140370178357800864439533623),(557,1085494518957662409),(564,8191196624330463207558),(565,1585337445967921181),(566,16175054954),(567,131957033476281),(576,120409141239978),(577,9335174031210683580598),(579,15906463915),(583,73148646198809848877400102),(591,1666466566462398514),(592,138553096110173),(596,623997044324505297010300420268),(597,120409074057386),(600,8781708637711678005421),(603,76473745654664120950431898),(604,9335110971469245931693),(605,9335151511563211866284),(606,623994626214584615929455706284),(607,1135039063399309484),(616,1657391190909968401),(629,767558189680284468151704805398),(636,134704335896755),(645,103366643761309),(646,194068768497678),(657,9150688575525389566132),(658,3800421136335905357838),(659,9298262511619103187123),(660,9298276039463032750258),(663,4722911475605067776056),(664,1139544311555875029),(676,1116992773280178230),(677,114852675792886373519163437),(679,114852675792881974466011165),(687,76472749287251825256480907),(689,28992077886),(692,4612231017210392854588),(698,213856219643910),(699,12282159242),(700,216059672625224),(701,963839045841436697),(702,224851335921670),(703,1612345848116297783),(704,74961592138866218084008086),(705,13245041498890371907606),(706,599234011597367187220919959691),(707,3547451),(708,100615784161424),(709,8634098644228005576842),(710,38690090848697359949873208),(711,3252579),(712,1139547611231617208),(713,23623245912),(716,576494839982768142),(718,316946806048744553038219624462),(719,124258908258418),(721,3383607),(722,1139543212648317098),(723,3449143),(724,9187564043226314096808),(725,1121530463204548777),(726,3547447),(727,3383611),(728,576493741612023834),(732,1693419988129865753),(733,1139544861848199306),(734,218258695880776),(735,3099395317538511470598),(736,3285347),(737,222656742391880),(738,9335052403228848341131),(739,8929296118144344219787),(740,224306009833544),(741,71939646596776408078753959),(742,309519165923762275976738906126),(745,22482518078),(746,3514703),(747,3187027),(748,3383639),(750,38689869393186286190911510),(752,3514711),(754,8966153571994233290886),(755,3416411),(758,3514715),(759,120960977551514),(760,68725584363582),(763,8855513642150062022795),(765,1099011914909311159),(766,8191340772507713495179),(768,12322906983029065572432),(769,190770636734478),(772,3383655),(773,35063091988392191936053318),(774,85770296074299),(775,11585073225236054728730),(778,76473745654669618575777965),(779,198463056855046),(780,3383659),(781,3416427),(783,3481963),(788,37480832969660159670714408),(789,837771247530205330),(791,6899906535768945041562),(792,999914576064487513),(793,1540287703315832914),(794,8966117539351138853014),(795,126456253702278),(796,3383667),(797,287236849347363233480350973990),(798,35063092006408789804146738),(804,73148498426729669506531496),(806,14429642890),(807,999917328870465671),(809,824256598411174023),(811,7932946731241672229003),(812,8966135536155247419546),(813,102816753819802),(814,70374918848574),(815,1080992019110232231),(816,8458366497383761163934009743867930),(817,28186771518),(818,28455206974),(819,38689869442725882091987006),(820,1558374128561045530),(829,4908892835657731628581331590660230),(830,16175194339),(832,76473450479737343095160976),(836,136353804386393),(845,23287824446),(846,15703957547),(850,1121528813870096557),(853,1558304301117038618),(856,9334899248403575406654),(861,9335137998015013822650),(875,76471457997153916479946886),(881,76473708765689471985008826),(882,38690238436166247341850686),(884,1117019161626460249),(888,549711573584510973498450698262),(890,1058448728246075526),(891,1094495120404390089),(892,9664602161),(893,183626025746502),(894,14832836817),(895,3449209),(896,1117012018828288152),(897,1094503917638443206),(898,103366643761291),(899,4929195053208743114279948005998748),(900,544997684231471129),(901,544999332492476472),(902,9003105609688003526823),(903,27717009470),(904,576511335744536638),(905,4722911482202137542712),(906,1040432681274458250),(907,70374650413118),(909,3481959),(910,38689869460746876463071270),(911,1094495120403906699),(914,1094495120471548039),(915,4722875446807511941168),(916,76473487157030168680571050),(917,61147003124512628533347499552801423432),(918,11142297325370740178986),(919,76473524293741835720483018),(920,4612194984013112418318),(921,1080983767806247005),(922,28723642430),(923,4722645736836559159318),(924,118209782366271),(925,193521630511121),(926,1360145915297792014),(927,576527278596030526),(928,8965959886421984624774),(929,118209782169742),(930,9298276030114432434290),(931,999917328803635350),(932,8523395679932774670486),(933,837771247731761298),(934,139104596893867),(935,1139543212648366288),(936,1121523864993988761),(937,1139547611231568050),(938,103914385932346),(939,1139544862318362829),(940,1121530463808848073),(941,3514721),(942,3481935),(943,2951812352254035705870),(944,3383643),(945,4722780864069048614986),(946,27808651491857247890653210),(947,9335151511563212128460),(948,120406926311558),(949,14698111110),(950,2810167),(951,3449175),(952,995415378779332754),(953,576517380843634702),(954,3547439),(955,2810191),(956,139103053766856),(957,4722762847470978908182),(958,1589819052812451862),(959,1094498968963309715),(960,213310893555784),(961,549710362740112861822162812954),(962,842270997189091467),(963,139104059367485),(964,999919526350078094),(967,12550627462),(968,1139547611231699122),(969,3383631),(970,2892111),(971,396355254343573518),(972,1085494518957400233),(973,34760011924706101771681818),(974,8634076146023963771018),(975,1139547611231748312),(976,2031745),(977,599232500440088165882096926854),(978,64986662719836433367130265),(979,183628106358871),(980,1085498366644265136),(981,3481969),(982,4722848418613416312894),(983,1071985917487980717),(984,3449203),(985,101716705247376),(986,1121523862846480534),(987,136355885326525),(988,1918659564040838266886),(989,3947837442596651810822),(990,1612345298024710199),(991,3416435),(992,11142315339769518014478),(994,13651153631026661179442),(995,76171514199768713148104873),(996,1135028616293875868),(997,999920078253867195),(998,1071985919098216587),(999,121510062260368),(1000,103366643605651),(1001,576529477149376541),(1002,1139544862318485724),(1003,9335052420824927125704),(1004,103916131229846),(1005,1966161),(1006,8191345281055680061587),(1007,11621966739224950030378),(1008,139104060407989),(1009,66526628151358),(1010,1103514963975757970),(1012,35063092006408789468790858),(1013,9335169527061702738093),(1014,1085497268072218825),(1015,11437445230550160171058),(1016,14295900304),(1017,6936866361981906311838118422577222),(1018,576493191252230170),(1019,1090000867967975594),(1020,136905573990505),(1021,136349642858551),(1022,8191349782456284315798),(1023,23623311433),(1024,999919527894032538),(1025,134704738697353),(1026,1116978479696125980),(1027,851282596235452572),(1029,136351858401432),(1030,12483125291),(1031,121510196502728),(1032,9298280542513307254996),(1033,127004801458239),(1034,113643749955257344492765209),(1035,128658296430691),(1036,136904768684149),(1037,833265998635532440),(1038,9187577558973267247304),(1039,1914089222441615402),(1041,1035928531555762310),(1042,1094477526070509718),(1043,1094477526070542490),(1044,1121528812863299737),(1045,139104060383445),(1046,1139547611231781084),(1047,1103503417425625244),(1048,2064513),(1049,119311374540934),(1050,9335110969269954388122),(1051,133605831188693),(1052,8966135555399117086874),(1053,1121530462063894697),(1054,136905573990569),(1055,8154384215269987958920),(1056,118209782145162),(1057,1094498968359362743),(1058,4612231017210124419128),(1059,70374918914110),(1060,8892402621749313249456),(1061,562999986703908926),(1062,8634076146574324023500),(1063,130304812941480),(1064,1035929081647349937),(1065,120409141239986),(1066,13356005721448725102666),(1067,9187564047074940551344),(1068,1414189110893436978),(1069,73146911988722732079726738),(1070,4722780864069048614938),(1071,35063091961364546388115530),(1072,576509136184361030),(1073,576501438931779598),(1075,8966176068551893532811),(1076,4722884455657577832503),(1077,1504258906229186574),(1078,1585337445699518489),(1079,128654404575387),(1080,4722830402015614976022),(1081,27918336062),(1082,576529477686247453),(1083,8892389113698807398538),(1084,126457998663827),(1085,4908892835657731624059587538313355),(1086,8966176068551625236614),(1087,599233709365912283561411625098),(1088,8486502191785355919560),(1089,38690090731581227435180057),(1090,999917878962176135),(1091,1121523865061089449),(1092,599230082330054890412320186514),(1093,1523775),(1094,16175161566),(1095,824256049930616982),(1096,111829881547431942942285874),(1098,9187550532427432263849),(1099,1121529913046130869),(1100,15772475614),(1101,8781695141208057888977),(1102,1121530463808970968),(1103,75264598406563314047271062),(1104,1121529911972389045),(1105,1117012564556595289),(1106,1949915),(1107,16175161563),(1108,75264118773201901591347400),(1109,74962293209729256948105416),(1110,8781713157805590659276),(1111,8966171564952266162314),(1112,126457260597387),(1113,1121528814205984976),(1114,1139547611231781052),(1116,1053945129088532618),(1117,128657021952147),(1118,76473524208164645364777099),(1119,8191345281055344517259),(1120,1558295504352665629),(1121,16175128798),(1122,76473745650166570851860680),(1123,103366643826845),(1125,133597307232307),(1126,1040432681274515591),(1127,4722848418062922137614),(1128,128654404575375),(1129,9298280542513306992820),(1130,8966117539901095993546),(1131,981886983818403975),(1132,616567590146589204267715207318),(1133,4722780864068108902429),(1134,599230082440861437500792627335),(1136,8966117537150907105427),(1137,8523395679382683443335),(1138,35063092001902990348443728),(1139,842274846687944858),(1140,32342566118351713927315536),(1141,1950091627960090650),(1143,316950433158366403938015133756),(1144,264950604278852041718247383122),(1145,7342218522535402225678),(1146,599230082477750442390086344843),(1147,1360145915297792017),(1148,1085497266528452713),(1149,34760602292582301121052759),(1150,999920078253801659),(1151,85222285721734),(1153,9335174027361318961352),(1154,75264524673637914204881096),(1156,9335147005211651268781),(1157,999917328870269063),(1158,16175161559),(1159,16175128791),(1160,62128581705790),(1161,118761685926041),(1162,139103053611165),(1163,76473450484245341574242449),(1164,132503232192657),(1165,1058448728715903115),(1166,73148203422957272563351750),(1167,118211191816345),(1168,1085498367919333575),(1169,1085498367919333552),(1171,8966180598543021744346),(1172,8191327264457341984921),(1173,1139544311555596466),(1174,1053963273782313164),(1175,183624683593798),(1176,15090940898555117887506),(1177,1179663),(1178,70376328200254),(1179,1085496717980950733),(1180,15973703895),(1181,103371644061172647422779414),(1183,69823657410009293121011916),(1184,8670969634721742667915),(1186,1071983720075436198),(1187,9335106446426121650314),(1188,8523395679932774801543),(1189,73146911988722182323912850),(1190,8929066404872709161106),(1191,76473450479736795956920521),(1192,1139543212648243404),(1193,11437787504121840328726),(1194,1058449279075721355),(1195,8929278091650200658107),(1196,1139539910891774106),(1198,12322934004626560786446),(1199,599233709365916789913845137612),(1200,1094477526137757862),(1201,1139514622124392616),(1202,8929061901822569136274),(1203,1089998115900416135),(1204,9187519002281500024982),(1205,106394770402078996147732567),(1206,132505379938449),(1207,136903762043084),(1208,8781695141208057913558),(1209,136903761952921),(1210,9298280542513911234761),(1211,103916265373864),(1212,616564265785070723021783359689),(1213,1139547610493149365),(1214,1139539913106481325),(1215,1139547609687875765),(1216,1612345848116207671),(1217,8929070911221921120426),(1218,1094478076094898346),(1220,842273746773524627),(1221,968376736504135827),(1222,1121529912375042229),(1223,842273747645841542),(1224,134706416558269),(1225,15772475607),(1226,1121498024323219628),(1227,1121523315305275561),(1228,1121523865061040297),(1229,9335174030111171870889),(1230,1932103070188789786),(1231,12618090917005437370455),(1232,119305602302014),(1233,576519580135342106),(1234,1085495067303846033),(1235,1117012562409136157),(1236,9335174031209609765079),(1237,71939757146615020061540506),(1238,2974049),(1239,8191340771957957787802),(1240,1094478076094898330),(1241,1085496717376938195),(1242,1121529911972421813),(1243,626472924476854018960980017339),(1244,1950137807649767462),(1245,968376736571383955),(1246,76473745663681218024734920),(1247,76473745663681217957617864),(1248,8966153550553824026801),(1249,9335174029561080512725),(1250,1121528814004134022),(1251,1139544861915447469),(1252,1121523865061097589),(1253,4464621031972453687313),(1254,8191340768109532520602),(1255,136901614297260),(1256,995415378108162204),(1257,100066833784975),(1258,36272091640008665385730100),(1259,121510599155912),(1260,8966117537701804040339),(1261,1121529913046376658),(1262,8966117537701803770003),(1263,1139543212648366256),(1264,126453501706321),(1265,1089990971155439762),(1266,1121530463137489065),(1267,101167351849095),(1268,4722875446808048959536),(1269,74962366933644158732271763),(1270,12618090910408166268950),(1271,12618090910408166268998),(1272,1139547609419407541),(1273,1139547609687883957),(1274,9335174031760506552529),(1275,9335174027911947329752),(1276,2974031),(1277,7932933216593492770967),(1279,205060126621702),(1280,1135041812513890484),(1281,1121523863249158325),(1282,8929061902373466046630),(1283,1504261105521393734),(1284,66526628003865),(1285,1139531114798727325),(1286,8191061518541000884358),(1287,133605831155925),(1289,1094503917571219669),(1290,981904030141407378),(1292,119861331779735),(1293,1630361895557619754),(1294,1058473471284658342),(1295,8966153550553756647558),(1296,8892402629995650326701),(1297,9335052420824927109274),(1298,1504261105521393678),(1299,1103514961828012178),(1300,15201184540224685473840),(1301,1950092726733455374),(1302,114912589840528),(1303,1135011021960085660),(1304,6899906535768877908119),(1306,98416425255046),(1307,8966135548799832473746),(1308,1121498024323022992),(1310,8486502191235264069766),(1311,1094498968963571890),(1312,73450582456316567458594962),(1313,1117012018828214457),(1314,8781690629910171271334),(1315,73148498426729669506531505),(1316,73148498426729117535846534),(1317,9335151499467107565724),(1318,5132053817913626334644123978662043),(1319,1139540462795194525),(1320,1878064824006098994),(1322,11437499272096421175334),(1323,1049460773398061206),(1324,9187577545776375971992),(1325,8486502191235264069775),(1326,10201538649),(1327,73148498426729117535846543),(1328,626472622097820655264481108122),(1329,1071983720074961031),(1331,139102919409821),(1332,4908892835657731691631724427624587),(1334,101167352037514),(1335,1089992620221554834),(1337,9187564047074940698790),(1338,9187564047075276095689),(1340,1504258906229702670),(1341,1491007),(1343,62128313155598),(1346,80274080784522),(1347,118211594363033),(1348,9799082127),(1349,1612416766616199223),(1351,8966104026349072146571),(1352,134154512908402),(1353,1139540462124204220),(1354,3247018815225808371782),(1355,1121528814205984944),(1356,1139547610761617589),(1358,1139544862318485692),(1361,4908912643605202259445476209877192),(1362,1139544860908757149),(1363,1630362445917470779),(1364,1094503917571219657),(1366,8597218688323234226386),(1367,76473229078276062672486568),(1368,14362542169),(1370,968376736503939206),(1371,9187478466036227449016),(1372,8006850813222590808208),(1373,119311374590104),(1374,119309428031632),(1375,183625354764305),(1376,34759975017706604103704602),(1377,999919524135018579),(1378,13208386729564038815782),(1379,138548129792081),(1380,981870490338173009),(1381,1179729),(1382,119860794843274),(1383,1949847),(1385,69521425950582240829399174),(1387,136903225057464),(1388,563012083009683516),(1390,1094498966211616915),(1391,16107307089),(1392,10537361498),(1393,4169428079804328435734),(1395,122602727850059),(1396,1121530463808970936),(1400,1035946125889290374),(1404,1826906),(1406,13577366650333239312401),(1407,1040455772025438313),(1408,1040455769877454919),(1409,842273747646120104),(1411,28790628444),(1412,8670969634171383144587),(1413,1094477526137757831),(1414,6899911046515666509959),(1415,9335169527061367193780),(1416,103367622207080622914215958),(1418,8523238036351483216022),(1419,10469744731),(1420,75264635254996223537774744),(1423,35063092006408789804146743),(1424,1139547611231748280),(1425,66526359715902),(1426,70374650413115),(1427,576494840385454118),(1428,1085495069049110694),(1429,1094495120403939478),(1431,1360181099871207462),(1432,133605830926517),(1433,93694038682141518159069203),(1434,16443154561),(1435,100953940049925980071526414),(1436,16107307057),(1437,131953811923116),(1438,1099011913835569335),(1439,222659493994568),(1440,224308761436232),(1441,1842004686677565480),(1442,1914089222441812010),(1444,1085494518957260905),(1445,4612194984015730008106),(1446,9297861653864911667262),(1447,1139547611231649980),(1448,66528037535806),(1449,14314948153214964662301),(1451,576510785451679773),(1452,950361788171845811),(1453,1139543212648169648),(1454,1089998668676251814),(1455,1071985917487882413),(1456,139104060121269),(1458,9335174031207529119901),(1459,1139544311555612853),(1460,4722848421910810181674),(1461,103916131229862),(1462,138553095553086),(1463,9298262516566905512115),(1464,16643727447),(1465,9298140897929844998198),(1466,70374650265617),(1468,66497856833793073716871316),(1470,1099011912292032595),(1472,12987624804171660656732),(1473,1612345298024849463),(1474,10201276503),(1477,576529477887721534),(1479,9187577548526832779416),(1480,76473745663672971553325268),(1482,119856431841361)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c42f284011045 0x1e0c1e8841b0182 0x1dc01280c10162 0xd0c04586c31116) (w 0xd0e03e8adc80ef 0x1de012876900ed 0x100618183c90781 0x22c20d834300ed)) (q (w 0x22340444025804a 0xd144404025804a 0xc1452b874e80ef 0x104450d408b8982) (w 0x1b2c36186c70827 0x133641b83f08847 0x1b32281c33d04dd 0x195c33d452d804a))) (q (q (w 0x4a60d681288b43 0xdc20d6c00512c9 0x1446e45e58042 0x36e28d80da8ca3) (w 0x141228dc08701fd 0x251a32bc1c5064a 0x3ac534467f8382 0x5941164697800e)) (q (w 0x1afe01f80088d6f 0x43c1e286e78646 0x1c66058876b147a 0x97c417870d16d5) (w 0x22bc413823902d6 0x1c3607384c50386 0x107c004884111c1 0x1c8e19187dc8e43)))) (q (q (q (w 0x2ad40e180e30f09 0x1cc602987308f07 0x27723c2c33d1099 0x3944a0478b8152) (w 0x20f440d84fe8f1b 0x11644b847c38a7e 0x2ca40a387c68fbb 0x21a3e3c5a908b2)) (q (w 0x129c456407580ea 0x20263fd86a88fcf 0x206e00d801706e1 0x2c43a18371050a) (w 0x20864188408850b 0xab406582490ec9 0x9a413583f0906f 0x11f446583a89083))) (q (q (w 0x16bc156816510b2 0x1722d7c6190ec2 0x143420446199036 0x19c2286c2f500a6) (w 0xf2428688658226 0x1b1c156883107ea 0x22b648688938d86 0x13322ccc12d0b31)) (q (w 0x1336493841905b6 0x22aa424c2d71091 0x2122455c2d705b6 0x221a457c2d316be) (w 0xbcc41048b788ce 0x1cd43ad83c90d92 0xa12410c8ad04c6 0x1b2207ac3ff01ea))))) (q (q (q (q (w 0x208645688210ad6 0x232629d843309f9 0x208436748cb86d6 0x237617986dc9043) (w 0x1a7a42ac2ad10a9 0x237e13187ad0496 0x1e2c1b680b1146d 0x21cc2f388de91c3)) (q (w 0x201c2ac48df84c6 0x17b4460480789ce 0xdc2476c3030b6e 0xa1405880ed1162) (w 0xc0c46f86c281db 0xf24461841b11c2 0x1a3a142c2270f42 0x1eb43ad86ef10da))) (q (q (w 0x228c423486d8e6a 0x1b0c1e4886c9147 0xc0c436c1110f42 0xa14461841b11c2) (w 0xec2142c22704c6 0x1e8413187350eb6 0x244c18188de9163 0x1b72458c7a11162)) (q (w 0x98c45886df16a2 0x1bb236ec2850792 0x1cd43d6875b0896 0x24fc18187a10792) (w 0x22c613183ef07da 0x245413e891f1145 0x1e8413183c91162 0x208436e83ef050a)))) (q (q (q (w 0x1b74131886c850b 0xa1420d88e10606 0x248a142c3ff044e 0xfca36ec4a70982) (w 0x249c20c82db0a62 0x1a8426083048a63 0x179c3ad824b0896 0xfcc16b88730e6a)) (q (w 0xf244408303067e 0x2742125c7a104c6 0x92c361430584d2 0x20841428531060a) (w 0x1a1c050808a8497 0x1b3417983890d92 0xf24423865d05d6 0x98c44c83ed0f42))) (q (q (w 0x22e410824b050a 0x17fa125c0b304fd 0x22a13fc1a711d6 0x10d41b8408b87fe) (w 0xe72142c0b10ace 0x10cc525837103be 0xa143a5879101b6 0x145441e853b0b22)) (q (w 0x1d2c27f40db8f16 0x1e2c06d841b01da 0x89c18285910a2a 0x18aa06dc8210116) (w 0x106c55684ff064a 0x36c48a845f14ae 0x145429d8591044e 0x2d8206dc8210116)))))) (q (q (q (q (q (w 0x120c110856708fe 0x1ebc12e40ed8162 0x207440781df0982 0x145411383051496) (w 0xa1619f85911132 0x3b21cec5730d91 0x245414b8a57123e 0x2264556828507de)) (q (w 0x14ec41e859101b6 0xffc410808b0a2a 0xdc400e81388117 0x131420c827d128a) (w 0xc1429888aa803b 0xf243d0884681b7 0x3b6045837504c6 0x72429c84670e0d))) (q (q (w 0x13f40ec8325100e 0x89c459841b0f22 0xb5c41085151496 0x3b41a283f305b6) (w 0x16bc2f941c98116 0x10ce1ce8406850b 0x72421982850d8d 0xd14525823f06ea)) (q (w 0x208404580ed0a2a 0x8aa0e4c3ff0792 0x724361422b8196 0x3b41c78821122a) (w 0x26cc28041c98116 0x119c3d7812303b2 0xa1628a874f0982 0x10cc2f9822b0d31)))) (q (q (q (w 0x8fc28a8375050a 0xfcc16b82d30d86 0x72428a83451496 0x22c07683c91042) (w 0x22c076838f122a 0x179450f408b9042 0x1e0c00440ed904a 0x19dc096866e8393)) (q (w 0x19c4156850c850b 0xc0c47944358d8e 0x209223fc36d06e2 0x2202286c1370166) (w 0x227a2d7c3031342 0xbcc37645e59432 0x179e17482e7055a 0x70c4e7813503fd))) (q (q (w 0x70c2f288428c57 0x113e06b844e8bcb 0x1da337c08b0d69 0x12242944077867e) (w 0x14a611c823d049e 0x21f4350c81b089d 0x220429484fb0926 0x35c0888567073e)) (q (w 0xfc416d82d300ee 0x210433783f500ee 0x14a61ff8893099a 0x1bb619f834b1679) (w 0x21242488199165d 0x1c1e16982db0982 0x4b4383844b0d79 0x1dd42f986b90792))))) (q (q (q (q (w 0x1a9c13085630e1e 0x133403b83f10116 0x98641888411126 0x124c0b786a10011) (w 0x220440e832509ee 0x2407d87d08d43 0x1a9e06b844f021e 0x29ec1e489110d91)) (q (w 0x2072350c6a106ea 0x1a8227bc88109ee 0xb6c29483f5111a 0x1dc1f8826105a6) (w 0x9864498841099a 0xd2c4da883d1631 0xffc130434b867e 0x1a8626088ae84c3))) (q (q (w 0x222c07a83751221 0x22c45686bd0792 0x224c266884107ea 0x273c4e040f584c2) (w 0x1ae626088490d42 0x276405986f50925 0x209a059c0ed09ee 0x1794244898501ee)) (q (w 0x21041fa85670166 0xfc435c82d305b6 0x14a426682610dda 0x26ec37a40b39126) (w 0x124425889cf1616 0xb6c16980b30aca 0x14a407a86ed07e2 0x72059c2611126)))) (q (q (q (w 0x2344a9401d9552 0x158c3fe85050b5a 0x3d61e487ad0606 0xdd41c489130d0d) (w 0x1b243d683031222 0xf2436186c70d9a 0x1eb207bc90f0f42 0x1e841ff86c70b5e)) (q (w 0xf2407b83050d86 0x14c405940f794f6 0xbdc029859c84c3 0xfc636486711672) (w 0x105c251858f0c4d 0x18243d5842b0276 0x28c2f985f90336 0x4b436484490896))) (q (q (w 0x1dc1f982c301b6 0x2cc2a284e90792 0x1b34362830508e2 0x3dc13086a907fe) (w 0x298448586a681b7 0x8e44aa856710fa 0x3de12b80d70476 0xc0c4238375127d)) (q (w 0x1b0c00e86c70f5a 0x3d408887fa803b 0x2ca07ac41b0d8e 0xf2400e80f501ee) (w 0x1e8433783ed07de 0x36c48a86a90d86 0x7653d83ff0166 0x45a06dc14f02a1))))))) (q (q (q (q (q (q (w 0x43c2af800900b6 0x13f452687c31432 0x1454261867d00ee 0x743378567060a) (w 0xd141a540f58166 0x54c544806481ef 0x10c40918b211676 0x43c2af8a8482a3)) (q (w 0x54427e8a4d1432 0x954128811714b2 0x3d426385151496 0xb5c28a8567038e) (w 0x19bc07b83f305ba 0x292a07ac0b3003a 0x19bc03b80f792c6 0xc14059801d0a2a))) (q (q (w 0x232c19f80f682a3 0x164441e821d02a2 0x145433780f50726 0x3d61ff80b3003a) (w 0x28e59c80a30d91 0x164081805b0e81 0x55c05180f7907e 0x45a051c3c9088e)) (q (w 0x28c590815301ee 0x22342b380db0912 0x48c41e839307e6 0x1dc525825104aa) (w 0x120c3378261060a 0x74059851501ea 0x130423384de80ef 0x1de1ff80768147)))) (q (q (q (w 0x1f0c02180b714ad 0x14ec22f8b650836 0x2de28a825712de 0x12bc242840d0245) (w 0x2d9441d80b70906 0x95c48a851507de 0x1dc1f783ed136e 0x76059866f003a)) (q (w 0x1de15686030751 0x5d458587a51015 0x26c44c280410012 0x19f432b85fb0f6e) (w 0x1044c240b78ace 0x14340e440419362 0x159c263801d0cde 0x2de00e866f016e))) (q (q (w 0x195c39084371479 0x1c4f583250136 0x742b380b7000a 0x290c100409b87fe) (w 0x14c40e180b101da 0x26c05986ed060a 0x26c204dc01d0cde 0x19bc04d825701ae)) (q (w 0x26e1ff80b3003a 0x94412a862b0245 0xc9428680090082 0x80205bc515167a) (w 0x24244e785911432 0x70c59e80b70836 0x26c337851501e6 0x26f200ec0b3003a))))) (q (q (q (q (w 0x216204dc5150eb2 0x1b1c34c86b50492 0x32c3b240b38d9e 0xab459b86d4816f) (w 0x1b6c53c86d081b7 0x3d600b865081db 0x3de1c183870b91 0x1d7a081c1e30441)) (q (w 0x11020a8c2ad02ca 0x55e23089971066 0x66e17683cd0811 0x215a06ec0dd0c5d) (w 0x12d451041c98986 0x98628f889c8493 0x61645981850391 0x80a16ec0050745))) (q (q (w 0xdc42a082970cbe 0xa5e02183930436 0xc962b8837b0e21 0xeca1a5c0e31235) (w 0x15942578b5f0306 0x2c417786c08747 0x44c58b42ef811a 0xdf408a86868767)) (q (w 0x56c5a78422879b 0x173c11d86cd0c36 0x180412b80d706f6 0xbd43678699152a) (w 0x98c35a83cf07a2 0x9dc1d08471055a 0xecc33843ed8792 0xf341ab43b387da)))) (q (q (q (w 0xecc1d485e90ede 0x23a45658277055a 0xff42c243b38766 0x1b0404f8b84879b) (w 0x2b8c36243ed8162 0x4c44688990d92 0x23405886c107da 0x2ce451443ed8ac2)) (q (w 0x1fdc17a87930d92 0xfc33887a7111a 0x226408784690d8a 0x5bc00183ed0ac2) (w 0xfce2b0801310ce 0xdf4343810b13cd 0x16c1de86710f2e 0x13c1a881c10012))) (q (q (w 0x10de329882287eb 0x4c44c810f07ea 0xfce1f6856107e6 0x2b041818b3d0d95) (w 0x48c1be81e310ba 0x81408581490d0e 0x8d439c86c10402 0x3041f6856102da)) (q (w 0x1b0c06b869907a2 0x19842fa423581ce 0x2b0420386cf0d96 0x1a1c091837d04aa) (w 0x8fc085840d0292 0x158411b8201040a 0x17cc0df446987a2 0xc2c1d58761111a)))))) (q (q (q (q (q (w 0xfb423481c30d96 0x35c34c83d10182 0x6fe11a80e70d86 0x1345368b0b1111) (w 0x38c06f81bf0d82 0x6fe2b080130f1e 0x8d6343837d1581 0x1b12234c9ed0d85)) (q (w 0xc2c1d944838822 0xece1d986c6890b 0xf12244c0a714f5 0x4bc195825f01f6) (w 0x4be4d881c30836 0xd4424286970d85 0x1b1c24480ad0012 0x98c35a8a7b07da))) (q (q (w 0x1584009425f8d96 0xd72249ca7b0ace 0xf4c1ea8b11058e 0x1a643b7862d027e) (w 0x1d542e8879303d6 0x173403b82e50d9e 0x130c3648b3905ee 0x1b0c36282ad0616)) (q (w 0x16443d825f0ce2 0xd442b0804f007e 0x1a1c2448009011a 0x8ec1f686c7013e) (w 0x2b43c788270d96 0x1ad4249856514f6 0xdfc177407784c6 0x1a1c2b081570d9a)))) (q (q (q (w 0xfb420f86cb013e 0x1a5c361823d03fa 0x3e434c8351104e 0x1dc2448009008e) (w 0x2b43c7823b0aca 0x124c13186b514f6 0x3e424286c481f3 0x241a886970d86)) (q (w 0x1b2c1f686c70912 0x1e3c2498565104e 0x98c35a8a7b015a 0xba40c7842e81f3) (w 0xd6c2ef875d0e36 0x2341a883bd06fa 0x3e4153809f0d0e 0x209c36586c50822))) (q (q (w 0xfb436380ad0f1e 0x63e13186b514f6 0x6344308b0113d1 0x6362b08a7f05e6) (w 0xb1e0ab86cd06fe 0xa9c0c784c30d92 0x27c343835101f2 0x7f41f68827083e)) (q (w 0x2b43c78493047a 0x3e613186b514f6 0x130c364837d0319 0x209c20f809f0d0e) (w 0x11c15381fd07da 0x8f407c8b03030e 0x1e3c03b84930476 0x2b400482630d6a))))) (q (q (q (q (w 0x11aa03bc48914f6 0xef42b0837d0efa 0x1a1c046835100ee 0x7ac34c86cf013e) (w 0x1ad43c780f90c5e 0x29ec056800904c6 0x196409740778912 0x4d416340f98836)) (q (w 0xab420f809f0d0e 0x1b1c1a886970d86 0x1b2413186b507da 0x13a412f86c50986) (w 0x2b40048077008a 0x124c2b2848914f6 0xf3c11f88ee825f 0x7ac58186cf0472))) (q (q (w 0xc2c26186c9025e 0x1a5c12f86c30d8a 0x1b1c1a8856109d2 0x1dc0b5804507da) (w 0x124c2b284890012 0x1ad453d80ad0f1e 0x141c5be412f84c6 0x1b341bf881506b2)) (q (w 0x81c4e786ff0ede 0x10e450d89610c3a 0x15841d0832b081e 0x1b1c04f8687011a) (w 0x1b2c07c81c302b6 0x1dc022816b025e 0x1e3c00484930aca 0x122453d83ed015a)))) (q (q (q (w 0x63613186b506a2 0x7ac3158b710de1 0x1b0c1e280fb0e1a 0x1b2c4d880f9031a) (w 0x1dc022816b025e 0x1e3c00484930aca 0x122453d80ad07da 0x98c35a8561011a)) (q (w 0x5f4091407786a2 0x209c4d881350fb2 0x6c50e40f9904a 0x262443d800910fe) (w 0x196c091813502aa 0x43c07c8351162a 0x1ad403b80e707fa 0x226443f412f84c6))) (q (q (w 0x39c1fe8003000a 0x63643d800882ab 0x19ec0be823d0382 0x3e40978155031f) (w 0x39c1fe810f06a2 0x4be03b82630d6a 0x55607383fd031d 0x5b40c7c3f50479)) (q (w 0x554001800510fe 0x1dc1fe810f06a2 0x4bc13186b501ce 0x43c097818e82ab) (w 0x1ad4073800300ee 0x8120c7c3fd04c6 0x43c00c818f0462 0x98c35a80e700ee)))))))) (q (q (q (q (q (q (q (w 0xfd411c418f87fa 0xff40878003031e 0x98c35a80e700ee 0x864100418f825e) (w 0x7043ec81230a5a 0x5540c7867b031a 0xff408783510ac2 0x98c35a80e700ee)) (q (w 0x70c21b4155825e 0xff4087812f02aa 0x1dc13186b501ce 0x267a097c6c314f6) (w 0x1a1a0aaca790eee 0x1a641548111011e 0x63609783d10796 0x1c5434c810b0469))) (q (q (w 0x30406f80e301ae 0x63e09782630d6a 0x6047800110b9 0xb944f682af031a) (w 0x17cc13987930bb2 0xdf4077840b0f2e 0x19c4343811705ea 0x2c4f3805b0216)) (q (w 0x4bc185856104c6 0x42ee408f809e 0x1b3c3cb83cf04f2 0x1a1c01685c506fa) (w 0x44c088867100ba 0xc2c13186b501de 0x4c087804f025e 0x603b856114f6)))) (q (q (q (w 0x1d8c15688990d8d 0x29ec009868706fa 0x4bc34c83d10ac2 0xfc26289aa81df) (w 0x2c5402e843502da 0xf44077810b022a 0x43c04780010d32 0x1dc13186b5031e)) (q (w 0x1584009812f0616 0xfcc363400194f6 0x4bc13186b5090a 0x23e00086c514f6) (w 0x1b1404781bf0765 0x98c35a8a7b0002 0x3e2000c12f0616 0x20940e184371026))) (q (q (w 0x23e13186b514f6 0x204c0df841b0655 0x23c009810f01be 0x158453d81c3104a) (w 0x4bc1d0807706a2 0x436582630d6a 0x77c0a481228003 0x209c4d8820102fa)) (q (w 0x80a03bc1c3104a 0x37c1ff8b0b1112 0x2c453d408f815e 0x1b32077c0010d82) (w 0x18e40ed87c50726 0x9a42f9811d0052 0xfe42048117145e 0xc5c18183c901f6))))) (q (q (q (q (w 0x158424083c7078a 0xf436586cf034e 0xbd44f382f9007e 0x22240878a890ce2) (w 0xffc0e180ef0406 0x98c35a804d1376 0x3e653d80010d82 0x1e8c1e788990869)) (q (w 0x279c54480f90d86 0x70c1018889021e 0x15843678a7b1376 0x4360804d07fe) (w 0x3e607782630d6a 0x4d40a687510a59 0x2a2417c85c503d6 0x80c444810f13ce))) (q (q (w 0xffc2b089bb0386 0x1ad400086c1009a 0x29ec07c80ef04c6 0x13439c8a7a809b) (w 0x802000c0010d82 0xab4431404d8426 0x2ba43d040ef8d8e 0x14d432440f9873a)) (q (w 0x159445984df08ce 0x24cc39e410b8a42 0x25b454989230332 0x147c1ce85650216) (w 0x1ad43d088310ab2 0x5360218220825f 0x2a4c4918ad7029e 0x6362ac85210aca)))) (q (q (q (w 0x1a1c104820d0c51 0x10c22b80fd031f 0xb0c35081770d8e 0x1b14233826f0246) (w 0x63445984df14ea 0x151429585650d52 0x15741ce85730d96 0x20c42ac851f0a42)) (q (w 0x1b020dfc6b50f42 0x17541fd81db957e 0x594362859b0846 0x107c363843d025e) (w 0x25b433882930d6a 0x42c549851f053a 0x20c43d08559037e 0x1b02104c565073a))) (q (q (w 0x7ec181830b06de 0x1b0c153844310be 0xe8c5af840f083a 0x48c0bd82090b4a) (w 0x248c14e8ad7116e 0x42c54982930dfa 0xe743658565037e 0x1e842ac85210a0e)) (q (w 0x6fe418855d0792 0xa9c0fdc93305c9 0x4bc09186c716be 0x1dd42ea8923116e) (w 0xbac4b68a930dfa 0x6fc08586230c42 0x157445a839d0aca 0x20c42ac851f0a42)))))) (q (q (q (q (q (w 0x171c15f410b8f42 0x256425c83a316be 0x1bf449188b70246 0x22d42b28a9305ae) (w 0x4be2ac85210aba 0x22cc051841d155d 0x156429088b5025e 0x13c44ce8640825f)) (q (w 0x12dc11b80c1034e 0x104409186c302f6 0x29d436284670ef2 0x159427188b309be) (w 0x148428388b50d96 0x1b1c2ae83c90ab2 0x20c41ce810b025e 0x35c182412f8f42))) (q (q (w 0x22dc09184b7076a 0x42c0978a930dfa 0x1564290855d073a 0x2c7a085c7a11062) (w 0x1b1c35a8457031e 0x5ec35089830086 0x9bc09182c302ee 0x137c53a86c508ce)) (q (w 0x1aa40c684e31166 0x141c290851f0216 0x22d42ac855d0d96 0x15143d0852b0aca) (w 0x42e1ce85731062 0x4c418882b313fd 0x10ac46083ad066a 0x16cc38d85ed0f62)))) (q (q (q (w 0x183c20885b50b6e 0x106c59886cb0366 0x15143d0852b0d8e 0x32c0e886c5047e) (w 0x4be41882590d32 0x56c28088ed0459 0x4bc2468491083a 0x1de44eb86c30196)) (q (w 0x1f8429f86990792 0x79c0ef825903b2 0x92422384670246 0x159445984df14ea) (w 0x8fc1ce88310f42 0x1bf429f412f8216 0x4c60f381df0fc2 0x150456b83ff0731))) (q (q (w 0x27d40a7851f0086 0x1e842b2846709c2 0xb9a0c6c39d1062 0x13c431f875d0662) (w 0x6cc02986c70822 0x25b436586710d02 0x1e84283851f0a2a 0x63e175839d1062)) (q (w 0x155c37e814d0a7d 0x47409881e9031e 0x95435a818302fa 0x1e841ce86a50d8a) (w 0x17ca0a6c8310216 0x1e6c20286cb0456 0xffc19886c106fa 0x14fc10d86870196))))) (q (q (q (q (w 0xf243bc86fd0d86 0x248c175823f0aae 0x95435a85650306 0x1e841ce86a50d8a) (w 0x20c4085825b0d32 0xb920c7c14d0d52 0x18442ea8a7915ce 0x14c36384110856)) (q (w 0x28143388681024a 0x145429a896d0d96 0x534354818f0a3e 0x1a9427086c5088e) (w 0x15940be818304aa 0x42c09882eb073a 0x48a0a6c7a11062 0x1e84098814d031a))) (q (q (w 0x2e3a098c10b1062 0x1aa41008365013e 0x1f8435a853f025e 0x9440f381df03b2) (w 0x137c12484670246 0x15941ce810b0262 0x240a085c8310f42 0x1392097c2ff05fa)) (q (w 0x4c62b284670b56 0x103c0a6c92b0d95 0x187c3b7847713da 0x2a420bec5eb0bd2) (w 0x5f41d483030616 0x1b0c1be8093055a 0xf241ff83fd0d82 0x854343855b0d52)))) (q (q (q (w 0x1e8410e81df03ae 0xe7425386c7092e 0x5f659a88310216 0x283c36588fb15f1) (w 0x1b1420d86c104de 0x3e41ba896f08ca 0x2cd40be853f0a7a 0x1b1c25984970f42)) (q (w 0x20c4085839d094e 0x9c421e83bc81f3 0x1db41ad417d8aca 0x110c0d3827103e2) (w 0x283c19e841b0a02 0x1aa43d4809304de 0x53c0a48219107a 0x15845908515040e))) (q (q (w 0x119c25384b30aca 0x20c425a80f90246 0xdf43d0839d0216 0x1b1c1758a06829f) (w 0x42c418839d094e 0x1b2c4f785df0eba 0x120a0c6c37d029e 0x141c0a384ef1652)) (q (w 0x1efc0c6813109ca 0x1b1c2b289ef0bb6 0x12d407c812308ce 0x129c20f837d0f42) (w 0xc2c418810b073a 0x107c0be814f0d96 0x129c1fe86c3029e 0x12d407c812308ce))))))) (q (q (q (q (q (q (w 0x1e841ce810b1062 0x25cc414414f8d82 0x1a1c1ff814e82fb 0x12cc07c812302fa) (w 0x20c4085839d096a 0x77c2ad40f98f42 0x53e20888f08217 0x1aa20bec0f90acd)) (q (w 0x1b1436386cb08ae 0x2a644b18558831b 0x6fe233818f9062 0x25da05bc0b70d31) (w 0x48a104c8310492 0x20c42ae87e10492 0x84e0d3822e841b 0x63210ec0f91185))) (q (q (w 0x2674310422b939e 0xfbc34c84230196 0x1e84418896f0116 0x1b1c0b283c90d86) (w 0x3c18786168117 0x6441ab814100aa 0x1dd43b783490e7a 0x59407e86230c3a)) (q (w 0x13243d0852b0ac2 0x1b2c2088227073a 0x3f636282770d8e 0x19e365851500cd) (w 0xdd441886c311f6 0x1a5a0a0c6c10f42 0x8d60ba822f808a 0x8de28a855112bd)))) (q (q (q (w 0x20409182190e95 0x20c43c884fd03ae 0x81c11582398f42 0x13243d0852b0a7a) (w 0xe7433e84c10986 0x8bc2dd422b8d6a 0x10344ca8982845f 0x12d44af8555045e)) (q (w 0x1e841ce84c1046e 0x1aa2117c0f91062 0xd5c2f185ad0fde 0x13f42fd81a70606) (w 0x8ac103822f0f22 0x158425a82370a7a 0x1e841ba883101f2 0x1b0413b867d0982))) (q (q (w 0x8be1ce84c30d8a 0x63e3d085ab031d 0x130408e82350901 0x1202124c0f9073a) (w 0x154c124812302f6 0x2a640c7851512be 0x13043d0883101f2 0x8aa124c22f073a)) (q (w 0x145445a82598306 0x66412486b501fa 0x1b040a0822f09ce 0x9ac143829f071e) (w 0x1e841ba883104d2 0x1b1c26186c50cfa 0x3f61ce817d0982 0x155c22884d30455))))) (q (q (q (q (w 0x8ae1ce88310ef2 0x5044b7808b0ead 0x19f43d088310456 0x130436384c30d8a) (w 0x1aa2045c6b5073a 0x18f427381a710a2 0x9bc36584b3163e 0x147c28a85330a6e)) (q (w 0x20c435a808b0a0e 0x1b1c26186c50f42 0x3f41ce817d0982 0x15c13a85be8117) (w 0x6440ca842f02ce 0x187418387750692 0xab423b87e90c46 0x22e20b3c4110ac2))) (q (q (w 0x1b0c3bc88bf01ce 0x130c36280f902ce 0xe7416184c10d8e 0x4b40da81991062) (w 0x59e1ce84c30d8a 0x65421782e108ed 0x18fc3ba871b0c3e 0x4b40b384f10c86)) (q (w 0x10442b088510d52 0x130436384c30d8a 0x15720b3c199073a 0xab436187790466) (w 0x18fc30f8477054e 0x139c0b381a709e2 0x9bc36584b30822 0x147c28a85330a6e)))) (q (q (q (w 0x1e8441880f90a0e 0x130436384c30d8a 0x22c07e839d02fa 0x136c26b818e82cf) (w 0x6fc273418f873a 0x1e120dfc39d0f42 0x25bc1378141068a 0x59c0c781bf0966)) (q (w 0x20c407c80fd0116 0x130c362867d0f42 0xe740be84c10d8e 0x59415680b68117) (w 0xfbc1f386b50d86 0x6fc137823f0792 0x14cc14f85590aae 0x130436387a109ce))) (q (q (w 0x22c24b882b073a 0x156205bc83102fa 0x136c418818f04b2 0x6cc31d40fd873a) (w 0x1aa20b3c561025a 0x1ad40b28167148e 0x1b1436584110332 0x1dd4499819282cf)) (q (w 0x69c48c84f10c86 0x63e0cc839d0ac2 0xc0c360838f0fad 0x13bc5c182a70d86) (w 0x1efc1a4847d1436 0x6442ca85970c36 0x63c42886a9025a 0x141c0cc856101f2)))))) (q (q (q (q (q (w 0x1b2c20885370a42 0x125c05b80fd0a2a 0x1b143d088310116 0x5f426086c70986) (w 0x1494360418f873a 0xb0c166805712de 0x1c40d586290f76 0x13242a284ef09e2)) (q (w 0x1b1436584110332 0x48c09f86a902be 0x59c0c7815b0e52 0x1b1c28385150a6e) (w 0x14841ce84c30982 0x22c24b80b701fa 0x1c641887a102fa 0x68403889b90c85))) (q (q (w 0x1aa4394812d0246 0x59c0cc85610d8a 0x1e8429085150a6e 0x125c07e85071062) (w 0x130436380b70116 0x56c0be839d0986 0x2441014071831e 0x654174812504ee)) (q (w 0x18fc3ba875d1266 0x69c48c84f10c86 0x63c23a807110a2 0x145429b86cb0822) (w 0x66407e85070a42 0x1b1c0458497016e 0x5f426184c10d8a 0xe743d088310ac2)))) (q (q (q (w 0xe7426e817c80e3 0x554361408b80e2 0x20b409786c50d96 0xe743d08831152e) (w 0x1f74362409185d6 0x11dc2078141016f 0xab417285cf0c36 0x254436382eb0d86)) (q (w 0x135424b883105fa 0x25b41c586c10122 0xdd437e808b0f42 0x25444268071073a) (w 0x3e44b682fd067a 0x1c437e839d1062 0x23f435b86b48123 0x104427786430b0e))) (q (q (w 0xc0c060823f0a0e 0x26bc54985570d8e 0x28b407c89370782 0x26f4365830105b2) (w 0x1e84418839d0fe2 0x1aec34e822c81fb 0x1ad41ce8831047e 0xb944fc847c825f)) (q (w 0x1b1c20882ad02ca 0xe7441886b50d76 0x4fc12b8116827f 0x55436083930aba) (w 0x1b1420e80fd0d86 0x26f416c86cb152e 0x22c04887f10602 0xe743d083751062))))) (q (q (q (q (w 0x1c414d86fd05d6 0x135447d80b68117 0xe2c3608375092e 0x254442686c30d8e) (w 0x1b2c07c86fd05fa 0x25b419e834709fa 0x20c43d0839d00e2 0x20c4038896d1056)) (q (w 0x87420d4091873a 0x24cc17e89510122 0x1c41ce88310116 0x22e33e856680e3) (w 0x24634380930d51 0x2adc21782070b05 0x1b14440812d0822 0x9c42b086c71186))) (q (q (w 0x3e41b6808d06d6 0x148411040b780e2 0x266c440889d00a2 0x1aa43d080b7129e) (w 0x1b04489836d0162 0xe74038883101f2 0x14ea09fc30b0606 0x55644e8141955a)) (q (w 0x154c4408a931165 0x253c05b415f82aa 0x1aa4418815f016f 0x1c407c836d0162) (w 0x1aa405b883082bf 0x25b43d940b781f2 0x22cc0288a970d4a 0x147c2ae80b71102)))) (q (q (q (w 0xdb4058883102aa 0x2de0af807101f2 0x1b2c28a808b09f9 0x2232045c83101f2) (w 0x22c3d0416781f2 0x4fe181839d027e 0x157436587df025d 0x9b425981650136)) (q (w 0x19f442686c70d8a 0x1c42b3888d0986 0xf0c06083c1054e 0x1f2c35a883101f2) (w 0x67c51c409b81f2 0xb04022803b0316 0xa9417f81168077 0x2b40d68021002a))) (q (q (w 0xf1c07080e50012 0x22dc10d81230076 0x14842a98207031a 0x130c260853b0a82) (w 0xf9c29584c901f2 0x1de4232879f07d6 0x1ad441880710136 0x2cd45b08542802b)) (q (w 0x266201dc0711062 0x3961ce846500e2 0x3e40c5c0150acd 0xc0c09f87a10d86) (w 0x5b43ce418f873a 0xf1c12a8481008a 0x11442d41ab81ce 0x39436e41ad800e))))))))) (q (q (q (q (q (q (q (q (w 0x48c45b81ad0f3a 0x63c07383c70356 0x11943cf80f90076 0x1c4361809b0ef2) (w 0xe74181813f0f42 0x1de423289f71062 0x4fc3d086c30136 0xe7403888310606)) (q (w 0x1c423289f681cb 0x3e40c588310f42 0x1e841ce809b0ef2 0x3e41e380e71062) (w 0x59e0b3839c827f 0xbfc0cc89330ebd 0x59453a892305d6 0x1de42b086b5002a))) (q (q (w 0x20c41ce87a10136 0x59c363813f054e 0x6b445b8122802b 0x11943cf80f90356) (w 0xeec41880710ef2 0xec00a87a10136 0x59c160877908ca 0xe743d0809b07ce)) (q (w 0x11944fb813f1062 0x1c4418809b0ef2 0x1fa200ac7a1073a 0x14ec36285070822) (w 0x125c135832d08b6 0x1e7c20f86cb0d8e 0x1c15387a100e2 0x20c425384b30582)))) (q (q (q (w 0x9bc28f853a8137 0x1e8403884b30136 0xae42a1409b9062 0x1de428f88fd0ab6) (w 0x1e8403880f904de 0x14ea09fc83114ce 0x1aa20b3c7a100e2 0x22dc35a86c5163e)) (q (w 0x8dc09188fd08b6 0x59c28385210aa2 0x107c04d813f04d6 0x1c407c879f0d96) (w 0x12cc25a84970f42 0x26e41884a70d8e 0x3e404d84d30acd 0x26e00a80e5073a))) (q (q (w 0x11f403680350251 0x187c09782290856 0x190c31f85870e36 0x5dc35a84ef02ca) (w 0x48c11f82550822 0x157436585070d8e 0x1b143ab89370fc2 0x240c3bc89bf083a)) (q (w 0x111c232846708b2 0x139a01ac8310f42 0x60c20e86c501fa 0xf9c4d2855d0d4a) (w 0x1e84038879f04d2 0x247c4fd406d9062 0xa4c4af83710a82 0x15740c184e70dba))))) (q (q (q (q (w 0xec038879f01f2 0x1b4481826b023a 0x14ea07ec7a11062 0x2c421b41298aa6) (w 0x63443c832d0e86 0x130c2608541040e 0x1c43cf852b0992 0x159c097c8310f42)) (q (w 0xee4094855909f2 0x1b4481826b01fa 0x1e84038879f01f2 0x248a036c6b51062) (w 0xf8c1dc812f1332 0x22dc0e586b50ef2 0x1c43cf806d0246 0x4a63d088310076))) (q (q (w 0x137c175896d03f5 0x18fc153812f0eba 0x9742798a6701b2 0x155c2ae85070a3e) (w 0x1aa40e581b30252 0x1ad40368123116e 0xd43cf86cb0076 0xe7407280150136)) (q (w 0x1b641887a100e2 0x130445d8a271171 0x48c45b81ad02fa 0x3e42ab80fd11fa) (w 0xd401d80710f3e 0x26c1ce80e5002a 0x1b407387a11062 0x7ac12580088077)))) (q (q (q (w 0x255c2a98083116e 0x130429d85411176 0x1de41f185670f3e 0xd403680e70076) (w 0x20c407c80150136 0x1e84072839d00e2 0x137c4908a92802b 0x4bc45c86b4806b)) (q (w 0x24742a980350982 0xcbc00380810a76 0x3e419f83b90652 0x20c43d080710f3e) (w 0x22ec09786b4806b 0x147c197808100fe 0x1c43cf84c10aae 0xee01a88310f42))) (q (q (w 0x147c0c1896d05a9 0x20c403885570aba 0xd401d84df09c2 0xd600a87a1073a) (w 0x147c01dcaa30651 0x20c407c882d0aae 0x1164232801500e2 0x1b63d0839d006a)) (q (w 0x22d45c8867d0411 0xb5c01d8591003a 0x1164036833f04de 0x3e401a846508ce) (w 0x1e841ce80711062 0x8e42c84035802a 0xee3d080711062 0x10a41d7827b019d)))))) (q (q (q (q (q (w 0x144c1a485ed0c8e 0x11dc3f4861d0c42 0x1ad401d86cb0822 0x147c19f81d112fe) (w 0x48c362841b0666 0x1194233845904de 0xe744188545088e 0x1b1c15687a10a56)) (q (w 0x104440c87e88077 0x1c43cf86cb055a 0xca2036c8310f42 0x130c21e826f04fa) (w 0x107c03686c504c2 0x129c363803b0f3e 0xd424b84b50966 0x3941ce80711062))) (q (q (w 0xd600a86c30f42 0x83201dc21d0739 0x1f9c16882d30146 0x1e8441884c1091a) (w 0x60c47c860a8103 0x1b04283812304ee 0x2dc2ae85570fc2 0x1b1c20880e51062)) (q (w 0x1b14274841d0102 0x1e8401a808b0076 0x2392041c39d002a 0x2dc2ab86c10a0e) (w 0x20c404182eb0137 0x20436386c50d86 0x22c274803b083a 0xe7400a87a1006a)))) (q (q (q (w 0x1b0c04d88308107 0x107404086c70d8a 0xd404584e90076 0x26e1ce80150f42) (w 0x26c175899909cd 0x1e84038808308ce 0x1fe40a74083873a 0x57c42f86c10a0e)) (q (w 0xab420880830792 0x39403880810d8e 0xec20e86c50d86 0x1e8401a808b09d2) (w 0x1b02040c39d002a 0xd24214827702aa 0x11dc22385070c3a 0xab4208806d0fd2))) (q (q (w 0x20424b84a70d8e 0xd4045803b0d8a 0x3e43d080150d86 0x3941ce80711062) (w 0xd64fb84e6802b 0x107a01dc23502e5 0x1e7c26188951336 0x1f4087406d88ce)) (q (w 0x1c002805d1046 0x38c0f54071814e 0x20618583aa80fb 0x2592041c4a71525) (w 0x198a045c005015a 0xd7204dc4f10f62 0x36c17240a38bc2 0x33e5288872816f))))) (q (q (q (q (w 0x36e0f381d90a01 0x1392072c81f0cc9 0x280a07cc45d0986 0x40c2a040fd83be) (w 0x25cc5c741038a76 0x5438741298b22 0x48429084ba825f 0x2c3c37e806c827f)) (q (w 0x1d3c08f84a70aba 0x53e20f841d08ba 0x1420afc2110e25 0x21ba0b3cae91402) (w 0x2d84206865b094e 0x39615680e482e7 0x17220bbc34d0cd1 0x1f4a0bec37706f2))) (q (q (w 0x5bc4a5418b8ada 0x6cc3fa418d8696 0x3a445d879c831f 0x95c52741ab800e) (w 0x6fe12b850a835b 0x231a0e5c03f1599 0x5bc38241d184ae 0xf143e483c683cf)) (q (w 0x26e208809a83f7 0x14fa104cb6f171d 0x8361a0832d067a 0xd6210ec37d0cd5) (w 0x198c3b788471586 0x1b2c23486c08457 0x8be056898e845b 0x9c25982fd09cd)))) (q (q (q (w 0x56415080bb1006 0x2ee2618a72804f 0x5665b7834f0a4d 0xf0c08382bd008d) (w 0x38c13683450212 0xd8405881c1041a 0x119c091822f02d6 0x6ec0b3841d11a6)) (q (w 0x19ca083c1c303f2 0xd62084c67710e2 0x8ea0b3c87103ca 0x27c1cc8107030e) (w 0x5ac058846501c6 0x234c2338123045e 0x41e0e181f90376 0x12e129804b02b1))) (q (q (w 0x12403284d9159d 0x27c015891900b2 0x16240dd81230006 0x48c083853f0096) (w 0x6ec0e188d308ce 0x12e11780e303f2 0x198c3b781670d81 0x1f2a083c0150002)) (q (w 0x2d74083815987fa 0x8ec0df882f06ce 0x41e1ba80b1011a 0x1dd40c980530211) (w 0x53c3cc80010ac6 0x684083815b0462 0xdd401387e50332 0x119c45b80150a7a))))))) (q (q (q (q (q (q (w 0x38c025807d023a 0x2340e081c30162 0x8bc00181fd03f2 0x540008734804f) (w 0x5400088468097 0x53e2f0893a820f 0x17843d880b90459 0x1b0c185804b0cc6)) (q (w 0x5436580010d82 0x7e404681c3034e 0x8240ac40b98162 0x17dc0ab807d041a) (w 0x7e40dd81c10ace 0x27c013800303fa 0x1a5c07183cd083e 0x2e40e180b107fa))) (q (q (w 0x540094027845e 0x1360de804c8027 0xe6205cc2f705cd 0x2ba402883470f52) (w 0x9c10141578986 0x8400f882482b3 0x34600c80d0803f 0x1b0436588910d85)) (q (w 0x1b2a0b3c6c70d8a 0x5436386c50136 0x3a6074867e8137 0x7fa0c3c37b080d) (w 0x1c074415982b2 0x9bc4b7824a81d3 0x4cc10c815883cb 0x7fe1fd88d483fb)))) (q (q (q (w 0x23f2104c51509f9 0xfec391420d87fa 0x8be132872c845b 0x1e0a012c5710049) (w 0xf5c41b42338006 0x8de003867e846b 0x54211cc001091d 0x54296415184c6)) (q (w 0x5ce09081728493 0x21d2125c56b0dc9 0xfec38c42598ada 0x97e07185a084b7) (w 0x26a0c6c0070319 0x41f8409b8002 0x11041b3888684c3 0x118409a82190406))) (q (q (w 0x96295802484c7 0x1632139c3ff089d 0x5411c42758ade 0x99613285988473) (w 0x24d213cc0eb11e9 0xff412f427d8ae6 0xa4e26187c684bf 0xa5a14dc0ab05b9)) (q (w 0x116425440a5814a 0xa76230841a852f 0xdcc07082810011 0xc841fd871f1656) (w 0xf440d800881c3 0xa96123854a8543 0x115205bc0b701d9 0x174c4ae40ed8932))))) (q (q (q (q (w 0x130c35282968553 0xabe28b88c8852f 0x223a159c1dd0245 0x213c41642b9828e) (w 0x1c2436442bd969e 0xafe36286cd0d0e 0xb065a781891059 0xf1a161c51d1549)) (q (w 0x1252163c3c514de 0x8a0c0c48d0302 0xf0a011c519112e 0x221415d836d11fe) (w 0x7fe1ff81ff0642 0xb8a151c2a3017d 0x140c28042b5856a 0x776091851d03ba))) (q (q (w 0x101c20582f11681 0xb4e5858a1e85a3 0xdd41bd87250d81 0x14c0ce852485ab) (w 0xb7628a883c85b3 0x5de00a869b02ed 0x1b12171c1650b61 0x1c0a177c6c904ea)) (q (w 0xbe613883bd08c6 0x2bf217ec21b1199 0xbfe36486711672 0x1c5a085c1e30215) (w 0x25d2180c8471592 0x154132430589d2 0x254599416382c6 0x168c2758358861f)))) (q (q (q (w 0xb3423b43298bb2 0xb744bb42c5858a 0x972166cb4f0b22 0x2d9c1608b4f01e6) (w 0x8be0b2822e81e7 0xe8407a8ad30479 0x1e8c27483ff021e 0x43c1d084e901ea)) (q (w 0x1754174425d87fe 0x2532196c73504e2 0x7243664331800e 0x112c42386c90712) (w 0x1c3c34384030be6 0x454089806300c2 0x43c000801500ba 0x3d412e83310667))) (q (q (w 0xffc08783a109d2 0x99419986c484bb 0x3d412e815b007a 0xe8427480150d52) (w 0x9761ff810f009e 0x18da198c16d11cd 0x244dd898b0666 0x13a412e80f5007a)) (q (w 0x9761ff810f0742 0xdca199c1f70479 0xf3c23f89e3065a 0x400a86c3055a) (w 0x782196c6c707fe 0x1b3414b86c91672 0xf2411f81830ad2 0xccc196820d04be)))))) (q (q (q (q (q (w 0x4740f5813d0d9e 0x2c403b86cb009e 0x64004803f0d8e 0xbec54486710002) (w 0x20ec124411d8e86 0x7dc5818779162a 0x8f407d8991145e 0x2c403b820d04be)) (q (w 0x1d0c01f801907fe 0x4d40f586ce81f7 0x47407d87a3065a 0x1dc00c82fb0012) (w 0x1d0c02783ff0162 0x1b2417b88ce823b 0x1b0c07a87a31186 0x13c05883ff002a))) (q (q (w 0x2a2433880010d8e 0x2c0c10b81168307 0x89c367875504aa 0x1a1c1c4884483c3) (w 0x410c82170d9a 0x28e43664227840e 0xfc10683c90ad2 0x37455e881b0012)) (q (w 0x120411f81e1044e 0x8141018a890306 0x1d0c000811d1312 0x2c403b86cb07fe) (w 0x1fdc40d86be823b 0x8ec06e8189157a 0x80a0c1cb0302da 0x6b20f0c0b1044e)))) (q (q (q (w 0x2ce44e58117092e 0x784367846d0d92 0x86410b86cd0d0e 0x1dc36583ff0306) (w 0x19c4101820508e2 0x1d0c05889891512 0x3d444c87a28307 0xffc3a189890306)) (q (w 0x2c520c1c0b100ee 0xfc3d187f70312 0x8ec0e081f70012 0xffc361825d047a) (w 0x6405880770d96 0x1fda0d6c7430306 0xfc07d81e70312 0x2c403b8743007a))) (q (q (w 0x8f207dc1ad0306 0x244dd81c10662 0x1d0c0c1801901f6 0x7941f480fe81f7) (w 0x2af419e880b010e 0xa8448589e7017a 0x8c40bf8a890012 0x22e446881c10376)) (q (w 0x47401e825d0d86 0x1d0c03b86cb01f6 0x174a043c3ff0162 0x139207dc001002a) (w 0x198c0cc83491516 0x1b2417584c10ee6 0x5407d80b905ce 0x5407782770002))))) (q (q (q (q (w 0x2caa077c2770002 0xef443140fb8c9a 0x218a08ec001002a 0x1dfc4e9826f05f2) (w 0x131420c82231072 0xf1c15380fb023a 0x243b583271002 0x400a805b00b2)) (q (w 0x4720bfc3fd009e 0xa9c1fe804f1132 0x6b626284448307 0x400a82a90d91) (w 0x99435441c18ce2 0x21dc24a80d102b6 0x6b436281c10982 0x2400c801b00b6))) (q (q (w 0x540c183c7064e 0x60e36083fd009e 0x54154888d0d91 0xa0a0d6c0010d82) (w 0x6b436281c1898a 0x13c3b580190036 0x7860bf867107fa 0x131420c87cd0305)) (q (w 0x175417a82e68307 0x7840c183bd0e6a 0x19c40008015009e 0x2a3c07d417f82fe) (w 0xff4190890b0ed6 0x3bc33840fb82fe 0x1cbc0e58b5a81df 0x4153884a82ff)))) (q (q (q (w 0x5fc5b641838d86 0x13c3b981991672 0x640e086c5002a 0x3ec00e805b0002) (w 0x6c00b837106ea 0x21da0bfc3ff1216 0xf9436441838306 0xdd400086c30306)) (q (w 0x1b3410c82bc8307 0x60c367846d05de 0x29b40de84fb040e 0x5fc3548825086e) (w 0xdc448583750606 0x423883ff003a 0x6c0e080170006 0x6b20bfc0fb0032))) (q (q (w 0x1b0407786a90026 0x16c361867102fe 0x704362804f01f6 0xb32077c0190036) (w 0xab408e40fb8582 0x16fa0bfc6c30d8e 0xc1c50d803304f6 0xba416282890622)) (q (w 0x28943d684110d56 0x199430f875d055a 0x16a2019c7350bda 0x2ee05d8a97028e) (w 0x9ba094c5150251 0x1b220a3ca131552 0x1da0c1c6710e76 0x210c195807f00f6)))))))) (q (q (q (q (q (w 0x2a43b4407b8386 0xc840708801015e 0x15b45c541ad87fe 0x12d430a84e6837b) (w 0xf2c17885c88397 0x66c07b88470e2e 0xd6a07bc7350eb6 0x15720cdc27706f6)) (q (w 0xbcc0c541e1890e 0x20e36e80828317 0x226a0f2c21b0401 0x9f2111c18508b2) (w 0x20c5ad42278002 0x21e3c780868107 0xbfc089818b0d31 0x2dc2118c6c90002))) (q (q (w 0x8c4367807d04c6 0x8c600985670986 0x130c12ec5930d91 0x1c3c31682310be6) (w 0x107c36080150002 0x8c600985670d8e 0x1cf2065c0cb0d31 0x164a13ec9331672)) (q (w 0x9f408a868706fa 0x1ad42b384c30d92 0x158c2f987750462 0x400a86c10e1e) (w 0x13d2118c6c70026 0x15d42de81af0612 0x129431486250c4e 0x440bc81430996)))) (q (q (q (w 0x65c593828d0062 0x1c6c2b18775158a 0xb2443987bf0cca 0x281a008c41116d2) (w 0x70436540318ba6 0x65e51f86ca82f3 0x43a0d7c5710815 0xdb20e0c3ff14b6)) (q (w 0x13b42cf427d87fe 0x10fa141c303081e 0x1d4c36542898b96 0x5a4158847c851b) (w 0xa5e27f86ca82d3 0xb62150c01510e1 0xff43ce42b185ee 0xb2600a8734858b))) (q (q (w 0xa12166c0150e4d 0x1064011428580a6 0xe24358815e8047 0xc84365415f802a) (w 0x73e27481ce85b3 0x1b2a177c5190d95 0x13a420f42f98832 0xc1e27d86ca85f7)) (q (w 0xcba0e6c4e90399 0x54205430989d2 0xc8600a84068623 0x1b2a195c5150d95) (w 0xc7436543198632 0xc7e18f86ca863b 0x133a193c3270d95 0x54204432d802a))))) (q (q (q (q (w 0xcc600a854c865f 0x1b2a0e1c1c30d95 0x13a420e41c5838a 0xcd600a877a8667) (w 0x1cda19fc4e91021 0x20b43654341802a 0xd3641286ca868f 0x1b2a1a7c0151105)) (q (w 0x54389435b9142 0x51600a814486bb 0x198a1b0c0150ac5 0x544394365802a) (w 0xdbe00a866486cf 0x259a1bfc0150f59 0x26a4365438b89d2 0xe8e4df86ca873b))) (q (q (w 0x199a1d4c98d0d95 0x290436543ab802a 0xebe2748a48875b 0x1c5a1d9c4e912c9) (w 0x540ea43b5802a 0xee62748a5e83ab 0x148a1ddc8d90d95 0x5446d43c189d2)) (q (w 0xf3600a88ce878b 0x1b2a1e9c0150e39 0x22f436543d58f22 0xfb600a865c87cb) (w 0x1b2a1f7c4e90fd5 0x2c8436543f1916a 0xfd637b86ca87e7 0x1b2a202cb2b0d95)))) (q (q (q (w 0x13a43fb41c7838e 0xd7e00a835e880f 0x1b2a204c5910d95 0x545ab440b912e) (w 0x106600a8b26881b 0x25aa20ec0150ee5 0x54434441f802a 0x10a600a8b808847)) (q (w 0xe6a1d8c0150761 0x54082439b89d2 0x21604286ca820b 0x153a217c0150a5d) (w 0x13a413c4435802a 0x8e6274823884f3 0x1b2a044c0150111 0x13a437144378efe))) (w 0x3d627480f48873 0x1fbc4e907ed 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,63),(8,21270163236108662985882585867741380646),(9,1826999),(10,129),(14,133605495619799),(15,1094484123408851079),(17,1121529913650503861),(18,1035949972367917177),(19,1121499123834839191),(21,128103306305670),(24,4722848418062922203198),(25,316947410622438424082054103054),(26,626472924403049029917168238768),(29,73148646162831089302077611),(32,1094478076094898315),(33,1826969),(37,428),(38,1094475326912929942),(40,1121528813870317752),(51,76473745587107379774406770),(54,9335174030110903435433),(56,1035949972368023696),(58,954879131560116373),(59,1094477526070411414),(61,8966135553199758074039),(62,1139513522344231051),(64,12765664863547799822362),(65,1139543212648005808),(66,626472923849565622568469332082),(67,118210050842758),(68,9150666050929243381894),(69,1089973376687325319),(71,7932942225992777425031),(72,100065759387671),(76,999901931882307726),(77,1089999768120098866),(81,1932092074401251350),(82,9187559539076192723097),(89,11585690314051039756338),(90,963870386017198219),(91,100953940049995807582715918),(92,1504264402646474766),(93,9187564045975429071030),(98,1135043455740772441),(100,9335137998015013798060),(101,85768014356507),(102,121510666264714),(103,4722888963653842223154),(104,1094477526070321287),(109,133604757184693),(110,8080516178031825715357),(112,1094501717742641302),(114,4722852930459380727850),(116,9335106464018911912083),(118,4612194984014522048541),(119,133606434529415),(121,76473745663672971687288988),(122,8191336271652905345139),(123,1837539022818754585),(124,1085494517749383337),(125,1139547611231650008),(126,136904768463029),(129,9187523502580377649304),(130,12987642871351694524560),(131,753752),(132,569517100915863111477770764304),(133,139102986379445),(134,1253404),(141,213308745809960),(142,126458199097358),(148,76473745663670222505738424),(151,3383358),(152,9187577559522553233577),(156,8781690634857772138630),(157,202317723697256),(159,9335174029561348718773),(160,75264635318068610969821394),(162,931039717331005828323848421448),(163,1094503917571219660),(166,1139534962686836850),(167,129665780637790831972638742),(168,3948013103324359688206),(170,75264635367608206870896850),(171,75264524642103368145567896),(172,1121499123901980838),(175,9334899244551593451545),(177,576517381112127499),(179,111834567592453645356679218),(180,1630361895557357579),(184,16912711773),(185,1139543209426755765),(187,8929278093840834084890),(188,1058472919313989746),(190,224306345467980),(191,1053968771273375758),(192,8781708649256550039720),(193,193530153795672),(194,1121528813870252205),(195,1585337445699518551),(197,68727060545565),(198,8929282580404407320715),(199,4722884429266077171738),(203,1017933926738837618),(205,1540297599927115798),(213,1053964373293752467),(214,1094501717742641357),(215,193522167382096),(220,69521425950599285541626006),(222,68725584298046),(223,139100771664029),(224,1035946125889323158),(225,102816619585650),(226,100617327632498),(227,1099006964489412722),(228,1121528813870252208),(229,626472924402940925382088851629),(230,819754100241612915),(231,837768498751094899),(232,139100771729565),(234,7626493056676983223126425174900808),(237,183632803979281),(238,626471110239488793536271581352),(240,1139531665628430507),(242,1121496924475826326),(243,129205234262155),(245,9334894775043940892811),(253,76170517976490847184847002),(254,1121499123834757255),(255,8966176086696251818199),(260,1139547611231699154),(261,1842038771873669164),(262,120960977551547),(263,1396182408629731369),(265,1414228693244788762),(270,684626314170916880),(271,1121530463137374361),(273,75264524673637914204881069),(275,925784),(276,1414163272303001642),(277,549711571813506426841722241046),(278,990912328974688403),(279,11142315362309506523184),(280,8929278100996183482507),(281,1094492919501873291),(282,4612167953619255377949),(283,9335106446426457194643),(284,1053968764359983142),(289,11585118260682304167978),(292,1117019166324744326),(293,4612208498113751253054),(294,8191327264457341853834),(300,68725382823965),(301,8486493186235368398982),(302,23624286296),(303,73148092607368896418242694),(304,1080943083996905510),(305,1121523315976364201),(306,576517380843585550),(307,220457719136328),(313,968376734759108743),(314,4464621029226359275576),(316,67103463626389338171990131),(318,118761685926038),(319,1589869078779486234),(321,97863179329587),(322,1035927979517337615),(324,8781695141208057626801),(326,1139547609016713330),(329,76171514199766513923932342),(331,134155586650226),(332,116010826260627),(333,1035949974515802259),(334,1121524965713928361),(336,463919145969762326),(337,70427898891316682393043092),(338,114852675792886373519155245),(340,38689795655747386485121038),(341,1630362445917298730),(343,75264598429080764441837767),(344,508963388580618257),(345,1139531664017686696),(346,826975986208353579167042306118),(348,100617193595030),(350,9335174031209676570792),(351,1117024664419500088),(352,1139547611231649965),(353,1139544311152943261),(354,1053962723422060682),(355,73148203427459771806204050),(356,3506238),(358,508963937866727472),(359,1630361895557636173),(360,1837662170604609624),(361,8966153550553824026774),(362,1094495115034959961),(364,120410953375858),(366,1139547611231617193),(369,576519580202524698),(375,136905640812658),(380,129208120270962),(381,15705333875),(382,1121523313090437255),(383,1657456613932376171),(384,8043483056852662157374),(386,9298280541962477576307),(387,124808731189362),(388,981901281160478835),(390,1085498363892015185),(391,93694961032858202682998803),(392,23623041104),(393,34457559077345613054541842),(394,846853145309220565352855535686),(396,118211795902578),(397,8191327264458348347539),(398,120410819158130),(399,117112149532786),(400,23623073880),(402,544986138285834302),(403,120410684416114),(404,8376924879037196996799359030321174),(405,139104933027954),(406,1657386792527724592),(407,23623073872),(408,1711436585662906428),(409,15436898419),(410,396364601333694486),(415,9298280537014675341427),(416,279253966913945622),(417,133605830647955),(419,1139547610761887858),(420,3449191),(421,129205167079563),(422,842273746773524594),(423,4464503913093844582425),(425,1117012018358452376),(429,1121511768218574962),(430,544999332492329016),(431,58827899101234),(432,3539006),(434,3440702),(435,3407934),(439,3473470),(447,481935743771099198),(453,1040433780785995891),(454,1139544860908814445),(456,3481903),(458,1139543211641364653),(461,69521020050158875686649971),(462,9335174018015335997554),(465,76473745654661923538010226),(468,1121515066753458290),(469,4243215057748501389374),(470,68312389450507019835555954),(471,69520097640877802478682227),(472,1585403424383631452),(473,6863013045421294633075),(474,5906235454),(476,69520097640877802478755955),(477,616562452064250361556197621874),(478,15436791879),(480,9150688572223633391731),(482,414381198463688733),(486,481935193276923918),(489,4243233078742872473638),(490,1139547610090455154),(496,37480131907821365445066780),(498,76472749431392302233903218),(502,6174670910),(503,9335169526508390031475),(504,1139547610761625714),(505,1139547610493157490),(506,986406529921523826),(507,7785363769252576936051),(512,999919527356244051),(513,14631010397),(514,986406526230118514),(515,1062978718233084019),(516,1139547609419415666),(517,1121520564311597170),(518,50033148256285),(521,13355960682153648021546),(524,34088082030630),(526,56628540211214),(527,12987642871347533709399),(529,517972787932618807),(532,1585403418477985884),(535,544992735422562360),(537,193530153369688),(538,14020088505352482938909),(539,1017933924591100018),(540,76473708761182573218447475),(549,23623245916),(552,139104597278893),(567,131957033476281),(591,1666466566462398514),(592,138553096110173),(597,120409074057386),(606,623994626214584615929455706284),(607,1135039063399309484),(616,1657391190909968401),(653,4462655056206179551408873255616652),(676,1116992773280178230),(698,213856219643910),(699,12282159242),(700,216059672625224),(701,963839045841436697),(702,224851335921670),(703,1612345848116297783),(704,74961592138866218084008086),(707,3547451),(709,8634098644228005576842),(713,23623245912),(721,3383607),(722,1139543212648317098),(723,3449143),(724,9187564043226314096808),(726,3547447),(732,1693419988129865753),(735,3099395317538511470598),(736,3285347),(737,222656742391880),(740,224306009833544),(746,3514703),(747,3187027),(748,3383639),(752,3514711),(755,12323506033797517328398),(758,3514715),(759,120960977551514),(760,68725584363582),(766,8191340772507713495179),(774,85770296074299),(780,8191327264453717778570),(781,3416427),(783,3481963),(792,999914576064487513),(793,1540287703315832914),(794,8966117539351138853014),(806,14429642890),(807,999917328870465671),(830,16175194339),(836,136353804386393),(850,1121528813870096557),(853,1558304301117038618),(861,9335137998015013822650),(875,76471457997153916479946886),(883,8080642294216769265798),(884,1117019161626460249),(892,9664602161),(893,183626025746502),(896,1117012018828288152),(901,544999332492476472),(906,1040432681274458250),(917,61147003124512628533347499552801423432),(920,563012083009413137),(921,1080983767806247005),(926,1360145915297792014),(927,576527278596030526),(929,118209782169742),(930,9298276030114432434290),(931,999917328803635350),(932,8523395679932774670486),(934,139104596893867),(935,1139543212648366288),(939,1139544862318362829),(941,3514721),(942,3481935),(945,4722780864069048614986),(947,9335151511563212128460),(949,14698111110),(951,3449175),(952,995415378779332754),(954,3547439),(956,139103053766856),(960,213310893555784),(963,139104059367485),(964,999919526350078094),(966,1058467972988493963),(967,12550627462),(970,2892111),(975,1139547611231748312),(977,599232500440088165882096926854),(984,3449203),(985,101716705247376),(986,1121523862846480534),(988,1918659564040838266886),(990,1612345298024710199),(992,11142315339769518014478),(999,121510062260368),(1002,1139544862318485724),(1003,9335052420824927125704),(1005,1966161),(1006,75264524673637914204905686),(1009,66526628151358),(1014,1085497268072218825),(1016,14295900304),(1017,6936866361981906311838118422577222),(1023,23623311433),(1026,1116978479696125980),(1028,136351656902713),(1029,136351858401432),(1030,12483125291),(1035,128658296430691),(1041,1035928531555762310),(1043,1094477526070542490),(1050,9335110969269954388122),(1058,4612231017210124419128),(1062,8634076146574324023500),(1065,120409141239986),(1066,13356005721448725102683),(1074,1286160),(1077,1504258906229186574),(1083,8892389113698807398538),(1084,126457998663827),(1087,599233709365912283561411625098),(1094,16175161566),(1096,111829881547431942942285874),(1100,15772475614),(1101,8781695141208057888977),(1106,1949915),(1107,16175161563),(1108,75264118773201901591347400),(1115,1121528812863414441),(1116,1053945129088532618),(1117,128657021952147),(1119,8191345281055344517259),(1121,16175128798),(1122,76473745650166570851860680),(1129,9298280542513306992820),(1131,981886983818403975),(1134,131956025802833),(1137,8523395679382683443335),(1147,1360145915297792017),(1154,75264524673637914204881096),(1156,9335147005211651268781),(1162,139103053611165),(1163,76473450484245341574242449),(1164,132503232192657),(1167,118211191816345),(1172,8191327264457341984921),(1174,1053963273782313164),(1175,183624683593798),(1176,15090940898555117887506),(1177,1179663),(1179,1085496717980950733),(1180,15973703895),(1181,103371644061172647422779414),(1186,1071983720075436198),(1187,9335106446426121650314),(1188,8523395679932774801543),(1190,8929066404872709161106),(1192,1139543212648243404),(1204,9187519002281500024982),(1206,132505379938449),(1207,136903762043084),(1209,136903761952921),(1212,616564265785070723021783359689),(1213,1139547610493149365),(1214,1139539913106481325),(1216,1612345848116207671),(1221,968376736504135827),(1223,842273747645841542),(1225,15772475607),(1233,576519580135342106),(1234,1085495067303846033),(1235,1117012562409136157),(1238,2974049),(1249,9335174029561080512725),(1250,1121528814004134022),(1251,1139544861915447469),(1252,1121523865061097589),(1254,8191340768109532520602),(1255,136901614297260),(1258,36272091640008665385730100),(1261,1121529913046376658),(1263,1139543212648366256),(1264,126453501706321),(1265,1089990971155439762),(1266,1121530463137489065),(1267,101167351849095),(1270,12618090910408166268950),(1272,1139547609419407541),(1273,1139547609687883957),(1284,66526628003865),(1285,1139531114798727325),(1286,8191061518541000884358),(1290,981904030141407378),(1297,9335052420824927109274),(1301,1950092726733455374),(1304,6899906535768877908119),(1306,98416425255046),(1314,8781690629910171271334),(1322,11437499272096421175334),(1323,1049460773398061206),(1325,8486502191235264069775),(1326,10201538649),(1329,1071983720074961031),(1331,139102919409821),(1341,1491007),(1347,118211594363033),(1348,9799082127),(1352,134154512908402),(1358,1139544862318485692),(1363,1630362445917470779),(1366,8597218688323234226386),(1368,14362542169),(1370,968376736503939206),(1372,8006850813222590808208),(1373,119311374590104),(1375,183625354764305),(1379,138548129792081),(1387,136903225057464),(1388,563012083009683516),(1391,16107307089),(1392,10537361498),(1400,1035946125889290374),(1407,1040455772025438313),(1411,28790628444),(1412,8670969634171383144587),(1414,6899911046515666509959),(1425,66526359715902),(1426,70374650413115),(1436,16107307057),(1439,222659493994568),(1441,1842004686677565480),(1442,1914089222441812010),(1444,1085494518957260905),(1445,4612194984015730008106),(1446,9297861653864911667262),(1449,14314948153214964662301),(1452,950361788171845811),(1453,1139543212648169648),(1454,1089998668676251814),(1460,4722848421910810181674),(1462,138553095553086),(1465,9298140897929844998198),(1466,70374650265617),(1468,66497856833793073716871316),(1473,1612345298024849463),(1474,10201276503),(1479,9187577548526832779416),(1482,119856431841361)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d8a21ec4e90f45 0x13a412f4441802a 0x8ce11986ca84bf 0x1b2a1a1c3430d95) (w 0x54132401d803a 0x10602086ca84cb 0x1b2a130c01504c1 0x13a404544439212)) (q (w 0x11162748b5c8117 0xea227c8270d95 0x13a443f403b89d2 0x82610486ca88ab) (w 0x63a22bc79f0d95 0x545b4418f802a 0x39600a80e488b7 0x63206dc0db0d95))) (q (q (w 0x54592418d89d2 0x61e00a818688bb 0x422115c0150455 0x13a40b34109802a) (w 0x118e27488d282cf 0x1b2a04dc4e90135 0x13a44a6407780ee 0x11a627489e288cf)) (q (w 0x2d32070c0e10d95 0x54067446b802a 0xaa600a82a8819f 0xa92068c0d10d95) (w 0x7c36542a5802a 0xabe15786ca803f 0xb1a236c9db0d95 0xb0436542c789d2)))) (q (q (q (w 0xc0600a83008583 0x1b2a0bbc4e902ed 0xb0c36541ff83fe 0xaf615e86ca8587) (w 0x1b2a23bc0151345 0x5416842dd85ba 0xb5616a86ca85a3 0x1b2a0eec1dd0d95)) (q (w 0x540b142d385a6 0x4a609486ca82c7 0x1b2a171c01505c5 0x540194147828e) (w 0x3be07786ca8067 0x1b2a07bc01501ed 0x18d436540fb81f6 0x3ce07986ca88fb))) (q (q (w 0x1b2a23fc01516e9 0x1ec36541ad835a 0x120600a873e80f7 0x42118c4e90461) (w 0x540184011802a 0xc602686ca802b 0x652011c0230d95 0x454014404d8df2)) (q (w 0x1cc00280bf0296 0xa8a014c1f700f2 0x15040e7802900e6 0xdc2014c21b13e2) (w 0x104c36140bf87fe 0x100c355414b8d8a 0x73e17a83ec832b 0x125c07241f78ce2))))) (q (q (q (q (w 0xdbc2088b448547 0x1b1c11a869886e3 0x10460d98476846b 0xd92134c26906a5) (w 0x11121a9c9ed0ede 0x40fb4413888e 0x120e4d386a283ef 0x1b0a242c271017d)) (q (w 0x100c1f640cb8196 0x24cc0bf44878002 0xa5614a8a448913 0x2e421284450d89) (w 0x1dd42ea8447009a 0x41b082c9059a 0x19c417b84c91672 0x6c00b804f069a))) (q (q (w 0xb3200bc05b0032 0xb1445c830715fe 0x6c001800101ce 0x3bc33882f70032) (w 0x13c354841d0d8a 0xc1e264805b1672 0x1b1c18383cd0d85 0xbdc027800101de)) (q (w 0xb32077c05b0ce2 0x107436280ef0826 0x6c02780010d52 0xbdc2648b390032) (w 0x5e00b805b0ce2 0x8c41968497080d 0xaa409786c50c5a 0x4043844f0d82)))) (q (q (q (w 0x5e2077c2f70f1e 0x9c423a86c7080e 0x2e41728125092e 0x17540268193065a) (w 0x4bc16487750c5a 0x132459c800106c2 0xf402c867105ee 0x13c00b8009007e)) (q (w 0x13420e86c4809b 0x19c459c80ef0d52 0x2402c803f007a 0x5e02784c9002e) (w 0x65c1a180790809 0x1d6c025403f875a 0x1e626187dc809b 0x14f422884610245))) (q (q (w 0x84442240b9971e 0x24c1a986e10dbe 0x21140f680ce81df 0x1a4c18583530a12) (w 0x7b6342868b0d2a 0x4ba108c0430d0d 0xffc558412f8002 0xaa604883408463)) (q (w 0x1b0c360837d06a5 0x84453d86c10126 0x84635483ff07fa 0x8420cfc19f02ad) (w 0x1f7418242118026 0x183436742cd920a 0x2061eb808085cb 0xbde2a28ae105c9)))))) (q (q (q (q (q (w 0xb22183c3fd0f11 0x120436640a38146 0xb9617286b48593 0x1b2435a80ed0d9d) (w 0x28aa076c6990d8e 0xa1620c8361050a 0x40f680ef16e5 0x15d41208b5281df)) (q (w 0x6cc06380c306be 0x31e093812b0822 0x49e1ba83c901f5 0x48410a8b0d02b1) (w 0x7b61f188c48257 0x25ba185c3fd0f19 0x7419580fb0eae 0x4ac0fe8122865b))) (q (q (w 0x440b845a8257 0x1e1c171434188e2 0xe8434c80cb078a 0xba421387c08687) (w 0xd0c174c1131266 0x3942ea8775092e 0x4025836108b6 0x39615681650d8a)) (q (w 0x116c2ea877505d1 0x1b3c11a804b06c2 0x1b14238800101ca 0x1ee2072c2ad02ca) (w 0xab41a141438286 0x11c40b282350d9e 0x8d60b280010546 0x43a151c0131131)))) (q (q (q (w 0x39c057805b80b6 0xdb41a2858085d3 0x285418f826e8687 0x3f406d853f08ca) (w 0xfca06dc2ef03be 0xed2042c085053a 0x231409882eb14f6 0x159414a8399068a)) (q (w 0xcac16e8abb06ea 0x10c04281490432 0xffc03340fd87fe 0x19c07e841a80cf) (w 0xaa435440fd85ba 0x81c10c86c114f6 0xa340d383ff0086 0x1aa2098c2dd067a))) (q (q (w 0xd941a486c50afe 0xfcc0098001088e 0x51c033840f0262 0xffc0218abb01fa) (w 0x69c146406785ba 0x168c1ac81f10606 0x17cc12e41318bb2 0x404886a90262)) (q (w 0x81c10c83ff0d82 0x19c1cc829f07e6 0xdd455d80fd12a2 0x1b3c02183ff05ba) (w 0x3f600085f080cf 0x434383ff0af5 0x19e36180670086 0x34c00380051419))))) (q (q (q (q (w 0x1542ba40d3814e 0x95411d405580ae 0x77e088841e8263 0x7c60d38507052d) (w 0xffc36080431709 0x6be1bd81ae84bb 0xd8214ac37b08b9 0xdf4188429d8002)) (q (w 0xed2154c2f5053f 0x1ccc19042dd8002 0xf540a682248623 0x64e0008192829b) (w 0x7ca0c8c0010321 0x40f741f38002 0x7d600081f483df 0xd7218fc001069d))) (q (q (w 0x41b243218002 0xd3e0008366867b 0xdfa1a9c00106dd 0x41d543598002) (w 0xd8600083d286bb 0x2c8a1b2c00107d9 0x43f143678002 0x9d6000827486df)) (q (w 0x10ba125c0010495 0x412c437f8002 0xe660008b6c84b3 0xa82192c0010649) (w 0x422d42a18002 0x8ae000822a8757 0x11aa084c0010211 0x406743ad8002)))) (q (q (q (w 0xc060008300819f 0xca20bbc00102ed 0x418743298002 0xce0008032861f) (w 0x11fa07bc00101ed 0x40c543b58002 0x4600080108317 0x120200ac0010029)) (q (w 0x40af43c58002 0xb2600082c882bf 0x73a142c0010509 0x405141cf8002) (w 0x6f600081bc8147 0x1f021b8c00106e1 0x450443cd8002 0xf4e1e481068003))) (q (q (w 0x1021ebc3fb08f9 0xffc1dd404184be 0x88e261822284bf 0x28521ddc2d90785) (w 0xea41ad82150532 0x24c4497817c8533 0x89a04ac09506aa 0x2034363417d84ba)) (q (w 0xd5604681f484bb 0x3e21adc01106e1 0x237417340f98342 0x49411c43718bce) (w 0xf0e09681f28753 0x78e0f181d71521 0xdca07ac3ff01e9 0xf8e1ff80bf08d2))))))) (q (q (q (q (q (q (w 0xc6e1ff80a90635 0x3ea03fc07f0611 0xffc1b943098726 0xffc18c836a86e7) (w 0xdae1ff89288633 0xd1a08dc0550235 0xdd42424347895a 0x17543ed822705ce)) (q (w 0x54c08142e78096 0xdb20a9c02b0a82 0xdfa191c3230152 0x17ca186c2dd061a) (w 0x3ac0f543298652 0x115c22f877883d7 0x69c141436d81f6 0xa0e0968b8303ea))) (q (q (w 0xe4e356835d0d5d 0x1aa21f6c91909c9 0xe6218fc1d3063e 0x191c18f85110a8a) (w 0xc84147833b0b86 0xb74165880906fe 0x1b041088231020e 0xff436683ff0026)) (q (w 0xfee15086c4863f 0x754161844707d9 0xf441e5866b0d06 0xbd4178864b0792) (w 0x41c34882eb05da 0x1a2c11382dd025e 0x1a4c118856507fa 0xf2e18f85450422)))) (q (q (q (w 0x8c407e83fd0d15 0xc7e18f83cb0d2a 0x2ae21e5c31d08d9 0x6140cf805115ae) (w 0xa620cfc31f07fe 0xf24220429987fe 0x42e0f1810b0606 0x2e3c22f8abb03b9)) (q (w 0xffc08583f30812 0xc7c17781210462 0xab4161869e8217 0x41c08583c907a2) (w 0x84418f80230462 0x8c11883988047 0x1b0c108831f00ce 0xffc19580b88047))) (q (q (w 0x5f437940b9863e 0x8840cf80b901fa 0x8c09182310026 0x1b0c18f821100ce) (w 0x8c41e982c08027 0xff40094023863e 0x12840898ac68027 0x8c407e810705ba)) (q (w 0xf6417887f28173 0xb743b7875d125e 0x9dc19e8353020e 0x1b4436d86e10217) (w 0x8c11883ff0172 0xa6405cc1230026 0xff4108831f00ce 0xffc3ab80da82fb))))) (q (q (q (q (w 0xf243ed89f305de 0xc7c118810705ba 0x1acc04982a081b7 0x67e1ff86c10dd6) (w 0x67c07e810b0db5 0xffc360823101b6 0x2e4108801302fa 0xff4108831f00ce)) (q (w 0x24c3b7893a8027 0x48a049c393067a 0x3f434a802301b6 0xc7c118868b00ce) (w 0x4e1fe82110026 0x2e52011c04d083d 0x10c009404d86ba 0x105c2be86068027))) (q (q (w 0x19e00988c28087 0x245c1e0811f0345 0x129c1f78083153a 0x36e009888c8173) (w 0xcba07ec0131131 0x159a085c2ed07ba 0xb24360417d8026 0x17241c082d0833f)) (q (w 0xa5a0d1c10b0ffe 0x141c23c81dd881e 0x5860b082a5093a 0x1caa0f1c0130491) (w 0x8463168381070a 0x6e41ba820704e9 0x88600982d907ae 0xb540c384010c65)))) (q (q (q (w 0x7fa118c013004a 0x164c22583750792 0x6e600981b883ff 0x4bc113821106dd) (w 0x7243d980508423 0x130c44d822300f2 0x147c137405188b2 0x88e00e830880f3)) (q (w 0x9261a3896f01f5 0x9d6009838f12f1 0x2514137831d055d 0x51c004813702f2) (w 0x102c0c082b70576 0x131417c8263086e 0xd62328034828f 0x1694064817b0105))) (q (q (w 0xc5c45440838d76 0xe740aa40c98026 0x55600982d90656 0xb64195839d0281) (w 0x443de41418026 0x11ec283838c8023 0xf241d283a7019e 0x9920bcc34f0c36)) (q (w 0x17e0b2822f00be 0xbcc22582770569 0x89a0c0c37906ee 0x44553426386f6) (w 0x30c08d83cc8023 0x10440638241048a 0xa743ba81b306be 0x25c14180a28187)))))) (q (q (q (q (q (w 0x2e0c0b1830f0086 0x16b4238812d04ee 0x10e19e8349053a 0x28442683c90761) (w 0xb6420d80e1035a 0xd9204bc013007e 0x1fb2051c227024e 0x125c15387d707ea)) (q (w 0x103c20d8aa70756 0x186c0b2803f05b2 0x10d2063c013069e 0x82208dc49907be) (w 0x1b02093c3d516b2 0xed20d6c29f007e 0x1d22120c66d100a 0x4c3a342458026))) (q (q (w 0xa0e00983c684ef 0x193a087c013021d 0x4c41a42978026 0xa9600988e28533) (w 0x296a156c0131291 0x4c2fe42af8026 0xade0098a22856b 0x295a126c0130499)) (q (w 0x4c55642c38026 0x266009809885a3 0xf9216ac0131611 0x4c4e642ef8026) (w 0x9e6009827885e3 0x18c2012c0130049 0x4c04442f38026 0xc26009843c8113)))) (q (q (q (w 0xea18ec013117d 0x4c22a403b8026 0xa6e009829a863f 0x6aa038c01300e1) (w 0x4c11541ab8026 0x7ee00981fa8457 0x1862163c013058d 0x4c4b4432f8026)) (q (w 0xba600982e8868f 0x34a1a1c0130685 0x4c02d40d38026 0xd7600983ba80b7) (w 0x10a2009c0130645 0xeb412080c507be 0x117c03c853e818b 0x5840d3835e80f3))) (q (q (w 0x1f6c1084161848e 0x151423886c50d92 0xccc21c82118d9a 0xdd418c896c8483) (w 0xbac20e83671266 0x111c4ef874f0332 0x1ef42158271077a 0x1b14096833d0692)) (q (w 0x20c20782410d9a 0xbac19242118422 0x111c3ea874f0792 0xdec190837f0a0e) (w 0xc660888a5c8483 0x10b4132844d1685 0x6a42be827b001a 0x16b40f781f300d2))))) (q (q (q (q (w 0x4b419e8349053a 0x6c42be400d82c6 0x91c132822900ae 0x58c006820b02ba) (w 0xa742f985870346 0x1ad436286cf025e 0x175c18a400d8422 0x3600686cc80d3)) (q (w 0xb420aec1f103dd 0x68e2a0853f093e 0x6a612481410039 0x25410381a30d81) (w 0x112c0f781f506ea 0x1f6c0d9812d044e 0x17cc35a86c50d92 0x175414e85ad025e))) (q (q (w 0x25619e87b10096 0x10e35a80430d89 0x3404a81a90d82 0x33c22389c8812b) (w 0x9f41388303085a 0x16b40fa808d017e 0x33e19e8349053a 0x1b02009c0130011)) (q (w 0xdd40c08207019e 0x4b411381bd14aa 0x1b1436486cf0fb6 0x16b409785f30366) (w 0x1ad402585d5053a 0x3604a800d08e2 0x1b2402181ff0d81 0x3609785f3001a)))) (q (q (q (w 0x1b3c3ed81bd0d85 0x3604a800d0087 0x25bc18280c904dd 0x3260b881f6812b) (w 0x1a1a006c0db0019 0x98c36440cf8222 0x28417341818d9a 0x60c1c489330d0e)) (q (w 0x10320c1c6c90226 0x68e34c86c30fb6 0x5720dec0d905e1 0x57614e83210b5a) (w 0x1e64b980790a81 0xa0a006c0fd0019 0x63c27a80c10606 0x63e19e87b10366))) (q (q (w 0x1b0a0f6c26b03d9 0xa9c23a8473031e 0xa2c09d86fb002a 0x1754097862d0522) (w 0xaaa00ac6c90096 0x5e407883e10936 0x164c2258015066e 0x186c09785f30fb6)) (q (w 0x5943648545069e 0x1b1c1af823f0822 0x5635a81b3001a 0x4bc316811305fd) (w 0x6cc14e85870166 0x1ad436380150d9e 0xce42874015801a 0x1b02078c24b020e)))))))) (q (q (q (q (q (q (q (w 0x25c0d1413b8302 0x1ad400a81e90306 0x1b34006804b0eb6 0x67447b40978276) (w 0x1b243ed80a282f3 0x63e00a80970307 0x1a1c02187db0359 0x195408d86990222)) (q (w 0x7a420d812f0be6 0x1b1c36486b5002a 0x6760c786cf001a 0x2cfc36182870379) (w 0xa9c32280f1079e 0x11ec30285c10d32 0x186c20a811b0486 0xd3c5a586550b0e))) (q (q (w 0x59424c812f053a 0x1ad400a819d0842 0x1b1c36480970a56 0x560c786cf001a) (w 0x16b410780c30219 0x1ad40d986cd053a 0x1b1204bc00d0d8e 0x494096837f1692)) (q (w 0x20243438a550712 0x1ad40f482fb012e 0x5414e85ad0d9a 0x8d43614097801a) (w 0x1ad400a81e9018e 0x30e04b800d0d8e 0x17e02f81150ce1 0x114c0a281190a21)))) (q (q (q (w 0x15e40ea86450c26 0xf6c02f87ff04ce 0xdec1e281870596 0x44434c80c30d82) (w 0x1b3435a85450992 0x4bc325804b0eb6 0x54363829d0eea 0x57202fc097001a)) (q (w 0x30e20d86c5025a 0x6c4017800f0af9 0xb8c39e81910b92 0xb2c147833b06be) (w 0xd9c083823f0332 0x30c261815f061a 0x1a1c1c485b906fe 0x7a404b805f1012))) (q (q (w 0x192c35a81650d9a 0x1b1c14e8775025e 0x52007c00d002a 0x69c0ee402f80ce) (w 0x8fc24b835f154e 0x55a02fc55b0aae 0x1b40a4807912de 0x2ec2d482890966)) (q (w 0x1b622c84c3087e 0x4203cc1550659 0x1b1440b8165025a 0xd3c30d83490d8e) (w 0x15140068011867a 0x134c1f940978d6a 0x7640eb817d07e2 0x106c04b83d5024e))))) (q (q (q (q (w 0x3c00a800d03d2 0x1b1c1e9805e812f 0xdd402fc34f0c36 0x1b417d832b08ae) (w 0x7a435a809708b2 0x3e0078015001a 0x441af8547154d 0x186c363809b102e)) (q (w 0x3435a81b3069e 0x260402b81428023 0x584360830f02c6 0x195420d81e9007e) (w 0xcf41a485ad025e 0x1dd4117834f0c36 0xa742c38243025a 0x1b1c0b282650d9e))) (q (q (w 0x3400786c50d6a 0x394361400f8022 0x3435a86c7001e 0xc4c03786aa801b) (w 0xbc006400f86b2 0x4613681ec801b 0x235a00ac00d0d51 0xbe056805b0226)) (q (w 0x1b3426880890ce2 0x3ea01fc6c90d8a 0xa3202bca150ee2 0x6a2037c1c5064e) (w 0x117c13a40898546 0xfdc122839a812f 0x89c1ba80bf04fa 0x219204dc0150162)))) (q (q (q (w 0x17ba05dc0ed0e62 0x2fe3bc82b70dce 0x80c014811102e1 0x1a1c10d809f03ca) (w 0x6041b2837506fa 0x1b0400a87db044e 0xaf2014c6c90136 0xfa042c085171e)) (q (w 0x1b3409782210c5a 0xa400a80b10d8a 0x81413f8592807f 0xa5c1ba80c105ee) (w 0xf5c20286cf15e2 0x2c41d0814105b2 0x224021409b8d6a 0x26c36180e50d8e))) (q (q (w 0xfc01480150d6a 0x226263817c807f 0x1ad43ed82950d99 0x5c204dc03f0d82) (w 0x28c1b2837d019e 0xa435a87db08ba 0xfe04d803f0d82 0xb6420282a50ed5)) (q (w 0x24cc0a8409b8162 0x28e11a81131672 0x264c363809b0d86 0x3435a86a90fb6) (w 0x67c04dc029007e 0x16408740c78fb6 0x84a067c0090ed6 0x4dc02d82050182)))))) (q (q (q (q (q (w 0x161c0bc8671019e 0xdd42c985ff0eea 0x51c363806f06da 0x1bc05d86ce80df) (w 0xa40a386c704ba 0x3435486b5007e 0x1ad2037c0c70fb6 0x3f436340a38146)) (q (w 0x28e3ed803f0146 0x1d3402483b7008d 0x25ec0fc8123051a 0x2aec22f87670252) (w 0xcac1b682ef13ca 0x19c4089805901da 0xa7c2ff877502f2 0x27c004876b0d0e))) (q (q (w 0x1bc36380ad014e 0x31c05186c3028e 0x3435a86a90fb6 0x26c360803f0052) (w 0xa602a8780801b 0xeca006c00d0d91 0xa6c1f183090042 0x49404540218162)) (q (w 0x19e417a83c4807f 0x5c408340478dde 0x21dc02d83bf05e6 0x9400180ad0226) (w 0x1b34199800d0106 0x247c1cd827c8093 0x8c1d686c106ea 0x12449b809f0222)))) (q (q (q (w 0x54199800d0106 0x2b41dc810e8047 0x36406986cd004a 0x1d6c0248023018a) (w 0xccc00680830096 0x6dc2df4023802a 0x40b482cf07b6 0x1a6436384770ffe)) (q (w 0x1d6c35a8687102e 0x3041a9861f0096 0x2c056811300b6 0x2e08a86cd004a) (w 0x24cc363803f0799 0xa743ba80250d6a 0x8c36680150016 0x5401781e28017))) (q (q (w 0xf1402689e08047 0x1b0401186cd06f6 0x19c00a800b0042 0x21dc363400b801a) (w 0x49414b83bf079a 0xee41d980030e86 0x1ad400680b1075e 0xaa433840238666)) (q (w 0x21ac346403f8d0e 0x53c02540498cd6 0x1fc43e7851a809b 0xdc09181850d4a) (w 0xd1c09a810f0f6a 0xebc1d980d508b2 0x3408980b10012 0x874084403781a6))))) (q (q (q (q (w 0xbd414f804880ab 0x17cc089805500a6 0x1b041a9875d025e 0xdc06983af011a) (w 0x2c006811100ce 0x17cc01f400b802a 0x364010812f0d82 0x44c1dc810f0222)) (q (w 0x34c005838b015a 0x204367400b802a 0x1ad434c86c30196 0x20c45380210d82) (w 0x12c2f68333001a 0xecc17083a88043 0x8e058829b0046 0xde1418879058d))) (q (q (w 0x8e4092808b0ed6 0x52c1538023077a 0x1dd412e86c70682 0x841a9861f053a) (w 0x3403380150016 0x8605884048017 0x4bc2f98113007d 0x44400580210d82)) (q (w 0x24b2011c01501b2 0x2a1c1a1826901b6 0x2c41eb82d90372 0xfe0058015001a) (w 0xf6c03580290239 0x66c1ab82ed054e 0x1ffc118837b030e 0x1a6436283bd0592)))) (q (q (q (w 0x4bc2f986c10d9a 0x8c01f804b0bc2 0x100a011c00b002a 0xbd40e783670632) (w 0x1b34012802f0ce2 0x3403380150046 0x19c401081da8047 0x19c362811301b2)) (q (w 0x8600a800d0016 0x2c416c825f0371 0x24641ba80348053 0xcac079805f0ef2) (w 0x25b4010840b0d6a 0xa43608abf0ce2 0x1b1406d83530eba 0x229433e83cb00ce))) (q (q (w 0x34011800b002a 0xddc0e989d4805f 0x964085833106f2 0x1b3c0b882e50166) (w 0x1d740108699005e 0xd4c2f986550b0e 0x36c295812f053a 0x229433e80290d82)) (q (w 0x8c00a800d00ce 0x19c072400b8016 0x1ad4363800b0d86 0x822005c00d01b6) (w 0x6ec005400d80ae 0x86128800a802b 0x2a011c24f0015 0x5bc005402982da))))))) (q (q (q (q (q (q (w 0xd6075800a805f 0x2a01fc0e70015 0x35c005404981c6 0x15606f800a80a7) (w 0x2a02fc23b0015 0x8f4005406b84ae 0x2060e1800a80df 0x2a041c16b0015)) (q (w 0x94c005408b84aa 0x28e3c7800a8137 0x2a053c34d0015 0x25f400540b39176) (w 0x31615a800a8177 0x2a063c9470015 0x282c00540998132 0x33e16a800a8197))) (q (q (w 0x2a06acab50015 0x9e400540d7838e 0x37e18e800a81b3 0x2a071c6d70015) (w 0x22e400540e584e6 0x3ae4c5800a81cf 0x2a076c34b0015 0x83400540dd81ba)) (q (w 0x23e047800a81e3 0x2a079c2370015 0x6fc005407d80fa 0x4260d5800a81f7) (w 0x2a086c1730015 0x79c0054119831a 0x476116800a8237 0x2a093c1fd0015)))) (q (q (q (w 0x9c005412982b2 0x1de03b800a804f 0x2a0a0c4670015 0x214c005414383a2) (w 0x346068800a828b 0x2a074c0e90015 0xb4c005401f803e 0x5261ca800a828f)) (q (w 0x2a03dc07b0015 0x21c005414f8466 0x546221800a810f 0x2a0aac4ab0015) (w 0x5c00540418082 0x55e4c7800a802f 0x2a095c12b0015 0xba400541599462))) (q (q (w 0x57e183800a82bb 0x2a098c1310015 0xfac0f0400b83d6 0x112a0b0c06b14ce) (w 0x270c03f41638806 0x6d42be407f84fa 0x11e02386d482cb 0x32a0b4c689020d)) (q (w 0xdf404940cb82c2 0x58606081768127 0x8e011809b0245 0x64a04dc14b0d8d) (w 0xd820a5c3530722 0xbc203416b86b6 0x62425f416d8576 0xd4017816d00be))))) (q (q (q (q (w 0x4d4094416f8616 0x33420341358432 0x4ac01480bb095e 0x5b42aa805e8177) (w 0xd6017830b006a 0xdca014c0290261 0x2ac05980eb0876 0x4dc140844480bf)) (q (w 0x86010813e8157 0x271409e811f08c5 0x1ac05c40cd8252 0x5744b780128173) (w 0x11407840138d82 0x5743bc81410012 0x58a075c03f0212 0x16a08fc04b0eb6))) (q (q (w 0x47c364413d815e 0xbec04b80eb023f 0xa0405140eb81fa 0x406080805507c6) (w 0x22075c0eb0d81 0xfc074831f02ba 0x2414083e281d3 0x15dc07486c100be)) (q (w 0x5f407e813500fa 0xd400940eb81d6 0x1b22009c03f0532 0x43c09fc04f05ce) (w 0x4f4004415d8152 0xc420b6c11902ba 0x2bc03f8375044e 0x5c6025875b0146)))) (q (q (q (w 0x5f4263801302da 0x4e08980eb0d82 0x4ac29b808b138d 0x3540af808f00fe) (w 0xa6c0588a890e86 0x4c0be84c70d82 0x9ba009c11301d6 0x443bc800901be)) (q (w 0xbec04b811f0212 0x31a008c6c101fa 0x1fe0018005039a 0x4607e80210022) (w 0x1572047c03f0201 0x1cc07f88c505be 0x50c0358915039a 0x1b0404b808f0022))) (q (q (w 0x4607e802105f6 0x3cc00482fd022d 0x1ce09a807d01fa 0x2ac156846f0e29) (w 0x1f4360805f0012 0x3f40be8011026a 0x17e0ae81408023 0x3ec02f803f02e1)) (q (w 0x2ce4360828502b6 0xbc07a800880bf 0x1d0c08b80fb0196 0x5f42638071014a) (w 0xbc0298116805f 0x4402f86c1014a 0x2d408740118026 0x24009c11500b2)))))) (q (q (q (q (q (w 0x1b240848162805f 0x44c025875b005e 0xfc0bb402f80fe 0xd44017805f8182) (w 0x56c499814a805f 0x43a038cb390282 0x1403fc05d146a 0x23e0388007018e)) (q (w 0x16a017c02f00be 0x3cc0638009004e 0x1f407e80e902c2 0x13c0a54097826a) (w 0x3ec013815b021e 0x1f407e8073018e 0x25c59c805f026a 0x4407e8021005e))) (q (q (w 0x1f6c1be8334805f 0xd441de86870122 0xbc008811500bf 0x25e0b186c880e7) (w 0x240a18099022d 0xa12052c07f00ba 0x14055c14102b6 0xbc0478119014a)) (q (w 0x121a047c0731672 0x2b7c047803f00a6 0x122c037407380e6 0xd601a803702ae) (w 0x28a01bc4c7023e 0x23e024803f0176 0x25a01bc0e3006d 0x1d6c01b811b00d6)))) (q (q (q (w 0xd626380350096 0x23c01a80290255 0xbc039817d098e 0xdc2008c01106a2) (w 0x43c1b9804f04e2 0x2405481090166 0x192014c04b0baa 0xcfc230802b034a)) (q (w 0x7ec1b1831705ae 0xe402180c50bde 0x1c0a080450106 0xa402c810f022a) (w 0x3f409e81130022 0x62c36740298d82 0x2408480428057 0xd4400980fd0022))) (q (q (w 0x4840ba402f8052 0xd60738141039a 0x3f4009802f000a 0x39a014c02906a2) (w 0x1c038402f80fe 0xde07e8029005e 0xa401b800500e1 0xde02f86c08053)) (q (w 0xda02fc11502ba 0x17c0048115027a 0xa404480290232 0x1bc003807e806f) (w 0xa4142815b0282 0x2aa02fc0371672 0xdc02f80051672 0x2c1c36440298052))))) (q (q (q (q (w 0xfc02984a10096 0xa60088029006f 0x17e058813f0e85 0x1bc02282c70085) (w 0x1ae02c810f004e 0x1b3c17f816f0d8d 0x1ac097862d0086 0xa4008800900be)) (q (w 0x34c015869880bf 0x5c364402b8d92 0x17c035c0ad021e 0xdc01480110056) (w 0x1d6c1d840118022 0x43c02583c90142 0x11401e82c701e2 0xa600880090282))) (q (q (w 0x25c3668319044d 0xae025875b0d92 0x602014c0110052 0x17404c40378022) (w 0xb9a02fc007022a 0x1b04054810f009e 0xa601486c9006e 0x20240d783290e15)) (q (w 0x2bc04e86c10d12 0x1b3400b810f011a 0x1436486a90fb6 0x47a00bc0110052) (w 0x5c014c03f00a6 0x44043813a802f 0x140354011802e 0x4601480170022)))) (q (q (q (w 0x1940d084db0205 0x32c1f48094802f 0x5a014c9390986 0x54c014811712da) (w 0x24e41b183170142 0xb1c14180f1021e 0x240228039007a 0xa4a00bc0110282)) (q (w 0x59407b403780da 0x1ef434381f504f6 0xd243628817025a 0x1b0c14e833d0b5a) (w 0x28401681190d52 0xbec01b8309011a 0x5c00880090232 0xbec0288488805b))) (q (q (w 0xb400481190026 0x2ca009c011002e 0x18c0e481c101b6 0x2a4087805d00c2) (w 0x36c0844017800e 0x1a3a016c0110026 0x24c342868d0846 0xbec01b86c10073)) (q (w 0x17c00b802d01b6 0x4e2009c0110026 0xf0c37440178986 0x16b404681070a92) (w 0x2844048017053a 0x43c17d83690792 0x464163828301e2 0x5040048045007a))))))))) (q (q (q (q (q (q (w 0x46400440178022 0xde0338010805b 0x128436680010d0d 0x12c3ad81050226) (w 0x5040ad809a8003 0x5c1a7861b005a 0xc6a00bc0370026 0x47449b83f9068a)) (q (w 0xaba000cb5b0002 0xccc05480010166 0x44c031806100ce 0x43c02f800700ba) (w 0x24411540018152 0x4400086890d82 0xb600b805f0026 0x41c12080b90905))) (q (q (w 0x1b04404802d01de 0x4c00880010d12 0xaca016c01700be 0xbac1e4814901f2) (w 0x41c07780e7005e 0x1c016810905ba 0x4400086890d82 0x1e00b805f0026)) (q (w 0x1c06d81090071 0x4c00880010d82 0x42000c01700be 0xc01a800781b6) (w 0x5a2000c001000a 0x4e08981150942 0x139a00bc1df0209 0xae42aa82770586)))) (q (q (q (w 0x2c43a1825b017e 0x8ac36c402d80ce 0x9c3448025804a 0x43c0aa808d013e) (w 0x22c01680d90076 0x42400480410016 0x2f44f3400b80ce 0xc7c087832f022e)) (q (w 0x2c00180ad00b6 0x42400080110196 0x19c012400b800e 0x23404f80270d12) (w 0x364022810f02aa 0x424043831f058e 0x8c5bc80dc804b 0x8e093812b0052))) (q (q (w 0x202c16182b90979 0x9a4380839f044a 0x2f408b80750046 0xcbc18b801513ce) (w 0xb1418f80e7021e 0x9400180ad00b6 0x400881090016 0x2c4184400b800e)) (q (w 0x1b540b586d2802b 0x2340ac804d02b6 0x3ec1804023824a 0x8c0878059007a) (w 0x22dc10c83750252 0x78c033807d0a8a 0x19c0798009002a 0x4c40bd81ca802b))))) (q (q (q (q (w 0x8e09581290116 0x19dc33a88910ce5 0xcf43d8804705ea 0x175405b82eb0046) (w 0x6c00c83e30096 0x39c08781a7009e 0x5400180ad00b6 0x2001c0f300ce)) (q (w 0x130c1664015810e 0x48c041806e8033 0x59a011c0270aee 0x1ec40118823034e) (w 0x33410a8219067a 0x2c00182fb0032 0x540088001000e 0x1d6c00b86c08047))) (q (q (w 0x5401180130096 0x4003800b0006 0x640bf40138022 0x130c531401585f6) (w 0x1b4c25080328033 0x5c02381110da2 0x64025875b020a 0x13c00d83e3002a)) (q (w 0x14056805b021e 0xbec00580030026 0x60088001000e 0x17b436181950d8d) (w 0x14c06080070096 0x1b22000c001007e 0x1aa436286710562 0xcac04240038d82)))) (q (q (q (w 0x1014067864c800f 0x6a4021803f05b2 0x2e00080db1326 0xd72008c0010305) (w 0x10c01f83650792 0x4600080110fb6 0x65c20281a706a9 0xe1c0074013807e)) (q (w 0x1b0c1cc83cf0706 0x1d6c2d6810b0026 0x4b4025829d0bda 0x19c367841b0d8a) (w 0x2c363801100f2 0xafa005c3510002 0x1b22007c0db01fa 0x1a1c3668389044e))) (q (q (w 0x5403380c2802b 0x20243668389001e 0x1aa434380010016 0x1a1c1be82dc8017) (w 0x1f6c03383fa802b 0x1b041be8091002a 0x10a005c6870016 0x7408b89a50582)) (q (w 0x93401f853912de 0x34400f812b01ca 0x21c05380770402 0x2c040814f0162) (w 0x15dc0a340158002 0x3b40a880fd139e 0x1da00bc0010102 0x66000803f0aee)))))) (q (q (q (q (q (w 0x20407680170086 0x55200bc0010016 0x35c4e780570e9a 0xcac0108007051a) (w 0x3c2003c0010102 0x8fc0228ad90792 0x2040aa81450032 0x26b4219401b8002)) (q (w 0x1b0c20783cf10aa 0x1c367801b00f6 0x436480170d8e 0x54360837d0016) (w 0xfc03b40078d0e 0x106c150807b011a 0x1c06d80670d8a 0x400a86c106fa))) (q (q (w 0x3a003c00b0d0e 0x2040588201040e 0x3e00380010016 0x89415f810d0731) (w 0x29c1008133040e 0x1ec17c857703c6 0x2040768019001e 0x1b341c480010016)) (q (w 0x1d12007c687000e 0x14099858b029a 0x2c404380a70402 0x1a2002c081029e) (w 0xf441ed8781077a 0x41c3ff806705da 0x44c34c8181078a 0xed42f0875b0ce2)))) (q (q (q (w 0x3c00286c10096 0x1a1c00386cd0712 0x982002c0010016 0xaf2003c6c90892) (w 0xcac4b9821f07ce 0x14000802106da 0xe5c23284568017 0x1400082090746)) (q (w 0x405080e0801f 0x25cc22b4015800a 0x341f8843105b6 0x48c11182c10116) (w 0x5f4010821f01ae 0x4002800b0656 0x18b408a82fe8017 0x1436386cf025e))) (q (q (w 0x4ea005c0fd0016 0xaa00ac00b002a 0x2e03380150016 0x1a00ac1150009) (w 0x1aa436286cd025a 0x5e0888004800f 0x1e00a800b000d 0x2c00a80110005)) (q (w 0x3c0064003800e 0x36c00140078002 0xcac06b8006801b 0x7da003c00100f2) (w 0x1c064400f8942 0x2c001800d0836 0xe0028111002a 0x7dc09680130805))))) (q (q (w 0x169c00a86a90d8a 0x4006841b067a 0x6ba003c0170016 0x1b3417a8abf0f2a) (w 0x1c36086c50ce2 0xe0058003002a 0x1ec20d8151001d 0x45409b80bd06d6)) (q (w 0x85c0048123003e 0x12401f805300aa 0x29c03b82010062 0x40018081013e) (w 0xa 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h39 h48 h55 h59 h61 h79 h80 h87 h95 h96 h112 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u23 := (R (R (R Z4019 u32 32) u87 87) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1390 u95 95) u123 123),(R u48 Z2446 48),Z3769⟩,⟨(R u65 Z452 65),Z1792,Z2729,Z3917⟩,⟨(R u80 (R u79 Z751 79) 80),(R (R Z2059 u103 103) u112 112),(R (R Z2961 u123 123) u125 125),(R u80 (R u79 Z751 79) 80)⟩,⟨(R u82 Z1109 82),(R u48 Z2235 48),Z3333,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1441 u96 96),Z2594,Z3808⟩,⟨(R u79 Z545 79),(R u98 Z1840 98),Z2768,Z3957⟩,⟨(R u82 Z910 82),Z2102,Z3004,(R u82 Z910 82)⟩,⟨Z1227,Z2276,Z3560,Z1227⟩⟩,⟨⟨(R u65 Z237 65),Z1506,(R Z2644 u123 123),Z3840⟩,⟨Z618,(R (R Z1901 u97 97) u103 103),(R u127 Z2834 127),(R (R Z4068 u32 32) u96 96)⟩,⟨(R u18 Z974 18),(R u98 Z2151 98),(R (R Z3122 u123 123) u128 128),(R u18 Z974 18)⟩,⟨Z1273,(R Z2323 u125 125),Z3633,Z1273⟩⟩,⟨⟨(R u80 Z387 80),(R u63 Z1566 63),Z2682,Z3882⟩,⟨(R u79 Z657 79),(R u39 Z1971 39),(R Z2907 u128 128),Z4132⟩,⟨Z1032,Z2198,(R u63 Z3236 63),Z1032⟩,⟨(R u82 Z1328 82),Z2354,Z3722,(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1397,(R u48 (R (R Z2459 u16 16) u47 47) 48),Z3784⟩,⟨(R Z510 u66 66),(R u34 Z1800 34),Z2739,Z3929⟩,⟨(R u80 (R u79 Z757 79) 80),Z2074,Z2966,(R u80 (R u79 Z757 79) 80)⟩,⟨(R u82 Z1120 82),(R u48 Z2242 48),Z3341,(R u82 Z1120 82)⟩⟩,⟨⟨(R Z190 u66 66),(R Z1469 u61 61),(R (R Z2615 u55 55) u59 59),Z3817⟩,⟨(R u79 Z551 79),(R u39 Z1854 39),Z2782,(R (R Z4035 u32 32) u96 96)⟩,⟨(R u23 Z924 23),(R Z2111 u97 97),(R Z3017 u114 114),(R u23 Z924 23)⟩,⟨Z1236,(R (R Z2297 u47 47) u61 61),Z3577,Z1236⟩⟩,⟨⟨Z276,Z1510,Z2652,Z3854⟩,⟨Z627,(R u34 Z1911 34),Z2859,(R (R Z4075 u32 32) u96 96)⟩,⟨(R u82 Z998 82),(R u98 Z2158 98),(R Z3198 u61 61),(R u82 Z998 82)⟩,⟨(R Z1282 u81 81),Z2329,Z3641,(R Z1282 u81 81)⟩⟩,⟨⟨(R u1 Z420 1),(R u98 Z1735 98),Z2693,Z3886⟩,⟨Z663,(R (R (R u39 Z1984 39) u47 47) u55 55),Z2912,Z4156⟩,⟨Z1043,Z2211,(R u63 Z3265 63),Z1043⟩,⟨Z1341,Z2364,Z3737,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1404,Z2499,Z3791⟩,⟨Z521,(R u34 Z1813 34),(R Z2750 u125 125),Z3936⟩,⟨(R u80 (R u79 Z804 79) 80),Z2083,(R Z2990 u50 50),(R u80 (R u79 Z804 79) 80)⟩,⟨(R (R u23 Z1151 23) u55 55),Z2258,Z3496,(R (R u23 Z1151 23) u55 55)⟩⟩,⟨⟨(R u1 Z207 1),Z1478,Z2621,Z3829⟩,⟨(R u79 Z557 79),(R u39 Z1868 39),Z2789,Z4048⟩,⟨Z937,(R Z2116 u97 97),(R Z3096 u59 59),Z937⟩,⟨Z1247,Z2303,Z3591,Z1247⟩⟩,⟨⟨(R u39 Z307 39),Z1533,Z2665,Z3866⟩,⟨(R Z639 u15 15),(R u98 Z1932 98),(R Z2884 u55 55),Z4114⟩,⟨(R u82 Z1009 82),Z2170,Z3220,(R u82 Z1009 82)⟩,⟨Z1288,(R u48 Z2333 48),Z3683,Z1288⟩⟩,⟨⟨(R u1 Z426 1),Z1746,Z2700,(R (R Z3903 u32 32) u96 96)⟩,⟨Z681,(R u48 (R u39 Z2016 39) 48),(R (R Z2934 u59 59) u61 61),Z4163⟩,⟨(R (R Z1070 u81 81) u87 87),(R Z2221 u123 123),(R u63 (R u48 Z3270 48) 63),(R (R Z1070 u81 81) u87 87)⟩,⟨(R Z1364 u59 59),(R Z2376 u112 112),Z3756,(R Z1364 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1429,Z2525,Z3801⟩,⟨(R u79 Z539 79),(R u98 Z1829 98),Z2755,(R (R Z3946 u32 32) u96 96)⟩,⟨(R u18 Z891 18),Z2093,Z2995,(R u18 Z891 18)⟩,⟨Z1182,(R Z2271 u112 112),Z3540,Z1182⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1496 u95 95) u125 125),Z2633,Z3833⟩,⟨(R u80 Z598 80),Z1887,Z2799,Z4059⟩,⟨(R (R Z964 u81 81) u87 87),(R u34 Z2131 34),Z3117,(R (R Z964 u81 81) u87 87)⟩,⟨(R Z1256 u17 17),Z2309,Z3596,(R Z1256 u17 17)⟩⟩,⟨⟨(R u79 Z328 79),Z1545,Z2678,Z3875⟩,⟨(R u79 Z648 79),(R u98 Z1943 98),Z2891,Z4122⟩,⟨Z1021,(R (R Z2193 u47 47) u59 59),(R (R Z3225 u125 125) u128 128),Z1021⟩,⟨(R u82 Z1319 82),(R u48 Z2341 48),Z3716,(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z446 65),(R u39 Z1764 39),(R (R Z2722 u55 55) u61 61),Z3913⟩,⟨(R u80 Z711 80),(R u48 Z2028 48),Z2948,(R u80 Z711 80)⟩,⟨(R u18 Z1089 18),(R u48 Z2228 48),Z3321,(R u18 Z1089 18)⟩,⟨Z1370,(R Z2381 u112 112),Z3761,Z1370⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1392 u95 95) u123 123),(R u48 (R Z2456 u47 47) 48),Z3771⟩,⟨Z455,(R (R Z1794 u97 97) u103 103),Z2730,Z3918⟩,⟨(R u80 (R u79 Z752 79) 80),Z2064,(R Z2962 u123 123),(R u80 (R u79 Z752 79) 80)⟩,⟨(R u82 Z1113 82),(R u48 Z2236 48),Z3335,(R u82 Z1113 82)⟩⟩,⟨⟨Z139,(R Z1442 u96 96),Z2597,Z3809⟩,⟨Z546,(R u98 Z1841 98),(R Z2778 u50 50),Z3959⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2103,(R Z3013 u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1229 u87 87) u96 96),Z2281,Z3572,(R (R Z1229 u87 87) u96 96)⟩⟩,⟨⟨(R u65 Z238 65),Z1507,(R Z2645 u123 123),Z3841⟩,⟨Z624,Z1905,(R u127 Z2837 127),(R (R Z4069 u32 32) u96 96)⟩,⟨(R u18 Z983 18),(R u98 Z2152 98),(R Z3123 u128 128),(R u18 Z983 18)⟩,⟨Z1274,(R Z2325 u125 125),Z3635,Z1274⟩⟩,⟨⟨(R u80 Z388 80),(R u63 (R u23 Z1568 23) 63),Z2683,Z3883⟩,⟨(R u79 Z658 79),(R (R (R u39 Z1979 39) u47 47) u55 55),(R Z2909 u128 128),Z4153⟩,⟨(R u23 Z1037 23),Z2200,(R u63 (R (R (R (R Z3247 u47 47) u55 55) u59 59) u61 61) 63),(R u23 Z1037 23)⟩,⟨(R u82 Z1329 82),Z2361,Z3724,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨Z88,Z1398,(R u48 (R (R Z2460 u16 16) u47 47) 48),Z3786⟩,⟨(R Z511 u66 66),(R u34 Z1801 34),Z2742,Z3930⟩,⟨(R u80 (R u79 Z759 79) 80),Z2076,Z2968,(R u80 (R u79 Z759 79) 80)⟩,⟨Z1126,Z2252,Z3445,Z1126⟩⟩,⟨⟨(R Z191 u66 66),(R Z1470 u61 61),(R (R Z2616 u55 55) u59 59),Z3823⟩,⟨Z554,(R u39 Z1855 39),Z2783,Z4039⟩,⟨(R u23 Z934 23),(R Z2112 u97 97),Z3071,(R u23 Z934 23)⟩,⟨Z1239,(R (R Z2299 u47 47) u61 61),Z3578,Z1239⟩⟩,⟨⟨Z281,Z1519,Z2653,Z3858⟩,⟨Z628,(R u34 Z1916 34),Z2872,(R (R Z4076 u32 32) u96 96)⟩,⟨(R u82 Z999 82),(R u98 Z2160 98),(R Z3199 u61 61),(R u82 Z999 82)⟩,⟨(R Z1283 u81 81),(R u48 Z2330 48),Z3661,(R Z1283 u81 81)⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z1736 98),(R Z2696 u114 114),Z3895⟩,⟨Z664,Z2011,Z2922,Z4157⟩,⟨Z1057,(R Z2217 u123 123),(R u63 Z3266 63),Z1057⟩,⟨Z1342,Z2365,Z3738,Z1342⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1423,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3794⟩,⟨Z522,(R u98 Z1826 98),(R Z2751 u125 125),Z3938⟩,⟨(R u80 (R u79 Z805 79) 80),(R Z2088 u33 33),(R Z2991 u50 50),(R u80 (R u79 Z805 79) 80)⟩,⟨(R (R u23 Z1153 23) u55 55),Z2259,Z3536,(R (R u23 Z1153 23) u55 55)⟩⟩,⟨⟨(R u1 Z211 1),Z1479,Z2623,Z3830⟩,⟨Z558,Z1872,Z2793,Z4049⟩,⟨Z951,Z2117,Z3111,Z951⟩,⟨Z1248,Z2304,Z3593,Z1248⟩⟩,⟨⟨(R u39 (R u23 Z310 23) 39),Z1534,(R Z2670 u50 50),Z3868⟩,⟨(R u79 Z645 79),(R u98 Z1936 98),Z2886,Z4118⟩,⟨(R u82 Z1010 82),Z2172,Z3222,(R u82 Z1010 82)⟩,⟨(R u18 Z1297 18),Z2336,Z3684,(R u18 Z1297 18)⟩⟩,⟨⟨(R u65 Z440 65),(R u39 Z1751 39),Z2706,Z3907⟩,⟨(R Z694 u16 16),(R u48 (R u39 Z2019 39) 48),(R (R Z2935 u59 59) u61 61),Z4164⟩,⟨(R (R Z1071 u81 81) u87 87),(R Z2222 u123 123),(R u63 (R u48 Z3272 48) 63),(R (R Z1071 u81 81) u87 87)⟩,⟨(R Z1366 u59 59),(R Z2377 u112 112),Z3758,(R Z1366 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1430,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3803⟩,⟨Z541,(R u98 Z1836 98),Z2756,Z3950⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2094,Z2997,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u23 Z1186 23),(R Z2272 u112 112),Z3542,(R u23 Z1186 23)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1497 u95 95) u125 125),Z2639,Z3835⟩,⟨Z600,Z1898,(R Z2802 u114 114),Z4060⟩,⟨(R (R Z965 u81 81) u87 87),(R u34 Z2134 34),(R (R Z3118 u123 123) u128 128),(R (R Z965 u81 81) u87 87)⟩,⟨Z1262,Z2311,Z3613,Z1262⟩⟩,⟨⟨(R u79 Z331 79),Z1546,Z2679,Z3876⟩,⟨Z652,(R u98 Z1948 98),Z2892,Z4127⟩,⟨Z1023,(R (R Z2195 u47 47) u59 59),(R (R Z3226 u125 125) u128 128),Z1023⟩,⟨(R u82 Z1322 82),(R u48 Z2342 48),Z3718,(R u82 Z1322 82)⟩⟩,⟨⟨(R u65 Z447 65),(R u39 Z1765 39),(R (R Z2724 u55 55) u61 61),Z3914⟩,⟨(R u80 Z713 80),(R u48 Z2031 48),Z2958,(R u80 Z713 80)⟩,⟨(R u82 Z1103 82),(R u48 Z2229 48),Z3325,(R u82 Z1103 82)⟩,⟨Z1375,(R u127 Z2420 127),Z3762,Z1375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1393 u95 95) u123 123),(R u48 (R (R Z2457 u16 16) u47 47) 48),Z3773⟩,⟨Z460,(R (R Z1795 u97 97) u103 103),Z2733,Z3923⟩,⟨(R u80 (R u79 Z754 79) 80),Z2065,(R (R Z2964 u123 123) u125 125),(R u80 (R u79 Z754 79) 80)⟩,⟨(R u82 Z1115 82),(R u48 Z2240 48),Z3337,(R u82 Z1115 82)⟩⟩,⟨⟨Z186,(R Z1446 u96 96),Z2604,Z3810⟩,⟨Z548,Z1850,(R Z2779 u50 50),Z3960⟩,⟨Z917,Z2106,(R Z3015 u114 114),Z917⟩,⟨(R (R Z1230 u87 87) u96 96),Z2283,Z3574,(R (R Z1230 u87 87) u96 96)⟩⟩,⟨⟨(R u65 Z239 65),Z1508,(R Z2646 u123 123),Z3847⟩,⟨Z625,(R u34 Z1906 34),(R u127 Z2843 127),(R (R Z4073 u32 32) u96 96)⟩,⟨(R u18 Z985 18),(R u98 Z2154 98),Z3177,(R u18 Z985 18)⟩,⟨Z1277,(R Z2326 u125 125),Z3637,Z1277⟩⟩,⟨⟨Z402,(R u63 (R u23 Z1571 23) 63),Z2690,Z3884⟩,⟨(R u79 Z659 79),(R (R (R u39 Z1982 39) u47 47) u55 55),(R Z2910 u128 128),Z4154⟩,⟨(R u23 Z1038 23),Z2203,(R u127 Z3260 127),(R u23 Z1038 23)⟩,⟨(R u82 Z1331 82),Z2362,Z3733,(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1402,(R u48 (R Z2461 u16 16) 48),Z3787⟩,⟨Z512,(R u34 Z1802 34),(R Z2747 u125 125),Z3934⟩,⟨(R u79 Z765 79),Z2077,Z2971,(R u79 Z765 79)⟩,⟨(R u23 Z1137 23),Z2253,Z3458,(R u23 Z1137 23)⟩⟩,⟨⟨Z194,(R Z1471 u61 61),(R (R Z2619 u55 55) u59 59),Z3826⟩,⟨(R u79 Z555 79),(R u39 Z1866 39),Z2787,Z4040⟩,⟨(R u23 Z935 23),(R Z2114 u97 97),(R Z3092 u59 59),(R u23 Z935 23)⟩,⟨Z1242,(R (R Z2300 u47 47) u61 61),Z3579,Z1242⟩⟩,⟨⟨(R Z296 u66 66),Z1520,Z2656,Z3860⟩,⟨Z637,(R u34 Z1917 34),(R Z2880 u55 55),(R (R Z4077 u32 32) u96 96)⟩,⟨(R u82 Z1000 82),(R u98 Z2161 98),(R Z3200 u61 61),(R u82 Z1000 82)⟩,⟨(R Z1285 u81 81),(R u48 Z2331 48),Z3680,(R Z1285 u81 81)⟩⟩,⟨⟨(R u1 Z423 1),(R u98 Z1739 98),(R Z2697 u114 114),Z3896⟩,⟨Z669,(R u48 (R u39 Z2013 39) 48),Z2932,Z4158⟩,⟨Z1058,(R Z2219 u123 123),(R u63 (R u48 Z3267 48) 63),Z1058⟩,⟨Z1344,Z2374,Z3739,Z1344⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1424,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3799⟩,⟨Z528,(R u98 Z1827 98),(R Z2752 u125 125),Z3939⟩,⟨(R u80 (R u79 Z808 79) 80),(R Z2089 u33 33),Z2992,(R u80 (R u79 Z808 79) 80)⟩,⟨(R (R u23 Z1154 23) u55 55),Z2265,Z3538,(R (R u23 Z1154 23) u55 55)⟩⟩,⟨⟨(R u1 Z212 1),Z1490,Z2626,Z3831⟩,⟨Z562,(R Z1877 u33 33),Z2794,(R (R Z4050 u32 32) u96 96)⟩,⟨Z952,(R u34 Z2125 34),Z3112,Z952⟩,⟨Z1251,Z2306,Z3594,Z1251⟩⟩,⟨⟨(R u39 (R u23 Z316 23) 39),Z1535,(R Z2671 u50 50),Z3873⟩,⟨(R u79 Z646 79),(R u98 Z1937 98),Z2888,Z4119⟩,⟨(R u82 Z1011 82),Z2179,Z3223,(R u82 Z1011 82)⟩,⟨(R u18 Z1303 18),Z2338,Z3686,(R u18 Z1303 18)⟩⟩,⟨⟨(R u65 Z441 65),(R u39 Z1752 39),Z2710,Z3908⟩,⟨(R u80 Z701 80),(R u48 (R u39 Z2020 39) 48),(R (R Z2938 u59 59) u61 61),Z4167⟩,⟨(R (R Z1072 u81 81) u87 87),Z2223,Z3317,(R (R Z1072 u81 81) u87 87)⟩,⟨(R Z1367 u59 59),(R Z2378 u112 112),Z3759,(R Z1367 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1436,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3805⟩,⟨(R u79 Z543 79),(R u98 Z1837 98),Z2762,Z3951⟩,⟨(R u82 Z906 82),Z2096,Z2998,(R u82 Z906 82)⟩,⟨(R u23 Z1192 23),(R Z2274 u112 112),Z3543,(R u23 Z1192 23)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1499 u95 95) u125 125),(R Z2641 u123 123),Z3837⟩,⟨(R u80 Z610 80),(R (R Z1899 u97 97) u103 103),(R Z2804 u114 114),Z4061⟩,⟨(R (R Z966 u81 81) u87 87),(R u98 Z2145 98),(R (R Z3119 u123 123) u128 128),(R (R Z966 u81 81) u87 87)⟩,⟨Z1265,Z2313,Z3620,Z1265⟩⟩,⟨⟨(R (R Z349 u87 87) u103 103),(R Z1547 u96 96),Z2680,Z3880⟩,⟨Z654,(R u98 Z1949 98),Z2895,Z4129⟩,⟨(R u23 Z1025 23),(R (R Z2196 u47 47) u59 59),(R (R Z3227 u125 125) u128 128),(R u23 Z1025 23)⟩,⟨(R u82 Z1323 82),(R u48 Z2343 48),Z3719,(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z449 65),Z1780,(R (R Z2726 u55 55) u61 61),Z3915⟩,⟨Z716,Z2053,(R (R Z2959 u123 123) u125 125),Z716⟩,⟨(R u82 Z1107 82),(R u48 Z2230 48),Z3327,(R u82 Z1107 82)⟩,⟨Z1381,(R u127 (R u79 Z2424 79) 127),Z3763,Z1381⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1394,(R u48 (R (R Z2458 u16 16) u47 47) 48),Z3774⟩,⟨(R Z509 u66 66),Z1799,Z2736,(R (R Z3925 u32 32) u96 96)⟩,⟨(R u80 (R u79 Z755 79) 80),Z2070,Z2965,(R u80 (R u79 Z755 79) 80)⟩,⟨(R u82 Z1119 82),(R u48 Z2241 48),Z3339,(R u82 Z1119 82)⟩⟩,⟨⟨(R Z189 u66 66),Z1447,Z2610,Z3813⟩,⟨(R u79 Z550 79),Z1852,Z2781,Z4034⟩,⟨(R u23 Z922 23),Z2109,(R Z3016 u114 114),(R u23 Z922 23)⟩,⟨Z1235,Z2285,Z3575,Z1235⟩⟩,⟨⟨Z244,Z1509,Z2647,Z3848⟩,⟨Z626,(R u34 Z1910 34),(R (R Z2855 u87 87) u103 103),(R (R Z4074 u32 32) u96 96)⟩,⟨(R u82 Z997 82),(R u98 Z2157 98),Z3195,(R u82 Z997 82)⟩,⟨Z1280,(R Z2328 u125 125),Z3639,Z1280⟩⟩,⟨⟨(R u1 Z417 1),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2691,Z3885⟩,⟨(R u79 Z660 79),(R (R (R u39 Z1983 39) u47 47) u55 55),(R Z2911 u128 128),Z4155⟩,⟨(R u23 Z1039 23),Z2205,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u23 Z1039 23)⟩,⟨(R u82 Z1332 82),Z2363,Z3735,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1403,Z2488,Z3789⟩,⟨Z516,(R u34 Z1811 34),(R Z2748 u125 125),Z3935⟩,⟨(R (R u79 Z776 79) u95 95),Z2080,(R Z2989 u50 50),(R (R u79 Z776 79) u95 95)⟩,⟨(R u23 Z1146 23),Z2257,Z3488,(R u23 Z1146 23)⟩⟩,⟨⟨(R u1 Z205 1),(R Z1473 u61 61),(R (R Z2620 u55 55) u59 59),Z3827⟩,⟨(R u79 Z556 79),(R u39 Z1867 39),Z2788,Z4044⟩,⟨(R u23 Z936 23),(R Z2115 u97 97),(R Z3094 u59 59),(R u23 Z936 23)⟩,⟨Z1245,(R (R Z2302 u47 47) u61 61),Z3589,Z1245⟩⟩,⟨⟨Z300,Z1532,Z2664,Z3861⟩,⟨Z638,(R u34 Z1922 34),(R Z2883 u55 55),(R (R Z4078 u32 32) u96 96)⟩,⟨(R u82 Z1007 82),(R u98 Z2163 98),(R Z3201 u61 61),(R u82 Z1007 82)⟩,⟨(R Z1286 u81 81),(R u48 Z2332 48),Z3682,(R Z1286 u81 81)⟩⟩,⟨⟨(R u1 Z424 1),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2699 u114 114),Z3901⟩,⟨Z671,(R u39 Z2014 39),(R (R Z2933 u59 59) u61 61),Z4160⟩,⟨Z1069,(R Z2220 u123 123),(R u63 Z3269 63),Z1069⟩,⟨(R Z1363 u59 59),Z2375,Z3745,(R Z1363 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1428,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3800⟩,⟨Z532,(R u98 Z1828 98),Z2753,Z3945⟩,⟨(R (R (R u80 Z829 80) u96 96) u112 112),Z2091,Z2994,(R (R (R u80 Z829 80) u96 96) u112 112)⟩,⟨(R (R u23 Z1155 23) u55 55),Z2269,Z3539,(R (R u23 Z1155 23) u55 55)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1495 u95 95) u125 125),Z2632,Z3832⟩,⟨(R u80 Z597 80),Z1886,Z2795,Z4055⟩,⟨Z963,(R u34 Z2128 34),Z3113,Z963⟩,⟨Z1254,Z2307,Z3595,Z1254⟩⟩,⟨⟨(R u39 (R u23 Z319 23) 39),Z1536,(R Z2673 u50 50),Z3874⟩,⟨(R u79 Z647 79),(R u98 Z1942 98),Z2889,Z4120⟩,⟨(R u82 Z1012 82),(R (R Z2191 u47 47) u59 59),(R (R Z3224 u125 125) u128 128),(R u82 Z1012 82)⟩,⟨(R u82 Z1316 82),Z2339,Z3697,(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z443 65),(R u39 Z1763 39),(R (R Z2721 u55 55) u61 61),Z3912⟩,⟨Z707,(R u39 Z2021 39),Z2946,Z707⟩,⟨Z1076,(R u48 Z2224 48),Z3318,Z1076⟩,⟨Z1369,(R Z2379 u112 112),Z3760,Z1369⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1440,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3806⟩,⟨(R u79 Z544 79),(R u98 Z1839 98),Z2767,Z3956⟩,⟨(R u82 Z907 82),Z2100,Z3003,(R u82 Z907 82)⟩,⟨Z1224,(R Z2275 u112 112),Z3553,Z1224⟩⟩,⟨⟨(R u65 Z233 65),Z1500,(R Z2642 u123 123),Z3839⟩,⟨Z615,(R (R Z1900 u97 97) u103 103),(R Z2805 u114 114),Z4062⟩,⟨Z970,(R u98 Z2148 98),(R (R Z3120 u123 123) u128 128),Z970⟩,⟨Z1268,Z2320,Z3632,Z1268⟩⟩,⟨⟨Z363,(R Z1552 u96 96),Z2681,Z3881⟩,⟨(R u79 Z656 79),(R u98 Z1950 98),(R Z2906 u128 128),Z4131⟩,⟨(R u23 Z1027 23),Z2197,(R Z3228 u125 125),(R u23 Z1027 23)⟩,⟨(R u82 Z1325 82),(R u48 Z2345 48),Z3721,(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z450 65),Z1781,Z2727,Z3916⟩,⟨Z722,Z2056,(R (R Z2960 u123 123) u125 125),Z722⟩,⟨(R u82 Z1108 82),Z2233,Z3328,(R u82 Z1108 82)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u127 (R u79 Z2427 79) 127),Z3764,(R (R Z1389 u95 95) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
