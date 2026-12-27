import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2084367 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16241279011) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 100617059360903) (lf 15638012103) (lf 134706483585203)) (node (node (lf 9887797121270329483274) (lf 16241279043) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 96768768688270) (lf 133604958691475) (lf 3482023)) (node (lf 99516071190675) (lf 12416622741) (lf 6241869899) (lf 3211591)) (node (lf 102265051635850) (lf 102816351084699) (lf 1908841) (lf 100065222246416))) (node (node (node (lf 2617368583) (lf 131953073193006) (lf 2617368583) (lf 2617368583)) (lf 11879653543) (lf 6241755211) (lf 139104933028053)) (node (node (lf 3154239495) (lf 15435874394) (lf 3154239495) (lf 3154239495)) (lf 132503030849709) (lf 16443416725) (lf 3391773)) (node (lf 5838921751) (lf 101167352037526) (lf 105181121517887267174711324) (lf 3244381)) (node (lf 990878240020267148) (lf 175926223011896) (lf 1117024664621465800) (lf 95667712540696))) (node (node (node (lf 84122371432583) (lf 138550679928886) (lf 84122371432583) (lf 84122371432583)) (lf 11745468587) (lf 183623811153990) (lf 136905641107641)) (node (node (lf 114909770817679) (lf 136354877866086) (lf 114909770817679) (lf 114909770817679)) (lf 8855234388183685070992) (lf 1777753) (lf 3326247)) (node (lf 10330573028832560988168) (lf 66524279021593) (lf 1585320401323098192) (lf 3211625)) (node (lf 123708011454609) (lf 1859779) (lf 16980517101) (lf 100066027552796))) (node (node (node (lf 2885804043) (lf 12885639232) (lf 2885804043) (lf 2885804043)) (lf 11879686315) (lf 132505178579089) (lf 8389369917)) (node (lf 1812127763) (lf 133603213631667) (lf 119311441764505) (lf 3211577)) (node (lf 7969822190145161560200) (lf 136902151184537) (lf 860261) (lf 3252619)) (node (lf 1482915) (lf 127008023060679) (lf 1657386792259289136) (lf 12214255651)))) (node (node (node (node (lf 1597575) (lf 16912449571) (lf 1597575) (lf 1597575)) (lf 6715398561535624495238) (lf 14027399305) (lf 134156727763122)) (node (node (lf 95118293082253) (lf 16912449603) (lf 95118293082253) (lf 95118293082253)) (lf 35737416622125) (lf 1744981) (lf 3227913)) (node (lf 117110136316053) (lf 1499191) (lf 6107586587) (lf 3440975)) (node (lf 10478164998020038606868) (lf 102816283967642) (lf 108807751456828358694338600) (lf 13087408144))) (node (node (node (lf 10134560903) (lf 102266795671606) (lf 10134560903) (lf 10134560903)) (lf 12416589993) (lf 6241755149) (lf 1135043461982863540)) (node (node (lf 96216999387271) (lf 16912449626) (lf 96216999387271) (lf 96216999387271)) (lf 106114751783057) (lf 1540279456911474710) (lf 3440927)) (node (lf 100615582834823) (lf 66524279136309) (lf 123709890863261) (lf 3473761)) (node (lf 19193348110) (lf 106115221553312) (lf 1117024664621220008) (lf 13087473688))) (node (node (node (lf 110512261111943) (lf 117660227125306) (lf 110512261111943) (lf 110512261111943)) (lf 102816082649227) (lf 1712209) (lf 136904768684216)) (node (node (lf 97317584773257) (lf 138554572243056) (lf 97317584773257) (lf 97317584773257)) (lf 1466419) (lf 66526963769431) (lf 3359023)) (node (lf 119307817394327) (lf 136901614297269) (lf 15101305049) (lf 3244397)) (node (lf 1008911880453030032) (lf 1679555) (lf 16980484269) (lf 13087506460))) (node (node (node (lf 5033517067) (lf 131954281152576) (lf 5033517067) (lf 5033517067)) (lf 15906250925) (lf 132506252353681) (lf 16980541660)) (node (lf 10134659219) (lf 8929043885775664726162) (lf 119311441666201) (lf 3375425)) (node (lf 3959660571) (lf 9150449853405433594008) (lf 1612345848116297798) (lf 3473785)) (node (lf 98967590600866) (lf 1035937878814244998) (lf 132506789224625) (lf 12885426211)))) (node (node (node (node (lf 1335443) (lf 105564793733166) (lf 1335443) (lf 1335443)) (lf 1384489) (lf 8560262142083443769480) (lf 68727597867061)) (node (node (lf 918828892453707914) (lf 14362124374) (lf 918828892453707914) (lf 918828892453707914)) (lf 62126769446959) (lf 14564368595) (lf 3457297)) (node (lf 1677910035) (lf 1396146674501730326) (lf 53332555817045) (lf 3342675)) (node (lf 121506572230805) (lf 35738221977629) (lf 132506789404841) (lf 9664503824))) (node (node (node (lf 11208351879) (lf 117659958689846) (lf 11208351879) (lf 11208351879)) (lf 15637881001) (lf 13758980237) (lf 2039929)) (node (node (lf 95667176464518) (lf 136354475212896) (lf 95667176464518) (lf 95667176464518)) (lf 132504104607917) (lf 119311441748167) (lf 3178789)) (node (lf 118209782145159) (lf 66524279136297) (lf 1135030266232471756) (lf 3162467)) (node (lf 106113677893785) (lf 106115221553312) (lf 15235375275) (lf 126454038577176))) (node (node (node (lf 110512261243017) (lf 126456320278586) (lf 110512261243017) (lf 110512261243017)) (lf 6862972516324592599178) (lf 7583965257) (lf 1024059)) (node (lf 7674566190327676371080) (lf 92487031319405306755432466) (lf 66526963769429) (lf 3522863)) (node (lf 119309428007061) (lf 101717107875993) (lf 15101272225) (lf 3375473)) (node (lf 811043) (lf 1745101) (lf 132507057627309) (lf 10469810204))) (node (node (node (lf 13624254603) (lf 14362001475) (lf 13624254603) (lf 13624254603)) (lf 26941189316623) (lf 1080987069898653840) (lf 3195139)) (node (lf 10403111059) (lf 7852171315) (lf 136903762026649) (lf 3522881)) (node (lf 3959644171) (lf 1531963) (lf 128108608643271) (lf 3219847)) (node (lf 88858040197222780681601030) (lf 5973286983) (lf 132506722107568) (lf 14362632278)))) (node (node (node (node (lf 1543577607) (lf 11677679662) (lf 1543577607) (lf 1543577607)) (lf 3825606697) (lf 12175256454401242972170) (lf 136905641320629)) (node (node (lf 139279) (lf 136353804124246) (lf 139279) (lf 139279)) (lf 62126769446953) (lf 14832836821) (lf 3424537)) (node (lf 47830433718279) (lf 101717107859607) (lf 68725718605853) (lf 3490135)) (node (lf 720662262378037388) (lf 68723839311901) (lf 136905372803273) (lf 136349106503696))) (node (node (node (lf 13356032135) (lf 126456051843126) (lf 13356032135) (lf 13356032135)) (lf 32438747504683) (lf 15906611405) (lf 1693419988130136120)) (node (node (lf 10035389090457605750792) (lf 16643981413) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 132503030800529) (lf 14430134471) (lf 3309861)) (node (lf 963870386017198214) (lf 66524279119897) (lf 1843415) (lf 3424615)) (node (lf 123708011454621) (lf 811075) (lf 15168258218) (lf 138548666662936))) (node (node (node (lf 900812294652559497) (lf 138550948364346) (lf 900812294652559497) (lf 900812294652559497)) (lf 4094042157) (lf 53331750395921) (lf 2072701)) (node (lf 7674638256168252833928) (lf 102816485367955) (lf 66526963769369) (lf 3424567)) (node (lf 7969714099905612644488) (lf 136902151184565) (lf 13060808269526108487714) (lf 3506545)) (node (lf 1859747) (lf 6912811079) (lf 62129454063665) (lf 136349911810076))) (node (node (node (lf 11476885643) (lf 15033983072) (lf 11476885643) (lf 11476885643)) (lf 1360113478899384334) (lf 63228026216531) (lf 3293443)) (node (lf 14161240211) (lf 7852236853) (lf 136903761928345) (lf 3227973)) (node (lf 102814874558611) (lf 3959840811) (lf 127558852821190) (lf 85771570872336)) (node (lf 127005338443943) (lf 7047159881) (lf 7718330419) (lf 15435874339))))) (node (node (node (node (node (lf 1138823) (lf 16241680498) (lf 1138823) (lf 1138823)) (lf 127005875364007) (lf 13490512009) (lf 133605898215603)) (node (node (lf 9887797121271134789642) (lf 16241942642) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 96768768655502) (lf 133605092909203) (lf 3514795)) (node (lf 99516339626131) (lf 16443187381) (lf 51133398212635) (lf 3342663)) (node (lf 102264984453258) (lf 12550815914) (lf 66528037642343) (lf 102264245534736))) (node (node (node (lf 2617434119) (lf 133052584837166) (lf 2617434119) (lf 2617434119)) (lf 12416524455) (lf 7315497035) (lf 139104933028021)) (node (node (lf 122887) (lf 16107044954) (lf 122887) (lf 122887)) (lf 106114751783081) (lf 9003002018649834406036) (lf 3522845)) (node (lf 84023517546404981246148614) (lf 100617260679318) (lf 139103322218709) (lf 3318163)) (node (lf 990879889489035404) (lf 175926223011888) (lf 1117024664621465768) (lf 100065759117336))) (node (node (node (lf 92918464454791) (lf 105565599039546) (lf 92918464454791) (lf 92918464454791)) (lf 102815948431499) (lf 183623811153934) (lf 136905574121688)) (node (node (lf 114908697043081) (lf 138553901154406) (lf 114908697043081) (lf 114908697043081)) (lf 8855301943827497320592) (lf 53332287348821) (lf 3162411)) (node (lf 88520954929301) (lf 94300641405253634983526424) (lf 193520556802136) (lf 3309929)) (node (lf 1008894837687255184) (lf 696397) (lf 16175177933) (lf 102265050841116))) (node (node (node (lf 5033287691) (lf 123158187999296) (lf 5033287691) (lf 5033287691)) (lf 11611234445) (lf 132506252353737) (lf 139104664527069)) (node (lf 5570224147) (lf 133602945163411) (lf 123709622509769) (lf 3391803)) (node (lf 1269787) (lf 136901614182553) (lf 893029) (lf 3375481)) (node (lf 1417385) (lf 118210990497927) (lf 132507057856721) (lf 12215148598)))) (node (node (node (node (lf 1204363) (lf 16912769148) (lf 1204363) (lf 1204363)) (lf 8486322024707362447522) (lf 15638143177) (lf 133605831098546)) (node (node (lf 112710479126669) (lf 16913031292) (lf 112710479126669) (lf 112710479126669)) (lf 62125695688749) (lf 5973385299) (lf 3260681)) (node (lf 954862087250813074) (lf 31339772698647) (lf 6107521051) (lf 3457359)) (node (lf 10478164998020038606860) (lf 102816283967642) (lf 108807751488355205353373736) (lf 117657408552976))) (node (node (node (lf 11208302727) (lf 105565330604086) (lf 11208302727) (lf 11208302727)) (lf 11879653513) (lf 14027432139) (lf 1117027414004367540)) (node (node (lf 783705509597364358) (lf 126458870415456) (lf 783705509597364358) (lf 783705509597364358)) (lf 132504104607919) (lf 1540279456911376406) (lf 3473695)) (node (lf 118207768879239) (lf 35737953558569) (lf 139103322218653) (lf 3490145)) (node (lf 19193315342) (lf 12953518256) (lf 15906660555) (lf 117657945423896))) (node (node (node (lf 92919001391241) (lf 12482986042) (lf 92919001391241) (lf 92919001391241)) (lf 12550791339) (lf 6510223437) (lf 1121530463204868280)) (node (node (lf 114909770817673) (lf 136355683172466) (lf 114909770817673) (lf 114909770817673)) (lf 32439284441139) (lf 53332287348761) (lf 3440943)) (node (lf 101715094462601) (lf 106115288719529) (lf 15101305041) (lf 3309933)) (node (lf 319523) (lf 1745091) (lf 15906480301) (lf 117658213859356))) (node (node (node (lf 9597722763) (lf 133053792796736) (lf 9597722763) (lf 9597722763)) (lf 15906218125) (lf 1080987069898653896) (lf 16980476124)) (node (lf 10403094675) (lf 8929061900174174208146) (lf 136903762043033) (lf 3440961)) (node (lf 6107144219) (lf 9150418326558640242840) (lf 1612345848116297766) (lf 3506553)) (node (lf 1368103) (lf 1035945575395639430) (lf 132506990739664) (lf 12886237248)))) (node (node (node (node (lf 1597587) (lf 11677491246) (lf 1597587) (lf 1597587)) (lf 3288670247) (lf 1663051) (lf 112434676543674628493180980)) (node (node (lf 1171471) (lf 126458199326806) (lf 1171471) (lf 1171471)) (lf 62125695688721) (lf 14832804051) (lf 3490065)) (node (lf 1677910023) (lf 1396146124410372118) (lf 53332555817037) (lf 3359063)) (node (lf 121506572230797) (lf 68723839311925) (lf 136904835915977) (lf 126453501706256))) (node (node (node (lf 13355835527) (lf 12214550582) (lf 13355835527) (lf 13355835527)) (lf 15637749897) (lf 14832771277) (lf 66527500640313)) (node (node (lf 95667109314694) (lf 138553498501216) (lf 95667109314694) (lf 95667109314694)) (lf 132503030833297) (lf 119311441748119) (lf 3195173)) (node (lf 819738705199775878) (lf 66524279136281) (lf 1008927826794610844) (lf 3309923)) (node (lf 123705863938201) (lf 581699) (lf 15839543498) (lf 131951596797976))) (node (node (node (lf 756688309946753158) (lf 131953878499386) (lf 756688309946753158) (lf 756688309946753158)) (lf 1417261) (lf 7584096337) (lf 942171)) (node (lf 7674638247921714299016) (lf 102816619602099) (lf 53332287332377) (lf 3277107)) (node (lf 101715631349897) (lf 136901614297257) (lf 15101206689) (lf 3441009)) (node (lf 1368227) (lf 116561924391106) (lf 139104127393965) (lf 126454307012636))) (node (node (node (lf 10403045515) (lf 14362894422) (lf 10403045515) (lf 10403045515)) (lf 11142049619144025096206) (lf 1080987069898621072) (lf 3227907)) (node (lf 12013723795) (lf 4094107701) (lf 136904298930377) (lf 3547567)) (node (lf 6107127819) (lf 33539064422427) (lf 128108608643239) (lf 3416479)) (node (lf 88859811120682653817520134) (lf 7047028807) (lf 1990771) (lf 737315)))) (node (node (node (node (lf 2617319431) (lf 123156980039726) (lf 2617319431) (lf 2617319431)) (lf 7046832169) (lf 13758980235) (lf 139104664576213)) (node (node (lf 3154255887) (lf 138552827412566) (lf 3154255887) (lf 3154255887)) (lf 62126769446929) (lf 16443449557) (lf 3490073)) (node (lf 47832447000599) (lf 100617327796375) (lf 53332555767837) (lf 3539287)) (node (lf 8117288054694580748428) (lf 95509714816837451367415836) (lf 136905372803241) (lf 138548129792016))) (node (node (node (lf 7305658333200028598407) (lf 131953610063926) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 32438747488267) (lf 14832738445) (lf 1693419987324829752)) (node (node (lf 114908697059469) (lf 16912449637) (lf 114908697059469) (lf 114908697059469)) (lf 132504104607889) (lf 14430134423) (lf 3326245)) (node (lf 963870385950048390) (lf 35737953443865) (lf 1835222) (lf 3457383)) (node (lf 106113677861009) (lf 1630403) (lf 1941613) (lf 10469269532))) (node (node (node (lf 1138699) (lf 12885450816) (lf 1138699) (lf 1138699)) (lf 7315267629) (lf 62128917192721) (lf 8389566525)) (node (lf 1543675923) (lf 133603213615283) (lf 103972048106303450790821912) (lf 3473719)) (node (lf 7969822190145161576596) (lf 136901614280857) (lf 16309346531) (lf 3539313)) (node (lf 10773348927599370633250) (lf 6912925767) (lf 1657386792527921232) (lf 138548935098396))) (node (node (node (lf 13624369291) (lf 15436636262) (lf 13624369291) (lf 13624369291)) (lf 1360112928808026126) (lf 50033618214931) (lf 3326211)) (node (lf 14161436819) (lf 12416622771) (lf 8265118743802991411352) (lf 3260741)) (node (lf 102814874558603) (lf 3959840795) (lf 127558852821158) (lf 9663963152)) (node (lf 100616656707719) (lf 5973286921) (lf 7718199347) (lf 15436374118))))) (node (node (node (node (node (lf 1204359) (lf 16643981347) (lf 1204359) (lf 1204359)) (lf 127005338427527) (lf 14564335817) (lf 134156727894226)) (node (node (lf 86321394720907) (lf 16643981379) (lf 86321394720907) (lf 86321394720907)) (lf 96218677297294) (lf 963886882651390098) (lf 3547567)) (node (lf 99516339658901) (lf 16443154581) (lf 6241869851) (lf 3162443)) (node (lf 1286173) (lf 12550815898) (lf 66528037642281) (lf 105562780467216))) (node (node (node (lf 4764917767) (lf 136351119769646) (lf 4764917767) (lf 4764917767)) (lf 11342766217) (lf 7315529805) (lf 136905641074869)) (node (node (lf 385039) (lf 16241279066) (lf 385039) (lf 385039)) (lf 97318524493969) (lf 1761367) (lf 3359007)) (node (lf 100615582834835) (lf 1515577) (lf 123709890928797) (lf 3375457)) (node (lf 157231907782670) (lf 175926222979120) (lf 1080992019110232232) (lf 102264782405656))) (node (node (node (lf 92919001325703) (lf 12482797626) (lf 92919001325703) (lf 92919001325703)) (lf 12550774955) (lf 183623811121166) (lf 136905574121656)) (node (node (lf 114909770817677) (lf 133057014022256) (lf 114909770817677) (lf 114909770817677)) (lf 8855301943827497287824) (lf 48934106603545) (lf 3244331)) (node (lf 101715094462613) (lf 106115288719541) (lf 193520556802128) (lf 3342697)) (node (lf 1008911880453062808) (lf 11953940565911115726914) (lf 16175177901) (lf 105563585773596))) (node (node (node (lf 2885902347) (lf 12885729344) (lf 2885902347) (lf 2885902347)) (lf 15906218155) (lf 123709085524113) (lf 139104597410012)) (node (lf 3422773267) (lf 133603213598867) (lf 136904298930391) (lf 3277117)) (node (lf 1946378259) (lf 7084382990303170461848) (lf 958565) (lf 3424633)) (node (lf 1482921) (lf 127008023044231) (lf 132507057856689) (lf 12482723875)))) (node (node (node (node (lf 1335435) (lf 100067235512366) (lf 1335435) (lf 1335435)) (lf 8486285992611741450374) (lf 14564270217) (lf 2007157)) (node (node (lf 112711552966797) (lf 14362034262) (lf 112711552966797) (lf 112711552966797)) (lf 35737416622121) (lf 6241853525) (lf 3244301)) (node (lf 954862087519248530) (lf 1396146674501828646) (lf 12765561280206010400794) (lf 3490127)) (node (lf 88521223397525) (lf 35738222026781) (lf 136905372803303) (lf 9664413712))) (node (node (node (lf 13355786375) (lf 12214362166) (lf 13355786375) (lf 13355786375)) (lf 15637815465) (lf 14832738507) (lf 1135041812513849524)) (node (node (lf 79174434898054) (lf 131956428636256) (lf 79174434898054) (lf 79174434898054)) (lf 132503030849681) (lf 1540278906820018198) (lf 3490079)) (node (lf 118209782161559) (lf 35737953558553) (lf 139103053717661) (lf 3514795)) (node (lf 157231907782670) (lf 12953518240) (lf 15906660523) (lf 10201284632))) (node (node (node (lf 110511187435657) (lf 123157785346106) (lf 110511187435657) (lf 110511187435657)) (lf 11745452171) (lf 7583965261) (lf 1024115)) (node (node (lf 114910844690577) (lf 138554706460786) (lf 114910844690577) (lf 114910844690577)) (lf 32439284424723) (lf 66526426882121) (lf 3457327)) (node (lf 101715631349909) (lf 106115288719513) (lf 15101304993) (lf 3342701)) (node (lf 352291) (lf 1679561) (lf 139104396091597) (lf 10469720092))) (node (node (node (lf 10403029131) (lf 136352327729216) (lf 10403029131) (lf 10403029131)) (lf 1062946280693907596) (lf 1008921229187940496) (lf 3162371)) (node (lf 12013707411) (lf 1482805) (lf 136904298930389) (lf 3473729)) (node (lf 3959644179) (lf 9150449853405433495704) (lf 1612345848116068390) (lf 3539321)) (node (lf 30239724216359) (lf 1646665) (lf 132506990739632) (lf 1597603)))) (node (node (node (node (lf 873787397950750854) (lf 13087653934) (lf 873787397950750854) (lf 873787397950750854)) (lf 3825541159) (lf 6107537483) (lf 139104933028083)) (node (node (lf 1140973579) (lf 131955757547606) (lf 1140973579) (lf 1140973579)) (lf 62126769446957) (lf 16443416787) (lf 3211543)) (node (lf 3691192343) (lf 101717107957927) (lf 68725987057755) (lf 3424599)) (node (lf 121506840682645) (lf 35738221912093) (lf 136904835915945) (lf 131951059927056))) (node (node (node (lf 11208417415) (lf 123157516910646) (lf 11208417415) (lf 11208417415)) (lf 8560118009301034123400) (lf 15906513101) (lf 1693419988130267224)) (node (node (lf 1187857) (lf 16107044965) (lf 1187857) (lf 1187857)) (lf 106114751733905) (lf 14564384967) (lf 3227941)) (node (lf 963853893275631750) (lf 35737953542169) (lf 1135030266232471708) (lf 3342691)) (node (lf 106113677893777) (lf 614467) (lf 15839543466) (lf 133051108442136))) (node (node (node (lf 900812294115631238) (lf 133053390143546) (lf 900812294115631238) (lf 900812294115631238)) (lf 4094009387) (lf 6510223377) (lf 942139)) (node (lf 7674638256168252850316) (lf 100617462112403) (lf 66526963769417) (lf 3309875)) (node (lf 119309428072601) (lf 136901614297241) (lf 1013430876934635680) (lf 3457393)) (node (lf 1400995) (lf 1630279) (lf 1135039063399170220) (lf 131951865233436))) (node (node (node (lf 11476787339) (lf 737347) (lf 11476787339) (lf 11476787339)) (lf 1360113478899417126) (lf 1728595) (lf 3260675)) (node (lf 14161207443) (lf 7852204085) (lf 123709622395033) (lf 3178821)) (node (lf 6107389979) (lf 4094124075) (lf 128108608413863) (lf 3383707)) (node (lf 100617059377319) (lf 5973352521) (lf 7852679219) (lf 1335386)))) (node (node (node (node (lf 4764803079) (lf 11677769774) (lf 4764803079) (lf 4764803079)) (lf 3825541129) (lf 112163810721930) (lf 139104664576181)) (node (node (lf 3154239499) (lf 15033172058) (lf 3154239499) (lf 3154239499)) (lf 106114751783085) (lf 16443482325) (lf 3522841)) (node (lf 3691175955) (lf 101167352135846) (lf 53332555702301) (lf 3277145)) (node (lf 990879889489084564) (lf 1581121) (lf 132506789159081) (lf 85772107743256))) (node (node (node (lf 1122313) (lf 133053121708086) (lf 1122313) (lf 1122313)) (lf 10994520700901422022666) (lf 15906480269) (lf 136905641238745)) (node (node (lf 97316511015049) (lf 131956831289446) (lf 97316511015049) (lf 97316511015049)) (lf 7084346957107568115856) (lf 14430036119) (lf 3211559)) (node (lf 1253401) (lf 66524816023593) (lf 1843297) (lf 3506535)) (node (lf 123705863905425) (lf 1663171) (lf 68727060930605) (lf 10940022812))) (node (node (node (lf 1812045835) (lf 13087801408) (lf 1812045835) (lf 1812045835)) (lf 4094009357) (lf 132506252353741) (lf 8389501021)) (node (lf 1812111379) (lf 133602810945683) (lf 103972048137830297449857048) (lf 3506487)) (node (lf 7969822186296669536392) (lf 106115288604825) (lf 1089997568896155810) (lf 3309941)) (node (lf 1384611) (lf 6912794631) (lf 1657386792527921200) (lf 11677319203))) (node (node (node (lf 13624500363) (lf 16107044931) (lf 13624500363) (lf 13624500363)) (lf 97318524510375) (lf 102158438020455122562727954) (lf 3350935)) (node (lf 7748434236364146507923) (lf 12148170901) (lf 9150593986187708924056) (lf 3293509)) (node (lf 85772310036618) (lf 3959775259) (lf 127558852591782) (lf 10939924496)) (node (lf 127005875314855) (lf 14027399367) (lf 134706483716307) (lf 16107044899))))) (node (node (node (node (node (lf 1335431) (lf 16644333688) (lf 1335431) (lf 1335431)) (lf 127005875298439) (lf 15638077641) (lf 134156727894194)) (node (node (lf 95118293049483) (lf 16644595832) (lf 95118293049483) (lf 95118293049483)) (lf 1450033) (lf 1089987672217763986) (lf 3383707)) (node (lf 117108525703317) (lf 1098979476296319124) (lf 6107586635) (lf 3359055)) (node (lf 51131384569883) (lf 12550750362) (lf 108807456308923179341512744) (lf 9664225296))) (node (node (node (lf 9597689991) (lf 138550143057966) (lf 9597689991) (lf 9597689991)) (lf 15637749927) (lf 7315628109) (lf 139104664330421)) (node (node (lf 96216999387275) (lf 16643981402) (lf 96216999387275) (lf 96216999387275)) (lf 132503030849705) (lf 1540279456911474758) (lf 3408159)) (node (lf 118207768879251) (lf 35737953558581) (lf 139103322218701) (lf 3440993)) (node (lf 19193348118) (lf 106115288670369) (lf 1117020816129196200) (lf 105563317338136))) (node (node (node (lf 110511187370119) (lf 13087752250) (lf 110511187370119) (lf 110511187370119)) (lf 11611234443) (lf 183623408467982) (lf 136905573990584)) (node (node (lf 114910844559501) (lf 136355548954736) (lf 114910844559501) (lf 114910844559501)) (lf 8855301943827363070096) (lf 53332287348809) (lf 3309867)) (node (lf 101715631349911) (lf 101717107974297) (lf 193520556769360) (lf 3178861)) (node (lf 1008911880453062800) (lf 1646787) (lf 16980484301) (lf 10469531676))) (node (node (node (lf 5033385995) (lf 126456722931776) (lf 5033385995) (lf 5033385995)) (lf 11879686285) (lf 132505178546321) (lf 16980541676)) (node (lf 5570453523) (lf 6863008549520194945170) (lf 136903762043081) (lf 3350935)) (node (lf 1946378251) (lf 9150449853405433594024) (lf 1892455) (lf 3449251)) (node (lf 1482925) (lf 963880284776317062) (lf 132507057660081) (lf 12483584058)))) (node (node (node (node (lf 1597579) (lf 102266258800686) (lf 1597579) (lf 1597579)) (lf 8486322021408760414342) (lf 15638012041) (lf 68727597867093)) (node (node (lf 918828891648401546) (lf 123159664394326) (lf 918828891648401546) (lf 918828891648401546)) (lf 35737416622097) (lf 7852433429) (lf 3293453)) (node (lf 1237015) (lf 1396146674501828630) (lf 1810525) (lf 3539279)) (node (lf 121506840682651) (lf 68723839311931) (lf 132506789404873) (lf 123154966773776))) (node (node (node (lf 10134610055) (lf 13087719478) (lf 10134610055) (lf 10134610055)) (lf 12416524425) (lf 15906480331) (lf 1135043461982617780)) (node (node (lf 95667176464522) (lf 133055940280416) (lf 95667176464522) (lf 95667176464522)) (lf 106114751766673) (lf 14564384979) (lf 3522847)) (node (lf 118209782145171) (lf 66524816023607) (lf 139103053652125) (lf 3539297)) (node (lf 88521223381137) (lf 12953452704) (lf 15906463915) (lf 123155503644696))) (node (node (node (lf 110512261177481) (lf 12483076154) (lf 110512261177481) (lf 110512261177481)) (lf 12550758539) (lf 6510223433) (lf 1024091)) (node (node (lf 6493974569610265067656) (lf 138555109113976) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 63225878470707) (lf 66526426882073) (lf 3506479)) (node (lf 101715094446217) (lf 136902151184567) (lf 15101272273) (lf 3285391)) (node (lf 417827) (lf 1745097) (lf 139104396091565) (lf 123155772080156))) (node (node (node (lf 11476770955) (lf 138551351017536) (lf 11476770955) (lf 11476770955)) (lf 1433647) (lf 1080978823225868432) (lf 3187075)) (node (lf 14161191059) (lf 4094074931) (lf 123709622493337) (lf 3506497)) (node (lf 6107127827) (lf 9150449853405299277976) (lf 1612345298024710182) (lf 3187075)) (node (lf 56628540203047) (lf 5436416071) (lf 132506990543024) (lf 14362001443)))) (node (node (node (node (lf 1105927) (lf 117659421818926) (lf 1105927) (lf 1105927)) (lf 2751782921) (lf 6107521035) (lf 136905641320661)) (node (node (lf 3154255887) (lf 133055269191766) (lf 3154255887) (lf 3154255887)) (lf 62125695672337) (lf 14295916693) (lf 3375385)) (node (lf 5838675991) (lf 101717107957911) (lf 53332555816989) (lf 3473751)) (node (lf 121506572181645) (lf 68723839311917) (lf 128108608430249) (lf 133050571571216))) (node (node (node (lf 13355901063) (lf 12214640694) (lf 13355901063) (lf 13355901063)) (lf 1400875) (lf 14027432077) (lf 1693419988130267192)) (node (node (lf 10035389090457605750796) (lf 16241279077) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 132504104607913) (lf 14564384919) (lf 3260709)) (node (lf 963870386017198226) (lf 66524816023605) (lf 1135030266232406172) (lf 3359079)) (node (lf 123705863938193) (lf 680003) (lf 15839346858) (lf 136349643374616))) (node (node (node (lf 900812294652502150) (lf 136351925076026) (lf 900812294652502150) (lf 900812294652502150)) (lf 7315234859) (lf 7583965201) (lf 745531)) (node (lf 7674638256168252850312) (lf 133602945179827) (lf 53332287234073) (lf 3359031)) (node (lf 6789122479188201341064) (lf 106115288703129) (lf 1859683) (lf 3482023)) (node (lf 1466531) (lf 5839069255) (lf 1974385) (lf 133051376877596))) (node (node (node (lf 13624270987) (lf 1597530) (lf 13624270987) (lf 13624270987)) (lf 1360113478899417102) (lf 50033618231379) (lf 3285391)) (node (lf 12013756563) (lf 4094074901) (lf 136904298930329) (lf 3195205)) (node (lf 85232590957988797898440714) (lf 4094124059) (lf 127008828350631) (lf 83572547584016)) (node (lf 96218610196615) (lf 5436416009) (lf 64329148424243) (lf 15033720928)))) (node (node (node (node (lf 1543626759) (lf 126455514972206) (lf 1543626759) (lf 1543626759)) (lf 7046897705) (lf 1679437) (lf 134706483601589)) (node (node (lf 122891) (lf 827482) (lf 122891) (lf 122891)) (lf 97318524526737) (lf 14832803989) (lf 3244315)) (node (lf 3691175943) (lf 101167352135830) (lf 68725987057693) (lf 3359067)) (node (lf 990879889489084556) (lf 35738222010417) (lf 136904835670185) (lf 10939990040))) (node (node (node (lf 9740205152083657170950) (lf 136351656640566) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 102816082665643) (lf 5033746447) (lf 136905641238713)) (node (node (lf 97317584773263) (lf 133056342933606) (lf 97317584773263) (lf 97317584773263)) (lf 8855301943827497320616) (lf 972895731106496662) (lf 3309863)) (node (lf 10330573028832560988180) (lf 66524816023577) (lf 53332555800657) (lf 3539303)) (node (lf 123708011454617) (lf 1728707) (lf 13429788191944442740780) (lf 95667980976156))) (node (node (node (lf 1812062219) (lf 117660629778496) (lf 1812062219) (lf 1812062219)) (lf 7315365933) (lf 123709085556881) (lf 8389500989)) (node (lf 3422724115) (lf 102816619585683) (lf 136903762043093) (lf 3522871)) (node (lf 7969822190145161576584) (lf 136902151184553) (lf 827491) (lf 3342709)) (node (lf 1417379) (lf 98531217821732469624815622) (lf 1657386792527724592) (lf 11678277678))) (node (node (node (lf 7453250302387237781643) (lf 16107724912) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 96768768688294) (lf 133605092925651) (lf 3449251)) (node (lf 86321931657363) (lf 16443154611) (lf 6241869907) (lf 3342661)) (node (lf 102265051635858) (lf 11584825526706189451290) (lf 127008761233574) (lf 95667175669776)) (node (lf 127004935774343) (lf 14564270279) (lf 134706483716275) (lf 16107462768))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23463c782931035 0x2042469c5630b7d 0x1e1246ac2930536 0x235646a877f0522) (w 0x178246bc40507a5 0x25c13b48d991aa 0x23763ba873691b7 0x1ba446fc7750d49)) (q (w 0x1b2a471c1a711c3 0x239e39c88e58ece 0x23a645585831161 0x160c475c4d90f61) (w 0x23be3ba86e891db 0x231c45684d90f65 0x23ce03a80aa91e3 0x1aa2378c6850de1))) (q (q (w 0x22aa47ac7390ece 0x1bba475c8c111d6 0x23de35683a50d06 0x1d9247cc1630709) (w 0x23f637588fb8ece 0x1d4a47fc3a50c6e 0x240e3b289018ece 0xf4a482c55b0af1)) (q (w 0x1dd4364490789d2 0x242e46f87629213 0x1d94486c7670e4d 0x18e4488c547121f) (w 0x24562c186349227 0x6ac48bc8df0e49 0x246e3ba87629233 0x247633f87650c71)))) (q (q (q (w 0x15a448fc8dd0ec5 0x1cea490c583122a 0x88c18f49238d02 0x1b22493c323124b) (w 0x89c2d448ef91de 0x24ae21588d69253 0x1aba496c7750ea1 0x24c60d4892f8d0a)) (q (w 0x1ad43a4c7610e91 0x1d2437c49338b7e 0x1a4a3a4c3c50b7e 0x92c14246938e5a) (w 0x24de11b8386926b 0x24e60d4827702c6 0x1a1e34386a50d92 0x16ca364c2e1063d))) (q (q (w 0x24243a8493b8bfa 0x24fe0b18386927b 0x1f524a0c2910749 0x1aaa4a1c8a30a2e) (w 0x1f324a2c6cd0eae 0x16ca4a3c3a1071a 0x6a24a4c3bd0782 0x160c46c494b82ea)) (q (w 0x151c31985e091b3 0x1ba43928751074a 0x75c1728014929b 0x2546197830c929f) (w 0x8324a9c3030c5d 0x1cda4aac03907c2 0xff41f44957925a 0xa0403b85b692b3))))) (q (q (q (q (w 0x90415085c512b7 0x257e4a281a892bb 0x25861ba837704f6 0x1a0435588f90351) (w 0x4540d549638d9a 0x259e17d82e692cb 0x17aa4b4c2650ccd 0x80c2bd496b8b82)) (q (w 0x25be275864892db 0x6aa4b8c6150c11 0x7a24b9c3a311c2 0x1fc400a497586ae) (w 0x1cb4395497790e6 0x15144bdc6ef12f3 0x25fe3ab870a92fb 0x1c324c0c2b70761))) (q (q (w 0x261636789838e5a 0x15124c3c67f0db1 0x262e0d28989922e 0x216238fc7750e3d) (w 0x263e425898d8c9e 0x2646445864f10ed 0x52371c7730dc5 0x5ec3fac8770fea)) (q (w 0xe8a4c9c84b02f2 0x222c00a499592fa 0x1fac00a49979016 0x21e400a47eb90ba) (w 0x1f9c00a47f78fee 0x19f437f47e7908e 0xf4a4ccc6bb078a 0xeba4cdc5270a46)))) (q (q (q (w 0x267e335899d84d2 0x241a4bac35d12e9 0x1a04366490789c2 0x268637682790d9b) (w 0x5fe0c0800b02fd 0x1ba40c0c7750dad 0x1b724d1c3110daf 0x1ab418889a58d06)) (q (w 0x26a63b38714934f 0x26b625589ab8d52 0x1d8c4d7c7750e25 0x26ce49686a49363) (w 0xc4a4dac9870d51 0x524d2c6ad134a 0x1b423f1c82f0fc6 0xa741d746858d0a))) (q (q (w 0x20c419788988da3 0x26bc392482f90be 0x26e634186ac936f 0x7a24ddc4eb0c8d) (w 0xcbc45849bd844e 0x1aca4dfc83510c6 0x1b860ed86e10ee2 0x1b4a4e0c9ad0349)) (q (w 0x19de35b82d10cee 0xf12369c7f103d1 0x75c1c147f18dea 0x7a24bac97503aa) (w 0x19f435d480b9016 0x1cc142467d83b6 0x270e30a86468d77 0x27161d582610705)))))) (q (q (q (q (q (w 0x191c32486191379 0x1e41c149bd83a6 0x242439249c7870a 0x272e4bd83a29393) (w 0x16da4e6c24b04fd 0xaac1d549cf8496 0x24ce49981da93a3 0x16d24e9c6150c0d)) (q (w 0x26841d149d58ab6 0x27663ba870693af 0x151422289db8e4a 0x230c2c688c893bb) (w 0x278639c856c93bf 0x1aaa4f1c6150c85 0x279e22289e592fe 0x1b6233fc67f13c1))) (q (q (w 0xac41d746d991ca 0x27860df83ac91cb 0x279c0d549e9869a 0x1a0c386844493cf) (w 0x27ae4d681aa8d07 0x21524f6c2030509 0x15fa4f7c7d7071a 0x6aa4f8c3bb0782)) (q (w 0x1b841a149f391ee 0x92435d83868687 0x1f7c40a80148d77 0x127c0c8810c8dc3) (w 0xbf408649f581d6 0x1f3c0b5889c93ef 0x9e44a281aa93f3 0x25664ac85f093f7)))) (q (q (q (w 0x169a106c1d30419 0x27f62f785ed080e 0x27fe0fa82a30505 0x280609282df063d) (w 0x280e202840b0be1 0x16da502c6810ea9 0x13244124a0780f6 0x146444e4a09902e)) (q (w 0x175228cc7cf1166 0x7941b44a0b886a 0x79c1b5436986da 0xa3c1d2436d83c6) (w 0x283e49e85dc941b 0x28460378075019d 0x284e0f181e706cd 0x82a50ac2290579))) (q (q (w 0x7bc4504a178446 0xb241c14a199066 0xe1250ec2371437 0x1b641864a1f85f6) (w 0x1b6413d4a2184f6 0x28963b7866c9447 0x289e0ed80010d62 0x18e2514c5810c6d)) (q (w 0x23bc1d14a2b89b2 0x19b400048ef84ee 0xcbc3db466d8cde 0x74c105466f865a) (w 0x28b615b83aa8417 0x28be406832f1021 0x28aa518c1ef04f5 0x7bc2b74a2b8666))))) (q (q (q (q (w 0x15760ec855c9467 0x16e251ac6810db5 0x16d251bc07900f6 0x11b251cc2370b76) (w 0x28ee2f685ef080e 0x28f603a80770b71 0xe9251fc93d04f1 0x17042da4a41865e)) (q (w 0x24b649687069487 0x1992340c6810dd9 0x12742994a458c1a 0x29261258280948f) (w 0xe94340c6810ea9 0x292e30686688eab 0x9da526c5c10cc9 0x283c13b4a4f8126))) (q (q (w 0x294624d862a941f 0xe84529c6d7061d 0x295e17f866894ab 0x1cea52cc2210501) (w 0x1834333473b946a 0x16ec3354a358b76 0x29762c785ea94b7 0x19aa49ec93d04ed)) (q (w 0x1dbc3824a5f893a 0x298614385de8e0b 0x1e52531c5f110d1 0xa44532c821051e) (w 0x23545324a6784de 0x29a64d7875094cb 0x1ce2535c33310d9 0x12641e947398ece)))) (q (q (q (w 0x246e48d870694db 0x17ac2f7822d0b4d 0x29be27983d28b4f 0x18b2538c1e306dd) (w 0x29ce32186490606 0xb0a53ac4cf0c71 0xc42161c2c503c6 0x1692162c56d0e76)) (q (w 0x1cee32186470462 0x18da53bc22d0c91 0x9341424a798c1a 0x24f649e85de94f7) (w 0x8324cec99d1415 0xc8c53ec31f0446 0x1ea43cf801494ff 0x2a063a985e08f3f))) (q (q (w 0xf140008a250de9 0x7760ee8014944b 0xebc1d6822906d5 0x2a1623183d29507) (w 0xc8a543c5570c0d 0xb841c54a8985c2 0x26664cc81da9517 0xf4a546c49b0cc9)) (q (w 0xffc1f3404f809e 0x272e4e58542951f 0x14d629a83d10a6d 0x206229bc45b0a8d) (w 0x1d62548c80f0cae 0xb841c24a938e5a 0x2a5e24e8604952b 0x150a54cc24f070d))))))) (q (q (q (q (q (q (w 0x139c3214a9b8996 0x8c43234a9d8b3e 0x1b5c1d24a9f8c86 0x2a8633488268daf) (w 0x17d433bc67703b5 0x195c45142f185e2 0x69c4d584a89547 0x69c48b8542954b)) (q (w 0x2aa608b81a6954f 0xc7a555c2e10c15 0x105c5124aad85aa 0x156c3024aaf882a) (w 0x2ace4da81aa9563 0xe641d04ab5861e 0xbfc300862a956f 0x160430686349573))) (q (q (w 0x2af62bc86051577 0x17c255fc2b70bd9 0x26dc2a34ac18b1a 0x69a562c4ab1587) (w 0x6c41d64ac782ea 0x11ec23b8a249593 0x13d427783d29597 0x2b362c085f089df)) (q (w 0x2a12537c4ed14dd 0xbfc1c14a8588ba 0x2b4648b8546959f 0x26422a8ad38352) (w 0x2b5e0b481a695ab 0x160c26c89110c75 0x35401380569223 0x29641424ad981b2)))) (q (q (q (w 0x2a4e549872a94b3 0x177a56dc2e10c0d 0x114c2a24add88a6 0x2b86327881895bf) (w 0x2b8e17f838705cd 0x7a432485c90c5d 0xbfc57181fd062a 0x12142bd86050c16)) (q (w 0xf9c54783cf0802 0x16a2571c55b0b6a 0x187c30b81e90b8a 0x2b9e32b880e95cb) (w 0x824574c819152a 0x1f7c2bc857f044e 0x193c4134aeb8ab6 0xf4c577c61b15db))) (q (q (w 0x2b8c25c83e10c0a 0x106c03d881915d6 0x156c40a87df0b72 0x187c1734ae38016) (w 0x2b8c302860b049e 0x2b8e00587df0ab6 0x45425f84e10f41 0x2a644074aeb821e)) (q (w 0x110254cc8190cae 0x12b2578c54713b6 0x1c5c0d68af38a12 0x2bd638587570d56) (w 0x112422b85f11041 0x26d64da830e95ef 0x7a257cc5c1104d 0x2a7c39d82fb0b8a))))) (q (q (q (q (w 0xc941874afb8c8e 0x1cf42b485810c8a 0x12ac38c872d0dba 0x2bfe164880d15fb) (w 0x2bfc278811b0f41 0x130426f881707b6 0x1814304855715f6 0x207c40687df0c2e)) (q (w 0x2be657c882095ff 0x243638a890d0a85 0x2c0625489ab0355 0x1822568cad1034d) (w 0x2c0e30b84df15f6 0x160c582c4530bb5 0x193c41385c11042 0x16ec35287750ea2))) (q (q (w 0x2bac5818825034e 0x1f7c29c88191036 0x46c57e46a5903e 0x2bec26084f10f42) (w 0x1f7c30b86090592 0x69a575c80d103e 0x2bee09089ad935a 0x2be257ec53d0a75)) (q (w 0x1cf42b4864f0b06 0x1cb435681a695f3 0x209440c812115f2 0x1a9440b83db15d6) (w 0x16e42ab8163101a 0x20541f48a9900f2 0x2a2a352cae3103e 0x2ba435246ad849e)))) (q (q (q (w 0x2b8e2c8857a9533 0x113c2a34ae983fa 0x2c0e110820c95d7 0x2c1e30482e11521) (w 0x2b9c584c2e10705 0x1a9454c80791032 0x2a6657786048d4b 0x1a9635285ab1032)) (q (w 0x253c30585ad0715 0x209a548c8151522 0x182430d8b0b95c2 0x1a9400a8a9101ee) (w 0x2a82352c7df102a 0x2c1c57f4a918a2a 0x16b41c14aff8c2e 0x2c3655582e1160f))) (q (q (w 0x2c3e0fd83510641 0x2b9a548c50f1521 0x176a588c819161a 0x114c589c5431526) (w 0x186c4108a910b06 0x16ec32788270b82 0x35c0d78090962b 0x17140f482b901a6)) (q (w 0x114c22a88210efe 0x2a4416d85450892 0x4240ae4b178fbe 0x1cac58b82e712ce) (w 0x18242ab8af90e5a 0xb40198aef0c0a 0x1e8409584bf07aa 0x2c4458a84c109b2)))))) (q (q (q (q (q (w 0x1f7c29c88191036 0x1a94002800307a2 0x1bfe37f83c48213 0x2b9c1708aef0c11) (w 0x155c54c4ae79032 0x14940484a9995f2 0x104068855504d6 0x24c04c877f037a)) (q (w 0x2abc22084470892 0x1334267847b0f42 0x1c6425584ad0982 0x48454c872d0e1a) (w 0x206c40c8ae7101a 0x42440b83db15fa 0x1f744098aff104a 0xc24483d1103a))) (q (q (w 0x42640f86a5002e 0x2b8a386c8150839 0x2a660f485d503fe 0x15e4571c0390af5) (w 0x186c54c81e315ca 0xf442ad86050c3e 0x4263ef86a50212 0x1e82352c5570b71)) (q (w 0x247c31d4ae5825a 0x207c41085830ad2 0x2b9e2248544923f 0x15a257cc11b1589) (w 0x114c4abc5db12ae 0x1cb438c4aff8b06 0x2c56127894e9623 0x2454481c9030bb5)))) (q (q (q (w 0x2c5e40f88210b06 0x2c6639786f1156d 0x2c5a36fc6f30dbd 0x6a258bc82108a6) (w 0xd4c3244917922e 0x2c7626085429637 0x4241e985c715d9 0xd41064109902a)) (q (w 0x2c8618e831f163f 0xc7418f81e5163d 0x2c8e2c08956963f 0x1cea084c1091031) (w 0x29a42534b25892a 0x160c22983db0bb6 0x129a534c8251412 0x2c8a561c4531586))) (q (q (w 0xd8c39986490ab2 0x186437e81e90e46 0x130c39d87a1078a 0x69a261c4c70996) (w 0x171c58544c78242 0xf4c5378b249647 0x1cc43b786f4964b 0x183c2ac86f5878a)) (q (w 0x176c48a856908a2 0x1cb43a887630e7a 0x129c38987190eea 0xf4a389c3db0b06) (w 0x42440a847f1646 0x13042618a088e33 0x172c22983db1586 0x1f7c3ee8813083e))))) (q (q (q (q (w 0x11d42dd85f3103a 0x205c410881f0212 0x1cec53444c38e32 0x130c1e98491092a) (w 0x16ec40a8719102e 0x208440f810908ea 0x1c662c185688987 0x113438a89010bb5)) (q (w 0x160c1ed8713094e 0x15540de877e8e27 0x110238ac44915ee 0x1dd42dc87070826) (w 0x176c4ab87510aae 0x1c4c26787a10e2a 0x19642ea826904ca 0x16ec40e87dd1026))) (q (q (w 0x160c29c881707b6 0x20942d08aa11042 0x2c9424884950926 0x17cc40a8b2307a6) (w 0x130c40d810908ea 0x26a425444c3903e 0x130c2e08b0a8b43 0x1c1e07a831e8987)) (q (w 0x16542bd82230c91 0x1c5612885b88e27 0x240630c82d70c0d 0x18541e984930cd1) (w 0x1be41e24a698b8e 0x4245348aec8df3 0xf9a534c819102a 0x2a862bc857b0072)))) (q (q (q (w 0x24a62bc89290afd 0x2a62561c4b90211 0xf4424a84930cd2 0x140f281e3090a) (w 0x2b0c55083e70b52 0x24a408488150fbe 0x29a6261855b14d2 0x1c52561c58d0c85)) (q (w 0x8242bf4715883a 0xb6c38a800307ce 0x2a842c881e905ae 0x11fc24a86070ab6) (w 0x29a42e285c307a6 0x156c08488150fbe 0x185433341098986 0x42432788270987))) (q (q (w 0x29a630a86648e2b 0x1692576c7151031 0xb5c3044af7844e 0x45c3d04b238c32) (w 0x26dc2a04b258956 0x1bf41e249b78956 0x15a439183d9164f 0x18140ed85570d72)) (q (w 0x183430786110432 0x1d6448a863b0bc2 0x1cac396876b0e7a 0x160c58985410b7a) (w 0xbfc31743d988a6 0xf62307c6050c16 0x96c54043d98a2a 0x1d942df87670c23)))))))) (q (q (q (q (q (q (q (w 0x1dbc31a8b170e8e 0x156430287310c1a 0x20743ee88130aae 0x114c40f85830be6) (w 0x143c33245bf9042 0x18343ba87250a82 0x160c2b489210e6e 0x1cae4108453103e)) (q (w 0x150448a850f1489 0xe0a3a3c7250ec6 0x248633387658bfe 0x1caa522c99b0cd5) (w 0x1d222dfc3db0b7e 0x1354268872b84b6 0x1d443a385db0bc2 0x209c2c1881d1026))) (q (q (w 0x1d2648786348e8f 0x199c287860d0a82 0x114c41385830cd6 0x16da540c821103e) (w 0x49c00a841b049e 0x15a41ea84bf0256 0x1bf439187330ab2 0x135426887a1078a)) (q (w 0x203c54084c109b2 0x1f7c3ee88130cae 0x160c2f98815103a 0x114c3a387750e6e) (w 0x193c40f841f1042 0x209429c881b1032 0x1f7440983d88837 0x209420f881f103a)))) (q (q (q (w 0xf642df882687b3 0x208420f881f1412 0xf6620d8817104a 0x193c20dca45104d) (w 0xf4c57683d91036 0xf6640c8109102a 0x6aa2dfc4610bdd 0x1abe379810f0d5e)) (q (w 0x26422189db0a89 0x140422146fd88aa 0x209a3bac5450e6f 0x10cc3efc64f0cd6) (w 0xf4c08487150b4e 0x6a21ecc3d9102a 0x1c2e38587570d56 0x206238ac099088a))) (q (q (w 0x199c41343d987b2 0x4841874a098c9e 0x128e08384a2948b 0x1072540cb190a85) (w 0x2bb62da85b300fa 0x2c5e40f87191041 0x2044517833f15c9 0x186c291866495cb)) (q (w 0x20645778a089633 0x1c321ecc10907b2 0x2062386c3d100fa 0x1c341e9842d0fbe) (w 0x27542ad85b3102a 0x151a1ecc10907b2 0x16342f5470d8892 0x28260f5856a8fbf))))) (q (q (q (q (w 0x42440a8ae10835 0x2b8604c81a88837 0xe92577c3d50889 0xd418e4b29865a) (w 0xd3c3234b2b863e 0x15761e0855c965b 0xbaa4fbc0ed13ed 0x74c10442eb83ae)) (q (w 0x12161df84848413 0xf9a1f5c3bb07d5 0x75c17443e78776 0x121e1df848685d3) (w 0x1072128c1d504a1 0x74c107441d877a 0xfa61dd83e8841f 0x24aa173c1d705cd))) (q (q (w 0x75c4b3492b877a 0x29961ce8a6492cf 0x2a3a50bc1d3142d 0x74c4aa4a8f8776) (w 0x161e2b0858692ab 0xf7a309c5650c25 0xed420c43df8766 0x8f60e6823c8833)) (q (w 0x162a2c4c5610b11 0x73c168458b8ac2 0x7c60e581f085a3 0x7ca23ec3b708f9) (w 0x7442ac41f38396 0x15660948b0e83a3 0x2aba178c56505e1 0xedc5654aaf876a)))) (q (q (q (w 0x25661dd8958876f 0x2a62565c4cb15f1 0x19e40004a99800e 0x19ee33d80008cf3) (w 0x2338c6710001 0x19d400046738ce6 0x19d635881da8003 0x76a358c6b303b5)) (q (w 0x1adc0ed46b38d6a 0x76e35c81da8d6b 0xf1235bc6f70789 0x1dcc35043c58df6) (w 0x1a663b386988d43 0x1a6a348c7570d21 0x1bcc34e469b8e5a 0x1a8e37986a28d3b))) (q (q (w 0x1b0a35cc76f0e61 0x1dc433846c38ede 0x1ac63b886b08ce3 0x1a2235bc7710d6d) (w 0x1d8433946898ec2 0x1ace3b086b28ce7 0x1a2a379c7610df1 0x1d3c000468b8e9e)) (q (w 0x1ad63a786b48003 0x1a3a1e2c74f0789 0x1c8c33c468f8e46 0x1bde3918b268cf3) (w 0x19ea360c6e70d81 0x74c00a467b8dce 0x7860f0801483a7 0x520ecc1d90029)))))) (q (q (q (q (q (w 0x75c00a41d583aa 0x77e0ef801483af 0x52373c7fb0029 0x1ffc00a46f99006) (w 0x1c8e3de80148df7 0x52396c8070029 0x1c0f440158efa 0x3600681e8800f)) (q (w 0x7a2008c01103d1 0xee40e841e98fda 0x125455c41d18abe 0x7661e081d88773) (w 0x1be22afc87b0dcd 0x21fc37d46e79106 0x1bee3e487228df3 0x52391c8870e59))) (q (q (w 0x73c17840158f12 0x1cb603c8a0685e3 0x3ec0eb83e50909 0x1d3e18b89668e63) (w 0x75a3abc03307d1 0xe823b0c00d000e 0x10e42f74767871a 0x1dc619f83a48edf)) (q (w 0x1dce00280f514fd 0x1df61d186810bbd 0x12a236ac6790da9 0xc3a3c4c6391362) (w 0x5ac26347bd8dbe 0x1fee2498a968fdb 0x1ffe30384950c15 0x19f2401c06f0335)))) (q (q (q (w 0x185c5614807872e 0x2a5e50285de9363 0x121255cc0f50909 0x81c1904af981f6) (w 0xe9447e863a961f 0x2c9e33d871091fb 0x3400880070dc1 0x2cc623a8608965f)) (q (w 0x177a599c237159d 0x1c2c2214b3588ae 0x2cde04c84570e17 0x2a1a59cc16b1551) (w 0x15cc18e4a878592 0x1aa426785a09677 0x2cf61f286e08b43 0x2a9259fc2210639))) (q (q (w 0x13b44d84b41822e 0x1e2608d87889363 0x2d0e41186531031 0x24b42204b458836) (w 0x17142f7492d8bb6 0x67c06383ae968f 0x29862dd8a609693 0x6925a5c66b075e)) (q (w 0x9942ea41a59356 0xc941d54b4d8b72 0x5ac3df4b4f850e 0x168608b85a096a3) (w 0x74a5a9c11b0951 0xccc3c44b558062 0x133c08b8b008f13 0x2d5e52586389603))))) (q (q (q (q (w 0x161a5acc9af0ec6 0x24722c3c6b10e82 0x2644e046b1899e 0x7f402a474187b6) (w 0x1a042f0491d82ba 0x3ec3b949c1874a 0x23543b887a08ee7 0x6dc0dc81b31022)) (q (w 0x2d6e16483848ee3 0x42a5aec34d1591 0x2d7e0d1819f01d6 0x17f42d384331499) (w 0x143c3354b618ab6 0x93c59e892896c7 0x120c08489d50ab6 0x18745974b3d87b2))) (q (q (w 0x17ac526859116cb 0x10ac21682450b4e 0x205457685b30b6a 0x14bc1e94b678212) (w 0x2dae3358b698a5a 0x2db640a816b0f7e 0x128e30d847f0945 0x96c17a82191265)) (q (w 0x160c589863b0bc2 0x12645464933922a 0xf842c78578951b 0x2dc617f838496df) (w 0x15e25b9c2bb075d 0x156c5b74b7587c2 0x10041fe85ea96ef 0x17bc20385ec96f3)))) (q (q (q (w 0x2df615d85f096f7 0x16ca5bfc55b0c1d 0xbd43094b818ab6 0x11fc3024b838c76) (w 0x2e0c31a4b858c36 0x2e1e026815e9707 0x19ea5c4c3e10af9 0x11142208063003e)) (q (w 0x12ac071847d0e22 0x1c84290401f894e 0x18c20c40e38de6 0x69a031c4450882) (w 0x109c3954419821e 0x109e2c185db0bc2 0x110a290c67d0e89 0x183430346f38826))) (q (q (w 0x1c862c089048e23 0x1cae2bf84010af5 0x2c7a5c5c5c10cd5 0x293258fc62f12a6) (w 0x150249dc5c11276 0x1c9c2208b8d8a02 0x129c38b89a912fe 0x2e042168aec971f)) (q (w 0x17fc3334b918ab6 0xf0c5c14b93870a 0x19f43a6875f11a6 0x18ec12d821905ea) (w 0x281447d85e1122a 0x150458987290e4e 0x26240d342198b06 0x1014205896a85eb))))))) (q (q (q (q (q (q (w 0x2e56199830e8787 0x2e5e16482e1101a 0x114c3ee881d0431 0x2e0a5ccc821103e) (w 0x1bdc3a9875d11f6 0x8642898511084e 0x105437a44278b06 0x160c57f892d03a2)) (q (w 0xf5452d86f588a6 0x234c39c86108ebb 0x4243354611962e 0xb6c303492d904e) (w 0x17245978aff8c3a 0xf844828aed0b2e 0x2c5e1e688150ab6 0x25e42a285050831))) (q (q (w 0x176c3ad8759125e 0x193c413866b0b76 0x744504803a8833 0x1bdc22187330126) (w 0x276432985130a02 0x2074023854511ba 0xe0a504c3ed1026 0x93c2a28a910c02)) (q (w 0x1d644bc8a090dc2 0x203c2dd85db0ea2 0x114c32988230cae 0x19942fe8aec9523) (w 0x205425f84831522 0x209c58b881f079a 0x203c32988230c9e 0x10643ae88190cae)))) (q (q (q (w 0x130426884d90f42 0x2c5c40f8583084e 0x2084229892d07da 0x1f74409881d1716) (w 0x209c32b880f104a 0x206432988230c9e 0x2d841e9441995fa 0x20541ec8b6708fe)) (q (w 0x17f433344278b82 0x5ec1c3475d95da 0x1842548c24f125b 0x1bdc399874b03a2) (w 0x1354268841f0dea 0x207c5cc83d30b06 0x20541ec8b3d08fe 0x193c4128813103a))) (q (q (w 0x194c4118657101e 0x1432308c82108a6 0x237c38f81a9087e 0x207c229841f0e8e) (w 0x11fc5c8882107a6 0x109c3088b6d08ea 0x209440a83d90212 0x194c4118657101e)) (q (w 0x143c40c864f104e 0xe92213cafd0832 0x237c4088ae50dd2 0x2cbc0d3859d157e) (w 0x16dc1c2824502c6 0x107430e85ff021e 0x2a4433384bf050e 0x2de41e18b7b15da))))) (q (q (q (q (w 0xf3441288150b82 0x4ac09386e0887f 0x5e407f80fc8a1b 0x12fc1f186e1129e) (w 0x130426c87a10a1a 0x10fc41084530432 0x20943ee881d102a 0x208c58b881f0a1e)) (q (w 0x209c5488afd0ca6 0x14f41e685330c9e 0x203c20c8427079e 0x282207ec8190cae) (w 0x1d443ac87a112f2 0x8642ed84d109b2 0x170441084530b06 0x12ec370875d0b76))) (q (q (w 0x2a4407e84830972 0xf3c58b8533103e 0x10642878427079a 0x193c4078823104e) (w 0x2bf440c86570ca6 0x1f7440e88150a7a 0x13d459240fd904a 0xf6c25542198982)) (q (w 0x109e482881e8833 0x109a21fc2450ba9 0x1dfc04c844507b6 0x1124232840707fa) (w 0x16e421f85b2884f 0x14361228386887f 0x25ac576858f0ab9 0xb8418e46118b82)))) (q (q (q (w 0xc9451781eb0deb 0x1bc446e83a50ada 0x236446a875b0ea2 0x199a38fc5831022) (w 0x1d4c2e488fb14f2 0xc9411485e10582 0x1d1e1d783ad050e 0xa6408d811903e1)) (q (w 0xe94255856d0d82 0x1bc44d788dd0e6a 0x247c3b6876303a2 0x207c2c1833f0c76) (w 0xc9436441199042 0x69c1d2880d021e 0x199a0f8c16b0fda 0x7c440888e516ca))) (q (q (w 0x15a439f86f1125e 0x155c40f87bf07b6 0x16042ce852b050e 0x15542f78aed1722) (w 0x203c1e185c112d6 0x2c2c40a84630cae 0x205c5a1841b079a 0x3f440d88190a72)) (q (w 0x109e213841a83e3 0x207c3a88b4b11b1 0xff4213890513b2 0x106c224840708ca) (w 0x24542ab8710884f 0x248c3b18b970ad2 0x1c6c38b89af0dbe 0x207c2c183db0432)))))) (q (q (q (q (q (w 0x102c3d08905022e 0x106c26084f507fe 0x109e21385548433 0x181430382e50909) (w 0x13d65c8855b0cc6 0x57c0b080e90219 0x1e8426781188d83 0xec440886c10233)) (q (w 0x103c0f28231045a 0x1b261e788250b46 0x1c463bf84570e3d 0x5f40ac89f70709) (w 0xfac0018005006e 0x1c7e1e7804d0822 0x152c40887110232 0x13d440f83db0d92))) (q (q (w 0x109c2958815079e 0x209432b880f0432 0x205c0f888211032 0x2d0c2f9841b0a72) (w 0x46607e881b1616 0x20843bf84570e8d 0x133c5988b408e23 0x2cbc3d0861d05b6)) (q (w 0x8a438882af0e3e 0x1b2408c83ad075e 0x13d440f858307b6 0x14ac2a587bf02d6) (w 0x195c4078219084e 0x205c40c81f11042 0x17cc41288150a72 0x2d0c20d83cf1616)))) (q (q (q (w 0x2c2a08cc0fd1036 0x1c842f041f19716 0xf541ed8a05103e 0x115c57087150d56) (w 0x23543df877f02d6 0x206c0df81b3037a 0x86608c8b4301fa 0x1aa42ad88fb1579)) (q (w 0xf541ed8aa9103e 0x12a425584750a12 0x45c41284cf1686 0x1dc45a881a6884f) (w 0x109c38d86f1125e 0x206410c87a1022e 0x46407e881b104a 0x205a0f8c1f11042))) (q (q (w 0x3f440d81f10a72 0x3f440d81190a9a 0x18c38287f081fb 0x4661a783aa80c7) (w 0x8220f8c2bb0bdd 0x8662bd85790072 0xf4a213c59907a5 0x2dd227ac4e709be)) (q (w 0xffc55046c98b26 0x13c41e947058af2 0xd841d8471189f2 0x126421988d68e43) (w 0x1d2e2e185ea8e8f 0xf4a3a9c5c90cd5 0xd8432447718b8e 0x188c1a486448f7f))))) (q (q (q (q (w 0x204e31186688fbb 0x20761c380f705d1 0xb7c19148258706 0x12542ba84be91af) (w 0x4b432486470642 0xd2432348d986aa 0x28261698384923f 0x1922517c5951635)) (q (w 0x17042cd85ed0452 0x2af613082bc94f3 0x18b2572c3cf1689 0x2032576c5a503ca) (w 0x167c5974b178236 0x25aa592c5c9168a 0x25ac4104b31950a 0x2a3a59ec44908a6))) (q (q (w 0x12d42bc4a8f806e 0x1d2e542874a968b 0xffc38284b107b1 0x2d2e40a89050ab6) (w 0x247a5a8c4490bdd 0x1c4c10c491f8c32 0x4245c88a6896c3 0x1512084c8150b26)) (q (w 0xb8447c4b659526 0x2db608a81a696cf 0x1822587c129161d 0x199a5bac61905b6) (w 0x205427a8b838b8e 0x2d0c58580fd0c2a 0x155c4918568902b 0x3ec25386070e2e)))) (q (q (q (w 0x11d4248848507b6 0x102c08483d9103e 0x205c30a84c10b02 0x1e841708b168213) (w 0x11d41ec860909f2 0x2e3c40784ff136e 0x207c1ed84c10cae 0x206c0848b4b167a)) (q (w 0x2d0c58580fd0c2a 0x42640c8815102e 0x130c2dd8b650bb5 0x185432185811036) (w 0x2d0c084881b08a6 0x199a084c0fd1616 0x170433343d98b9e 0x2d0c40ac6150f43))) (q (q (w 0x42441080fd1616 0x42428786688213 0x3f45a18b0b0c2a 0x181457c86068213) (w 0x207e1708b209037 0x16b4410c2fb0705 0x195c4078667164a 0x2b9429c88191036)) (q (w 0x2c2c30a86430c8e 0x2d0c084841b09e6 0x8b42d240fd81fa 0x106e2e183d28213) (w 0x199a279c26504a1 0xacc2f7480f8b92 0x132c5a94ae58b8a 0x19241aa8b6095f3))))))))) (q (q (q (q (q (q (q (q (w 0x2c5e54985de9617 0xf4c592c5c70cd5 0x129e4d784a6967b 0x14ca487c90f0a85) (w 0xa6433e4b43879e 0x58c0d44b4b852a 0x2d8609081aa96a7 0xeb25b2c1b50759)) (q (w 0x14240d34b8f869e 0x10b45364b978952 0x2e6e30b86049733 0x2a341e94b9d88fe) (w 0x17c21e1c5c10786 0xac02a4a8d8452 0x2e8615885ee973f 0x2c2a5d1c2dd0c11))) (q (q (w 0x151a585c55b0b1a 0x24a25d2c5db1526 0x151a5d3c5790816 0x173433547498e92) (w 0x16541b186489753 0x2eb654985e09757 0x12a25d7c45b0a6e 0x253c1c2447988f2)) (q (w 0x2ece08d83109763 0x191a59ec99b1679 0x171c3324bb58c46 0x2ee608a8ab4976f) (w 0x19225ddc61d0cd1 0x126c3164bbd86be 0x2c5c29b4bbf8c8a 0x10c40474bc188b6)))) (q (q (q (w 0x2f162c085e09787 0x8f25e3c55b1251 0x20ca5e4c6750d86 0x147c5404bcb8c9e) (w 0x2f3619f883e9503 0xe2a5e7c72f0a89 0x156c2dc4bd18496 0x2036524880c97a7)) (q (w 0x19ea4ccc4d11331 0x19d25eac16d02e2 0x19e25ebc289051a 0xf4a5ecc16f02e6) (w 0x76a5edc5290a4a 0x1f8a5eec289051a 0x19f25efc011001a 0x1c5ef4be1867a))) (q (q (w 0x126c248860497bf 0x2f96054828297c7 0x2f8a5f3c24b070d 0x12442424be98ab6) (w 0x27ae08b89ea97d7 0x1d2e276874b14dd 0x2ae25f6c1f90af5 0xb6c1c14ab98922)) (q (w 0x16d4217841c97df 0x276c2214bf18b72 0xad41ae83b097e7 0x2fde1ab83ac97eb) (w 0xe125fcc2af075d 0x5e40ce4bfb85ca 0x160c47e41038206 0x3ac0d148fd8522))))) (q (q (q (q (w 0x103c56c4bfd833e 0x19aa56cc0d90466 0x89c1074bff84d2 0x2e042ad8b4c9803) (w 0xb6c30c8606969b 0x30160fc827e9807 0x301e1c380f70705 0x176a604c16b0351)) (q (w 0x260c22684410846 0x302e46e87510e7a 0x1cea606c7390ad5 0xba2576ca7315da) (w 0x16ec2ef4c0f85fe 0x78c15089fc9823 0x305634282769827 0xe9260bc42b08d9))) (q (q (w 0x3cc0eb49a39346 0x181417f82e69833 0x23ec31b4c1b8c16 0x307e12a8a26983b) (w 0xc8214bc29703b5 0x74c1424c218406 0xcb44d14c2383aa 0x15fc11382089347)) (q (w 0xe341d14c258af2 0x30a61f08c24984f 0x9e2615c3e50afd 0x13cc2d94c2d83de) (w 0xb40af44f38b72 0x30c61ea856e985f 0x199c619c4390a65 0xa4c3c14c358cd2)))) (q (q (q (w 0x30e614889a2986f 0xeaa594c2911651 0xcc2bf4c3b8562 0x16042ee4c3d8062) (w 0x310601b857e987f 0x15ea621c1ef1155 0x11245664c458b1a 0x311e2e9866a959b)) (q (w 0x83220dca030835 0x1af40f94c498aea 0x185456d46bd8ce2 0x31362cc85ea9897) (w 0x2e0c1df84f51035 0x2e0e5f186150c0a 0x2a7c17d880f0ec1 0xefc07d8b830c8e))) (q (q (w 0x2e0e30a86070c0a 0x10be2da842f0b71 0x283a627c4af1035 0x193c4374a0f8522) (w 0x193c44e4c5190c2 0xf6c2224c539166 0x315e22b85e098ab 0x232462cc64f1145)) (q (w 0x2e962298ba498b7 0x20d262ec64f10c1 0x115c3c74c439886 0x114c5f9854698bf) (w 0x31861c382e697e7 0x268a631c3db13d5 0x193c4614c6583de 0x2f2c4204c679142)))))) (q (q (q (q (q (w 0x31ae229854698d3 0x1812636c64f1081 0x27ca627cbe3189e 0x8a43224c6f822a) (w 0x31ce2e285b498e3 0x16e41c3807b0839 0x1d841228c75885e 0x191c4b38a9f05f6)) (q (w 0x313c1df860701f6 0x48455a49678c0a 0x31de2298442989f 0x1b9a33fc67f0e11) (w 0x2d8a384c00d000e 0xa743b04b638b76 0x1c3f34c798546 0x74c13f4c7b801a))) (q (q (w 0x7a4006800703aa 0x9fc0398b5498fb 0x4463d4b558502 0x31fe6038b5498f7) (w 0xe1a63ec01118f9 0x320611f8c7f98fe 0x320e333849d0c55 0x1c00680110fd5)) (q (w 0x32161508b548fd7 0xd9a643c90f0c71 0x322611182fb062a 0x15fa645c72b07cd) (w 0xf6c42f4c8d8ab6 0x156c2bd4c8f90ce 0x324e30a82e89923 0x3256114822304fd)))) (q (q (q (w 0x320e2e48c830ea5 0x121264bc8dd0ad5 0x326e3048c998926 0x56252fca5f0c55) (w 0xf6c2534c9d808e 0x327e2e485b4894f 0x297c3144ca18482 0x145428b87da8c53)) (q (w 0x328e2e289fc94bf 0x1e72652c3d108d9 0x1eb2653c7d909b2 0x2442654c8a709b2) (w 0x2a142f84cab88ae 0x213428b87c2995b 0x32c62e085ec995f 0x151a557caaf0885))) (q (q (w 0x147c4544cb388aa 0x11e265aca5f0f9a 0x10541db4cb7921a 0x92c41043b7882e) (w 0x32ee1258bf09973 0x26da65ec24b0b71 0x32d428c49b78996 0x32fe1258c948a33)) (q (w 0x1822660c35f0761 0xeb2661cbfb01f2 0x14e42424cb99972 0x2f0626c8bc0998b) (w 0x16da5f2c1f717c9 0x11941e94cc7846e 0xd41414cc988be 0x306660c8ccb805e))))) (q (q (q (q (w 0x14ca666c321063a 0x12745b484331336 0x9943358969199f 0x334e1208c7299a3) (w 0x1914323840b15ed 0xfec00d803e99ab 0x32961e78ca48037 0x11c623883cd08e5)) (q (w 0xbfc56780790709 0x994134827e88e7 0x33662c185dc99af 0x17fc2ae4cdb8522) (w 0x337e026815899bb 0xfa52dca5b0bbd 0x151c22283fb003a 0x19aa01fc4550172))) (q (q (w 0x17b21fdc667199e 0x188c3334ccf8b1a 0x338e1af83aa99c3 0xf4a672c4b70641) (w 0xffc4824ce788ce 0x1424243ff8816 0x261413c4ce987ce 0x1e26267878899d7)) (q (w 0x2e0a676c32105cd 0x163c1e94cef8ab6 0x164c1e94cf18b86 0x33d61a7831c99e7) (w 0x33de42b84cf0f49 0x1eba67cc34f0c91 0x22c267dc4c9099e 0x33ee67d87b70996)))) (q (q (q (w 0x33f644784d90f55 0xa8c67fc34b0761 0x180407d82ea9a03 0xf6c2b64d0385fe) (w 0xf3c1e8846e9a0b 0x33ec67e88989a0f 0x33f614e83aa99f7 0xbaa684c07504fd)) (q (w 0x342e190831d01e6 0x57a686c3e9097d 0x256a022c0450256 0x3424141495b849a) (w 0x343e21e808e9a13 0x6740d1866b00da 0x191424d841a9a23 0x89c141441b8c92))) (q (q (w 0xd844f04d13845a 0x345e1b083ac9a2b 0x24268cc24b159d 0x2940d64d1b80e2) (w 0x347e01480549a3b 0x6aa690c10502c1 0x2940d44d23814a 0x26561c689949a4b)) (q (w 0x349e1e683d109f5 0x2f0a259c4b31571 0x6c45fb4ab980e2 0x34a60dd8bf49787) (w 0x6a5ccc3bd1731 0x6c468b401b842e 0x1d860088760842f 0x128a398c3bf0e61))))))) (q (q (q (q (q (q (w 0x79c64144a389c2 0x236626f88d889c3 0x2c2308c3c70c21 0x4e2057c0af0006) (w 0x1072058c137000a 0x4de2d985b500fa 0x128a09cc1e90ec1 0xb9466144a38a5a)) (q (w 0x2d260da8b488ec3 0x1d72308c3cd0c21 0xdb41d5475d877e 0x1ffc31786069907) (w 0x345e2e0883a9987 0x24142ad8ae307cd 0xe42ba8c0095c7 0x34b61a283aa9a57))) (q (q (w 0x1de2697c4550f35 0x34b463e4d3188aa 0x34d639a81d09a67 0x2cba69bc42b0839) (w 0x832597c34b068a 0x230a175c2eb000a 0xbc1904d3987b6 0xc841018cd49a77)) (q (w 0x15ec39585a89a7b 0x16cc2098c769a7f 0x160c4674d418b76 0x1fec40d4d439186) (w 0x16cc03e82509a8b 0x14842c44d478b6a 0x1626250810a8a43 0x35262da842f0ba9)))) (q (q (q (w 0x352e45f85831195 0x32aa611c0111845 0x443914d4d8672 0x15fa391c007001a) (w 0xf6c45f4c8b9916 0x243e487863a9a9f 0x15a6a8c0f102f9 0x10f40484d53881e)) (q (w 0x355e07883849aab 0x19aa6acc12d063d 0x18a41ec4d5b8b9e 0x9941c14d5d8b9e) (w 0x207c11086f49abf 0x3400881d8903f 0x8dc1c14d61800e 0x359616981389ac7))) (q (q (w 0x1e5a6b3c01103a5 0x1ad43724d6988ae 0x1b9615183aa8d6b 0x1ec0be4d6b86be) (w 0x18da6b6cc07070e 0x92c63f4d6f8b06 0x35ce22d8b169ae3 0xf041de83c9087d)) (q (w 0x59c0b2867a887f 0x27b64f6855c9aeb 0x35de15782b51ac9 0xb8437a8035063d) (w 0x7ec6b2831e9af3 0x2d2c37f4d7b806a 0x35fe31486669afb 0x36061228b0909c1))))) (q (q (q (q (w 0x34ea6c1c4cf08f1 0x10143244d3b8062 0xb4c3164d85880e 0x3c418f4d8785c2) (w 0x362e13485b49b13 0x4bc18f4d8d9a92 0x3646101831c9b1f 0xc7c19081fd1ac9)) (q (w 0x36560fe8c8a9b27 0x7a6cbcbbf19f1 0x2c74324401f87b6 0x36660df83b0963b) (w 0xd4c6b04d9b86ba 0xd943234d9d8692 0x34008879e9b3f 0x7d41904da1800e))) (q (q (w 0x8fc6034da386a2 0x4400381d49b4b 0xd2c6b08cc29b4f 0x17342364da9869e) (w 0x17ba6d5c5ed0be2 0x239c13c4dad87f6 0x199c2f286449b5f 0x36ce0b487cc9b63)) (q (w 0xeaa6dac1a91296 0x163410c4db19b62 0x36e60ea8a429b6f 0x7a4008800d000e) (w 0x28b46d886231ac2 0x31ea6d8c3ab0562 0x18543224dbb8caa 0x36fe32b888c9b7b)))) (q (q (q (w 0x37063d686530f69 0x370e45786531139 0x36e26d9c1751b65 0xd641af81e91ac2) (w 0xd7c1ac80071b62 0xd641af800d1b62 0xd7c1ac80111b62 0x4543d54db99b62)) (q (w 0x18fc6584dc58242 0x36e41588db10cce 0x7bc1624db18b82 0x36e6219846c858b) (w 0x1bec3fb85170fe9 0x3400880071b8f 0x4400387f69b93 0x1b40474dcb801a))) (q (q (w 0x1f0a6e6c1a3033a 0x45c4244dcf82d6 0x45c4184dd18f4a 0x252a6e2cdc50f46) (w 0x526e9c277128a 0x272413b4dd5801a 0x1c2600887089393 0x25c6ebc1ef13f5)) (q (w 0x1e943c18851022a 0x9dc4c284429bb3 0x20fc0f788c0930b 0x377605289189bb7) (w 0x4c0c14ddf95be 0x2942234de1801e 0x4841884de387b6 0x9d40308c1e9bcb)))))) (q (q (q (q (q (w 0x1d5466d4de784f2 0x183454347558522 0x1ce431b89510ad6 0x327a543c8fb130e) (w 0x9145844c9f848a 0x37ae11b82749bd3 0x37b637488df1a49 0x9e26f7c2910745)) (q (w 0xcb41d04df1814a 0x37d621e85d49be7 0x37de093812b03a9 0x37e6459861d115d) (w 0xd42398d5703a5 0xbfc181831d063e 0x37f605289fa9bf7 0x37e26ffc6571139))) (q (q (w 0x37e644e86530c9e 0x3806147809713e5 0x235653388d510d1 0xb9a701c229057d) (w 0x8ac15f4e058016 0xeba703c0d501a2 0xc5413f4e098552 0xf2c3074e0b8706)) (q (w 0x1822706c3c1077e 0x294c5944e0f85c2 0x92c42b4a53865a 0x79c5384e118cae) (w 0x7c62e081f094e3 0x335a709c8df0d2d 0xe4c4034cd78406 0x3856329888c900f)))) (q (q (q (w 0x8f23afcb4b0ebd 0x1dcc242406180c2 0xa7c15286d29697 0x9d403082789c2f) (w 0x2bae26a8aea80c3 0x2a862bc83fd1541 0xa2c19883290cf9 0xca60bc89768517)) (q (w 0x2232198c72b07a5 0x93414049778c9e 0x15fc61e83e69c33 0x35045824e1b8e56) (w 0x387627b86469a83 0x17ba70fccf10bdd 0xa843694e2188d2 0xa6c62b4e23854e))) (q (q (w 0x182c3ff84849c4b 0x38a6110820e9c4f 0xa0a715c1b1075d 0x1c9456f4e2d8126) (w 0x7ac13f4e2f91be 0x18641ac86469c63 0x38d608f866c9c67 0x32c271bc2fb13a1)) (q (w 0x2dec5b44e398b22 0x151271dc5cf0cd6 0x28144bc85df16c6 0x28a25b1c6ed0dde) (w 0x36fc4244a298c1a 0x38f62ad872a9b7f 0x300271fc4d10dfd 0x237c0d44e418062))))) (q (q (q (q (w 0x237c1bd81a69c87 0x391e2cc8cac9c8b 0x13dc3108cc90aa9 0x392e30a86689c93) (w 0x280c5bd86630c85 0x104c59b4e4d8b32 0x39460b48ae09c9f 0x2442729c35713c1)) (q (w 0x2dec6d64e5588a6 0x1cbc4978ae09b5b 0x114c17a4e578a8a 0x396e23081369cb3) (w 0x15ac2b783f30b15 0x280c21c83d287e7 0xc2c0d5458b8bde 0x74410d856a9cbb))) (q (q (w 0x19ec33687350cea 0x9d413d809d0142 0x47471a40a183de 0x397e0e8856a9c6b) (w 0x38d40d64e618e66 0x39961ac83ac9cc7 0x9d22b6c5d90ad9 0xb341bc80a10512)) (q (w 0x60446e89510596 0xe8432a86e91212 0x17341e940a183de 0xb3605288168597) (w 0x17ba1bcc0fb05cd 0x186c19845d98b82 0x12642c543318ab6 0x399e4a282768b17)))) (q (q (q (w 0x16da645c55b1915 0x109a734c26104d2 0x109e2f785f10ba2 0x1b4a2e8c46119cd) (w 0x3062673c2b90566 0x80c610831d1a12 0x308618186669833 0xfea666cd091999)) (q (w 0x102c0844e6b96f6 0x2da2084c9c31b7a 0x270c6de8e4b0816 0x169420586469cdb) (w 0x29723eec7dd0c46 0x171c1984a5d88ce 0x39be04d878a8663 0x163e2c784670be1))) (q (q (w 0x2daa738c4a10c55 0x13e43244a5d94ba 0x17b25b5c3550b26 0x1bcc2db4e738462) (w 0x39d6052894a8de7 0xc8273bc59d07a5 0x39e60d581eb021e 0x2c8220dc41b0bd9)) (q (w 0x39ee1a7858d0556 0x39f6437828f11b5 0x21bc420832f0741 0x3a0632788a69cff) (w 0x19344524e83919e 0x194c4664e858c9e 0xb84743ce851152 0xb4636a82d09d13)))))))) (q (q (q (q (q (q (q (w 0x14ea36ac02b02b9 0x343c0d04e8b894a 0x29061478a409a1f 0x9ca48cc9190a8d) (w 0xe1c190823703d6 0x6a40d58163021e 0x24b2139c685125e 0xf542be492d8492)) (q (w 0x340e983229d1b 0x35940f48011000e 0x3a4613181a09d1f 0x5de339869f02ed) (w 0x9ea339c64f0f99 0x8dc34fc1ab128a 0x3a5623a8e0e9d27 0x27ea74bc265070d))) (q (q (w 0x23840d44e99812e 0x9c414180fc91c3 0x9c6143809303d6 0xb460e780e505a1) (w 0x131a74dc59b0be1 0xe1a4dac121136a 0x1ad41cd4e919d22 0x13fe27f8aa48737)) (q (w 0x16da35ac55b085d 0xf6c51945cb8b96 0x2a962cd841a9467 0x180c4b34e9d8572) (w 0x19413d4e9f8c02 0x3a8e03c8b089d43 0x1fda752c2450b95 0xe1418f817b0252)))) (q (q (q (w 0xadc5524ea79402 0x11542298794954b 0x3aae239800c9d53 0x1a92756c16b154d) (w 0x9ec2b78413046e 0x1a960f783db1bc6 0xe1222cc4591449 0x10f42d94eaf831e)) (q (w 0x3ace327878c9d63 0x13ea75ac64f0f59 0x191424c8eb78816 0xa7c1404eb98c8e) (w 0x29413d4ebb847e 0x3afe05481d69d7b 0x1e8e3378bcd0f45 0x19be3378a6b0f4d))) (q (q (w 0x5da535c1eb1d19 0x12946e24bcd8fe6 0x1eb432787b89d1b 0x3b0e1228c729d83) (w 0xa0a762c1171a45 0x369a763c2a503ea 0xba26d3c1e9001a 0x5e40c788131c96)) (q (w 0x188c1ad86469d93 0x6842e3808e9d97 0xba4132800b01fe 0x572766ce4b0cd6) (w 0x188417489f701e6 0x12c1b18a9f1386 0x185440d4ecf9d96 0x3b2c76781389da3))))) (q (q (q (q (w 0x392c61984c29d9f 0x12c1b1815c9da7 0x3b5e54f8d609dab 0x3b66008800d02f9) (w 0xf4a76dc6530fad 0x16645b48edd9752 0x3b7e32386490c42 0x27604e8e350fe1)) (q (w 0x3b8609186710d29 0x1e52771c5c1118d 0xd1c7474ee58b82 0x37ec3334ee786a2) (w 0x3b9e773831e9bf7 0x22ba756c5171d59 0x372a774c2e10ca6 0x19ac1328351068e))) (q (q (w 0x3ba475783831d4e 0x134426a84589d4f 0x6a42a1854502e6 0x47c08e88df12f2) (w 0x290470086e90dde 0x3b341c24459812e 0x79c132881c9d9b 0x166c15c85ec903b)) (q (w 0x35846d385b49dd3 0x3bb632988609dd7 0x27242a24eef90d6 0xe1c28782371393) (w 0x26c4774ef18cd6 0x194c3cb4ef3851e 0x188473584269deb 0x3a5c1c383d904c2)))) (q (q (q (w 0x2a5e54b86aa9def 0x3bee1488ef988a6 0xa442298b631281 0x3bfe2ce85f09dfb) (w 0x1d6a56ec29115b9 0x2941488add04e6 0x3c0e0e9831c9e03 0x21a2782c007001a)) (q (w 0x3a5c6bf4f0788a6 0x3c261c2813905c2 0x151a785c65310d5 0x78c7844f0d8e5e) (w 0x3c4612283829e1f 0x12fc24a862d0c02 0x5742078055005a 0x191c4b781e303ce))) (q (q (w 0x262a24ac53b09d6 0x1fdc00a851508aa 0x43c09589971326 0x5e40c6853b092a) (w 0xdc40e380a502f6 0x2a4c56f449582c6 0x2a4c582498b95ba 0x2eb456f4a9395be)) (q (w 0x17fc2dc4bad88a6 0xe0c6038d6d05d2 0x79c0d782451e27 0x125429d84eb0c8e) (w 0x1454451449581fa 0x1d442a285e11192 0x9dc367890912f2 0x3c5607e8ea911aa)))))) (q (q (q (q (q (w 0x3c5e3cd85150f19 0xa3c73e851510c1 0x1c9413b85451e2e 0x39f638789d90d0a) (w 0x39f46fb8aef097d 0xf441e4862d0c02 0x16642f7844908da 0x3f411b80a51e2a)) (q (w 0x314c2c0853b09d6 0x14ec275896f0c8e 0xe14130824304ca 0x2bbe24a81e7070e) (w 0x316c6fbc2911759 0x3c6625089f69cfb 0x15140ae86af0e5d 0x3022065c4490196))) (q (q (w 0x2943e288691c5e 0x32a357ce7d10c2 0x1abc15985ef014a 0x3c644b7858101fa) (w 0x314c0d784eb0c8e 0x32e0d7853b0a32 0x32a673cce70bdd 0x125457783851d2e)) (q (w 0x3aa448b85448197 0x109a24ac0fd014a 0x201c00486ff0912 0x54224844f0896) (w 0x1e1c3bd87910f36 0xe842a28287051a 0x1ba439283a5141a 0x11544c447879c86)))) (q (q (q (w 0x12543c387850352 0x2940b1817b02f2 0x23544e4449581fa 0x17ba3c3c0fd1d52) (w 0x6843c38b7b1b72 0xe1c11b826104c6 0x3f405284951d2e 0x108443283c4892b)) (q (w 0x136c2218a0d0e3a 0xfc4246897f0dd2 0x2b5435588df0766 0x245e22a81a90e2a) (w 0x245c4e4c1631d21 0x18c424a850f1e2e 0x4f462980fd014a 0x32c0a683251d16))) (q (q (w 0x3a5c673414d838e 0x2b7c0b18449112a 0x237c4bc81a90a8a 0x29455b86e90dde) (w 0x217c44d87cb0a3e 0xe64464449583ce 0x1cc0be451f8faa 0x301c577c0d3122f)) (q (w 0x147c2f7826504d6 0xe942a282870892 0x1ba439283a11282 0x29462881631c86) (w 0x147c1438b5099cf 0xe844a083a50a8a 0x228a5a8c6e90e4a 0x25026dcc7d502d6))))) (q (q (q (q (w 0x1fa4bdcadf12f6 0xefc07d81d70486 0x104c1ea84bf0076 0x3140608443088a) (w 0x333c2f7820b0892 0x1fe74b81e30566 0x1fc060cdb90351 0x2d4446f89d912f6)) (q (w 0x339c1c28e97014a 0x21a2062c0fd092a 0x25fc392807f15be 0x1f1460486ab11be) (w 0xe140628861014a 0x3f424a851919ce 0x2944708ab680ff 0x22cc43187cf13f2))) (q (q (w 0x54c0a681af00fe 0x32c1928155028e 0x3aca03fc0fd1d16 0x151469780c588aa) (w 0x1512065c8df0e4a 0x2f320a6c725018a 0xed403380250c9e 0x27640628443088a)) (q (w 0x166c40580e1029a 0x6a42c08df718b6 0x2dc407e80cb0356 0xdc406581a902c6) (w 0x9607e80a5030a 0x84401f868b0e39 0x1a444bf872509b6 0x237c24683f10272)))) (q (q (q (w 0x2b5438a83830d56 0xe1c22a81630352 0xfe147813d159e 0x369c0d4816316e1) (w 0x3c54367859b1372 0xa3c01f823704ee 0x29431880251e2e 0x25bc2c084eb0c8e)) (q (w 0xe0a012cc5101fa 0x32e09c803f9b4e 0x14ec012835b06c6 0x9e2012c07f1d16) (w 0x1a144978a0d1cba 0x314a0a6c28f0de2 0x3432012c1c7004a 0x5f4002812701f2))) (q (q (w 0x55609c838482a7 0x1634755815316e2 0x1604357859b0b32 0x54e275896f0c8e) (w 0xd8c0aaced902a9 0x14ec28c815306b6 0x1fc01281af18a6 0x25dc44d402581fa)) (q (w 0x54e197845880ff 0x1cbc1c3892f16a5 0x3aa43c38545046e 0x1cbc0a68eb288b3) (w 0x3165e580c50a8a 0x22a442081530f35 0x222445d8809119e 0x2f32062c0a5018a))))))) (q (q (q (q (q (q (w 0x110c77981a900d2 0x198408e811f11be 0x53470086e90e1e 0x20cc43a832f1482) (w 0x1a622a8515114e 0x5340a9c70f0e6d 0x1a44548841092b 0x31440628f1708aa)) (q (w 0x71c0c28c53014a 0x47c2258a2480d3 0x6ac2a2816502ce 0x135446f89790352) (w 0x2adc37486ef09a2 0x21d43e6832f1502 0x193c453889f0fe6 0x2662062cbcb014a))) (q (q (w 0xa34345c3910896 0x2bac2a285430512 0x1ba439283a51cfe 0x1f6c1978c0911be) (w 0x202446788a91082 0x29406288891176 0x314c062c51918a2 0xdc40128069035e)) (q (w 0x5345e7402581fa 0x3b94261406988aa 0x1a43c686530f2e 0x8541cd46af8bae) (w 0x9e439bc2f304aa 0x1a1450683a304ee 0xa3c2a2872f0de2 0x20dc3f0878108aa)))) (q (q (q (w 0x3f435784588f0f 0x266612a839a8d5f 0x19641b886af0f0d 0x1faa357c0fd014a) (w 0x6a40b18ef714f2 0x11542a2872f125e 0x1abc3c2885d08b2 0x227a512c0fd014a)) (q (w 0x1c741e288b70ca6 0x108424683f109b6 0x110c2228547076a 0x11540a6870f0e5e) (w 0x136e7668386878b 0x23544afc95f04ed 0x3b241c182370b82 0x143c33584db02c6))) (q (q (w 0x71c0528185144a 0x3f429d84eb1d96 0x28a433344db804a 0x15142248ee512d6) (w 0x28962eb872f0eda 0x4e42c88b891b55 0x7bc3c989f11c76 0xbb4177895103d6)) (q (w 0xa340b1839b070a 0xe840d482870512 0x1bc449786df074a 0x1e443cc832f144a) (w 0xdc43c380690ef6 0x110a3bdc1850cb2 0x24bc4ec81a90a16 0x11542a2872f0e4a))))) (q (q (q (q (w 0x11643bd88610f0a 0x3f429d80a501fa 0x38e44f80e28ef7 0x108424683f10a02) (w 0x110c2228547076a 0x11540a6870f0e5e 0x3bf4772448d8cb2 0x19ac2468799065e)) (q (w 0x2b7468b448d8a1e 0x26623c3c5bb0eb6 0xe8c13b833d066e 0x1e463788685141a) (w 0x1e0441f828f0f0e 0x196424688370fc2 0x6a2246c50f0cd6 0x20de0a9892f0a0a))) (q (q (w 0x1234430878508aa 0x71c05281850ef6 0x9426d80fd06e2 0x194c40a88ae891b) (w 0x26661228da689b7 0x19242db8a2586c6 0x177c2c084130b76 0x22b462f8e250886)) (q (w 0x534387875b09b6 0x22743c7828f0136 0x218c07e84eb1d96 0x3a2c246888f106a) (w 0x1a1c37444db804a 0x136c4588a410d0f 0x20d43c7809b051e 0x123607e848d10c6)))) (q (q (q (w 0x47c18586851bcd 0x15146ef872f023a 0x16ec54b44db88a6 0x143c0c3866b0352) (w 0xc9c19583a309b6 0x114c0528efd16c6 0x3c4c3334a298522 0x3b525a8c5c9048a)) (q (w 0x5f46d3812701d6 0x3b3c4e38383070a 0x14ca075c4eb1d96 0x3aa5c4c5ef08c2) (w 0x3ae2758ecb16a2 0xe925e7c1af0a76 0x112c71f46878d0e 0x15142a18d7519cf))) (q (q (w 0x237c4bc81a915d6 0x1bfa68bc6e90dde 0x150a28dc51d0a36 0x1f6228ec54519ce) (w 0x221445c88051452 0x2532514cefd065e 0x1f0441f8c0911be 0x114c1488a291066)) (q (w 0x1a2c2a1494d814a 0xa341d08aeb0a8a 0x1a1c37487250512 0x6a428b832f11be) (w 0x228c3fe88b5118e 0x1f5441d887d1b72 0x12745c4468b814a 0x21f61ec85cf1ab6)))))) (q (q (q (q (q (w 0x19ac3338461148d 0xa1c514c5c10bb2 0x339e19786871713 0x35d607e80a50fb2) (w 0x1c8a43ec2b310f9 0xa1c15c82771666 0x1b347718a290cce 0x2944538c090d56)) (q (w 0x301c0be4dab90fa 0x242c6044de7870e 0x15942b0889f0c6e 0x9ec36c89509217) (w 0x38be0e681cb0db3 0x2946ba8ce71b55 0x18745ef4ce781fa 0x28a433382b91b57))) (q (q (w 0x20cc329883d0b82 0x2534345887d19ce 0xe4433e494d81fa 0x1faa673c3a10dfe) (w 0x28a433382b90c3a 0x2b7c434887d0b82 0x194c46f886b0e4a 0x29443085171812)) (q (w 0x21f607e894d0f8a 0x2b7420985bb0b6d 0x8dc4ec8a0518ee 0xe8c47786e90dda) (w 0x1fc24a6c0a50522 0x15142a1844b09a2 0x1f340b985051c6a 0x2bac3e387d10f76)))) (q (q (q (w 0x19ec28d8d168f77 0x30240b387f310ea 0x38408f87bb1216 0x25e40d481ab15d6) (w 0xe8437486ef11be 0x2e2445647bb865e 0x237c3748941074a 0x22740b580a50352)) (q (w 0x21f443187cf137e 0x9424681af179e 0x1b54106402581fa 0x89c27588d9020e) (w 0xd544b7812d0642 0x1b562878544891b 0x71c323848d1b0d 0xd5429d8d5909d6))) (q (q (w 0x3b7c2d247c7804a 0x12fc1dd89550aea 0xc84113848d090e 0x4b44b781c705c2) (w 0x1f1c29d8d5909d6 0x1f1e01283551402 0x121e2ba8487097d 0x574020820d11b2)) (q (w 0x191c19082271e32 0x13ac096896f05c2 0x1f1c0d7853b1ab2 0x1f1e01283551402) (w 0x19f43978aeb0a39 0x1a1c192833d04e6 0x14760528391072a 0x345c484802304f1))))) (q (q (q (q (w 0x14741d189730dd2 0x2bac28d451d814a 0xcf446f867d0e4a 0xe540c386870352) (w 0x146a0c3c0a50722 0x3840b380230cf6 0x25e40d4827915d6 0x1ba437788df1212)) (q (w 0x2940c383a312e6 0xc947448d58830f 0x9ea3e8c0a50d0e 0x258c11b88d983d6) (w 0x242e1708b091512 0x25563c6864f0f35 0x1f4607e87d1051e 0x15146bf84551dc9))) (q (q (w 0x356439782e105a6 0x9ce343832504e6 0x1e32485c12d1215 0x175c139828f1dea) (w 0x3f4052890b08b2 0xe448e83e884e7 0x18ac25f83cf020e 0xc8416983b914a2)) (q (w 0x299222cc12d1ab2 0xd1c3438e8f0b9e 0x19a422c832506a2 0x242c139850f0cd6) (w 0x9ce07e80a5025a 0x151222cc28f0f21 0x11640a9c72f02a6 0x9cc753889c88b3)))) (q (q (q (w 0x71c3e380250fa2 0x2d9c43542738a76 0x1cbc49786530352 0x1f466af8ee68f23) (w 0x3c2a341c3d50d05 0x143c33587d105c2 0x317443787910a8a 0x218c3c2886108aa)) (q (w 0x4b407e80a504e6 0x3a1a139c0250a76 0x1c8a3e8c0a51216 0x17bc6fd82b30572) (w 0x2b7c22488c71dc6 0x302446f87250a8a 0x22c445387d90a2e 0x247607e80a5110e))) (q (q (w 0xa1c1488a291145 0x1fcc43a87cd0a3a 0x2e2428e4a29913e 0x200444088b7118a) (w 0x237c392865315be 0x28a40528edb1812 0xfa424b84be8a3b 0x241c233815d07a6)) (q (w 0x371c113800f0be2 0xd442ac83211b26 0x3b9c6b282df0096 0xa444518d5b1752) (w 0x21d43e68187050e 0x1474287889f0fe6 0x61e09680a51216 0x14740c385171db5)))))))))) (q (q (q (q (w 0x242c6e180a51216 0x61e07e80a5123a 0x14761708de91dcd 0x3594773491d825a) (w 0x3f40c387d09453 0x6bc012853b0f8e 0xa1c5a3418784e6 0x2b7c13c844910d2)) (q (w 0x1c9477381eb0a8a 0x237c1708a890d9a 0x302428b886b0d56 0x1f1405288610ca6) (w 0x9cc0d7818710c6 0x9407e853b025a 0x61e32888a8804b 0x1f1e4c782738cae))) (q (q (w 0x1e321bac37504ed 0x33ac62a47d18cae 0x163458e4a6583de 0xc9433e88510a36) (w 0x27ec4f981ed03de 0x2c7642788450fca 0x1b3435487390d49 0x2945b086ab12fe)) (q (w 0x2d1e6ff884c8d4b 0x2182073c0e705e1 0xd0a5c4c8430cae 0x9e41c88395042a) (w 0x1b3c37783a3074a 0xaf611682bc8687 0x390a5d4c1fd1a15 0xe8c47786e906fa)))) (q (q (q (w 0x1aac3668374979f 0xdd41bb81a886eb 0x2f3a62ec0a506eb 0x18d25e7cc5d014a) (w 0x305a31ac5650ac2 0x17042db85d916f6 0xf147258858982f 0x4f4034850f0a2a)) (q (w 0x1b3a62ec6311096 0x340c13c84bf0d06 0xc8418f864703d6 0x3174414812d06aa) (w 0x115414784a509d6 0x115424a80688d07 0x215c3278458892b 0x212c3c184550d06))) (q (q (w 0x61405287e5109e 0x392c1e24459838e 0xf1631880690a1e 0x8dc4bf87870de5) (w 0x39d46e986ab125e 0x115413983c51066 0x12943e8813d051e 0xe462443c5814a)) (q (w 0xc846818227097e 0xd546ac896f0c8e 0x3f427583c5025a 0x38e26880e2878b) (w 0x110c57585470842 0x1a40a6870f0e5e 0x1154453883310ea 0x29b))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(13,1188999232510689289),(15,465561775529117575924051373723523234676770),(18,8265006138966349717657),(31,842272098311569576),(34,65289927187896921448718471),(39,7822338328240803946633),(48,91284893901607603404111910),(49,6774572422831445352316657853841474),(52,29319845619328535547224078),(63,16913186902),(78,16617053857906804222962006482395258895),(80,164713781428584335205748102873626003759138),(87,11678122127),(88,117659959230615),(96,1288161445293195278),(98,623996741465653901774352556079),(101,102816418201768),(113,20605488346416716349614915931322466332),(115,4316911943906366947368),(117,626472923443615654656536158353),(126,1425454),(129,8117409665079062012051),(132,76473745663680668939780273),(140,136902151168176),(155,15839543500),(156,98968060395688),(166,41209759574918706178641833284794982414),(169,1945608371445563406),(170,842272097908883612),(187,1825580289944514897476308764278790),(191,12483526811),(192,3383607),(195,16912171067),(210,188567989174286),(232,23757471843),(233,873790146729820294),(234,873792345753075846),(235,873796743799586950),(236,124804368777350),(237,14905419600110310195234),(238,873791246241448070),(239,873793445264703622),(240,873797843311214726),(244,107214464712872),(248,1139543210836107409),(249,10847144912192706764806),(260,819750800968704134),(261,1035927981531660455),(262,1035923583082487942),(263,1035927981128999046),(267,136902150955161),(268,8560329705972183711912),(286,1342104577746755594),(296,837765199746654346),(312,3288653839),(313,2064443),(325,8295805143538884275084386078416930),(331,1000289707586574404255930925073),(350,8597047526795563597968),(353,1080969475564880016),(354,31435871654542306642878486),(357,9335137999113586016450),(358,117659421818895),(360,282270278373146871828672757766),(371,837769598330101906),(372,1089971177462849682),(373,599232499111751435999570624679),(376,4316799350066922192914),(378,436899746758737942),(404,64684431138816591129526358),(408,76473598089726430063116454),(417,582583352616985332079934690775999503859726),(436,1116998273120780440),(438,1116994424628682904),(442,274752016084230158),(444,950361788171845811),(461,2515266397298923014271456770277404),(475,247615514129579596624601300998),(476,136355885244595),(481,1139543211440177346),(482,5050852361747629417228894076411963),(492,139104597450925),(495,12027736550504451858438),(499,117661167575174),(500,126457260597382),(501,126458200121478),(505,891425031574052344718489354278),(509,1139540462124204226),(511,133606166700233),(524,1540287703315832854),(525,9187564043773922443440),(526,13691871370),(531,75264524556531677361733805),(535,15168282794),(543,138554572824763),(556,304928727658230789137912412680800495419439),(568,131956429430928),(569,134702725243019),(572,12618090910408166268950),(574,12470512453668838203410),(578,117661972979858),(579,4908920073965447274378494494294162),(582,75263565330329698854740121),(586,29319808725840388128120846),(593,9335146994218279608473),(595,1860043276859138130),(601,14564352151),(609,139104933011692),(611,157236001693722),(621,10322970482954274217036331028325492653316737663010),(624,139104865894573),(631,1013429226861772953),(633,1017924578943811722),(634,1121515618656944322),(639,3431504273660417622038),(646,12550774938),(652,138553498763357),(653,123314123386407213708361757),(654,1094477526070403222),(655,9298239962829606625341),(656,2434149150677748454006948261855266),(666,138553499295900),(667,1585329197751664657),(684,100616656593031),(686,16242229475),(687,1035908187906162790),(694,108203030283585266032975910),(707,2271889873848535090615370251567138),(708,1103480874954039442),(709,8892326058356624605360),(711,1085494517279621265),(720,1292599619347955737),(723,9150670557827942711496),(735,1085497266327126161),(741,112713499254954),(744,1085484072456175761),(748,139104395854000),(775,9298276039463033012434),(776,1139543762806636745),(777,13724936101522781667380),(788,1117027414004564148),(794,206716307021912),(822,14351864145614343323654),(823,1116998270905163831),(824,14499438098204019736582),(825,10470006812),(826,14315123789751604543522),(827,2312442300355490579888528234397714),(828,14942159955973048975366),(829,15089733908562725388294),(830,15089887040847405711394),(831,1508763056686546982),(832,3023169),(834,3547439),(835,6899375048332698574862),(836,3252489),(837,5030631849448468632120735123906607),(839,3318029),(840,3481873),(841,3514641),(844,3449113),(845,3514649),(846,3547417),(847,211692274780913678),(848,3416349),(849,3547421),(850,56630687752239),(854,1094477526070411403),(855,344407131440044219019837595311342378033180),(856,15532703509395867631641),(857,14647165183078376472610),(858,133606166601898),(859,14499591248083033849922),(860,3187043),(861,102816082608267),(862,2068969203979630533421375311396870),(864,534854176828936409132123234440),(865,3186987),(868,1121523315976626377),(870,3481903),(872,106114617548960),(873,963869287847886934),(874,193528878342224),(875,170978420654128),(876,299601136580997818180438376462),(879,3547447),(880,783706608773414958),(881,3416379),(882,106115221545129),(883,1089951383434608754),(888,3547457),(890,1094477526137757862),(891,14942313105852063088706),(892,1080944184179867760),(893,702641815480746012),(894,53332488568849),(895,15052993570294320398402),(898,8560329705974532849858),(899,950360688727310483),(900,1089970077414260850),(901,43985431379982),(902,193528073035864),(904,1121515617918664857),(905,1121523315976634537),(906,43985162944529),(908,13208413754460270772294),(911,315820256189040086022491627819377106296977),(912,1121502421899804825),(913,1116991675178483832),(917,127008761258150),(918,15838961803),(920,8523350641186648252554),(923,2515266397298923036788905084207132),(924,3449191),(925,9187577558973267247304),(928,3800425643781877055505),(931,121510599205058),(932,4464634540575601393744),(933,9187564043776003088578),(935,837771247530205330),(937,16980345005),(938,36574175493948579860906031),(939,126457260597391),(942,1139544312226930892),(943,112736502093620529255030818),(944,134156727574675),(946,1103515514603790506),(947,1441187618846343197),(951,1085489020191482032),(952,1139541012081344706),(953,1035943925054292115),(954,12988012083499487592462),(957,344406965935594234134052347268964356464732),(958,4169450593402942357552),(964,4464634531228745654297),(968,106694787972989070875295758),(975,684627416971264024),(976,16980541681),(977,1116992773347090489),(989,47152571513921277534855182),(990,1950089428668399638),(991,1121523865061171353),(995,2064570),(1000,9664159760),(1006,626472924366146514227314466984),(1007,1121528814205984976),(1009,819735405792378934),(1011,837749804301860922),(1013,864790096045736000),(1014,1288079527045947421),(1016,14315123807345938333762),(1018,80273610948698),(1019,1008886590141939808),(1021,133605831188693),(1023,133605831123122),(1025,66497229585940075653529739),(1027,123617277192009961460531234),(1029,1135006073687965820),(1030,6899902035466106880046),(1031,16980541613),(1033,139104932823221),(1034,139104933011697),(1037,1099011914909532372),(1038,8929291587603662266541),(1039,73450729886136926427553966),(1040,102816753819818),(1042,1089973926376145066),(1047,9150548936445525671993),(1051,51133398253582),(1086,42041865958934843033941936922413899873),(1128,8264925050529462878257),(1129,1639378441399271468),(1130,8855301942176215605295),(1131,842273746773524627),(1132,1360178899841269774),(1133,1360113478899417105),(1134,3383655),(1135,3383583),(1136,21542158350),(1137,21542158358),(1138,132504104575136),(1139,2941231),(1140,9150621011627119288416),(1141,9150621011629736509529),(1142,69518842983037269615321177),(1143,2398346971951317467150),(1144,9150666047626010296409),(1145,783720353071489158),(1146,2941215),(1147,157784281120816),(1148,12550815771),(1149,3449209),(1150,36574175471422335386845231),(1151,4464634540573453647920),(1152,1121529913046130869),(1153,1697919189174255696),(1154,133606233923782),(1155,977399330331181209),(1156,3383599),(1157,73450176483814163370860558),(1158,188572754477144),(1159,4464580493531446706232),(1160,36574175471427284195803161),(1161,4464634536726706651192),(1162,13872496542763753201752),(1163,85772310036623),(1164,436897547735449614),(1165,3088719),(1166,1094492919501873305),(1167,1121529912375042229),(1168,9335147005764091469994),(1169,3481959),(1170,824256599686439062),(1171,100617260703894),(1172,9150666051479267770566),(1173,119311240405195),(1174,102816082534539),(1175,3547423),(1176,29058351118),(1177,34349391983192909070833691958862412966622522867746),(1178,102816082608270),(1179,12550619179),(1180,11143121552821555945486),(1181,9335147008512400974026),(1182,34156139261147557071765518),(1183,12550750235),(1184,1441214007528063023),(1185,1080949679992873053),(1186,2482463),(1187,11806618818198368641080),(1188,1933507),(1189,157236270161934),(1190,508960088569380911),(1191,8965991420966902775942),(1192,11437526296992653131814),(1193,1135043461982617785),(1194,16912613392),(1195,34156139369264188121284678),(1196,8892375605098747134086),(1197,129754184671371),(1198,132502896615563),(1199,216198623455821838),(1200,274752016017047566),(1201,166588562423822),(1202,157233853964302),(1203,1121530463943147702),(1204,139104596893867),(1205,139104396050640),(1206,1044962122311065775),(1207,1121523864993988761),(1208,1139547611231568050),(1209,292766964349321230),(1210,869297544836251801),(1211,14362320982),(1212,3514721),(1213,4169401060404111015983),(1214,176478126571600),(1215,3481935),(1216,1085473625417785504),(1217,3514703),(1218,2951812344557387202574),(1219,3449143),(1220,157786428899408),(1221,4169450602750603173935),(1222,138550948094010),(1223,16912957498),(1224,2064579),(1225,707150362641645626),(1226,29319845686888028321480733),(1227,1134987379708313724),(1228,102816418193576),(1229,1139534415615557826),(1230,9298240007366338158752),(1231,1139531664957218976),(1232,1445681871819423758),(1233,2398324453952576495638),(1234,1292563332980850710),(1235,1292563883072208918),(1236,3449175),(1237,2810143),(1238,396364600662245398),(1239,3383639),(1240,9187573055923462873301),(1241,3023135),(1242,391843957598208026),(1243,29319845718421472788291606),(1244,3514655),(1245,1121530462063755417),(1246,9187573042176412975271),(1247,9150593972441799458873),(1248,4169432579004432842800),(1249,1139547611231617208),(1250,869297544769192109),(1251,12550815883),(1252,8117409660680814100507),(1253,3579082729848245289008),(1254,102816149790886),(1255,129755929600175),(1256,132504104665263),(1257,1139547611231699122),(1258,133606502359210),(1259,2398346971951317434382),(1260,3383631),(1261,2892111),(1262,436899746759098382),(1263,9298280537558256320614),(1264,123708011643033),(1265,1139547611231748312),(1266,2744607),(1267,43985162911758),(1268,123708011634841),(1269,396364600662237198),(1270,8929246549407895470222),(1271,8929061886975671803965),(1272,15503745190),(1273,292764765326065678),(1274,121508115734677),(1275,116560246309013),(1276,123155772080155),(1277,216198623187353614),(1278,9150670557827942449320),(1279,869295345141883022),(1280,842274297670213779),(1281,132505715417264),(1282,3481969),(1283,129753781854347),(1284,102816619602074),(1285,1135039063399211180),(1286,1441187618644942865),(1287,34156139369243293977493518),(1288,6494024117452704669832),(1289,1116998273120780461),(1290,7084382987553988771984),(1291,1035929631336022183),(1292,1035927975893524519),(1293,12550750259),(1294,12549775403),(1295,102816753819802),(1296,16926990841658739207225358),(1297,1400645325454360590),(1298,9187320823554581553305),(1299,2028404384168011861222355525255174),(1300,6899906536868456636566),(1301,13872496542762679066649),(1302,132504104665257),(1303,1121523315305275561),(1304,11142297321521912561678),(1305,13208332681419566800943),(1306,16979501165),(1307,15167873163),(1308,15167496235),(1309,8892393616199057277072),(1310,15167774859),(1311,1661854653933207566),(1312,11806461178466844139537),(1313,139104396001450),(1314,1396163716999209010),(1315,1103505068840812700),(1316,102816149790862),(1317,16980344949),(1318,139104597450972),(1319,1360165705768886314),(1320,1117027414004408500),(1321,34154552728568326877552662),(1322,2398346976349900914710),(1323,139102986346675),(1324,96218677321870),(1325,13577943169909817737264),(1326,76473450484245341976895633),(1327,1134992874514653275),(1328,1657454966879428688),(1329,8560226104488653357120),(1330,31133049948863736691679246),(1331,1080943079768596527),(1332,1139547611231781084),(1333,127558851551271),(1334,995414828352340162),(1335,1121520016837673154),(1336,1116998273120706712),(1337,9298280542513307254996),(1338,13872496542762007986201),(1339,1121515066820534441),(1340,1139547611097399465),(1341,96218408665227),(1342,69519986937908557633470598),(1343,8486326530506415587462),(1344,4612122915974116999197),(1345,9150454355355659141272),(1346,1085491219483205826),(1347,8539496118570289373311757392994342),(1348,1094477526070509718),(1349,1094477526070542490),(1350,1085495067505270953),(1351,119311374540951),(1352,12550643851),(1353,508966138500882524),(1354,133603213631642),(1355,1292595222710714416),(1356,623993417178057513059625566343),(1357,1585320401323089945),(1358,1121530462063894697),(1359,136905573990569),(1360,8560329705974331482306),(1361,16107044923),(1362,9187564022883134406825),(1363,436899747295608854),(1364,157236001456153),(1365,1094498968359362743),(1366,828762948898046099),(1367,55497297290311080404730786395747106822),(1368,134156727935186),(1369,20871036942),(1370,252231819058135054),(1371,1441220604597829661),(1372,111611974123661),(1373,1693488165703065688),(1374,7084346957107501006992),(1375,1085497268139204777),(1376,1121528813870252208),(1377,1121530463808970968),(1378,3579064714900986707990),(1379,157236270161942),(1380,106115221397657),(1381,3579060207452397428761),(1382,132502963167313),(1383,134702725243050),(1384,436897547735482390),(1385,436897547735482382),(1386,53332219740177),(1387,157234122432534),(1388,70427603630808318149271692),(1389,1099011914909311159),(1390,13577312604388260847663),(1391,193521630584924),(1392,19193348113),(1393,1094502268303753416),(1394,132505111208081),(1395,193528073035868),(1396,1085494518957400233),(1397,193522167455817),(1398,623997044361407791259610415304),(1399,515036254834863527255426039944),(1400,436897547735875654),(1401,12617982821816877670422),(1402,12359728404784943906830),(1403,1080992019110232231),(1404,12618009843415447429145),(1405,396364600662482970),(1406,1753185),(1407,1139544311555645621),(1408,544983389170769934),(1409,1035925232752582790),(1410,1657386792527921249),(1411,130307363135666),(1412,133603213631658),(1413,75264598474125007253782681),(1414,1094505015673315511),(1415,1040432681274515591),(1416,3514711),(1417,34156139369260889183813712),(1418,8965991420966903046278),(1419,1589832798117167152),(1420,1139544312227045589),(1421,1121523865061089449),(1422,17677845032762196528017406810367461390934218831616800232488974),(1423,623996742240588306150480822446),(1424,8486331036855090659496),(1425,1121529911972389045),(1426,16980345037),(1427,12507189738243388162054),(1428,11806425149669825175577),(1429,101167352135815),(1430,1121530462130938039),(1431,7121276478999942758446),(1432,9335137996365679460546),(1433,134702725242923),(1434,1657386792527462417),(1435,62127373238289),(1436,1288079527045734425),(1437,8597223194669492920498),(1438,1139534415011578050),(1439,828762948696940713),(1440,396364601467551769),(1441,1008927826257715356),(1442,1044962122311344343),(1443,15033909344),(1444,8117508750867732578449),(1445,8486466160789045043374),(1446,9298253519815964197066),(1447,12952477745),(1448,9334894774494990540956),(1449,19194404878),(1450,7158129430352400441490),(1451,13873091075089707499576),(1452,12655605966224877092920),(1453,12550619187),(1454,106115154288793),(1455,66498742309027761852973196),(1456,157236001693710),(1457,11843949168156174057520),(1458,106115221397649),(1459,133603213631515),(1460,1139532215182966941),(1461,1121523314298642585),(1462,157233853972505),(1463,1085494518957662409),(1464,134702725243034),(1465,132504104468625),(1466,1121529911972421813),(1467,1094507216106086601),(1468,132506990485703),(1469,132506990485680),(1470,1085495067505336465),(1471,9298276039463368556754),(1472,133606502359242),(1473,139104933011682),(1474,1139544311555875029),(1475,65289410679057909309161617),(1476,12886425664),(1477,16980517084),(1478,12986944727089064575051),(1479,136902151168160),(1480,1094504467327066306),(1481,9335147005764091469978),(1482,11437526291494759243798),(1483,12618861025944446623766),(1484,121510599155912),(1485,1121529913046376658),(1486,1121529913046393045),(1487,900812295659192457),(1488,1085497266528592045),(1489,1099011913835520147),(1490,508966138500882520),(1491,9150666051479267909830),(1492,73148535320217816925634729),(1493,1121523315305160857),(1494,508963939007823920),(1495,4169432588351825117201),(1496,8965991420965225054342),(1497,11437373169657520111641),(1498,1139547609419415733),(1499,139104597278925),(1500,252231819058159630),(1501,139104530170037),(1502,1121523865061171369),(1503,76171514204269013099806900),(1504,36574175493945280184918033),(1505,106115020071065),(1506,1657452763560935472),(1507,9150679567226287751366),(1508,247605539200120032794440384522),(1509,12214837302),(1510,222849156487340519047714390022),(1511,35738087718959),(1512,102816284008602),(1513,133606166577322),(1514,15089733922307694616582),(1515,117269494144196338226946082),(1516,14942272563556993163270),(1517,1013431425616593053),(1518,122105197422654854925770786),(1519,819754099772031030),(1520,1012671525831125987457279295522),(1521,133605831155925),(1522,792729753027223687),(1523,12550791322),(1524,133606166700245),(1525,119311374639250),(1526,1044962122311000233),(1527,133603213615274),(1528,15167996042),(1529,508960090112999438),(1530,869287647553724561),(1531,106115020095641),(1532,106114483224721),(1533,133603213394067),(1534,990879889489027212),(1535,139102986313901),(1536,1049465169229701254),(1537,1121529913046163637),(1538,1040428282691272873),(1539,12550750355),(1540,157236269916174),(1541,1616854395612930118),(1542,1896072624640639014),(1543,1103514961828012178),(1544,1657454962584191024),(1545,9150670557827942441133),(1546,1950085030084952078),(1547,9335137991964344270992),(1548,8523269561548874842287),(1549,8966135548799832473746),(1550,1896081971361939512),(1551,16616688737389691836617105506075492358),(1552,139104060121269),(1553,480375143361745342276480090246),(1554,8523413684433464967302),(1555,1441187618846277661),(1556,69823804979450584575099014),(1557,1040455773166289031),(1558,11142297321521979711502),(1559,65289336892081614470955143),(1560,1612398074918617126),(1561,1067476271821914268),(1562,1139544861177446556),(1563,6862837375892594237487),(1564,34154552728566677006131222),(1565,132504104665261),(1566,127008760782983),(1567,1657452763561164848),(1568,1040455769877831815),(1569,8486511180284925698087),(1570,1121528813870399654),(1571,139102986543277),(1572,8597079050343285055622),(1573,9335174031210079281335),(1574,1121528814205796553),(1575,391843957598208014),(1576,16913006656),(1577,16913268832),(1578,1504258906229702670),(1579,1657386792259026961),(1580,16107151472),(1581,16913399920),(1583,1008885488952279121),(1584,6715425589180903932050),(1585,463919145969459214),(1586,31132238179530654429159446),(1587,16913317990),(1588,16912924726),(1589,193521630584920),(1590,138550679658550),(1591,2398328961401165651982),(1592,1121530463204548777),(1593,132506319167658),(1594,15168135338),(1595,1504264404458881038),(1596,58640023505268317957251218),(1597,837768498281513018),(1598,810744701695393960),(1599,873801143859667114),(1600,873801143859667117),(1601,9150454355355390812312),(1602,72844938756707061037490322),(1603,4464634536726975152184),(1604,1116998273120755879),(1605,1094501717406695558),(1606,133606166544550),(1607,1035945574924869696),(1608,133606233923750),(1609,76473745672655979001831570),(1610,101716571013289),(1611,1860043827621675046),(1612,121510397894802),(1613,9003105604190109843602),(1614,65289410570967669760229511),(1615,139103389049005),(1616,139103388950701),(1617,9150670554525783662760),(1618,123159598211216),(1619,9150287705671201398812),(1620,1116976276981891161),(1621,36574175471427282584936465),(1622,8892375602350840627376),(1623,8264979100320718872634),(1624,139104396050608),(1625,193520556769297),(1626,138548934877277),(1627,34760196396652087829258262),(1628,869297544567840928),(1629,124257364729994),(1630,124258371461295),(1631,102816753770665),(1632,1121502421899878560),(1633,9298276039463032750258),(1634,123709286932626),(1635,15839346731),(1636,1013426478418247825),(1637,96768768532615),(1638,7158165463547868733606),(1639,1121528814205984944),(1640,9334993863583336865963),(1641,132506319184045),(1642,9187577558973266985127),(1643,1067480117562171565),(1644,13577348635934797389872),(1645,111225640025577860217970735),(1646,134705611301043),(1647,65289410570967669760229521),(1648,139104932954293),(1649,136902151110825),(1650,977399328988913830),(1651,3568255358670103675185909797356260992454246429),(1652,963886882651439303),(1654,56221839824645732097507474),(1655,139104933011687),(1656,8892398124748299206850),(1657,9187528014428355788994),(1658,1121502422369714342),(1659,9150422813659485626426),(1660,1121523865061171383),(1661,1117015867252736089),(1662,106115221545133),(1663,869295345208991904),(1664,869295345141883040),(1665,134704335896755),(1666,1612345848116207654),(1667,131955691233424),(1668,96768768655499),(1669,8929061902373466046630),(1670,69521204589670402100478086),(1671,586850075887736166076705276042),(1672,76472675432724834878128272),(1673,128104850071694),(1674,136904298733721),(1676,134702725243055),(1677,918845935957803149),(1678,157233317101590),(1679,900812294585450633),(1680,65288783476248604570755208),(1681,19193520150),(1682,19193520154),(1683,1008925627905581208),(1684,106114214731921),(1685,128106460790951),(1686,106115154485424),(1687,1134986279256858705),(1688,702640713217220636),(1689,7121267467952464429224),(1690,27381350499),(1691,14027415690),(1692,1135033558256771143),(1693,101167351849095),(1694,75264635363083714307678358),(1695,9150666051479267508390),(1696,111233498847462767226265614),(1697,9298276032309361516649),(1698,1099011914909589718),(1699,1062973769357050028),(1700,1135039062660710570),(1701,9150675058121249792105),(1702,36574175471427282383609873),(1703,1089997561311977543),(1704,85772310077578),(1705,1049431082355728518),(1706,1067447680156934282),(1707,102816283811987),(1708,968375087236792473),(1709,139104395952301),(1710,9335169527061702672557),(1711,130304678707373),(1712,124806650757288),(1713,12550815787),(1714,842273747646120104),(1715,58639543853887556504600710),(1716,1089950282312196177),(1717,136902151102633),(1718,111612980969628),(1719,13872496542763753201720),(1720,106665178693807),(1721,13023910282176974159889),(1722,344406966280474425558349779837086155071516),(1723,7121285486199533084817),(1724,1094477526137757831),(1725,6899911046515666509959),(1726,18777373889419200718953653516160606242),(1727,1139547061408858292),(1728,1139547057717436589),(1729,103367622207080622914215958),(1730,136903225057464),(1731,9298262511619103187123),(1732,828762948696760467),(1733,124256693625002),(1734,1135039062660751530),(1735,968375087236792467),(1736,1040432681274720431),(1737,8523238036351483216022),(1738,8523413693229625057414),(1739,623997044361371742119478616244),(1740,1013416031379914905),(1741,1013416030842986649),(1742,1121521114201645228),(1743,616567892008974100318041473176),(1744,810742502202212376),(1745,824254950418882710),(1746,102816082665619),(1747,98967590625448),(1748,623995229164649726271867469996),(1749,76473598089696189533716534),(1750,1139543212715163824),(1751,1616818657659502606),(1752,139104932995265),(1753,10469466139),(1754,157240632238094),(1755,75264524642109965081100456),(1756,131951865233435),(1757,837768498281513075),(1758,1139547611231748280),(1759,14362820694),(1760,16241590296),(1762,117659959230487),(1764,8264952087524081369181),(1765,1008905284121591904),(1766,66498447125093785481150608),(1767,837755298705260571),(1768,963872585039691799),(1769,3357573160184586780686),(1770,54408008319304680359378960),(1771,3800277003555106373646),(1772,569508638730345755353794609199),(1773,9150620988537844391975),(1774,23689814038),(1775,508960090381213718),(1776,13087752347),(1777,1504258906229653551),(1778,1396163716999208998),(1779,102815746982026),(1780,133603213631661),(1781,1360181098931675174),(1782,21542330394),(1783,1441214007528095791),(1784,166029477404710),(1785,1441187618913443865),(1786,1135039063398908045),(1787,4169432588352093691951),(1788,134705208270944),(1789,9335115457474271305909),(1790,26391433494550),(1791,15033172027),(1792,292764765258956817),(1793,8855301948225745174700),(1794,837769598330101899),(1795,4868293345967603203088656224075916),(1796,106114617442449),(1797,6899915550115562381482),(1798,138555110088899),(1799,1099011913835569335),(1800,1116988926331912283),(1801,2351385),(1802,14362239062),(1803,7896017208799139078230),(1804,96768768458891),(1805,1040455773099180175),(1806,1121530462734844057),(1807,72846377854967832542462128),(1808,1085497267669303441),(1809,8892294512816187367510),(1810,1657386792259166225),(1811,1094498968627724434),(1812,1035927981732978822),(1813,106114684526745),(1814,96768768655375),(1815,36572404367797585227046926),(1816,96768768688167),(1817,1121529912375124149),(1818,14351864157160289263626),(1819,1085473625216540847),(1820,1139543212379472041),(1821,9335137975471669878941),(1822,133606166569126),(1824,1049465169229701263),(1826,227053110976534),(1827,75264524615080672010715312),(1828,5132066197918445213763341976281233),(1829,139104933011676),(1830,9335174030110232223920),(1831,111608013733905),(1832,157234122432529),(1833,123708011618457),(1834,4464621029226963206169),(1835,436899746758737937),(1836,508960090381041686),(1837,1085497267736682641),(1839,13209463093723271061542),(1840,14906581562903059292198),(1841,963203791195346234260118945802),(1842,136902151151776),(1843,1292559484488859662),(1844,13557440685),(1845,9335137998563628826800),(1846,9335174031207931773085),(1847,963849490866233359),(1848,1117027414004105365),(1849,1085497264984948905),(1850,157236270161967),(1851,8892380098803105546409),(1852,1288130660778958862),(1853,616566985941803192001534238888),(1856,16644022392),(1857,16913465464),(1858,1982589),(1859,2064626),(1861,1835095),(1862,100065759387671),(1863,6899906541266771706006),(1865,770141377353924622),(1866,1099011912292032595),(1867,130304678666394),(1868,216198623187353617),(1869,1121528812326486185),(1870,9187564022882530304145),(1871,1121529912039489715),(1872,11142045110595588571147),(1873,1094477526070419595),(1874,112713499369645),(1876,131951059804241),(1878,436899197539819542),(1879,995398333932773533),(1880,124258572910733),(1882,10201571352),(1883,8597191663976556691608),(1884,75264635291046463315312792),(1885,842269349196734606),(1886,166029410254886),(1887,58639506973898111863349386),(1888,16912678936),(1889,132506319282349),(1890,157236001628185),(1891,824254950418817166),(1893,1139547609419391129),(1896,9335174031210079502548),(1897,9335174031209945268380),(1899,9187577551825501847724),(1902,9335137989767737180354),(1904,1744450650320982378149293051691014),(1905,1139547061072363632),(1906,1139541007517220880),(1907,6899906540167259955350),(1908,1121528814205477009),(1909,129754453082280),(1910,12885844032),(1911,16241918016),(1912,5132033993945379417800170963066894),(1916,1292595222710853680),(1917,10588940064447313485871),(1918,9334561461385602465839),(1919,1085481872895901865),(1920,463045192032451792870035693615),(1921,58639691477385238230941830),(1922,480376352582748896381598236818),(1923,1080969470195408960),(1924,76473708517959602950963354),(1926,237501021880400),(1927,76473708517959602951004314),(1928,12550815917),(1931,1134986277444886544),(1932,134702188167317)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2084367,get4 s2084367 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2084367 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20c00d86890d19 0x2dc13c85450852 0x1a4436687250172 0x1aac46f823b0472) (w 0x5d473a8dd315aa 0x11541398659029a 0x6e05287d1051e 0x20e0f583250641)) (q (w 0x1b343748279141a 0x38a0a6c6ab11be 0x2bac2a285470852 0x1a4439280e3816e) (w 0x21d422a86ab11be 0x1a4c4bc80e28473 0x9da071c87508aa 0x1bbc36783a306e6))) (q (q (w 0x196411c81a901c6 0x38e14788a7030e 0xa3c071814d1ce9 0x9e404183a481c7) (w 0x4b407187d08107 0x4f422c83c50036 0x61401280fd014a 0x945a3853b038e)) (q (w 0xbcc1858b1c81c7 0x9e41d283a304aa 0x17644c6414d84ee 0x1b340a68187850e) (w 0x151422486e90d56 0x53660488df0e4a 0x18c40a681870685 0x26e442787e5027a)))) (q (q (q (w 0x237c39285450892 0xbcc5f0414d9812 0x9dc1d283a304aa 0x1bfc42c85d9050e) (w 0x53442b84d10c9e 0x1124225844f10a6 0x1c942a2854315be 0x1aac46f86cd0dd2)) (q (w 0x1f0c0528caf1812 0x1f94422884f1096 0x22944e188a8829b 0xe8419286550ca2) (w 0x13ac37487cd071a 0x195c0528db511be 0x112c040418781fa 0xdfc2a2818b0476))) (q (q (w 0x19f4164868f0a36 0xc9419b8d5917ba 0xe844198289051a 0xe340b487bb0746) (w 0x1fcc43a87cd15d6 0x1b8c35088a7113e 0x237c39286e90d4e 0x195c040c0a51b6a)) (q (w 0x9407e814d030e 0x38c0d780b50a76 0x20a071c025168e 0x1aac46f86cd0dd2) (w 0x940718b88830f 0x38e548855e804b 0x62e44681211065 0x876336821d0ce9))))) (q (q (q (q (w 0x8e61c18d5f1b4d 0x8ee11c881d0271 0xc2e1e083bb0af1 0x17042ec82b31dd5) (w 0x3bac12288248687 0x19221b9ccef0476 0xdfe260853f178a 0xf16725823b0cd5)) (q (w 0xdca210c75b06fd 0x22fc1b9cbab1d96 0x113e28284fe8853 0x1c9449789af172d) (w 0x113c2a144598e5e 0x764713444f88b2 0xe1a22cc2e11af2 0x5ec19444ff8486))) (q (q (w 0x146e22480d08653 0x5f229fc089033d 0x225a336c003000a 0x147a33ec88d0ca6) (w 0x16d2341c3a11282 0xe12344ce97048a 0x98c0cc468d9aca 0x166c45e468f870e)) (q (w 0x7ac0f782350b2a 0x1a9e09d815a8d43 0xe7c330865b190d 0xe14548894e8cb7) (w 0xf1640983c48dc7 0x1bce00380111ba9 0x157a3c3c2ff0271 0x446b0800d1b6e)))) (q (q (q (w 0x1c4466f481d800e 0x3fc5fe852f16d2 0x166c324498d8112 0x2e5e02a8160963b) (w 0xaf62f782bd0bd5 0x311a0cdc1070335 0x4e47824bc58a5e 0x3176082819c97c3)) (q (w 0xc8266fc1d71e05 0x193442a4ceb844a 0x36de3c386689a2f 0xfca6e1c657114d) (w 0x22840e881ef1b5e 0x201c58587350e8a 0x1a1c4c5832b1146 0x3f4052865f0cc2))) (q (q (w 0x1fcc44f8e850c9a 0x30b44504dc78c9e 0x228c3748b0b1212 0x20cc6e3894d0746) (w 0x3f4052864f1d0a 0x58c2868eea985b 0x26e411981a90476 0x9e408786cf02be)) (q (w 0xdcc45081ef1bfa 0x1a1c192896f1386 0x13ac7658833014a 0x20dc6fb423b9152) (w 0xe6a1b9c0a508a6 0x1b3c12989b91812 0x166c30c82791016 0x22ec4648e8703de)))))) (q (q (q (q (q (w 0x290a6e3c9df1012 0x17042ae8eeb048a 0x270c462859b0b1a 0x371a6e9c6531d96) (w 0xdcc6e988410656 0xbcc4b786470b02 0x13ac1b88687064a 0x7bc0914dc7814a)) (q (w 0x19c4381869507be 0x111c1f883b30cf6 0x141428580231396 0x6a413c817302de) (w 0x73446f890913b2 0xe8c47789730dd2 0x4f4616823b1b8e 0x3f405284eb094a))) (q (q (w 0x7bc1f783de8247 0x19c13d84470886 0xe1c5e68703046e 0xdc42528399100e) (w 0x58c43a87f3113e 0x25a44c68c928477 0x3b2c5d589f11b4e 0x235446488bd1b72)) (q (w 0x277c765881c87df 0x17bc2f88e970b36 0xfbe0b1828707de 0xfbc0f7882d1dc1) (w 0x9ec0f581cb0046 0x4f41c38385046e 0x58c08784eb094a 0x2a7c1ec8bde87df)))) (q (q (q (w 0x47408f823a87e3 0x260c11dc1ab0352 0x1cfc39e8685125e 0x1cd43a281d107e6) (w 0x1fcc44f80a5100e 0x1ae472f469583de 0xc9c4b78bd70b02 0x1ce437483a1064a)) (q (w 0x1ae60f786a911be 0x1fd46d383630089 0x2fec122824f05b6 0x58c2758387070a) (w 0x228434a86b90352 0x13ac3268e851616 0x1fcc44f828d014a 0x48c14888a31066))) (q (q (w 0x11607e80250a76 0x19362ec85c11cb5 0x25bc4e1858d0aba 0x39345b4469589d6) (w 0xd8c43b80eb078a 0x1e3402288a90d2a 0xa3c14882871146 0x3f4012853b0246)) (q (w 0x3ae2e484c2808b 0x18545c18a9f1ac2 0x232446283c59d96 0xc3450e827a8e6b) (w 0x1aa435589870d9a 0xbbc11b8a208e8b 0x30240b1839b070e 0x230c0f787450352))))) (q (q (q (q (w 0x202445d8e871616 0x193c1b880fd1082 0x7bc40a8428900f 0x3f405284eb0e8a) (w 0x20f430a83f08853 0xe1c512869487e3 0x30240b185050d5e 0x3b2c1f884290352)) (q (w 0x294275839f100e 0x3f41468289050e 0x239c13d43f18ca6 0x1d0c0e8823d07e6) (w 0x5cc5ec87330d8e 0x1ae40d581a9023e 0x3a1c58588c303de 0x210440488bb1112))) (q (q (w 0xa34144829109d6 0x746329864f01fa 0xfce2758dd312dd 0x5bc2828ae707dd) (w 0x25e40d581a902e6 0x1ba437788df1212 0x7441f983250742 0x193c329873507e2)) (q (w 0x940918291008a 0x29429d84eb06e2 0x121c106404581fa 0x89c01582e10942) (w 0x25bc323815f02b6 0xd54190831f1402 0x942758045025a 0x128c1e940458a76)))) (q (q (q (w 0x114c41b84da8247 0x2e1a0e8c2f3014a 0x43c2978b69120e 0x376c3cc8dfd10fa) (w 0x19ac2878b9100d2 0xc9419581d11dc6 0x22e444280250d0e 0x3f40528887100a)) (q (w 0x232c32788cf107e 0x11429d88a70ca6 0x27546ed827880d3 0x3b8c37482371212) (w 0x1a44a683a311de 0x193c46780fd014a 0x11445386531196 0x231c7718dac80d3))) (q (q (w 0x233c03482870522 0x229c44380fd0c9e 0xd446c94069808a 0x8c77041d19452) (w 0x194c48588ca87df 0x11445380a500d2 0x1a1a022c53b01fa 0x8ea034c32f014a)) (q (w 0x1c94342892f13b2 0x1bdc22585450e5e 0x196c5ee84d509a2 0x227c05283930cc2) (w 0x1a414688750fe6 0x163c1658a5c8477 0x1b3475081768597 0x25443a286db0352))))))) (q (q (q (q (q (q (w 0x2ad408f811d06e2 0x170452e43f1865e 0xbbc1f881ef1142 0x22a443e81850736) (w 0x227c05283710476 0xa2443b88750fe6 0xa44451828f0f1a 0x3f44198069051a)) (q (w 0x1a629d80450c62 0x160435b84d10c75 0x112c450857d0e02 0x7ac0f783d507be) (w 0x19c13d84470886 0x38408f817700ca 0x25e40d481ab15d6 0x237c48489d911f6))) (q (q (w 0x61437486eb0dde 0xcbc03487bb0742 0x227c3f988751066 0x1140528371094a) (w 0x24e2034c0fd0a76 0x36aa11dc685125e 0x176433382b90566 0x114c3c0883b0b82)) (q (w 0x21040a9844908aa 0x8ec329864f107a 0x3f40528687065e 0x22f42c08c9087e3) (w 0x23ec0f581ef0c6e 0x30aa1f9c6a90e8a 0x7bc45e84298ab6 0x8dc37c86d903d6)))) (q (q (q (w 0x6a40b1838717f6 0x2a4417c82ef07e6 0x1ff446281850736 0x18c41b8868b116a) (w 0x2b3431b43f3814a 0x1aa449788fb02a6 0x16441f2857c8897 0x1b640f581ef1186)) (q (w 0x1b8c11b82451b4e 0x112c0d48163070e 0xe6c17682f905de 0x3a1c45d81851c1a) (w 0x2943188371018a 0x61443e40c58c9e 0xbe4333839b1dca 0xbb61b885650c1a))) (q (q (w 0x17042ec80091cd5 0x27c416540e381c6 0x38e5fd84a301c6 0x1dea243c5c11afd) (w 0x35d43bc40e381c6 0x17044f88a5c89b7 0x136c3bd80e3117e 0xb2436c81eb03de)) (q (w 0x14141c38385046e 0x112c60481a902c6 0x29431880c505da 0x193c32983f3051e) (w 0xa44144828d073e 0x14ec03483f1050e 0x38ba062c04501fa 0x29406280e3839e))))) (q (q (q (q (w 0x4da062c0fd008a 0x11841fd81cf8782 0x21042e085d916f6 0x20ec146c7810c9e) (w 0xa1c148828f018a 0x1a407e804507e2 0x8f451883de818b 0x2f6433d86c70e06)) (q (w 0x38c1d9816f02e6 0x47c22386870512 0x6a40d58aeb0a16 0x237c48489d912f2) (w 0xcbc1d086e90dde 0xfba071c0a506e2 0x6a413c817302de 0x25cc37488df1212))) (q (q (w 0xa3c146416f8746 0x20b441d816f050e 0x3144a680e30fc2 0x294252813d00d2) (w 0x1a607e853b008a 0x35fc45185bb1e01 0x28a41698351090e 0x18c474384e11dce)) (q (w 0x23146a58372818b 0xb4c1a884871b26 0x3a1c2708ee71452 0x18c448580c50ca6) (w 0x1a409680fd014a 0x22a2022c53b008a 0x195432888a5078a 0x12fa034c4eb1096)))) (q (q (q (w 0x340c113802b1892 0x3564323832102be 0x229a015c35512de 0xe343bc406980d2) (w 0x2a7c0758c7a818b 0x216427586151d96 0x193c329885710aa 0x13ac01540e38cae)) (q (w 0xb5c6ac402b825a 0x38c0344173868e 0xb2a034c0450a76 0xa1c45188a10946) (w 0x3bf40f7801b0f9a 0x4f44b0838d06ea 0x2294052883310ee 0x38e32888a90caa))) (q (q (w 0x6142e08a5d0035 0x2843dd88a31142 0xcbc45480e3129a 0x21dc4198651014a) (w 0x212c44f87f310ea 0x6e09e80fd0c62 0x119c5bd82b90685 0x14bc09b83c116d2)) (q (w 0x1704333866b0c3a 0x1e0c050cefd10a6 0x29424a832f01c7 0x534414885910aa) (w 0x6c32b864f0ca6 0x32c4429401b81fa 0x31ec4c582270442 0xc841cd825304be)))))) (q (q (q (q (q (w 0x1f941928337067a 0x54a129c859109e 0x284378878308aa 0x6a42828253074a) (w 0x21640c280a5030e 0x212c32988550c9e 0xa3c1cf80e28143 0x215432788590142)) (q (w 0xf4a050c84b0ca6 0x1e0c5bd8461039e 0xa1c14785c10bb2 0x2844a6816f10a6) (w 0x216442a81730946 0x534052864f0ca6 0x4f43f288451096 0x2860968309094a))) (q (q (w 0x228c1a88e3b0271 0xa1c14883210646 0xe341ba81eb0f9a 0x1944454887712c2) (w 0xdf40d440e38cae 0x54e0c388ef029b 0x1e3404084610245 0xa1c14785d916f6)) (q (w 0x253445185c102a6 0x22a4052817301c6 0x19543288877114a 0x6c09680a10cae) (w 0x14ec02280690c62 0x2cac0ea401b81fa 0xc4a022c383138e 0x156c6ca40699446)))) (q (q (q (w 0x2866c386468103 0x12343238d871ab1 0x1a1a071c4eb06aa 0x29427589c3064a) (w 0x48c4df86868247 0x10742db4123814a 0x54e5e282450b92 0x5be11882230af5)) (q (w 0x61e2ad81ff1855 0x22cc426812301f9 0x227432988af0c9e 0x36b2091c01b0a76) (w 0xa4445681cf8b82 0x48a129c879050e 0x22cc4578253123a 0x3f4426864f0ca6))) (q (q (w 0x195c00d853b113a 0x199a00dc01b113a 0x194c37341238b5a 0x1c447658ed684a7) (w 0x130c5c185c90b8e 0xf6c38c428d8c2a 0x56c78c8d588597 0x13ac1aa80e30c8e)) (q (w 0xd8c58e40e3825a 0xcf630c864685db 0x170c2df434386b6 0xdd60f78d0486e7) (w 0x2fc21d9c29118b5 0x193c44d43c59ac2 0x369c00683c487df 0xfc619788a6878b))))) (q (q (q (q (w 0x3400380110df5 0x112e1ed885087e7 0x3400380110df1 0x18141bc860688c3) (w 0x121e2ac808086f3 0xf0400783bd09e5 0x12562c08cb0891b 0x4dc2d9842d0cd5)) (q (w 0x136e32788b28947 0x16cc1e6842b0b4d 0x57a2acc5c1026e 0x163e1a8856599d6) (w 0x17822dfc51d09c1 0x2482145c63b0516 0x31da2d5c5b10b56 0x114c4c18979171a))) (q (q (w 0x15ac1458d348cb7 0x196c3b5873d0eb2 0x160c229865303de 0x142c73187f08517) (w 0x260c63b8415082e 0x28e42ed44159372 0x1054367875904f6 0x160c14584d109aa)) (q (w 0x21b42ac886908a6 0x216c3f488651706 0x21ac415886703de 0xa3220bc8610ca6) (w 0x58c5c9428d90ba 0x2e3422141ad835a 0x15aa2acc9791306 0x17642c082871b5e)))) (q (q (q (w 0xa1c24a465b92d6 0x1b3c39e82790ad6 0x21a432d84490ab2 0x7bc3f488650516) (w 0x47408f8aae8517 0x170432d81ad0892 0x26e44c1841510d2 0x7bc42d87e910ca)) (q (w 0x194c43586571086 0x32c4434411f8aae 0x15ac14385810b06 0x47c367873d04f2) (w 0x21b414584d109aa 0x21ac20b8557051a 0x218c05288610ca6 0x3144415886703de))) (q (q (w 0x1e1208fc01b1022 0x112422a85ef0566 0xe0c1648312835b 0xa3658a842e8517) (w 0xf8425c83d30c16 0x2bfc3f58187184a 0x14ec4218b85193e 0x21842ad885d0cae)) (q (w 0x2f1a0c3ceed10d6 0x61c6284415879a 0x3bb208fc11f0036 0x61e00d886b0036) (w 0x38a20bc5ff0c89 0x217c275802b1386 0x6c01283551d16 0x16fc7734025823e)))))))) (q (q (q (q (q (q (q (w 0x195c437884305c2 0x217c09688610c9e 0x47c0c380251d16 0x173c0d6401b8036) (w 0x369a012c45310d2 0x38e116802b84c2 0x36d208fc1690351 0x215a0c3c84b014a)) (q (w 0x6b642888531ade 0xd741ab88e51ac1 0x26246044495875a 0x8842bd45598a2e) (w 0xd741d8865b845a 0x1a2e0dd83ae8d0f 0x56a34ac1391c4d 0x61a357c4bb095e))) (q (q (w 0x130425f46b79812 0x7a40088be08d73 0x7940f382c08db3 0x1b5636a866a8dcf) (w 0x14ea37dcc3710a5 0x39443e74703825a 0xeac00d47338362 0x1d0e1d6801a8e6b)) (q (w 0x12562e084950945 0x34c23a2c7d10f05 0x61c05285451812 0x9dc36789b912f2) (w 0x14cc21685b7046e 0x199c6b0850f0c4e 0xa1c15b82b10cd6 0x2942e084a30756)))) (q (q (q (w 0x6c40dd87c701fa 0x1f0a3bdc01b0e86 0x250a35bcdb50d6e 0x1c942a2850f14b6) (w 0x1eee35588df140a 0x3f405281b10d6e 0x6c14381bb1d52 0x1cd63a1877b0e6a)) (q (w 0x1f1a3a1c1691c9d 0x334239acb470e6a 0x358460b85d916f6 0x125425181bb074e) (w 0x12341ab835d0b82 0x195432888cc891b 0x125468b8858892b 0x1cd424687c6892b))) (q (q (w 0x1a2c00d448d8036 0x1be43a180148d17 0x4400683f30b72 0x31ec6b08da7000e) (w 0x6b432b818687e7 0x1cbc393892f11f6 0x17820c3cea90a8a 0x317c47487331366)) (q (w 0x2134456878f11a2 0x1834314855b030e 0x128c33586670a1e 0xebc0d883f30b92) (w 0x3f41ab835d064a 0x6c39a8361091a 0x291a0c3c7c70d16 0x267c1f9c667085a))))) (q (q (q (q (w 0xabc1e244a38f8e 0x26141be87148d17 0x110a1bec6570f1a 0xf541be81ad1236) (w 0x241c0cc8145097e 0x1d7429d855b00f6 0x2f143068629083a 0xe9c14383250cce)) (q (w 0x9842da8267014a 0x39a41de841304d2 0x61c3458ea90582 0x1cd41b0835d06ae) (w 0x2d1c246801b01fa 0x9a473484a30f8e 0x61c1d3868b0582 0x1cd41ae8357091a))) (q (q (w 0x23941e241458036 0x61e0dd8bf517ee 0x20946b68bd313f9 0xd5c0aa82450b8a) (w 0x38ac1d5836106ba 0x3054397854286fb 0x355c02a815d0982 0x19b4299817d079a)) (q (w 0xc1417f8237070a 0x37e456784730c4e 0x19ac3338eeb0a1e 0xac405282870b82) (w 0x2b240c3837d056e 0x61e00d80fd028a 0x8dc239c16312bd 0x128e1c1848d870a)))) (q (q (q (w 0x5540528e8705b6 0xac41438ac9030e 0x3f40a2837d056e 0x369c5f841878036) (w 0xd5c065468b9ac2 0xdf415b82b1030e 0x39a20c3c1450036 0xb041bec2451ada)) (q (w 0x2b241d683ab0376 0x1cce0c381450036 0x228239ac3570d15 0x376c6a185830c9e) (w 0x1a143a882790bc2 0x110438789d918b6 0x1dee0528ea90e87 0x1dec4568c5f0e85))) (q (q (w 0x68c0a7803b07aa 0x16ac50b842d0256 0xef420e81d70a76 0x275405780a50826) (w 0x5e4412838317e2 0x99c13482af1cd2 0xa1c39a850d048a 0xd5c0d88a911c56)) (q (w 0x5140c3873306c2 0x5520a7c01b01fa 0x3aa44ee45ab86ae 0x29425f83d518a6) (w 0xebc30181bb028e 0x3a9473485b9120e 0x2d446b6843f0a32 0xe0c1ab88250a76)))))) (q (q (q (q (q (w 0x1ccc0a785ab048a 0x61c0a2801b01fa 0x8dc2dd893c828f 0x58c6dc83871de2) (w 0x1cba0a7c7bb0352 0x14642a2823b8476 0x53e0528ea9029e 0x28142be88e918ad)) (q (w 0x302438a86ab07aa 0x1e3c44e89f918be 0x25bc0a788ad0f9e 0xa1c0528ac90a76) (w 0xeac11682210756 0x61c0a3835d1a52 0x51600d80fd028a 0xac42e087870ccd))) (q (q (w 0x39a41f9866a828f 0x1f1c0a382c104d2 0x6ec564853b1ab2 0x5141a683ab075a) (w 0xdf40aa41478036 0x53e29d8d5905a6 0x43c0f58dfd0dc1 0xc7c18e8b2b138e)) (q (w 0x2b240a783aa830f 0x6c0a2834d028e 0x8843818320828f 0x5140a3834d0756) (w 0x8841d5401b8036 0xe144e3817c828b 0x53e75c8668828f 0xdf6329865710a9)))) (q (q (q (w 0xdf442586551149 0xfce6ad8db686fb 0x16ae3d68e750f49 0x1c0e3d686570f49) (w 0x1cce41986571051 0x113a39acb450e25 0x1c8a227c1170996 0xeb415782b5068a)) (q (w 0x1a523a1c1b5075e 0x1fd234ac0111ac2 0x1dee008800d000e 0xe144e38d51063d) (w 0xeac1d681c31aee 0xeac15d81c28f9f 0x195446247d1875a 0xc7c6ab81868cab))) (q (q (w 0x61e1d582871aee 0x29422985591951 0x5523f8cca711e2 0x20161a583451b02) (w 0x151c403c4531285 0x1adc46f87250a86 0x356c6e4481d814a 0x237c39285430a1e)) (q (w 0x14f440e80a50d6e 0x1c8c7718ba0903b 0x13640f88776906f 0x112422a88f1106e) (w 0x32a428b855915be 0x29435b88df0e4a 0x6c402881d194e 0xd2c1a2853d04de))))) (q (q (q (q (w 0x114c4a1854283e3 0x1adc46f87bb0e4a 0x1f3c14387f1014a 0x9bc00d87d10756) (w 0x30ca0f8c1f10a7a 0x2cb4334866709be 0xabc15a86d90c46 0xd3c1d683ab0386)) (q (w 0x9bc00d8afd03e2 0xa4c2ef41f18a7a 0x267c0da8ea88d6f 0x8e46b283f30f77) (w 0x150c2a3850f0cd6 0x2940d488df0e4a 0x12fa1f9cf0902c6 0x19a411c83170772))) (q (q (w 0x111428783d50cd6 0x239211cc45315be 0x32c6ad83b9831e 0x25fc392823911e2) (w 0x2940d486ab11be 0x3c240b183f30982 0xd1429e826f0036 0x1eea065c34b069e)) (q (w 0x8e62a185470a1e 0x1e321f9c1b517f1 0x1af23ddc7831cea 0x178413c85850396) (w 0x39d445145858526 0x24442c246bd90a6 0x1f460ba88568b0b 0x1eec35e8585114e)))) (q (q (q (w 0x4440898067076a 0x16ac0d581a90886 0x1a1449789d9140a 0x3aa439787250e52) (w 0x9bc00d83f30472 0x1dea033c0a50a7a 0x151c397892f1cea 0x19c63d846108a6)) (q (w 0x173c1588a3a80cf 0x1dea11ccbc507e6 0x19c11c8c7b0cae 0x136442b40678a7a) (w 0x32a42d58e75076b 0x16ae28787528b0b 0x14f411c88f115be 0x368426c87228d7b))) (q (q (w 0x161446f87250d7a 0xd2c57e80cb00ce 0xc241928345069e 0x7c429e826f0036) (w 0x24bc73c827880cf 0x3aa436a40cb8d0a 0x8e629e823904d2 0x11543cc84d90eed)) (q (w 0x2e2a2c2c5430a8a 0xb046d885850a1e 0x8e429e826f0036 0xeac1d681b50e5e) (w 0x19ac60888f08473 0x1514260850f0c92 0xadc1168ea90a8e 0x32c397875b0472))))))) (q (q (q (q (q (q (w 0xeac0da8287014a 0x9bc00d8067075a 0x2eba033c1f10a7a 0x143442141f18b06) (w 0x6a40b188611296 0x151211cc72f125e 0x9601282390b56 0x2a2442142398fd6)) (q (w 0x6ac4a5886b021e 0x16ae397892f0ca6 0x1af6224845314c5 0x1af42a385ab10c1) (w 0x88c118886d09b2 0x6c3d383530452 0x210a2d5c53d04de 0x1e4449786bd9296))) (q (q (w 0x13642a188610e5e 0xd24334886d0a1e 0x1e9c2d582390606 0x9bc00d8067014a) (w 0x29401242398a7a 0x1af4430402580ce 0x16ae0d481631412 0x114c2878b8b10d1)) (q (w 0x21b235ec5470a86 0x1af426084d9176a 0x1e9c2d588df0e4a 0x9bc00d8067014a) (w 0x210a2d5c2390a7a 0x7ac4a5827b126e 0x43c0b1832110c2 0x1a1449781ab0352)))) (q (q (q (w 0x1e1415c85d88d7b 0x1124229845510d2 0x270c77746d58a8e 0x1b5426084d910da) (w 0x16ac3f586bd0e5e 0x2943d38239004a 0x14f4137801b00ce 0x19e1a48bb4804b)) (q (w 0x2e0211ccea90a8d 0x202a2d5cbd304ca 0x115478b851507e6 0x233a35ec5470a86) (w 0x368236ac7b909b2 0xd141f9874309b2 0xed43d24743869e 0x1dec1f9878c876b))) (q (q (w 0x150c28a8d2e8f23 0xbfc36c47bb8a8e 0x2cb467c82b11cf6 0x232406584208fe3) (w 0x1fc475485450a2a 0xa1c05287bb0982 0x201622a878c8843 0xdfc26087f11145)) (q (w 0x20143ad85470a8a 0xdfe05282870196 0x151c26087f11951 0xdfc65447f1900a) (w 0x9bc00d87f10472 0x1f1c13781870a7a 0x145436a41878756 0x1eec21082398b0a))))) (q (q (q (q (w 0xdfe29e826f0036 0x61c1bf81b50f9d 0x1f1c29e826f0036 0x226a0c3c3ab075a) (w 0x151a1bfc7b90996 0xaec2304421900a 0x1e4605a87908f9f 0x32d23e7c2af0f9d)) (q (w 0x32a42a184210f22 0xd1429e826f0036 0x1eea210c187069e 0x1af452f42398472) (w 0x354c57746bd8a86 0x994135866d180e 0x2df42f781551d2e 0x151447887cf0892))) (q (q (w 0x1af43a18a5f15be 0x9bc00d84210472 0xd3c1a287c70a7a 0x2940654187830e) (w 0x3a3a210c3ab050e 0x143235ec1ab021e 0xd1449786bd16a6 0x1f1c0c3872f0842)) (q (w 0x58c6924187814a 0x1af65a989368843 0x6c654823b0a8d 0x1cba11dc53d04de) (w 0x3aa411d82390196 0x14f4137801b014a 0x88411686f51b2e 0xeac14382b5056e)))) (q (q (q (w 0x1f1c0c381e50696 0x61e15b8e9a8197 0x8ee15a81b51981 0x32a43a1c64f0da9) (w 0x151422988f08f23 0x26023ddc53d0a86 0x26c3c647cf8696 0x940658c508fe3)) (q (w 0xabc1588ea8804b 0x201609c89d28197 0x357240ec39d0049 0x294631483783ce) (w 0x3c5c6548cb290ab 0x36a211cc5850472 0x22a22c2c3450272 0x14c242dc85902ea))) (q (q (w 0xd146d448798866 0x4bc09881d890fb 0x22e622988c4910b 0x2ea245fc4550f2d) (w 0x114c48c48cd83ca 0x1c53f48d1814a 0x1c6b348e78272 0x214a477c00d03d2)) (q (w 0x185466a490b9546 0x214c65587829233 0x2c8248dc85710a2 0x37c20a2c31d028a) (w 0x1c2248ec72f0d0a 0x6d40ce49219b76 0xc841108d64926f 0x239a49cc3ab063e)))))) (q (q (q (q (q (w 0x9a416048e78696 0x250e0b5884a927b 0x494556494b8f86 0x25862c68cf8929b) (w 0x15124b4c6e70231 0x348c46f87250a32 0x263605282769303 0x2c844d9c2d70271)) (q (w 0x2c841758d0a937f 0x2b5c56387cc85d7 0x277e116857a93bb 0x337a1d4c1b10751) (w 0x35b42db49fd849e 0x2886052895e9413 0xe0c1c2823702c6 0x57c2b280549447))) (q (q (w 0x246e48d87a48acb 0x33c06a840900ad 0x33e1358d5480af 0x2352204c26b1be9) (w 0xc2474648d584de 0x13fe0bd84fe944b 0x355a39ac5950e69 0x166c73d4a3181e6)) (q (w 0x28ee0f38f0e9473 0x14820a9c4ff02a5 0xf3c72345218ac2 0x29761a78d96948f) (w 0x27f2523c3c7148d 0x9946d349fd887e 0x298e3738d2c94bf 0x33fa53fc3d50821)))) (q (q (q (w 0xd141d64aad856a 0x2b3632b8ca8955f 0xeaa473c8e71271 0x45c56b4ae7850e) (w 0x25863a5896095af 0x2122575c3bf0c09 0x8b452e4aef99ee 0x35941c14a5d83ca)) (q (w 0x1c24329877a95fb 0x2c7622b8c549617 0x27320d2c16b0349 0x80c69f4b4583ea) (w 0x92c21f8c7e96a3 0x34e404c89ea96fb 0x2e1e44d879b0f72 0x243e42b890f1099))) (q (q (w 0x2e3645e82930f25 0x23325c9c2410501 0xa8c60c48cd8696 0x160c5d24ba18696) (w 0x2cfe59f8b209753 0x22825d7c81d168d 0x181a5e2c8510cae 0x2f364078d610272)) (q (w 0x215c42981f110a1 0x25604a867a83e3 0x231c44a84c91159 0x6960d28d828993) (w 0xec233dc34b18f9 0x44404a4bd78546 0x33f409c40958226 0x2f7e16f8d8e97b3))))) (q (q (q (q (w 0x2f8618e827d0705 0x2f825fac23f1b4d 0xed40f84be19aca 0xb8c6c741f18f06) (w 0x30560538e1897f7 0x35c06980850389 0xb8453e8a88982f 0x30b675186ac9857)) (q (w 0x235e16f8a7d11ad 0x1a361c382430d19 0x1f9e3f386570fe9 0x29f607f81af02ad) (w 0x1822253c4a70e49 0x370c42b4c3388fe 0x11e46a784aa986f 0x265e327899688f3))) (q (q (w 0x9fa624c42d0839 0x304a631c2a703ea 0x3ec3834c138b8a 0x167402784108e0f) (w 0x329e0e48dcc9927 0x182a655c42d026d 0x14c2659c0f701f2 0x104c6f14cb58ff6)) (q (w 0x33ae4fb815899a3 0xa0c142822917e9 0x2c6e2cf8b1a97eb 0x182a619c61b1865) (w 0x340e1718cff8906 0x3161d080c50f05 0x34164a082911341 0x345e1e383bb1251)))) (q (q (q (w 0x16e2692c28704fd 0x8ac0294d319ada 0x242029c5f10822 0x7ac71e4d3584ce) (w 0x21fe43f83d29a9f 0x306a5cac2c91729 0x354e1e083bf0026 0x5640af83010219)) (q (w 0x355e2e081369aab 0x21e26aec66f1055 0x2644b24879994a 0x35d60e083ae9acf) (w 0x36066f9811511c5 0x360e1e683cf0a61 0x752561c6191585 0x32d26c7c0a905c6))) (q (q (w 0x32d65c8855b0872 0x1dea6cac4551cad 0x1dba6cbc2b90566 0x10e42d3476f8866) (w 0x39a43b74da98866 0xcf46b04dab885a 0x16cc15b82b1074e 0x343219ec4390ede)) (q (w 0xb9a6d6c00501e6 0x3cc3a74dbb8906 0x371e1aa8d588e9f 0x36ea6e4c1151bbd) (w 0x191c302860706b2 0x29dc6604b2d965a 0x114c4514a7786be 0x2f5e1ae8bd69983))))))))) (q (q (q (q (q (q (q (q (w 0x36ee60d80f30c15 0xc8c2ff8cd70ccd 0x368c1018b511ac2 0x14e400d8173025a) (w 0x374e4d381a699af 0x2dea6eac2ad16f5 0x2e142994b7b8b82 0x378e5c8855b0872)) (q (w 0x195c6f8c5391139 0x2d0e1e68b429be7 0x37d62e083fb0b4d 0x28c04f80db144d) (w 0xe846da8189066e 0xa54378892f0d46 0x265417a872f0532 0x37d4451845315be))) (q (q (w 0x21843e6838d1b66 0x21d444f87f3114e 0x9cc6f1850f0cae 0x228a06dc53d1686) (w 0x1ca45028657160a 0x4e417e815d0f76 0x32242c0840f0976 0x24145588607044e)) (q (w 0x16ec2e486630e56 0x2e442ad8b7707c2 0x14bc29683d30a1e 0x6261398df301b6) (w 0x150a19bc61d1ac1 0xab4392801b1952 0x36540d3874511be 0x1d12351c53d06e2)))) (q (q (q (w 0x32a404c801b1baa 0x1a8c1bb89cb12e6 0x1a8e143853d06e2 0x1a8c087875d097d) (w 0x1a8e2e08b7b16f2 0x108c5ea874d11a5 0xf741388c770352 0x4dc2ab85690ad6)) (q (w 0x281414a8b050b76 0x2eb449789d911ba 0x160c39787250e52 0x228435188a315be) (w 0x21d43f988a710c2 0x14b41e981890cae 0x143c6f980db0a5e 0x375206dc2730cb2))) (q (q (w 0x1d3c4b841898b82 0x1a0458243dd8976 0x205439d44239282 0x18545a18de30a5b) (w 0x16ec3ae46818a72 0x2b7c3948a05160a 0x16046ff86571146 0x100425f86150c86)) (q (w 0x1a042978b690b32 0x270c321853907ba 0xdc428780db0c2a 0x45434f40db84e6) (w 0x9cc6f18df487bb 0x3baa351c5391686 0x34a42dd8bf70da2 0x28143d68b050376))))) (q (q (q (q (w 0xbd43c68729022a 0x114c6d98d9515be 0x228c41988a10b06 0x378c32b88a7113a) (w 0x1d3613985390a1e 0x20cc3aecdc90f59 0x6c32b889d1146 0x143c351874d01fa)) (q (w 0xcda3a6c53901b6 0x4dc33382b70562 0x1ef219bc5c116f6 0xccc39787251c8a) (w 0x229c3d687bb022a 0xd743bd47bd913a 0x6c45648bc30da2 0x6c3ae47bd8f7a))) (q (q (w 0x20cc3de875d81fa 0xcdc32b889d1146 0x143c3a6852f16d2 0x1d3629c80db04e6) (w 0x5cc6d18bd9063d 0x289a0b9c12d069a 0x27c12d83390682 0x176c08881131222)) (q (w 0x24bc50287031b6a 0x1cbc3948bad02e6 0x36cc2c180fd05ea 0x228440e845315be) (w 0x1fcc453889d1146 0x378c32b8875113e 0x9cc1b8850f0d46 0x96e3a6853901b6)))) (q (q (q (w 0xcde297833716d1 0xce612d80db04e6 0x2d422edc1b51c11 0xa5a351c55b1742) (w 0x24446a68bad0682 0x19e438083df0b06 0x5c40b681130ce2 0x26457081ab088a)) (q (w 0x176c49789d90f1a 0xfb407e872f0e4a 0x2da440e84530a82 0x22744518ca90f5a) (w 0x21d444f87f3114e 0x96c5ae83390cae 0x143c25285390e9a 0x35820b6c27301b6))) (q (q (w 0x2a7c5968359101e 0x36c0b686151386 0x266a06dc27306e2 0x378c6d4416d89c6) (w 0x1e8c1d241719686 0xf0c297817084b7 0x228420f8932852f 0x227c32c8de30a66)) (q (w 0x23ec3948a050fe6 0x143c22985410e4e 0x28d45894339913a 0xffc4508583122a) (w 0x1c9c47d833916d2 0xa5c45184530a82 0x195c453816d113a 0x126426082730a1e)))))) (q (q (q (q (q (w 0x126461a416d81b6 0x9cc30a84e50673 0x139c5b480db02da 0x36e13980db02da) (w 0xf241e585390a61 0x3c00987e682db 0xdc406d82738012 0xd0622b89c081b7)) (q (w 0x14d21efc16b16d9 0x1a841ee44a58a72 0x4e2271c7b31076 0xe1c29ac2db047e) (w 0x2ec22a0c18f1d5e 0x14d41c24671925a 0x4c45444535870e 0x5e40ea46a1840e))) (q (q (w 0x1e65848a9500f2 0x15fa380c17903b1 0xe0a3a6c3e5040a 0x1ef64a7817903aa) (w 0x1c02338c92d0ce2 0x1a8403c470182f6 0x1ef60bd87bc8d43 0x348a3f3c4ff0019)) (q (w 0x205641d87b3022a 0x31fa1d4c35d0751 0x10b44e748d3850e 0x21e42f849158872) (w 0x7dc0e98c01014e 0x4e4153827f0502 0x234c5d641d39826 0x193c62d88b31a86)))) (q (q (q (w 0x182416d82e503a6 0x14c4249849d1c1e 0x92c29c8cb5122a 0x2a1a499c7c70a1e) (w 0x1bac4a04995865e 0x2945dc49cb932a 0x21043dc87a3144f 0x1824164864f10de)) (q (w 0x36a42988493093a 0x360c49980fd0036 0x169a51ac539196a 0x6d41c388790b5a) (w 0x182416d8a83031e 0x14c4249849d0ff6 0x129451a8da90036 0x32d46c189330f8e))) (q (q (w 0x2b7c41a48798a72 0x350c5d64a359076 0x316c43788b30522 0x21e465a850f0c9e) (w 0x2a1e49980fd0a72 0x22cc4208dc90f71 0x2eb2596c64f18b6 0x6c41d78b5d850e)) (q (w 0x21046a18dc90f72 0x143c3278c5b1166 0x3f429c8cb510f2 0x21e649984a5150e) (w 0x2a1e249849d1c1d 0x381c0b188d51441 0x30ac5448031152a 0x3a942db84bb046e))))) (q (q (q (q (w 0x129475780fd1b52 0x10ec21c84331b06 0x2c7c7078531085a 0x10ee1708cb5150e) (w 0x10ec6f4887d0089 0x2a1c58f8e0f0906 0x14e465a887905c2 0x37aa43cc7c71266)) (q (w 0x10e43b785b7050e 0x7bc41d487d885a 0x2cb407e4933917a 0x3584642868e9443) (w 0x182454f82e50a82 0x127c24e87fb16ea 0x245429884f50926 0x2a7c6cf45418496))) (q (q (w 0x1a3e249849d16ea 0x369a596c2db11f1 0x2dd415e85b71dd2 0x1d1c2578ea50872) (w 0x268a15ecb9909ea 0xa1c0f78b99822a 0x21bc46188410f72 0x1a3c298864f0ede)) (q (w 0x150400d80fd057a 0x32d43e38d83094a 0x1cea15ec8790a72 0x360c29884f5093a) (w 0x245400d8a209743 0x143c3e382bd1742 0xaf629c8cb510f2 0xcf415b8e651ac1)))) (q (q (q (w 0x10b43b785b31d4a 0xee4286433d8872 0x1fec5ba8ed68773 0xcf42988493093a) (w 0x2dd415b8eea867b 0x1d1c257858b0872 0xcf61dc833d09ea 0xcf45d089151441)) (q (w 0x143c15e87c7042e 0x14e465a8879094a 0x16cc6ce881e857b 0x10b421c876f1b56) (w 0x2f7c4fe458b922a 0x16dc7528d9d1af2 0x10e4216858b0b66 0x21e43e38a870a62))) (q (q (w 0xaf615e8539196a 0x1eb20e9c24b03a5 0x206400d80a51772 0xb2416d82e503a6) (w 0x14c4249849d0c12 0x32d46c188331b52 0x26541258e308edf 0x27043938819050e)) (q (w 0x114c2c18adf12f6 0x2274450876f1146 0x21841978539196a 0x20cc06d884b0a1e) (w 0x2ee23b7c2bd114e 0xeac3d680a5064a 0x74c15b83a91032 0xb2416d82e50272))))))) (q (q (q (q (q (q (w 0x14c4249849d0c12 0x360c4198da90772 0x2d745be41d3996a 0x74c45185830eba) (w 0x14e465a889d1142 0x212c252850f0ede 0xaf4453883301b6 0x155c2c08c0c83a7)) (q (w 0x21f42d985eb0d96 0xea621684390866 0x2944c5865f13ad 0x228a1dcc8610522) (w 0x20640f783b90752 0xea6425850f122a 0x2e8434785410035 0x22841d4853109ea))) (q (q (w 0x129429c8cb5113a 0x20cc06d884b1152 0x2e821d4c1d3057a 0x228a1dcc9150a82) (w 0xee440c8dc9067a 0x1eb429c8cb5113a 0x20cc0e983a9042e 0xaf442584a50a1e)) (q (w 0x1b1403041d381b6 0x1bd4359868503d6 0xcec19a872f0b7a 0x25ec56f898b064a) (w 0x162c45140618522 0x10ec6e387ad00c2 0x1fcc44f850f10c2 0x32d444e82e11152)))) (q (q (q (w 0x14e429889151032 0x36c42581d3150e 0x245440c881d057a 0x2a1c29c889d0a62) (w 0x36c15e884b03a6 0x74e04c878280c3 0x315a10bc5831395 0x37243d242bd947e)) (q (w 0x13543788ce6867b 0x1cbc14a829909a2 0x160c56f8bad121e 0x143c20f817110a6) (w 0x215c422884f0fca 0x378c428884d0f86 0x2a4a0b8c0db00c2 0x16ec2e088530b06))) (q (q (w 0x5c4299849d0cce 0x1842878de310a2 0x210c1978539109a 0x5c606d88571052) (w 0xed43c181890035 0x25e42a2854308aa 0x2dec14383a50dde 0x353c0d64189909a)) (q (w 0xe6c17782f9061a 0xe941d082950532 0x1c9c37886df11f6 0x6244298adf0e5e) (w 0xcbc0b8818516d2 0x18432c850f1086 0x215c414884f0fca 0x5c606d8539109a))))) (q (q (q (q (w 0x378c14ccb431be9 0x39821d4c53900c2 0x9c408e88dd0cf2 0x2eb4392809f0146) (w 0x160c56f855905ea 0x5ac1d4885308a6 0x143c3e18de310a2 0x212c3f280610be6)) (q (w 0x213442b8829108a 0x365208ec0db0a72 0xcf21d4c6fd0a16 0x1e0c2ed80fd0036) (w 0x47419b88530752 0x212c030850f02e2 0x36c29c884d1052 0x2d0c19c852c823b))) (q (q (w 0x2a4c42941718c2a 0x30842c085990b76 0x2a746b089c30c86 0x14bc5b480eb09ea) (w 0x1854426850f02e2 0x1cea0b8ccef1706 0x5c408e433d8672 0x47603080db0a72)) (q (w 0x3ab20b8c9a71a45 0x34244a743b9822a 0x18429c8de2883f 0x1bac2c189948867) (w 0xcbc0f782168877 0x129608a8170842f 0x7bc4ca452d8f4e 0x250445588e90dd6)))) (q (q (q (w 0x182298c32f12f6 0x234c1d242998532 0x24d43ab84be8a83 0x254418781eb021e) (w 0xcbc2a086e90302 0xa940aa458b8496 0x24c3cc8ebb0502 0x114c0b585591b2a)) (q (w 0x229c3ec88c71162 0x126416482db0b16 0x245429984931866 0x2d0c030850f0496) (w 0x23c41dc87b28b17 0xee645187d5115a 0xee4298897b1161 0x162c07e801b0cde))) (q (q (w 0xa1c40643b98a1e 0x15645d68093014a 0x20e441d84530b06 0x20cc41f87c1106a) (w 0x47428782990772 0x20421dcc5390866 0xa1c04980a51492 0x160c2298bad0ab2)) (q (w 0x2184287829910d2 0x218c43688670f8a 0x14e4219811d0772 0xa4448e8ade8533) (w 0xee646388b11bb6 0x85e45582171159 0x162e397892f1029 0x24c27488e104b5)))))) (q (q (q (q (q (w 0x8ac23882850822 0x4e41528221045a 0x1704143816305b6 0x31fc1c3838307c6) (w 0x13a61258671139e 0x241457f85970d15 0x26322dec3e10ab6 0x96c32fc6e91212)) (q (w 0x2dec2db8287046e 0x162c3dd46718b82 0x85e1dc82170a62 0x85c41a897b1075) (w 0x6c2de87a30ce2 0x54c20e84e901fa 0x14ac297850f1522 0x18414c811d16d2))) (q (q (w 0xa941d48784842f 0x31fc1c182db0272 0x357429643b98496 0xee407e801b03de) (w 0x2a440a985bd10ce 0x85c430882b10c6 0xa64295850f16d2 0x25d210bc061023a)) (q (w 0xa664e882ab1902 0xb6c14e82a302a9 0xee6125838318fe 0x19b42418a311a19) (w 0x30cc1c2814709fa 0xad4157815489d3 0x10e423580d28a5b 0x5f403685b700e6)))) (q (q (q (w 0x34e5a183871ada 0x16ca091c5ff0245 0x2e14299842d0872 0xeac11780d288d7) (w 0x48c0e18bcd0a5a 0xb6c1728a830bfe 0x14e42358b4309d2 0x10cc6fa83b90036)) (q (w 0x18408e82171686 0xa8c09c40d38a72 0x92c1c18c7f05b6 0x2bfc2d68c208773) (w 0x3abc1d68a8309d3 0x89c01d452d8706 0x181425784bb0822 0x2bc09181370cc6))) (q (q (w 0x63c0da838708e2 0x4e454183e30092 0x14e429682db129e 0x2a4419b8b690a5e) (w 0x85c06981530772 0xee400d8061023a 0x18429c80d302a6 0x422069c217023a)) (q (w 0x358440241238452 0x85e29c8ed282a7 0x2a7c39d83d902a9 0x85c249849916ea) (w 0x47421985391686 0x85e03080d30c2a 0x17242d688211ac1 0x18547368a9d1706))))) (q (q (q (q (w 0x34c10b84c316d2 0x325a069c061023a 0x15643928bad04e2 0x214c2298adf0b06) (w 0x378c2ab88511bea 0x143c3e1846b1686 0x213442b884b00c2 0x2e9208ec0db0a72)) (q (w 0x16ec42983b50b02 0x2e445bb8cd7120a 0x2134069806107c2 0x12fa10bc0db0a72) (w 0x1e940968d590c06 0x2de409b8325067e 0x143c2e08189052e 0x14e442b80d300c2))) (q (q (w 0xb8c75f418981b6 0x15ac0f583230506 0x256c09b88850aae 0xa4458280fd0b76) (w 0x1e0c46e8a05050e 0xea43928729175a 0x6244298adf0b06 0x14bc5b4821710a2)) (q (w 0x210c29c884d023a 0x36c287884b10ae 0x30aa0c4c0d300c2 0x5544428a8903f6) (w 0x24542db8dfb049e 0x378c2998439085a 0x34c6f48a8708d6 0xdba10bc53900c2)))) (q (q (q (w 0x2a2428e81fb09d2 0x1e458481311af2 0x34c0308189042e 0x7c45a7891a8313) (w 0x47419b86a30bb6 0x213401280fd02e6 0x1841ce80db0a72 0x12fa08ec0d30312)) (q (w 0x4c4473417389fa 0x3abc3508079155e 0xe0c6f4824b042e 0x34c0c4811d05c2) (w 0x2a7448f8c7a823b 0x14bc0758b6909ea 0x1d1c34041898c2a 0x18408e82ad0bb2))) (q (q (w 0x2b946ce89be83e3 0x3f405285590892 0x212c2e08ee903e2 0x378c426846b0f86) (w 0x34c08e81890a72 0x1e0c19e80db00c2 0x2d0c6f1816b1b2a 0x6243e18539109a)) (q (w 0x34c06d850f1096 0x36e030811d0c2a 0x36744e184b3063d 0x312c1708e0f1bd2) (w 0x34c08e80db0c2a 0x198c4a4406180c2 0xf041df816d0c0a 0x208418f406180c2)))))))) (q (q (q (q (q (q (w 0xa12069ce8f1aca 0xb7c18d81d7005e 0x476114870881b7 0x2ef20b6cbf501f9) (w 0xf0457541898b36 0x85e6ec882883e3 0x1a2138c3c11509 0x8a434a406983de)) (q (w 0x9a432186490c32 0xa5e5238c4d0b32 0x12b2156c617153d 0x9c20843379356) (w 0x29bc14b433d8066 0x149c40d82711336 0xa5e30a81f10a46 0x139432185991335))) (q (q (w 0xa5e30a81f1052e 0x83a1cec1ef02e1 0x178c09b420f8062 0x154432343d988ba) (w 0x9fc7208280885b 0x10e65dc88328867 0x228444683751065 0x69c5638dce88d7)) (q (w 0x20c46eb88928967 0x13a604c81aa89cb 0x148228ec24b1a61 0x14862f085df04be) (w 0x3252296c1eb13f5 0x135c37f452f8b5a 0x28c59344d389a6 0xa4c60c80fc89af)))) (q (q (q (w 0x23846134531850e 0x294222458b82d2 0x19c66ac81c28b7b 0xe92340c9e518ed) (w 0x399c0d5468b96c6 0x4d2350c0970d1f 0x1a3a351c0030016 0x2f740ed897304aa)) (q (w 0x8720edc3350676 0x38402e825d0032 0x6ac05b80b90352 0x307a00cc2f3012e) (w 0x3840328023042a 0x6ac0d4827904ee 0x8e179892f0d0a 0x1763ef82691581))) (q (q (w 0x1bc41d280230745 0x4fc06e81a68047 0x1a1404140b78222 0x8c78640838de2) (w 0xd5c38440dd814a 0x31c0d140e186ba 0x9761258a58843b 0xcee049833581fa)) (q (w 0x1aa447d8a4b14e9 0x23ec5ab46b3867e 0x1cdc1d146c58d52 0x1b343748279074a) (w 0x6a44af86ab11be 0x1552365c291014a 0x157237ec1bd09de 0x73c46246ff9c72))))) (q (q (q (q (w 0x3a1c44182870522 0x220c23383fa8e6f 0x232c26c854287f7 0x1c245c58ce10a1e) (w 0xfec2ec82b90566 0x10c420e42b38b82 0x1d5e14988da87f7 0x7d418e80db0641)) (q (w 0x1cb420e475d8496 0x14343b7c9cf122a 0x1d723efc5c90ea6 0x2bf40fa8c950d76) (w 0x3a1c3ef824b1106 0x8c3ad47df86fa 0x22dc0528add0fcb 0x1cdc41188011102))) (q (q (w 0x20163ef8823004a 0x27ac6fe8a6b08f1 0x26b223cc0a5022e 0x10440e883d5021e) (w 0x1f5c0268d4b02d6 0x198c295899b0c86 0x11e43da84ef0dfa 0x160429c88971106)) (q (w 0x74408789f2901b 0x190c4658d4b0c66 0x160444186fd0cc6 0x1bdc0ed46338982) (w 0x1ed408b84c513e6 0x1134228880d0c66 0x177c2ee84491ad2 0x1cdc011871b0eb6)))) (q (q (q (w 0xdf44008881116e 0x225c2e385c9114a 0x201445780a50a72 0x208c2dd85c1118a) (w 0x30fc67c41db8fbe 0x133c35588cb140a 0x11e2226c4c11d8a 0x1aa44d4844d187e)) (q (w 0x208c76286ab140a 0xd2c384444d8fbe 0x113414383ab1a5a 0x76c43589e90f6a) (w 0x14e444b85c9114a 0x17044628805115e 0x4741d741db8b76 0x266a08ecaaf075a))) (q (q (w 0x1572226c5491636 0x914504445196d6 0x19ac295844d0e12 0xdf46fd88831afe) (w 0x3aea23cc1db1106 0x3c41c540a7814e 0x183474a44c585be 0x1bde1a9831e8c67)) (q (w 0x1472012c02510c5 0x1b8a28eccbb125a 0x15741ec46e38f7a 0x1ef666785ed0bde) (w 0x5b604980a502d9 0x1f7e2cd8c710be1 0xb3e16781691369 0x2cc2402c71105d9)))))) (q (q (q (q (w 0x3084323480d9cee 0x1c61148118c46 0x2084412484f801a 0x21f62c6830a90f3) (w 0x22ae3d3811b1055 0x2b823d1c7a31ab9 0x212a458c44313ca 0x4da469c9dd0966)) (q (w 0x320246dc5b30856 0x208432348e78542 0x243e0fa8ccc91d3 0x92c2a0491b86a6) (w 0xf9c0198934923b 0x7422bbc57707fa 0x7041d8491f824a 0x148c331881a925b))) (q (q (w 0x256e2ad85391722 0x269e4cd804d0d81 0x1d4c286807b1891 0x254c70749bf9cd2) (w 0x272e0bc8e2692a7 0x277626781170951 0x15ea4f2c55b0a39 0x27f669f8e1b1a26)) (q (w 0x2aa2496c2b51259 0x29ba47cc92f11f2 0x28263238549176e 0x11661708d8908b1) (w 0x288629581b9133d 0x209251fc34b0dc9 0x92c1e08acf0772 0x291e33487530a3a)))) (q (q (q (w 0x33f451f8be10755 0x29ae0dc8aae94b3 0x1de43ce811709d1 0x14ea543c1c1037e) (w 0x16ec4e749e193c2 0xc8454786489583 0x283448e80fc951f 0x2a402080d6958f)) (q (w 0x34840c98a1e8153 0x2bae04584ef0dfa 0x2c6e0ac802f01a1 0x150a593c02b070d) (w 0xd745644b4f8a2a 0xbc28d82f496af 0x332406b42f5821e 0x41c07f813b005e))) (q (w 0x19240b0815f045a 0x146e02581af06c6 0x1554017819701a1 0x41c07f8cc90276) (w 0x2d6c55a4b5d835e 0x2d740b0822302da 0x12c0f281af021e 0x16b7)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(12,389328223537849340062758766730645495627793),(13,15033811097),(15,465561775529117575924051373723523234676770),(17,1072086299601892661888882589710),(18,1008911881928704047),(21,98967926169768),(31,842272098311569576),(34,7158178974896976445586),(39,7822338328240803946633),(41,4888635183947949998675866315522182),(43,435805674616520401644369838214),(46,1121528813870252205),(48,16309264599),(49,6774572422831445352316657853841474),(51,1139547609419407541),(52,31131869222130632009891854),(60,8965991420967171367046),(63,16913186902),(64,8966158068996791148678),(65,130872972157190267312922638),(74,123615100178949695544107023),(78,16617053857906804222962006482395258895),(80,623997043402050974995499638963),(83,842269349196734603),(84,62870636662092568835793031),(87,11678122127),(88,117659959230615),(91,10552798666439797186579),(96,1288161445293195278),(98,96720928460606464999227408),(101,869292046472192081),(103,130302598029450),(105,6899906536868590977174),(109,480377259277109102104450097290),(110,2028481147332108214015003686461474),(112,8929093428119875035250),(113,128105185681579),(115,4316911943906366947368),(117,139104933011629),(126,1425454),(129,8117409665079062012051),(132,76473745663680668939780273),(140,136902151168176),(142,8929093427020363464818),(143,157234122432526),(145,76473745663680668939722921),(155,15839543500),(156,98968060395688),(162,8486371569801828384942),(163,102816283852946),(166,157234122547214),(167,76473745668175471400386712),(169,9335174031206992150696),(170,842272097908883612),(182,842274847224807439),(183,127008761127081),(184,252231818856939542),(185,5030592243830799285141530316308630),(187,1825580289944514897476308764278790),(191,12483526811),(192,3383607),(195,1121528812326625449),(196,1121528812863496361),(197,117659958722583),(205,66498779112442267255906444),(210,299616249482075197641676996622),(214,931005871798895159290219675704),(231,139104395739312),(232,8523238035800989048982),(233,102264245534735),(234,873792345753075846),(235,873796743799586950),(236,124804368777350),(237,1139543762537996402),(238,873791246241448070),(239,873793445264703622),(240,873797843311214726),(244,107214464712872),(248,16376553667),(249,10847144912192706764806),(260,819750800968704134),(261,1035927981531660455),(262,1035923583082487942),(263,1035927981128999055),(267,569508639837186475852587991087),(268,8560329705972183711912),(270,66498631615052520713519249),(284,12987642871347265273953),(285,1121502421430018193),(286,1342104577746755594),(296,837765199746654346),(297,1089951383434608731),(301,11807033199947460124720),(302,102816082632846),(312,1085492319867273425),(313,1597626),(325,11437823592292419944470),(326,73450582393254627870400646),(331,9335174031211086225629),(332,8892204447971136626841),(342,1121529912375287977),(345,871586261144307917732147109913),(350,34155991543079228959498254),(353,1080969475564880016),(354,31435871654542306642878486),(357,13208413754460270772311),(358,117659421818895),(359,4243142982560129671197),(360,282270278373146871828672757766),(371,837769598330101906),(372,1089971177462849682),(373,599232499111769452597506064552),(374,1121528812863299737),(376,4316799350066922192914),(378,3245559438304858114609298866405402),(389,15571148995),(404,7896048723000072126550),(408,76473598089726430063116454),(410,102815679758382),(411,1292580927314640918),(412,9335151502766246666396),(413,102815678971919),(414,8560262142083443318919),(416,4169432570757491589137),(417,1121529912375025817),(436,1116998273120780440),(438,1116994424628682904),(441,132504909906065),(442,13208337187767973240879),(444,9003105606937009897652),(446,1982650),(447,9298122867041077305433),(461,2515266397298923014271456770277404),(462,463901551636111382),(468,53332488708113),(473,1135039051855175727),(474,9150422813660022513722),(475,247615514129579596624601300998),(476,8965991424265974833324),(481,1139543211440177346),(482,12081004712),(492,1085495618469372113),(494,2029353540382831616014),(495,1288079524898250777),(499,117661167575174),(500,126457260597382),(501,126458200121478),(503,138552827142230),(504,1116942189973676087),(505,106114483200145),(509,13624254602),(511,133606166700233),(516,138554573168781),(522,9150679567226287792326),(523,9187573050975391776947),(524,1540287703315832854),(525,9187564043773922443440),(526,13691871370),(527,601697498894834647785387901062),(528,19194404911),(529,34156139369260887371612207),(531,75264524556531677361733805),(532,1094501717473804423),(534,1121530462734844065),(535,15168282794),(537,8597218666330316988586),(540,6715020197586421358606),(541,794830951929376754432416866342),(543,138554572824763),(549,1035930174715650106),(550,76473745582605427870720169),(551,53332421566489),(552,9187568544625240498329),(556,73450139590326567721721994),(560,1080962878159519856),(565,108207347321653600325419055),(568,131956429430928),(569,698084333675954190),(572,1139543761732690034),(574,12470512453668838203410),(578,117661972979858),(579,8966158068996791148697),(582,6899884018312510038030),(586,16913416378),(593,842270990074765326),(594,252231818856939545),(595,1589827299216908370),(601,1288131758479073302),(609,139104933011692),(610,842273747041968275),(611,157236001693722),(612,9150666047630171045977),(617,123314123386405014953541657),(619,12507189738243388203018),(621,138553498271835),(624,139104865894573),(625,2776769478865242419453027998127900671114297358),(626,569517102317626487904107937806),(628,19193315345),(631,1013429226861772953),(633,1017924578943811722),(634,1121515618656944322),(639,102815948316811),(646,12550774938),(652,138553498763357),(653,41376785445821109830766492950790873233),(654,15168135343),(655,9298239962829606625341),(656,500915584819723041118006952914951292125218),(662,752127529204236302),(663,1067477918673133737),(664,69822624248208378479124497),(666,1094477525533655194),(667,1585329197751664657),(671,8117346603139205382289),(672,96721223748140282277273656),(684,436899197002948622),(686,16242229475),(687,1035908187906162790),(690,4381495706021814894946548746158214),(694,108203030283585266032975910),(699,69823841868439531554300079),(706,76171292622637906038980776),(707,2271889873848535090615370251567138),(708,1103480874954039442),(709,292766414593564686),(711,7969817691493806317718),(720,1292599619347955737),(723,9150670557827942711496),(725,133606166577325),(734,183623811121199),(735,76473708517959602481078422),(741,112713499254954),(744,1085484072456175761),(748,139104395854000),(749,106114617417873),(775,9298276039463033012434),(776,1139543762806636745),(777,13724936101522781667380),(788,1117027414004564148),(793,1094477526070108243),(794,206716307021912),(806,1139543212043927697),(810,133057014005819),(813,127008761061545),(815,176474837868586),(822,10470252679),(823,1116998270905163831),(824,554662124151880725197212582032),(825,10470006812),(826,14315123789751604543522),(827,2312442300355490579888528234397714),(828,14942159955973048975366),(829,58337496915970829881565356),(830,16242098262),(831,1508763056686546982),(832,1292595221972467726),(833,96723363809133160428929071),(834,3547439),(835,8523413681683813367961),(836,124257364713626),(837,76468727491679102341414960),(838,842273746907775115),(839,216198623455789070),(840,3481873),(841,3514641),(842,1094492369276207272),(844,3449113),(845,3514649),(846,3547417),(847,211692274780913678),(848,216198623455789073),(849,117657945956491),(850,56630687752239),(851,4381530368342877992106098368331910),(854,1094477526070411403),(855,7933050312382290796692),(856,15532703509395867631641),(857,86749762600709384632279065),(858,133606166601898),(859,13577312604387119849489),(860,968389381894357081),(861,102816082608267),(862,157242712481806),(864,534854176828936409132123234440),(865,3186987),(866,10589570629969407311928),(868,1121523315976626377),(869,2515298595527229456841517163577370),(870,3481903),(872,106114617548960),(873,963869287847886934),(874,9298275989428407902297),(875,170978420654128),(876,828762948831117480),(879,3547447),(880,783706608773414958),(881,1094481374629568646),(882,106115221545129),(883,1080963428250927248),(888,3547457),(889,810742502202146832),(890,1094477526137757862),(891,1121496924475957398),(892,1080944184179867760),(893,8855274904080005603375),(894,68010194857576208979402897),(895,9335142504913243078825),(896,1022419930287661190),(897,12483493912),(898,8560329705974532849858),(899,116010826260627),(900,1089970077414260850),(901,43985431379982),(902,193528073035864),(904,1121515617918664857),(905,1121523315976634537),(906,43985162944529),(908,13208413754460270772294),(911,315820256189040086022491627819377106296977),(912,1121502421899804825),(913,1116991675178483832),(917,127008761258150),(918,15838961803),(920,8523350641186648252554),(921,12483739702),(922,1121523315976626345),(923,1089933786348920879),(924,3449191),(925,9187577558973267247304),(928,3800425643781877055505),(929,9298275989426595913817),(930,12483428368),(931,121510599205058),(932,4464634540575601393744),(933,9187564043776003088578),(934,1040455773166362759),(935,102266997989527),(937,16980345005),(938,36574175493948579860906031),(939,1360149213027319825),(942,58639802162356030841102474),(943,112736502093620529255030818),(944,134156727574675),(946,1103515514603790506),(947,1441187618846343197),(951,1062971020645097627),(952,1139541012081344706),(953,1035943925054292115),(954,12988012083499487592462),(957,98967590600794),(958,4169450593402942357552),(963,134702188298408),(964,4464634531228745654297),(968,1135043455740551257),(975,684627416971264024),(976,16980541681),(977,1116998272919207993),(989,12987624852550708895836),(990,9187568552324171047088),(991,1121523865061171353),(995,2064570),(999,1085473625350676640),(1000,1116994970223075355),(1006,626472924366146514227314466984),(1007,1121530463808782505),(1009,819735405792378934),(1010,913629974573363986701794689038),(1011,842272097640358027),(1013,864790096045736000),(1014,1288079527045947421),(1016,79170877382671),(1018,80273610948698),(1019,1008886590141939808),(1021,133605831188693),(1023,133605831123122),(1025,66497229585940075653529739),(1026,9187564028380759531673),(1027,1080949678986207313),(1029,1135006073687965820),(1030,76473450434695301386748073),(1031,16980541613),(1032,1139547610761855157),(1033,139104932823221),(1034,10552618574138192035887),(1037,1099011914909532372),(1038,106115153797167),(1039,73450729886136926427553966),(1040,102816753819818),(1042,1089973926376145066),(1047,9150548936445525671993),(1051,1139547061408899245),(1063,7158147444751044247694),(1066,463919145969639449),(1069,138550948364315),(1084,1089973926577488042),(1086,136905372786883),(1087,1080980472493310064),(1090,1022435325195247754),(1109,7084369463005371957271),(1112,360328653864837134),(1116,1090003058870198353),(1119,1089950282312065105),(1126,8929264569304701395113),(1128,508960090112778262),(1129,157242646298646),(1130,1080969473349263407),(1131,69520134534379144305860742),(1132,1360178899841269774),(1133,15839543505),(1134,3383655),(1135,3383583),(1136,21542158350),(1137,21542158358),(1138,132504104575136),(1139,1085474175374975149),(1140,9187577545776241746090),(1141,9150621011629736509529),(1142,69518842983037269615321177),(1143,98967590600871),(1144,9150666047626010296409),(1145,783720353071489158),(1146,2941215),(1147,157784281120816),(1148,1950161454934712345),(1149,3449209),(1150,36574175471422335386845231),(1151,4464634540573453647920),(1152,1121529913046130869),(1153,1697919189174255696),(1154,133606233923782),(1155,977399330331181209),(1156,3383599),(1157,16107651184),(1158,188572754477144),(1159,7158165463547868733609),(1160,36574175471427284195803161),(1161,4464634536726706651192),(1162,121509793718447),(1163,85772310036623),(1164,76473745663680668939780263),(1165,9187352347652193116329),(1166,11806790008317904691256),(1167,8523238035800989048979),(1168,1089973376486047912),(1169,3481959),(1170,824256599686439062),(1171,100617260703894),(1172,9150666051479267770566),(1173,119311240405195),(1174,1013416031379857553),(1175,3547423),(1176,29058351118),(1177,8855473083357954695207),(1178,102816082608270),(1179,8117436673482283974801),(1180,7121285486749557293206),(1181,9335147008512400974026),(1182,8855504605810728960144),(1183,12550750235),(1184,1441214007528063023),(1185,102258473934875),(1186,2482463),(1187,11806618818198368641080),(1188,1933507),(1189,102265050841115),(1190,828762948898070675),(1191,8965991420966902775942),(1192,11437526296992653131814),(1193,623996742166720263963106812087),(1194,16912613392),(1195,34156139369264188121284678),(1196,8892375605098747134086),(1197,9335147003015178461378),(1198,132502896615563),(1199,216198623455821838),(1200,616566985905080863730773270711),(1201,166588562423822),(1202,157233853964302),(1203,1121530463943147702),(1204,75264487577461392254812304),(1205,139104396050640),(1206,1044962122311065775),(1207,1121523864993988761),(1208,1139547611231568050),(1209,292766964349321230),(1210,869297544836251801),(1211,14362320982),(1212,3514721),(1213,4169401060404111015983),(1214,176478126571600),(1215,3481935),(1216,76170591479681533438451734),(1217,3514703),(1218,2951812344557387202574),(1219,3449143),(1220,157786428899408),(1221,4169450602750603173935),(1222,166029477404714),(1223,16912957498),(1224,2064579),(1225,707150362641645626),(1226,1042418959786412277015595376678),(1227,1134987379708313691),(1228,102816418193576),(1229,1139534415615557826),(1230,9298240007366338158752),(1231,1139531664957218976),(1232,1445681871819423758),(1233,2398324453952576495638),(1234,1292563332980850710),(1235,2821350558468657580999291496881050070063194257),(1236,3449175),(1237,2810143),(1238,396364600662245398),(1239,3383639),(1240,9187573055923462873301),(1241,1094475326778867880),(1242,391843957598208026),(1243,29319845718421472788291606),(1244,3514655),(1245,1121530462063755417),(1246,9187573042176412975271),(1247,139100771721389),(1248,4169432579004432842800),(1249,1139547611231617208),(1250,869297544769192109),(1251,12550815883),(1252,8117409660680814100507),(1253,73450582433783175621877915),(1254,102816149790886),(1255,129755929600175),(1256,132504104665263),(1257,1139547611231699122),(1258,133606502359210),(1259,2398346971951317434382),(1260,3383631),(1261,2892111),(1262,1540297598853333017),(1263,1040455770616176806),(1264,117660697690265),(1265,1139547611231748312),(1266,133606166454447),(1267,43985162911758),(1268,123708011634841),(1269,396364600662237198),(1270,8929246549407895470222),(1271,8929061886975671803965),(1272,15503745190),(1273,292764765326065678),(1274,121508115734677),(1275,116560246309013),(1276,123155772080155),(1277,216198623187353614),(1278,74962256293718162515812518),(1279,869295345141883022),(1280,842274297670213779),(1281,132505715417264),(1282,3481969),(1283,129753781854347),(1284,9335174031759768043704),(1285,1135039063399211180),(1286,1441187618644942865),(1287,34156139369243293977493518),(1288,6494024117452704669832),(1289,1116998273120780461),(1290,7084382987553988771984),(1291,1035929631336022183),(1292,1035927975893524519),(1293,12550750259),(1294,12549775403),(1295,102816753819802),(1296,1139534413736288413),(1297,102816282968111),(1298,83568722632727),(1299,252231819058339865),(1300,6899906536868456636566),(1301,13872496542762679066649),(1302,132504104665257),(1303,1121523315305275561),(1304,12550594707),(1305,13208332681419566800943),(1306,12987588814959610134582),(1307,15167873163),(1308,75264524651099022461124785),(1309,9335169496821240537242),(1310,15167774859),(1311,106115154436265),(1312,11806461178466844139537),(1313,139104396001450),(1314,1396163716999209010),(1315,9335043399330477555887),(1316,102816149790862),(1317,16980344949),(1318,139104597450972),(1319,1360165705768886314),(1320,1117027414004408500),(1321,34154552728568326877552662),(1322,2398346976349900914710),(1323,139102986346675),(1324,869297544769233071),(1325,13577943169909817737264),(1326,76171514204247570341306537),(1327,130304208887976),(1328,1657454966879428688),(1329,8855306450726129352848),(1330,31133049948863736691679246),(1331,1080943079768596527),(1332,1139547611231781084),(1333,1013416031312847005),(1334,995414828352340162),(1335,1121520016837673154),(1336,1116998273120706712),(1337,9298280542513307254996),(1338,13872496542762007986201),(1339,1121515067424448672),(1340,1139547611097399465),(1341,96218408665227),(1342,55616380669045303061651592),(1343,8560262142083443261511),(1344,4612122915974116999197),(1345,9150454355355659141272),(1346,1085491219483205826),(1347,86446498006562404527955996),(1348,1094477526070509718),(1349,1094477526070542490),(1350,1085495067505270953),(1351,75264192524140601371189414),(1352,12550643851),(1353,508966138500882524),(1354,133603213631642),(1355,1292595222710714416),(1356,623993417178057513059625566343),(1357,1585320401323089945),(1358,1121530462063894697),(1359,136905573990569),(1360,8560329705974331482306),(1361,16107044923),(1362,9187564022883134406825),(1363,436899747295608854),(1364,157236001456153),(1365,1094498968359362743),(1366,869295344739156113),(1367,106115154485408),(1368,134156727935186),(1369,20871036942),(1370,252231819058135054),(1371,1441220604597829661),(1372,111611974123661),(1373,1693488165703065688),(1374,7084346957107501006992),(1375,1085497268139204777),(1376,111063225196653),(1377,9187573055923462799541),(1378,3579064714900986707990),(1379,11806790008310522642449),(1380,106115221397657),(1381,3579060207452397428761),(1382,1116976276981882939),(1383,134702725243050),(1384,436897547735482390),(1385,436897547735482382),(1386,53332219740177),(1387,1288077326143430681),(1388,70427603630808318149271692),(1389,1099011914909311159),(1390,13577312604388260847663),(1391,193521630584924),(1392,19193348113),(1393,1094502268303753416),(1394,132505111208081),(1395,12953518129),(1396,1085494518957400233),(1397,306288694091985532322646442955558781821064),(1398,623997044361407791259610415304),(1399,9150548933144977547322),(1400,436897547735875654),(1401,12617982821816877670422),(1402,12359728404784943906830),(1403,1080992019110232231),(1404,12618009843415447429145),(1405,396364600662482970),(1406,842273747176341672),(1407,1139544311555645621),(1408,544983389170769934),(1409,1035925232752582790),(1410,1657386792527921249),(1411,130307363135666),(1412,133603213631658),(1413,133052987965608),(1414,1094505015673315511),(1415,1040432681274515591),(1416,3514711),(1417,34156139369260889183813712),(1418,8965991420966903046278),(1419,1589832798117167152),(1420,1139544312227045589),(1421,4381515505807781684651155264700551),(1422,12322934004626560786446),(1423,623996742240588306150480822446),(1424,8486331036855090659496),(1425,1121529911972389045),(1426,16980345037),(1427,842272098244427930),(1428,11806425149669825175577),(1429,101167352135815),(1430,133603213615131),(1431,7121276478999942758446),(1432,9335137996365679460546),(1433,134702725242923),(1434,1657386792527462417),(1435,62127373238289),(1436,1288079527045734425),(1437,8597223194669492920498),(1438,1139534415011578050),(1439,8486331036855090684078),(1440,396364601467551769),(1441,123160135016604),(1442,842273747444818089),(1443,15033909344),(1444,8117508750867732578449),(1445,8486466160789045043374),(1446,9298253519815964197066),(1447,1585335794821455960),(1448,74962256293718160435437736),(1449,19194404878),(1450,7158129430352400441490),(1451,106114214764697),(1452,12655605966224877092920),(1453,168384721279067809800363785357589339862234530499199031),(1455,66498742309027761852973196),(1456,157236001693710),(1457,11843949168156174057520),(1458,106115221397649),(1459,133603213631515),(1460,1139532215182966941),(1461,1121523314298642585),(1462,157233853972505),(1463,1085494518957662409),(1464,134702725243034),(1465,132504104468625),(1466,1121529911972421813),(1469,139104395796656),(1470,1135039060043497647),(1471,9298276039463368556754),(1472,133606502359242),(1473,139104933011682),(1474,1139544311555875029),(1475,76170813101849437205921880),(1476,12886425664),(1477,16980517084),(1478,8855473062466562695215),(1479,136902151168160),(1481,96768768712846),(1482,11437787536557365993494),(1483,4381495706021261492624337325392006),(1484,292764215570382873),(1485,1121529913046376658),(1486,1121529913046393045),(1487,900812295659192457),(1489,1099011913835520147),(1491,9150666051479267909830),(1492,4464621031976145264728),(1493,1121523315305160857),(1494,508963939007823920),(1495,1008912431886819375),(1496,8965991420965225054342),(1497,11437373169657520111641),(1498,1139547609419415733),(1500,252231819058159630),(1501,139104530170037),(1503,76171514204269013099806900),(1504,36574175493945280184918033),(1505,106115020071065),(1506,15436562534),(1507,9150679567226287751366),(1508,247605539200120032794440384522),(1509,12214837302),(1511,35738087718959),(1512,102816284008602),(1513,133606166577322),(1515,869290946692645017),(1517,1013431425616593053),(1521,133605831155925),(1522,792729753027223687),(1523,12550791322),(1524,133606166700245),(1525,119311374639250),(1526,1044962122311000233),(1527,133603213615274),(1528,15167996042),(1529,508960090112999438),(1530,6899915548466227757198),(1531,106115020095641),(1532,106114483224721),(1533,1094492919300546707),(1534,990879889489027212),(1535,139102986313901),(1537,1121529913046163637),(1538,1040428282691272873),(1539,12550750355),(1540,157236269916174),(1541,1616854395612930118),(1543,1103514961828012178),(1544,1657454962584191024),(1546,96768768483467),(1547,4543774792309250173201555955736712),(1549,8966135548799832473746),(1550,1896081971361939512),(1552,139104060121269),(1554,8523413684433464967302),(1556,69823804979450584575099014),(1557,73450729886136376067539078),(1558,133603213631627),(1559,65289336892081614470955143),(1560,1612398074918617126),(1562,1139544861177446556),(1563,16644522104),(1564,34154552728566677006131222),(1565,132504104665261),(1566,127008760782983),(1568,1040455769877831815),(1569,8486511180284925698087),(1570,1121528813870399654),(1571,139102986543277),(1572,14832722058),(1575,391843957598208014),(1576,16913006656),(1577,16913268832),(1578,1504258906229702670),(1579,1657386792259026961),(1580,16107151472),(1581,16913399920),(1582,8117382631936224346265),(1583,1008885488952279121),(1584,6715425589180903932050),(1585,1085468127255675049),(1586,31132238179530654429159446),(1587,16913317990),(1588,16912924726),(1589,193521630584920),(1590,138550679658550),(1591,2398328961401165651982),(1593,132506319167658),(1594,15168135338),(1595,1504264404458881038),(1596,58640023505268317957251218),(1598,810744701695393960),(1599,873801143859667114),(1600,873801143859667117),(1601,9150454355355390812312),(1603,4464634536726975152184),(1604,1116998273120755879),(1605,1094501717406695558),(1606,133606166544550),(1607,1035945574924869696),(1608,133606233923750),(1609,40047374898444427758836872034806734993),(1610,101716571013289),(1612,121510397894802),(1613,9003105604190109843602),(1614,65289410570967669760229511),(1615,139103389049005),(1616,139103388950701),(1617,9150670554525783662760),(1618,123159598211216),(1619,4543804506497560867060990052827280),(1620,1116976276981891161),(1621,129757540491467),(1622,8892375602350840627376),(1623,8264979100320718872634),(1624,139104396050608),(1625,133605830647955),(1627,34760196396652087829258262),(1628,869297544567840928),(1629,124257364729994),(1630,124258371461295),(1631,102816753770665),(1632,131947905630289),(1633,9298276039463032750258),(1634,123709286932626),(1635,15839346731),(1636,1013426478418247825),(1637,96768768532615),(1638,7158165463547868733606),(1639,1121528814205984944),(1640,1504313882884890671),(1641,132506319184045),(1642,9187577558973266985127),(1644,13577348635934797389872),(1645,111225640025577860217970735),(1646,134705611301043),(1647,7158165463545855164550),(1648,139104932954293),(1649,136902151110825),(1650,977399328988913830),(1652,963886882651439303),(1653,534854176644378894203255701640),(1654,56221839824645732097507474),(1655,139104933011687),(1656,8892398124748299206850),(1657,9187528014428355788994),(1658,1121502422369714342),(1659,9150422813659485626426),(1660,1121523865061171383),(1661,1117015867252736089),(1662,106115221545133),(1663,1094498968694833299),(1664,869295345141883040),(1665,1094498968694874259),(1666,4169256925423617753102),(1667,131955691233424),(1668,96768768655499),(1669,8929061902373466046630),(1671,586850075887736166076705276042),(1672,76472675432724834878128272),(1673,128104850071694),(1674,136904298733721),(1675,1117024664487215299),(1676,134702725243055),(1677,918845935957803149),(1678,157233317101590),(1679,900812294585450633),(1681,19193520150),(1682,96218677297201),(1683,1008925627905581208),(1684,106114214731921),(1685,128106460790951),(1686,106115154485424),(1687,1134986279256858705),(1688,124257364689052),(1689,7121267467952464429224),(1690,918831641232777354),(1691,14027415690),(1692,1135033558256771143),(1693,101167351849095),(1694,75264635363083714307678358),(1695,9150666051479267508390),(1696,111233498847462767226265614),(1697,9298276032309361516649),(1698,1099011914909589718),(1699,1062973769357050028),(1700,1135039062660710570),(1701,9150675058121249792105),(1704,85772310077578),(1705,133603750527158),(1706,534854175943384603354314457224),(1707,139104396001484),(1709,139104395952301),(1711,130304678707373),(1712,124806650757288),(1713,12550815787),(1714,842273747646120104),(1715,157233853964305),(1716,1089950282312196177),(1717,136902151102633),(1718,111612980969628),(1719,13872496542763753201720),(1720,106665178693807),(1721,13023910282176974159889),(1722,123708011577489),(1723,7121285486199533084817),(1725,6899911046515666509959),(1726,18777373889419200718953653516160606242),(1727,1139547061408858292),(1728,292766964819116057),(1730,136903225057464),(1731,9298262511619103187123),(1733,124256693625002),(1734,1135039062660751530),(1735,4929105909737559610537468450955402),(1736,1040432681274720431),(1737,8523238036351483216022),(1738,53332488175633),(1739,1085466478122246234),(1740,1013416031379914905),(1741,1013416030842986649),(1742,1121521114201645228),(1744,810742502202212376),(1745,824254950418882710),(1746,102816082665619),(1747,98967590625448),(1750,69521204589670402100715667),(1751,1616818657659502606),(1752,139104932995265),(1753,10469466139),(1754,157240632238094),(1755,1139531664017686696),(1756,131951865233435),(1757,8966135548799832473751),(1758,1139547611231748280),(1759,14362820694),(1760,16241590296),(1761,16643981371),(1762,117659959230487),(1765,1008905284121591904),(1766,66498447125093785481150608),(1768,963872585039691799),(1769,252231818252861462),(1773,9150620988537844391975),(1774,23689814038),(1775,508960090381213718),(1776,13087752347),(1778,1396163716999208998),(1779,102815746982026),(1780,133603213631661),(1782,21542330394),(1783,1441214007528095791),(1784,14429192282),(1786,9335169526511208825026),(1789,9335115457474271305909),(1792,292764765258956817),(1793,8855301948225745174700),(1794,837769598330101899),(1796,106114617442449),(1797,6899915550115562381482),(1798,138555110088899),(1799,1099011913835569335),(1800,1116988926331912283),(1801,2351385),(1802,14362239062),(1803,7896017208799139078230),(1806,1121530462734844057),(1807,72846377854967832542462128),(1808,1085497267669303441),(1809,8892294512816187367510),(1810,1657386792259166225),(1811,1094498968627724434),(1812,1035927981732978822),(1814,96768768655375),(1817,1121529912375124149),(1818,14351864157160289263626),(1819,1085473625216540847),(1828,5132066197918445213763341976281233),(1829,139104933011676),(1833,123708011618457),(1834,4464621029226963206169),(1836,508960090381041686),(1844,13557440685),(1847,963849490866233359),(1848,1117027414004105365),(1849,1085497264984948905),(1850,157236270161967),(1856,16644022392),(1857,16913465464),(1858,1982589),(1859,2064626),(1863,6899906541266771706006),(1865,770141377353924622),(1868,216198623187353617),(1869,1121528812326486185),(1870,9187564022882530304145),(1871,1121529912039489715),(1874,112713499369645),(1876,131951059804241),(1878,436899197539819542),(1880,124258572910733),(1882,10201571352),(1883,8597191663976556691608),(1884,75264635291046463315312792),(1885,842269349196734606),(1886,166029410254886),(1888,16912678936),(1889,132506319282349),(1890,157236001628185),(1891,824254950418817166),(1893,1139547609419391129),(1896,9335174031210079502548),(1902,9335137989767737180354),(1905,1139547061072363632),(1909,129754453082280),(1911,16241918016),(1916,1292595222710853680),(1917,10588940064447313485871),(1918,9334561461385602465839),(1919,1085481872895901865),(1923,1080969470195408960),(1928,12550815917),(1931,1134986277444886544),(1932,134702188167317)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2084367 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33242aa819701b1 0x5640af81070452 0x20c428d882f16b6 0x12c43981af1b7e) (w 0x22c0cf41979a52 0x21cc0cb854909de 0x6bc0cf4197835e 0x21cc277808b0a92)) (q (w 0x23de47b81a88a37 0x24c143885f105e 0x54406880d91592 0x58c19481a30082) (w 0x13dc277808b0a36 0x36fc0d785490a9e 0x1ba44a0415190e6 0xebc46f881710be))) (q (q (w 0xbc06381a70506 0x68c192810f006a 0x2254083816102b2 0x6bc2aa84691992) (w 0x2c6a063c04110e6 0x31c0c981910a96 0x6bc0b183290082 0x66417e802a818f)) (q (w 0x66606c8387070a 0x6640448aeb0da5 0x6bc5ed854b009a 0x41c664419990e6) (w 0x31c0cc819d0aaa 0x21cc6df81af02a2 0x24c14388f682a3 0x20bc04580d101b2)))) (q (q (q (w 0x31c2a784f709de 0x12c0cb885f02c6 0x6bc43981511a52 0x17c2063c53b1b7e) (w 0x29401141518b22 0x66624f810c832f 0xafe0f281e7057d 0xca611f829d18fd)) (q (w 0x1c4a24fc01b09f5 0x146e2ca88730e0a 0x2bae6df855b1805 0x33ca28dc55b0a35) (w 0x259c10c86b50c2e 0x21cc6df855b048a 0x2c6e575851b0da6 0x8fc5aa826913a9))) (q (q (w 0x1b4c58d85351b4a 0x36fc4398aeb0a36 0x2bae0df801a8a37 0x197e148865f1281) (w 0x1b4c0b7865b0755 0x196e2ad8c9f15fe 0x1a2403d86b50839 0x1a1c36985ab048a)) (q (w 0xb245dc87ab15d6 0x29432d855b1986 0x3e4242465b902e 0xe1430587ff0d0f) (w 0x156c32d868985b6 0x29435e865e8cb7 0x217c4a086e911be 0x36fc28d88310cb6))))) (q (q (q (q (w 0x2bac1d6465b902e 0xc9441783330f56 0x146c44c88310cb6 0x327c1348b7c8a37) (w 0x7e44ef8c048cb7 0x92c4ea865b0da6 0x36fc2ad86890a36 0x349466c451b8bae)) (q (w 0x1bb44ca8a0503d6 0x20bc2c185410dd6 0x2e0c1dc889910be 0x92c2da8d490b76) (w 0x175c6df883110e6 0xd0235ac51b1126 0x217c44c882f0b06 0x1ad21a0c85f0536))) (q (q (w 0x83c13f46b583c6 0x8fc6c5820f8502 0x36fc34486b50da6 0x203c1f746b58a36) (w 0x92c1c18cdd111a 0x92c5f743ef9b7e 0xfbc36946bd9b7e 0xd043b2864487df)) (q (w 0xfbc64a82a3045a 0x224c35e8e170f16 0x36fc28d86b50496 0x226421d85408683) (w 0xee448c885f105e 0x20c443989771136 0x88c0f588930bae 0xd0410781e304fe)))) (q (q (q (w 0xd0628d8dbf0496 0x270a1dcc2911731 0x59c71a43ef8e22 0x21c43f784e50352) (w 0x1f2c1ca86751062 0x1b3c3d589b9018e 0x275c196832b064e 0x217c1488d0504f2)) (q (w 0x7bc2b387ef1122 0x1392063c8171062 0xeb40dd8dc515ce 0xb3440b8567018e) (w 0x26e4604888c818f 0xb340f782790d9e 0x205c063878b0526 0x115c00c43959062))) (q (q (w 0x2b2442f8d0513ae 0x13946e283950f96 0x159c43887ef1122 0x9e436789b90d26) (w 0x7bc063878b0526 0x6616688171062 0x31e449851b0cf9 0x29434740198032)) (q (w 0x10ee22d8544872b 0x7bc13a8a1d0619 0x24241488831018e 0xc944a086e90302) (w 0x31e6df88170032 0x9d64ba81bb17f1 0x1a3c28d823710f1 0x39bc6df801909ca)))))) (q (q (q (q (q (w 0xc3640b878b0526 0x139643c82651afd 0x39bc2c182930579 0xd8413a88990f16) (w 0x9d46e2817084eb 0x20c428d889303de 0x217c00c8325102e 0x223a13acdbf018e)) (q (w 0x23ec1d78a2b0382 0x1a3c2fa86a9050e 0x22641668bb90356 0x225c19288171062) (w 0x6413a8879046e 0x1eac6df80c710be 0x266215ecdc5061a 0x21e415e835f06b2))) (q (q (w 0x31c42f801904ea 0x13944ba42bd9b7e 0x9d415e836106ae 0x36fc063885f0032) (w 0xd0444b401980fe 0x392200cce150032 0x3b2c3238621134e 0x2b3c33340c7837a)) (q (w 0xaf66108d7e84eb 0x192a10dc21b0b0d 0x160447f42cd8e22 0xc362f785eb050e) (w 0x19ac6bf874714f1 0x16444b581e50b82 0x188433443418aba 0x146e2e08c2089cb)))) (q (q (q (w 0xadc1d582311961 0x6444a86d30b0f 0x30ec575836c8c43 0x36fc43988e711ca) (w 0xdb600c88951b62 0x19a430487611931 0x188416d861d0c97 0xdb66df867d06da)) (q (w 0x18863b082db1935 0x21cc30e8e231ae1 0x22546df867d0f42 0x1d1c3ef46938032) (w 0x25f452046b5953e 0x1744542878b111e 0x19ac186850f0892 0x17442f8430d90e6))) (q (q (w 0x20bc2e0830c8d7b 0x183430a861b1132 0x19f400c88951062 0x1a4c40b836d10be) (w 0x643d08894861b 0x124c3434019861a 0x6600c807e861b 0x21821b6c24b0705)) (q (w 0x2644584493928e 0xeb4114802a8cfb 0x156c5f84687875e 0x3334194867a8d27) (w 0x1b4e47183a08cf7 0xc6c142807301b5 0x1bae5df864881b7 0x1be609781310df1))))) (q (q (q (q (w 0x1c4642b832f1085 0x1f343a3c6570f85 0x124e249884a8ec3 0x28ca3b2ce5302a9) (w 0x17dc25447ab9246 0x1aa447d89a90c72 0x133c08a89b516da 0x3c1248c7e8bef)) (q (w 0x7940fa867a8fdf 0x5400983291a66 0xd1452c467b8fde 0xa7411f8e0a8fdf) (w 0x34ec33d429d99fa 0x1bcc151834b13fe 0x11f233dc7ef053a 0x11f625584ad0916))) (q (q (w 0x2952245c06b0121 0xcb46e9837b06ee 0xa445e74377822a 0x8a4181870886f7) (w 0x682407c3af075a 0x2a441be4817892e 0x1764116896a905f 0x10e02180d89063)) (q (w 0x303a438c3b518d5 0x2246333888f903a 0x224e32988bf0ee9 0x224c159801b0f69) (w 0x1cdc011870f0e5e 0x22dc440880104de 0x3a1c29e80a50ca6 0x11ce23983848567)))) (q (q (q (w 0x9d417f82870919 0x36c415e8d7f0756 0x17041598eef0cce 0xace0528e8706fa) (w 0x27640d4850b18ed 0x2b7c3978725125e 0x29432982b3118a 0x203c0e087968567)) (q (w 0x16dc11b82450eae 0x35d43cb448d8cce 0x1d5e13b8757050e 0x3541d68d7710f1) (w 0x35644181c11992 0x3543cb8d690d6d 0x301c0be806d00e6 0x1d5c11b83870706))) (q (q (w 0x2941be848d0b76 0x148c29586cd140a 0x16c6f340d59d0e 0x85433a86c3047a) (w 0xe8c1d2839104aa 0x302413c88df0dd2 0x22dc400837d06e2 0x194c3eb8737046e)) (q (w 0x1f5c0528c09128a 0x12363298e870a56 0x2b0233ac32d18dd 0x35a459b85df0826) (w 0x28140b5837d0536 0x2644528c090d56 0x12344af46b78f2e 0x31c465448d82d6))))))) (q (q (q (q (q (q (w 0x1adc2a08325065e 0x23142a4837d0496 0x152c441899b0c22 0x20f43f688df0dd2) (w 0x3a1c29587d708f2 0x31e29c8897114a 0x123605282910919 0x1504063832d1b81)) (q (w 0x1ba424688230496 0x11e441e87ed11be 0x14e444b88a506fa 0x1844462852b0fae) (w 0x3a1c2a588831336 0x1aac06a80fc818f 0x21e459c8cb90b5e 0x4746e08b0b0cce))) (q (q (w 0x26fc0708229101e 0x31c77783af075a 0x152c3eb8611118a 0xdf4295899b0a9a) (w 0x225c74388a51106 0xa4c54b40c78a72 0x3f43cb8d691a46 0x20f452381c10242)) (q (w 0x16ec0ed88c5101e 0x225c3358b8b0cd2 0x3a1c06387530a72 0x2b3c41240d586fa) (w 0x76e11b811d8cd2 0xdf435586cd04ee 0x2947438479018e 0x35606a8eef0e6e)))) (q (q (q (w 0x3a1c23c8b611079 0x3540528539112e 0x208c125811c81ab 0xdf4063847901aa) (w 0x220c6b840c79d0e 0x209208ec37d01ab 0x15643eb882f0eba 0xa94462879708b6)) (q (w 0x220c3848c95054e 0x92c06388af114a 0x3a1c08e8bff06fa 0xa1c19788f6823b) (w 0x35c4465883d02c6 0x79c4098afd070e 0x220c743811d03ca 0x254208ec37d0496))) (q (q (w 0x20f4164832f0dae 0x204c57e83831196 0xa1c12e8e8703ce 0x24d40f5824b0502) (w 0x11e61be811d0126 0x213c65089ed1049 0x474049825d08f2 0xdf412588831d0e)) (q (w 0x11e65c58e86823b 0x23140638453115d 0x177c462447988f2 0x123674385bb0b82) (w 0x1cdc743875b0cd6 0x65c23c811d01fa 0x200408e80fd0e6e 0x134a08ec8b71102))))) (q (q (q (q (w 0x1e5c0d481a7012a 0x1f5c0d881b51b82 0x151c28285130a2e 0x12343ac89790a8a) (w 0x229445b88811002 0x203c33580c7115e 0x47477787530cd2 0x31c45784531d0e)) (q (w 0x3be47438b8b118a 0x19ac2dd80c7115e 0x2567438b8b118a 0x116c3eb81b50f2d) (w 0x136464389130a2e 0x37043848ce31196 0xeac19280e10606 0x18344078095050e))) (q (q (w 0x2e2c3348753118a 0x2294743811d1dde 0x22e204ac0c7115e 0x22bc74384490bb2) (w 0x352a08ec287018e 0x16b44628b130af6 0x35fc65884d90b76 0x338c11882231196)) (q (w 0x370408e850f03ca 0x207443c824501c2 0x3bbc1d580c7115e 0x25406a80fd0e6e) (w 0x65e1be82871d0e 0x287c0c783df0fad 0x11e614383af0756 0x370423c81970e11)))) (q (q (q (w 0x20f443c824501c2 0x1cdc77783ab103a 0x1cbc49780d501fa 0xdf4143811d0a8a) (w 0x143c06388af114a 0x281424640e1812a 0x31c45785450e52 0x38607080950a1e)) (q (w 0x31c45782b31149 0x47604a80fd0a1e 0x38206ac37d01aa 0x9d458540e188a6) (w 0x3a1c2e082a70542 0x1dba0cbc37d0496 0x2f9c0cb88c501c2 0x31c457837d023a))) (q (q (w 0x10ea04ac0d5012a 0x143c2dd889d1ae6 0x1e3452b82751ca6 0x228c14382a918f2) (w 0xe0c14c8d71180e 0x14ca063c24b10ee 0x199c1cd849d030a 0x17842dd825f043e)) (q (w 0x10ec3948a050bbe 0x14f41b8850f122a 0xc8206ac2f308b6 0x303c070c22101b6) (w 0x3543a98669058e 0x2d8c34583a3064a 0x1fcc44f8e8508b6 0x2f9c74380c71dde)))))) (q (q (q (q (q (w 0xa1c1258c070706 0x21dc6b881971146 0x2d404a865306fa 0x303c64a80e081ab) (w 0x35c43a98669058e 0x92c603838317ce 0x18ac22885b481c3 0xe0c3318acf181e)) (q (w 0x57208ec24b180e 0x3254115882501b6 0x199c2e482c703ca 0x266c27789f7023a) (w 0x38429585270a46 0x31c05a80d5113a 0x92c1c18be71d0e 0x194c43b8d71032e))) (q (q (w 0x58205ac37d012a 0x6f44cd84ef009a 0x64c17a815681ab 0x2d0c02681af1326) (w 0x143c0b1837d06e2 0x36e04a8653113a 0x58c0ae810f1cb1 0x227428781971146)) (q (w 0x35406d83d30932 0x24545f3882105fa 0xa9414f8b0b14ae 0x21dc6b880b50f1a) (w 0xe0c74380950ca6 0x374a070c37d0496 0x7ac08789bb07e2 0x10449a815b0276)))) (q (q (q (w 0x126407080bd0192 0x245406a80db07a6 0x208456782fd1066 0xa7c5858d6514ae) (w 0x58c05a878d054a 0x35c45f38383180e 0x31c777824b10ee 0xdf474380950ca6)) (q (w 0x21dc1438d70816b 0x2f61be80950ca6 0x20941258c950eb9 0x79412e8be700e6) (w 0x92c04a865310ee 0x26fc6b240c786fa 0x3a1c04986751066 0x35c405e80b51b82))) (q (q (w 0xe0c04a865310ee 0x3261be824b018e 0x3594101855d1941 0x3545cc883281ab) (w 0xe0c064893503d6 0x2543298e87018e 0x2d46e0837d0496 0x15340e140bd817a)) (q (w 0xe1c52b818f0552 0xe0c6038c791972 0x3bbc12588771ae2 0x3a1c1be80b5017a) (w 0x245a05ac0950ca6 0xd2c19040bd81ee 0x1a3c08a88331aca 0x170437382e8818f))))) (q (q (q (q (w 0x2274064c891103a 0xeac1d681bf0376 0xbc0638dc112ea 0x254329887703aa) (w 0x3a1c04980b501fa 0x3561be824f046e 0x31c34381bb1b81 0x1451882d911e6)) (q (w 0x14341c3823701aa 0x3f404a8653017a 0x31e1be8093016a 0x20ca06ac9751591) (w 0x1a3c44e8115103a 0xbec34340db8372 0x3546e080db075a 0x194c1c3850d046e))) (q (q (w 0xdf405a80fd012a 0xd2c27080d281ab 0x3a1c1be8879069e 0x2274447866881b7) (w 0x36c1d681b9031e 0x3dc1c08993005e 0x194c1b880c701aa 0x24c05a80fd012a)) (q (w 0x10e2063ce8706fa 0x25d45858dc10696 0xc9404a865306fa 0x1d4c0c780bc81ab) (w 0xeac17d80d50a1a 0xb240638287075e 0x31e743837d0126 0x7bc2d6816f1141)))) (q (q (q (w 0xd2c1af88331afe 0x3f404a86531b4e 0xdf41228e87016a 0x28ac0e0889c81ab) (w 0x2ee414985f50f1a 0xd6441988a3114e 0x9ec06a8d2d0a36 0x1aa435588fb0d9a)) (q (w 0x194c1d3895f0352 0x8dc05a80fd012a 0x3704192838502c6 0x3a1c1c1824512ea) (w 0xa1c4af40d586fa 0x3f406a83af01c3 0x58c11b8093016a 0x3561be8383070a))) (q (q (w 0x58c06a80e10755 0x3f41c18385046e 0x3561be8093016a 0x2ac1c3817b0179) (w 0xeac1d680bf11e6 0x31c018837d016a 0xc5410440ab81aa 0x31c01880ab0446)) (q (w 0x16da018c0b501aa 0x172433580ab9892 0x2d405940bf848a 0xbec17480050016) (w 0x3562c189c0818f 0x336a070ccb11145 0x1b1c0f9823d04ae 0x9dc03286790d7e)))))))) (q (q (q (q (q (q (q (w 0x44446f89090352 0x27cc374875b0226 0xa444a08d050106 0x8c44538cb11146) (w 0x21d410883530452 0x19618483250fe6 0x19ac2db80731891 0x2c2c12285c9070e)) (q (w 0xdc47438dc100ca 0x2d407e80950ca6 0xbec0188eef0126 0x20e063831706fa) (w 0xd541a884e11615 0x3a1c17d80c70106 0x1cc69d87f48107 0xb7c04a8653070e))) (q (q (w 0x752063c08306fa 0xb7c43b824f1a76 0x2543298083018e 0x2c05940c786fa) (w 0x14dc44e40f7800a 0x4460d781b30f1a 0x130408880bd070d 0x3704397815702ba)) (q (w 0x227c1be86750046 0x20c04987f310ea 0xbf404a86531066 0x9c01780c705d2) (w 0x3f40188eef0522 0xcb45dc40bd816a 0x56c2068a6c8223 0x1cc1c3411382ae)))) (q (q (q (w 0x228c1be80bd0fea 0x303c04a86530f42 0x2d407b8e87018e 0xd0446d883080e7) (w 0x1405940bd8b82 0xdf4039824f016a 0x13ac1f8894081ef 0x1a3c484818b0dd2)) (q (w 0x228c0ae829104ee 0xbf43d0802f004e 0x3dc1748c0f03aa 0x8dc12781111b82) (w 0x20c063883300e6 0x21dc743837d0592 0x2d407e80950ca6 0x9e0188eef0126))) (q (q (w 0x24c05a847301f9 0x9c6b1837d004e 0x3f40188eef0522 0x257a018c37d016a) (w 0x1dc69b4073846e 0x31e2e880ae8107 0x31c2ec82870945 0xdf433587a1093a)) (q (w 0x24c05a80fd10ee 0xc445185c1004e 0x9e74380950ca6 0x228a018c2910945) (w 0x16dc2dd85c10bbe 0x194c74384430826 0x1bfc52140c7812a 0x3de14382911146))))) (q (q (q (q (w 0x1dea088cb170a89 0x321a08ec351068e 0x17ec3c4418f8c1a 0xc5c06d41938bea) (w 0x2a9a06dc38310f2 0x64c62741979952 0x227429c888d014a 0x58c453850f032e)) (q (w 0xc0c50f83590cd2 0x45419280fd0ca6 0x5bc1ce88a08327 0x2c2c1af82bd0b5a) (w 0x25432981150326 0x370419280b501fa 0xdf41228e8712ea 0xd2c1a2877a8327))) (q (q (w 0x7ce2c182c4835f 0x194c0d781931065 0x64e1be8245012a 0x2d407e81150729) (w 0x64c1d58287046e 0x87c5758dc0843f 0x20cc0c983ad016a 0x24e210fc0950ca6)) (q (w 0x7043c686a1021e 0xa1c10f881d113a 0x9140c983ab075a 0x3f404a8653046e) (w 0x228a0c9c37d016a 0x16dc2dd85c1166a 0x64c04a86531ada 0x6ba10fc37d1d0e)))) (q (q (q (w 0x6e429583ad0ea6 0x87c498875a835f 0xdf40c9838702c6 0x87e05a80fd012e) (w 0x6e40d788790759 0xa1c064889d043e 0x301c1c180b501fa 0x1e341be8e870326)) (q (w 0x36a064c0950ca6 0x65a06dc37d0326 0x30d42878499176a 0x2094607811514ae) (w 0x35dc44e8dc11066 0x3245b281c10376 0x58c06d83ab075a 0x64c1c18387180e))) (q (q (w 0x2543298e8706fa 0x36e3d082be8193 0xe0c6038825181e 0x303c06d82e88327) (w 0x6be08a8a5281b7 0x29f40ab81bd0671 0xb0c0d78dc102ba 0x3a1c3d086691146)) (q (w 0x2d407e80950ca6 0x234210fc0c91dde 0x6f44b7889d0316 0x5740ab84c114a2) (w 0x228c16181af1b82 0x194c41980b501fa 0x2f40648eef012a 0xac116822b043e)))))) (q (q (q (q (q (w 0x36c51882d901da 0x194c41988770592 0x2d40648193012a 0xdf205ec37d1d0e) (w 0xa1c05a80fd1446 0x336066821c81b7 0x365a05ec0bd01b5 0x2f47018a150a36)) (q (w 0x64c12280950ca6 0xdf474380b50192 0x1c3c3ad80c6817b 0x227c05284530046) (w 0x25432987f310ea 0x32477780b501fa 0x16dc0388c48818f 0x9142e4875304da))) (q (q (w 0x188c2e382cc81b7 0x2c2a0abc35b19c2 0xee46e0815701b6 0x7bc05e8cb11146) (w 0x32477780b501fa 0x25432988771066 0x28ca06dc37d1d0e 0x55e0f780a51b5e)) (q (w 0x22340c583130bf2 0x370406d836312de 0x32c445182910772 0x7bc05e80c91dde) (w 0x194c41980b501fa 0xc4206dce87012a 0x6aa0c9c115065a 0x15ac10ec73f125e)))) (q (q (q (w 0x87e0f783130bf2 0x62c11ec5390035 0x64c6e080a5043e 0x32477780db0b02) (w 0x20cc05a80fd03de 0x370206dc0950ca6 0x2d40c58115047a 0x64e04a86531066)) (q (w 0x2d410fcd2301f9 0x36c11ec6dd1372 0x8f418840db8326 0xcbc05a80fd03de) (w 0x194c41980c91dde 0x26845064193812a 0x38211ec28f012e 0x272070c5810b06))) (q (q (w 0x270426a84d1084a 0xa4447e87551a0a 0x14e444e864d1146 0x1e343f98875113e) (w 0x3840f7832f047a 0x36c45381930316 0x3f474385670aba 0x20cc0648eef016a)) (q (w 0x27605e80950ca6 0x2c2a06dc2910d15 0x37044538bab1026 0x1d4c06d832d065e) (w 0x2d407e8e870a1e 0x25432980c91dde 0xfe429040db8982 0x1784193832f0656))))) (q (q (q (q (w 0x1bc450283a51bde 0x36c2a2872f0e52 0x3bbc14888a10fe6 0x194c06480b501fa) (w 0x227c22980dd012a 0x3bbc14887f310ea 0x27405a80fd0192 0x36e04a86531066)) (q (w 0xcbc3ad83d70a41 0x8c4f381ed064e 0x2944fd89f312e6 0x227c29c888d0316) (w 0xa4441987f310ea 0x3f40648eef013a 0x194c06d889d016a 0x76c347409d812a))) (q (q (w 0x14e4026818b1336 0x1e346e081bd01ae 0x112405284570cea 0x21dc743837d013a) (w 0x3bbc14880bd004e 0x20cc05a80fd0192 0x25432980db113a 0x27605280fc804f)) (q (w 0x73c45140db816a 0x194c43b8e87004e 0x127a013c0bd012a 0x13c427b84eb09f2) (w 0x2d400d40bd816a 0x38664f8eea81bb 0x1e340de8e49089a 0x1d6c2ee8c570b76)))) (q (q (q (w 0x227c43b82910046 0x64e05287f310ea 0x19c2e08a7901c1 0x266c3a98d6481c3) (w 0xc42ae8b6b145e 0x160403388770326 0x3f41be80a50c92 0x2f432380dd016a)) (q (w 0x324777802706aa 0x37674380950ca6 0x228c2c6855d01c1 0xd5405e864901ba) (w 0x2543298e8706fa 0x37ec6bf40bd804e 0x9c1be80bd10ee 0x3a1c2e080950ca6))) (q (q (w 0x276466885b881bb 0x336c5078751046e 0x29409b888d0b76 0x38645185830a72) (w 0x24a429c8b0f07cd 0x2cf41e880e11142 0x32477780b501fa 0x9c270811d114e)) (q (w 0x194c43b80bd01ba 0x271a070ce87012a 0x2c3c39587f50636 0x9c08e8a0103a2) (w 0x64e1be80950ca6 0x64c45087e519b5 0x227c05281370b76 0x138445387f310ea))))))) (q (q (q (q (q (q (w 0x3bbc06e88a30522 0x2f405a80fd0192 0xf3474380950ca6 0x38605a801b01c2) (w 0x85412a82f31791 0x1a3c4fd897313e6 0x1fd4052805b0327 0x74448f8b0f021e)) (q (w 0x228c14880e10aba 0x2f4270811d01ba 0x1fcc44f83711d0e 0x2d407e80950ca6) (w 0xdf401380c91dde 0xe6c0c2817c817b 0x954179805b070e 0x27cc0c98237042a))) (q (q (w 0xdc434789fb12e6 0x7ec032832080b7 0x37405f8d6481bb 0x43c1b88e870fea) (w 0x29401882df00b6 0x3f40648eef0522 0x3a1444f87f3016a 0x194c05e8dc106fa)) (q (w 0x37c205fc027012a 0x223405f824f018e 0xc416f805b022e 0x1fcc44f8e85014a) (w 0xdf401380950ca6 0x3bbc14880bd1b82 0x2fe05a80fd0192 0x11243a988311615)))) (q (q (q (w 0x132c54d85470a1e 0x228c05e8dc11d0e 0x31e04a8653017e 0x20c42ec89bf0ef5) (w 0x139435988a681bb 0x227406e8a850a96 0x9c43b8dfb018e 0x3bbc05e8dc106fa)) (q (w 0x2fc45185c10192 0x1c9474380950ca6 0x1a32063c1ab11be 0x16c12780f70e5a) (w 0x2234098812f0fea 0x227c742810f018e 0x9c05a80fd0fe6 0x17040648eef06fa))) (q (q (w 0x25432980bf1146 0x333a02dc0db1d0e 0x32a42db8a2f0056 0x110c2a384130982) (w 0x1aac46f897f0e4a 0x14e444e80db017a 0x37446d855d0892 0xdf401388771bf6)) (q (w 0x194c05f88a30b82 0x364a070ce87012a 0x58c2868e8f00ca 0x236c2ae80e10352) (w 0x21dc1b88dfb01ba 0xdf401380b501fa 0x32477780bd1b82 0x194c05f88a30b82))))) (q (q (q (q (w 0x16c06d8e87012a 0x223408b80c6804f 0x2f46e080db004e 0x2d82013c0950ca6) (w 0x28202dc121066e 0x1bac2d283cf0816 0x9a032c2d305c2 0xf6c4d6409585c2)) (q (w 0x2d646a898c8143 0x1e6a05eca0b11b5 0x346a05fc8c9166e 0x147c1d140c78862) (w 0x281437485dd10d2 0x21ba064c6ab11be 0x228a06dc8c90522 0x37645687d51d5a))) (q (q (w 0x3aa4070cc5f1159 0x93c51b838681ef 0x4c612585b4825f 0x64e3f781f50db1) (w 0x28c43fb881d0dc1 0xc7c5958193138e 0x6f604a831d138a 0xd2c1a2829d007d)) (q (w 0x372c40e8b2e839f 0x73c788834b068a 0x16d20dec1bd012a 0xc746c8827d0aba) (w 0x18746108d2d05fe 0x33f436c41cf8cce 0x744192818e83a3 0x7441a6806119f6)))) (q (q (q (w 0x19ac28781cf0c52 0x36820c7ca3f0cce 0xd3423086f31782 0x1b6414382ab0552) (w 0x3aa408841cf98fa 0xaa414385bb0223 0x143c0c789d11a5a 0x7461a2831d14ae)) (q (w 0x24c75489890355 0x32dc45141db94f6 0x76c37c84c9112a 0x34b415481d1118a) (w 0x274416b8321021e 0xd1418e8a570a1e 0xf041de85b883a3 0xc1c3318d0e83b7))) (q (q (w 0xc7c0e180f101d2 0x3a666f82d5129a 0x14ec03881a10ce1 0xc142ae85b9146e) (w 0x70a0f6c6690c3a 0x198c18381950286 0x4420a1c31f03da 0xa1c0a18a570a1e)) (q (w 0x9f40ed80e90406 0xaa40e8820113a2 0x73c55783451a5a 0x4460c785bb147e) (w 0x214c0a182d70ca9 0x9f40ed80e90222 0xaa40e882010406 0x2abc1a28d2d13a2)))))) (q (q (q (q (q (w 0x63c51f85bb039e 0x3a60c785c9037a 0x3a607481bd186d 0x6f407e81118f8e) (w 0x4460de81108287 0x63e088834f19f9 0x1e920cac1170355 0x63c5a341c39222)) (q (w 0x6f45a3418f837a 0x34f40748494839f 0xc7c71b82ff05ae 0x3a61a281cf037a) (w 0x1f1a088c111039d 0x5240a741d1837a 0x7440338623096e 0xeb407483450222))) (q (q (w 0xd3c36c4067868a 0xd3c51f86d881d3 0x73c0c7826f0286 0x48c685406780ce) (w 0x2ebc07e41118442 0x3f2033c1bd00ce 0x115c2224123853e 0x3f475d87808287)) (q (w 0x52604980a50132 0x63e1118a1f1b4d 0x6f61aa84f70c91 0x3a620e7c11b0955) (w 0x6520e8c7831ba2 0x1de43ce87cb012e 0x6560dc8b8e812f 0x2ab45fc8aaf0271)))) (q (q (q (w 0x1bec0e841db8382 0x7b6157811883a3 0x1b3c4dc811f012d 0x15345c5409784f2) (w 0x8560338aaf023f 0x51440f8a5d00c9 0x2962032c34f0232 0x25467a423d869e)) (q (w 0x23841d08c5084ab 0x7641df8aaa84af 0x2c24518825f83aa 0x9d60f3882484df) (w 0xc72147c0a50061 0x2644f34299812a 0x1ac4354429d87b6 0x7ec1a982988567))) (q (q (w 0xa6c54b8ae083f7 0x3af40528962857b 0x9be616826e857f 0x86a162c6d310c1) (w 0xbe424786130ebe 0xe841d2813f04b2 0xb4e4a080fc859b 0x351216ac6150c09)) (q (w 0x1446b42df80c2 0x4c632d813085d3 0x2a92179c30b0e09 0xd2c2c242f586be) (w 0xbf61858aa085f3 0x36b20f4c1e9109d 0x158410d40fb81f6 0x69608b81a48437))))) (q (q (q (q (w 0xaf2183c3cf1925 0x4f40cb42bd88ae 0xc5e1bd86ca832f 0x4c2193c0610e3d) (w 0xd243ee41319d86 0xc1e23383068657 0x39e25480e70c71 0x1e1ae8357000d)) (q (w 0x5de0bb805f16c1 0x6aa19bcb590951 0x2bc01d43398d02 0xfe4177821a8683) (w 0x1ba431b86390742 0x72c144829111f6 0x27cc62786a911be 0x4840528d2302e2))) (q (q (w 0x17c01082d08397 0x131c6f28a450722 0x24bc36f83a116c2 0x84c1cd40218de2) (w 0xe841d282ef04b2 0x374c26388df0dd2 0x51a02fc121136a 0xa1c71642138906)) (q (w 0x37e06f86768437 0x365212cc0610cd1 0x2a1c3e542d18a02 0xa72177c5390372) (w 0x1eb43c688a1022e 0x3024177429d911a 0x131474980fc85df 0x4d408781eb0326)))) (q (q (q (w 0xbe4595831f063a 0x25546f482e10132 0x7040df80270f8e 0x3f209ac0670a72) (w 0x64e04980a51726 0x225217cc54d0cd5 0x43c296411f823e 0x1c8a1a6c31f063a)) (q (w 0x19aa1abc3450696 0x14c452d437b9dc6 0x2c74460875306ae 0x28144bf837b08ae) (w 0x229c44c8c090d56 0x6e444387d90f32 0x19c2a685390382 0xbe40334357826a))) (q (q (w 0x2c74424437b826a 0x5121bec745178a 0x195c1be82e114b2 0x1aac4bf85390382) (w 0xc820a2c06705de 0x7f4040855b1882 0x14e434a834b028a 0x4d41bd85c900ce)) (q (w 0x7f41984081804e 0x9c23a829d1562 0x1e343bd8b0108ae 0x20443b888d0f5a) (w 0x7040df837b0b92 0xd5c0338539026a 0x9f42ae8bf08103 0xc746c8861d0d46))))))))) (q (q (q (q (q (q (q (q (w 0x34b452b8669063e 0x175c040834514c6 0x14e409a81c1037e 0x2312040c0670a9a) (w 0x1ecc3ea8895034a 0x170431441459146 0x6fc0a28215149a 0x153429c81350372)) (q (w 0x516040835700ce 0x176441882b10d29 0x2ac455d8904834b 0x11d447d83d5117a) (w 0x2c0435489eb0e82 0x1e5417784cf022e 0x6fc4518db90f66 0x69214ec1c10372))) (q (q (w 0x51408f829d042a 0x154c29c83570102 0x1eb2040c13500ce 0x6fc0d582ef022e) (w 0x1dfc33d8744823f 0x20409ac099014a 0x4d2040c0670382 0x2aba09ac0811c12)) (q (w 0x4d404e41458102 0x4d604088e4813b 0x4d43e78aaf0789 0x2c2401341358102) (w 0x2045578687034b 0x2ab45fc8694842b 0xa7603385390102 0x8dc5028c110b6d)))) (q (q (q (w 0x2cdc4af86ab0826 0xbbe14984570352 0x242a1a2cdb31285 0x4d404e834505de) (w 0x1d1410a8761042a 0x2abc14e409d842a 0x2760408027013a 0x248209ac29d004d)) (q (w 0x3f468082150da2 0x2045578081013a 0x5143688694853b 0x27407e8d01053a) (w 0x27603385390102 0x344411486951ce1 0x28841d783ad0cd2 0x2043e385390a56))) (q (q (w 0x19c04e8a6b042a 0x19c04e8a6b026a 0x2041a781108103 0x36f4466409d83ca) (w 0x446040834f0b2a 0x272074c0e90101 0x2abc074809d8222 0x46404041118762)) (q (w 0x2041a78110826b 0x1e5404c80c08223 0x24f426140c18382 0x33f40f68d0b0756) (w 0x9541a781e703c6 0x2e3c04041458102 0x7b40e0895483db 0x361c4e280e8842b))))) (q (q (q (q (w 0x191467c849b12d2 0xd3c14c820303fa 0x315c06042558102 0x1b3c48489b90ea2) (w 0x8540f581b904f2 0x3f405282550b02 0xd3c3e382990406 0xa1c0f681c10102)) (q (w 0x8f403240c1826a 0x19606087c70102 0xcac0748cfd05d5 0x2041a78109013a) (w 0xe1c3368b028183 0x188c074802b19fa 0x30414c8cd50442 0x1940ca834f026a))) (q (q (w 0x24f417c402b8102 0x2e3c11082030382 0x194040834f0532 0x29404b402b8056) (w 0x6544f481c103a2 0x3f429c82870102 0xd3c0f583ad0056 0x76c16040978102)) (q (w 0x20404b8cf5028a 0x25e032802b013a 0x44407486230859 0xac04e809719fa) (w 0x4640328081069e 0x26ca015c0670102 0x19601582b1056e 0x25e1ed867f18a9)))) (q (q (q (w 0x2cfc51c887d12c1 0xaac0338081069e 0x25424a40678056 0x2046d8806700ca) (w 0xae04081190056 0x3632032ca3d04b9 0xa0467882691b6e 0x7e41268a3d13aa)) (q (w 0x1d34482857f03ae 0x120c25c847f0c0e 0x7c40308ab10ab6 0x1960328cba80cf) (w 0x334c1e2859117d9 0x1a4c7028cc28103 0x2d4412081311942 0x2762ad8081078a))) (q (q (w 0x16da060c52f0bd9 0xa842f780e99a6e 0x4462e2824112ba 0xa0208cc5d5026d) (w 0x17aa09aca3d1b1a 0x170c46d85ef01c6 0xe1c60d40e3885e 0x8dc349800b146e)) (q (w 0x1114387868504f6 0xf540a88449014a 0x324448281eb0442 0x3f41e2859115d2) (w 0x4dc23f80810b8a 0x4bc3e3408187a2 0x2045a6841d028b 0x2fc2040c3d1170a)))))) (q (q (q (q (q (w 0x2e142ea8265028a 0x1f1a0cac3d1026e 0x1ffc5c281c185c2 0x29455a8c6883a3) (w 0x1eb408a883283af 0x1ee408a884083b7 0x75c0f6c1db0c9e 0x321a10ac7a30592)) (q (w 0x146445988cf0daa 0x11b40ed89370c9e 0xc9411885f103ae 0xe0410a82b70756) (w 0x3f400d82c918ea 0x4dc2e283c500ca 0x3ec0ca81d11836 0xf3c03085390102))) (q (q (w 0x1ffc5c28be307a2 0x1814250860d173a 0x28ac420408188fe 0x65645988cf0f72) (w 0xcc01c8bf502b9 0xb609584bf005a 0x92435d8e2918fd 0x5fc03681a283a3)) (q (w 0xcfc42b417f8306 0x6c436842158f4a 0x12e40338c248363 0xb84040860f0c5e) (w 0x8b44f8841e80cf 0x30a211ec1f917da 0xa341e283d300ca 0x9561708081193e)))) (q (q (q (w 0x18041f08ba7097d 0xa76030866907a6 0x5ca033c25500cd 0x19c1e383bf0776) (w 0xb8409980810a72 0x18f425f406785ca 0xeec18581f102e7 0x5cc3024255877e)) (q (w 0x95414683d282e7 0x20409980670d92 0x4e2033c2e505c2 0x19c00d87350262) (w 0x9a464041318a72 0x3224357860f0cd6 0x29c19489f7038e 0x18400787e70d76))) (q (q (w 0x4e429c801b0102 0x38346ad8928814f 0x29c4a783c70776 0x4c403380610272) (w 0x14e4033801b047a 0xb244d28d2280cf 0x29e2bf81eb022a 0x1b3413d82370d25)) (q (w 0x27243e041318d56 0x5240988c090352 0xb8403080a71066 0xe1a053c57f03d6) (w 0x6820a4c26316a6 0x1e720a4c14916a6 0x29409881491812 0xc03080a70f5a))))) (q (q (q (q (w 0x4e417280810216 0xf942bf81eb03fe 0x19c3a6801b01fa 0x357c33540678a72) (w 0x28dc1228692814f 0x15fc11388ef070a 0x19c30584b90af2 0x19c4e987c680cf)) (q (w 0x4c43a98cc28263 0x15e42bf822711de 0x4c6030860b0972 0x91c4ea85c90f8d) (w 0xefc103831519be 0xb9c2bf81fd0272 0x19c09884b90906 0xc6c68b829c8293))) (q (q (w 0x78c2e785d31a7e 0x71e03086150cd6 0x15fc31f84bd0641 0x15d432441ff8af6) (w 0x5cc2bc423d896a 0x7fc18d8315047a 0x12f42bf41738c0a 0x4e40b781fd0642)) (q (w 0x2040b9862f038e 0x5ce0a486050262 0x71e42983b517e5 0x1ccc5dc8333114d) (w 0x21320ffc7030cae 0x104c04981ff038e 0x16446a38b811a26 0x4e4119815d0662)))) (q (q (q (w 0x15ec30a8d530592 0x78c0718d3e82bb 0x1cac1e9861502ba 0x311c09c415d9aa6) (w 0xf4c25a815d0462 0x14e4395857b0afe 0x3b46a9808100c2 0x19c0b98c1b01e6)) (q (w 0x5760a486050262 0x1a4a0e3cb6f1db9 0x7fe0f181f904a2 0x7fc09c8c470539) (w 0x18430a815d038e 0x2c6a986050102 0x5240b98c1b01e6 0x1a4a079c13100ce))) (q (q (w 0x3cc3e341318482 0x3246da406780ce 0x68446a80a5042e 0x28dc51e8c170216) (w 0xeac5f8800b025e 0x16ec1348a5f04d6 0xf346c2840f026e 0x6c2c081e30b4a)) (q (w 0x2eb44fc40c981fa 0x2354052895f09c6 0x31c758809081e7 0x7140798ad91422) (w 0x8b411982370b02 0x3f400d85190756 0xf141168d49017a 0x19c4b3863f0192))))))) (q (q (q (q (q (q (w 0x31e29c80610102 0x1ca44ec8a051a81 0x314c2718adf0e4a 0x102409b40f38a72) (w 0xa4c4c241498116 0x36a0aecea91e2e 0xce44c281db0a2a 0x576229815d0476)) (q (w 0x9ec0d485031431 0x2c143ad8685125e 0x57420985b30b76 0x314c05284e301e6) (w 0x8dc119822d018e 0x3f40648d49078a 0x19c04080610036 0x259c31f85810a72))) (q (q (w 0xf14120820e818f 0x3c6467f810c8193 0x5ce28e87c681e7 0x10c42d940c7818e) (w 0x114c48541c7887a 0x574280886083ff 0x316c62985190cbe 0x5744bd8c5082bb)) (q (w 0x29429c8c5318b6 0x352411b832506be 0x3814128415d83c6 0x1a1402180b48477) (w 0xeac0e285430e5e 0xec3428a4e8087 0xa1c110822b0e5e 0x68428c80430a86)))) (q (q (q (w 0xb9458a83810216 0x12dc25a860b0476 0x57432484c1095e 0x8dc1e481c718a6) (w 0x78c6a480bd0232 0x14e400d808100c2 0x2b7a021c17301fa 0x2940aecc7713b6)) (q (w 0xf1412287c6838b 0x242c0e28b468477 0x1c408581a10a32 0x2c0978a370826) (w 0x10c11d8bf10b72 0x31c0b9801b01fa 0x10e29c808100c2 0x6546ef864f03b5))) (q (q (w 0x1eec39388fb18b6 0x4640e381a10a32 0x9141c0810b18a6 0x14745f8801b01fa) (w 0x183c1bc8483025e 0x1840218cc30c5e 0x369a021c5390102 0x2c7c12280c783f6)) (q (w 0xb8456d8bf103aa 0x2043e3812f087e 0x10e0218d0300ce 0x6566da894b0351) (w 0x60a021c1730085 0x5240d041c5946e 0x2fc20a4c19d0392 0x368c1e28241026a))))) (q (q (q (q (w 0x4d600d851d06f2 0x6a40ae850b03b5 0x24bc62d80a51bbe 0x314c28c87bb0e5e) (w 0x94417083810342 0x51407e853900c2 0xf1408c8a9f038e 0x42c25786071a92)) (q (w 0x20429c84bb026a 0x18340b986050906 0x2940ca41458086 0x52434186e911be) (w 0xc840158025064a 0x4bc51b820d06f2 0x4d408580670006 0x120c04085390976))) (q (q (w 0x18340b980fd0c0a 0x5140f180610086 0x10c11d8bf08087 0x18ba021c14503c6) (w 0x340c56d825f03f6 0x43c6e68980826b 0x2bc0e484490076 0x314c1838411142e)) (q (w 0x13d402483e30c92 0x2408582f507a6 0x6c0338061000a 0x94409a80fd0a72) (w 0xf142cd808117e2 0x10c07181370b8a 0x7bc05283dc828b 0x5263f1855f0f3e)))) (q (q (q (w 0x57624182e50c15 0x1cbc01d868511b1 0xc1c11c80af014a 0xf8c25784bb18a6) (w 0x5141e9860f0092 0x4d40ae81490012 0x2045f88251046e 0x4dc2e283c500ce)) (q (w 0x3f429c801b01c6 0x93c3e340498086 0x1ab43e341358092 0x330a0a2c049146e) (w 0x36cc385414998c2 0x7241c5819d131e 0x11240a482f51d3e 0x12e418380a500a6))) (q (q (w 0x28dc07e8061095e 0x14e400d800b0216 0x20400783d30b3a 0x38c09b85c5078a) (w 0x4d42dc84130086 0x14e0248003028a 0x192425f822912b1 0x4cc029860f09ea)) (q (w 0x2c1e9859d028a 0x6c0248003001e 0xf1403380810a72 0x10c07181370b8a) (w 0x12403287c68093 0x38c09b85c5078a 0x2c05640438086 0x3b467f4049800a)))))) (q (q (q (q (q (w 0x1a1c1c340538216 0x4d60b587c081db 0xeac15780cb01c1 0x10cc35e80488197) (w 0x3bfa070c2a70502 0x368a0a2c3d30ba2 0x4b629c801b025a 0x20a20a4c4bb1b75)) (q (w 0xcbc46341738e22 0xeaa0fdc83b10d2 0xf12106c66b14c2 0x8ee00d8ca10dca) (w 0x8f60ed8ca915a1 0x8ec0ff8db30cae 0x56a11dc5390086 0x1e0c26083b50376))) (q (q (w 0x160c22983a90e92 0x212c4288853195e 0x52404080f30476 0x14e403383790c1a) (w 0x24bc0a6827681e7 0x1d6c05282170d0a 0xa8c485820d01fa 0xf141d58ea9050e)) (q (w 0x5263a98ac916ca 0x52411d80f310ad 0x3ce021806700c2 0x6c1ae8ca10789) (w 0x2f144888c36829b 0x53448581ff0e06 0x19c02180f3064a 0x384445340f38a72)))) (q (q (q (w 0x2c145f88583029b 0x19ac3a285bb182a 0x2504143829b01fa 0x28145e28b89074a) (w 0x7fe3b687690de2 0x2f1432b8d6f114d 0x6b648581ff035a 0x370c5c4832f0e65)) (q (w 0xde430681ad02e6 0x19c021806101e6 0x355a079c539168e 0x32a45d440e381c6) (w 0x7fc31d41ad9146 0x210c10a83b50b06 0xac0d6865710a6 0x83619f891083ff))) (q (q (w 0x7fe5a381ff1789 0x30da10bcefb1ce9 0x17241e2812d03fe 0x14e407181370b76) (w 0x19c03080f3164a 0x10c5c1804301c6 0x7fe0308e4a81e7 0x6bc3db423b8086)) (q (w 0x6be41f88c710da 0x9564158a270f4d 0x6a12cc2590085 0xa36079853900ca) (w 0xa76079815d028d 0x21b43d38e5510d1 0x1b12155c86310ce 0x6a4157c8c711e2))))) (q (q (q (q (w 0x1e8c15580a50cbe 0xb0403280fc8583 0xf4c1838ca685d7 0x19ac17581e30b9a) (w 0xe0c11b838502c6 0x23b44818d6e85d7 0x2cda17cc91311d6 0xbe4453879905a2)) (q (w 0x231c478891285a3 0xd02168cea905a2 0x8ae15182210456 0xc1e23884110ee1) (w 0xeac118822f1962 0xbac54181b50456 0xa7433589c703ba 0x18429c828d00a6))) (q (q (w 0x57402180670102 0x12ec1df823b01e6 0x8ae12c86010972 0x180411589251511) (w 0x8ae07984bb04b2 0x4bc4a783e30ee1 0x182c04083bb04b3 0x20d214ec04301e6)) (q (w 0x6d405282d1156a 0xb4608781631aa2 0x20d43d7816d1771 0x15643e042eb864a) (w 0xbac0b68ab51066 0x104422484711692 0x14e416885c707a6 0x3cc021808100c2)))) (q (q (q (w 0x43c2dd832500ce 0x8ec1b48a8301fa 0x240958ccb01c6 0x2aac306860b0592) (w 0x12fc302804301e6 0x5b455a42d1853a 0xb240ae82d10fc6 0xc940798aab0c16)) (q (w 0x5b614e84bf021e 0xc35d801b0265 0x19ac14e84bf02da 0x8a41118231045e) (w 0x57402180610a72 0x5b6079822b1556 0x22b20e8c00f03a1 0x289c3d9429d8cbe))) (q (q (w 0xaac14e84231076 0x16ec0718c75046e 0x1e8c07e85810cd6 0x14e41d58283046a) (w 0x182c164804300c2 0xd40b680670476 0xa340998029005e 0x3cc0ae822b1556)) (q (w 0x1a2c47880dc82db 0xaac22480cd053a 0xb0c11b83d30822 0x14e40718c750b8e) (w 0x20402980f300ce 0x10c33580fd050e 0x14e11d87a300c2 0x14c15b82b5060d)))))))) (q (q (q (q (q (w 0x20403085390cd6 0x2425e810f0086 0x2aac14681330052 0x5b411680f302ba) (w 0xa607980650456 0x962029c06501e5 0x19ac1dd80f30102 0x12fc30580610086)) (q (w 0x742014c22b0052 0x2282066c17d0cda 0xb046438505035a 0xaac14e87a3035e) (w 0x6c33585bb0f46 0x201c64340dd81fa 0x45403440e39226 0x38c41f88c10f6e))) (q (q (w 0x24c05781b505d6 0xeac19282230076 0x8dc58a80dd1506 0x12dc2608a0318ea) (w 0x181430682c9096a 0x10c03380f31556 0x12bc30580fd00c2 0x6c27e840d078e)) (q (w 0x14e411d808100a6 0x96c15540698052 0xad448487a30dd2 0xec04980af04ee) (w 0x6c63a8237162a 0xf0c110828701fa 0xf1c1e6840d00d2 0x2aac029801b09fa)))) (q (q (q (w 0x12bc25b84b50c16 0x19c04085390052 0xa611d80f30086 0xf12029c7530271) (w 0x3cc0148053014e 0x68a014c0610086 0x2552021c10b0392 0x317c33e405395aa)) (q (w 0x30ba033c8ad0f1e 0x130401684bf031a 0x10c095806700a6 0x1b8c209841d07a2) (w 0x99c734836709fe 0x320419480cd053e 0x35841e085390222 0x17fc33482e50c06))) (q (q (w 0xb84014816300c2 0xaac6f683a4805b 0x1c2a029c5390f46 0x169c02980cb014a) (w 0x1ec69b841d079a 0xa1c1348e690826 0x19e29c838702c6 0x1e8c02983b304a9)) (q (w 0xdac03383ab1946 0x14e4016801b01fa 0x19a417082c91ac2 0x58c03080290bfe) (w 0xb6014855b070e 0xf4439d84eb0085 0x33403d841d079a 0xa7c133855b1cd2))))) (q (w 0x14e4640832911ce 0xb841728d610782 0xe1c03080290bfe 0x2b940214053805a) (w 0x10ac2d284311ada 0x13d426f84e70b96 0x14e41b286470c8a 0x87)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14794586003383372562438),(3,869296444452053127),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(12,14362787926),(13,15033811097),(15,465561775529117575924051373723523234676770),(16,8782565635006702199873616392675357),(17,1072086299601892661888882589710),(18,1008911881928704047),(19,242),(20,133605831139508),(21,1581239),(22,614091709662032428865814872232),(24,6899883986427813683214),(31,842272098311569576),(33,1526548162190513189243320032294579202995836350940451111058),(34,7158178974896976445586),(36,9866182799),(39,7822338328240803946633),(41,601703845755392129837449953448),(43,435805674616520401644369838214),(45,391858252256043022),(46,1121528813870252205),(47,20605062391047775217350854084302962714),(48,16309264599),(49,6774572422831445352316657853841474),(50,124257364730025),(57,770141927713751054),(60,8965991420967171367046),(63,16913186902),(65,14027415695),(74,12550856883),(75,3837386685927330725902),(78,9150679562275062669480),(80,463919145969467414),(84,62870636662092568835793031),(85,129757204529290),(87,11678122127),(88,117659959230615),(90,11142914389993918423082),(91,10552798666439797186579),(94,1135039062661013676),(95,9298239956233342238746),(96,72846340943450441059262633),(98,96720928460606464999227408),(99,75262532177551932897190023),(100,8486322028006434267304),(103,130302598029450),(105,6899906536868590977174),(106,36574175471417937340334128),(109,9298239982621621100591),(111,2312442300355490579888528234397717),(112,4888630230978350443125037581279379),(115,511841506800300719987525046715560516452374),(116,129756399222922),(117,139104933011629),(118,869297544500609178),(123,131956428898385),(125,8486475169636828995731),(126,1425454),(129,8117409665079062012051),(132,76473745663680668939780273),(136,16174669997),(137,547231159739103878495264227476),(140,1135039062660972716),(142,833266547921461338),(143,10552551026191699206158),(145,97318390079534),(150,118209782292633),(151,15168135307),(152,1094501714789507210),(154,819740900195745819),(155,15839543500),(161,1504264402646474766),(162,72845602970109649049952401),(163,102816283852946),(164,344405636829362233295825795725257958727777),(166,136351187296376),(167,76473745668175471400386712),(168,1085494517749383337),(169,9335174031206992150696),(170,842272097908883612),(171,3800470679780097130543),(183,127008761127081),(184,252231818856939542),(185,9150449853955188408377),(187,389297983337239243640005395209081923452934),(191,8117405149934226931858),(192,3383607),(195,1121528812326625449),(196,1121528812863496361),(197,117659958722583),(199,6899915544067912818842),(201,11812577295),(202,157242646298638),(203,74956979898837953971167254),(204,995394484165582994),(205,66498779112442267255906444),(210,12550856874),(216,869290946961055897),(222,1121523865665069209),(224,138554774053043),(225,3772904556625328925885042268782648),(226,124257297457298),(227,15168282765),(229,299616552119358490713870753839),(231,12617969311017995788313),(233,102264245534735),(234,873792345753075846),(235,9297978699071476850710),(236,124804368777350),(237,100065759412247),(238,873791246241448070),(239,873793445264703622),(240,873797843311214726),(244,810744151738220686),(246,138550680158231),(248,16376553667),(249,299615645461810701747874029590),(253,9150666030035837517881),(255,139104933011671),(260,819750800968704134),(261,1035927981531660455),(262,36574175471427284195876889),(263,8486322025807343861928),(265,8966086009753754288284),(266,9150422813657874776121),(267,34156139337732391445159983),(268,8560329705972183711912),(269,96218407903247),(270,24092262414),(271,19194560534),(284,12987642871347265273953),(286,74960116115550314823286810),(296,837765199746654346),(297,1089951383434608731),(299,9298023737267176292366),(301,11807033199947460124720),(302,102816082632846),(303,73449143448125039587704966),(311,1094477526070386822),(312,1085492319867273425),(313,1597626),(314,1089973926376087722),(325,11437823592292419944470),(327,842270994436988975),(331,9335174031211086225629),(332,102816686727334),(341,614090803521236679886690058296),(342,1121529912375287977),(343,5821678028870164076281622504013880),(345,10588976097641707798553),(350,508966135883055121),(351,842270990007615526),(353,1080969475564880016),(354,7083955081260038307862),(357,13208413754460270772311),(358,1961803824511007935035857034988361793918625469738294386710),(359,4243142982560129671197),(361,1441247545854009400),(362,1139547611231699154),(367,134156727894237),(371,837769598330101906),(372,8486344547653704138899),(374,1121528812863299737),(375,508932598161088526),(376,4316799350066922192914),(377,1044962122311344342),(378,1121528811387101353),(380,337598327834085893651216722526821929320504),(382,1044962122311319761),(389,15571148995),(390,121510397894811),(395,307043285586819996007662845978),(403,2709856361877761168782390677248236135935844497),(404,873804443132747949),(405,76473745650164369345388712),(408,76473598089726430063116454),(410,102815679758382),(411,626464155262989654142744985622),(413,102815678971919),(414,8560262142083443318919),(417,1121529912375025817),(418,102265050603547),(422,6789226075716680278030),(438,12550815919),(441,132504909906065),(442,13208337187767973240879),(443,292766415063400473),(444,9003105606937009897652),(447,9298122867041077305433),(468,53332488708113),(473,1135039051855175727),(475,247615514129579596624601300998),(481,1139543211440177346),(482,12081004712),(492,1085495618469372113),(495,1288079524898250777),(499,117661167575174),(500,126457260597382),(501,126458200121478),(503,76473745663660875314561177),(505,106114483200145),(509,13624254602),(511,133606166700233),(516,138554573168781),(522,9150679567226287792326),(523,9187573050975391776947),(524,1540287703315832854),(525,9187564043773922443440),(526,13691871370),(528,19194404911),(531,75264524556531677361733805),(532,1094501717473804423),(535,15168282794),(537,8597218666330316988586),(541,1585329197751697425),(549,1035930174715650106),(551,53332421566489),(556,73450139590326567721721994),(565,108207347321653600325419055),(574,846853145309220564801958363154),(578,117661972979858),(579,8966158068996791148697),(581,918828892453724301),(585,11806781000567619272760),(591,8265118743802991411374),(594,252231818856939545),(595,1589827299216908370),(601,1288131758479073302),(609,139104933011692),(611,157236001693722),(619,12507189738243388203018),(621,138553498271835),(628,19193315345),(631,1013429226861772953),(633,1017924578943811722),(634,1121515618656944322),(639,102815948316811),(646,12550774938),(652,138553498763357),(653,139104395665589),(654,15168135343),(666,1094477525533655194),(671,8117346603139205382289),(684,436899197002948622),(690,4381495706021814894946548746158214),(694,108203030283585266032975910),(699,69823841868439531554300079),(707,139104395731113),(708,1103480874954039442),(709,292766414593564686),(711,7969817691493806317718),(720,1292599619347955737),(723,9150670557827942711496),(725,133606166577325),(734,183623811121199),(735,76473708517959602481078422),(744,1085484072456175761),(749,106114617417873),(763,36574249186323443329744921),(776,1139543762806636745),(784,9003105604190109917365),(788,1117027414004564148),(793,1094477526070108243),(794,206716307021912),(805,9335151513211137122482),(815,508942495779250218),(822,10470252679),(823,1116998270905163831),(825,10470006812),(826,292764215570276366),(834,3547439),(835,106114953076896),(836,1094498968627798197),(837,76468727491679102341414960),(839,216198623455789070),(840,3481873),(841,133606166315146),(842,1094492369276207272),(844,3449113),(845,3514649),(846,3547417),(847,211692274780913678),(849,117657945956491),(850,56630687752239),(851,4381530368342877992106098368331910),(854,1094477526070411403),(857,86749762600709384632279065),(858,9187577559522418901161),(860,968389381894357081),(864,534854176828936409132123234440),(866,10589570629969407311928),(870,3481903),(872,106114617548960),(874,9298275989428407902297),(879,3547447),(881,1094481374629568646),(882,106115221545129),(888,3547457),(889,810742502202146832),(890,1094477526137757862),(891,1121496924475957398),(894,68010194857576208979402897),(896,1022419930287661190),(897,12483493912),(899,116010826260627),(902,193528073035864),(905,1121523315976634537),(906,43985162944529),(908,13208413754460270772294),(912,1121502421899804825),(917,127008761258150),(920,8523350641186648252554),(921,12483739702),(924,3449191),(925,9187577558973267247304),(929,9298275989426595913817),(930,12483428368),(931,102265051111452),(932,4464634540575601393744),(933,9187564043776003088578),(935,102266997989527),(937,16980345005),(944,12483526684),(946,68009198638803042557984921),(947,1441187618846343197),(952,1139541012081344706),(953,1035943925054292115),(954,12988012083499487592462),(957,98967590600794),(958,4169450593402942357552),(963,134702188298408),(964,4464634531228745654297),(968,1135043455740551257),(976,16980541681),(977,1116998272919207993),(981,15680196387296646717487),(989,12987624852550708895836),(990,9187568552324171047088),(991,1121523865061171353),(995,2064570),(1000,1116994970223075355),(1007,1121530463808782505),(1013,864790096045736000),(1014,1288079527045947421),(1016,79170877382671),(1018,80273610948698),(1021,133605831188693),(1023,133605831123122),(1025,66497229585940075653529739),(1026,9187564028380759531673),(1029,1135006073687965820),(1030,76473450434695301386748073),(1032,1139547610761855157),(1033,139104932823221),(1034,10552618574138192035887),(1035,8117526775161846710412),(1037,1099011914909532372),(1039,73450729886136926427553966),(1048,139104395853993),(1051,1139547061408899245),(1066,463919145969639449),(1069,138550948364315),(1080,106394622548901028470464570),(1087,1080980472493310064),(1090,1022435325195247754),(1109,7084369463005371957271),(1128,508960090112778262),(1129,157242646298646),(1130,1080969473349263407),(1133,15839543505),(1134,3383655),(1135,3383583),(1138,132504104575136),(1140,9187577545776241746090),(1143,98967590600871),(1144,9150666047626010296409),(1146,2941215),(1148,1950161454934712345),(1149,3449209),(1152,1121529913046130869),(1154,133606233923782),(1155,977399330331181209),(1157,16107651184),(1158,188572754477144),(1159,7158165463547868733609),(1160,36574175471427284195803161),(1161,4464634536726706651192),(1165,9187352347652193116329),(1166,11806790008317904691256),(1169,3481959),(1171,100617260703894),(1172,9150666051479267770566),(1173,119311240405195),(1174,1013416031379857553),(1175,3547423),(1176,29058351118),(1177,8855473083357954695207),(1178,102816082608270),(1181,9335147008512400974026),(1183,12550750235),(1184,1441214007528063023),(1188,1933507),(1189,102265050841115),(1192,11437526296992653131814),(1193,623996742166720263963106812087),(1194,16912613392),(1195,34156139369264188121284678),(1196,8892375605098747134086),(1197,9335147003015178461378),(1202,157233853964302),(1203,1121530463943147702),(1206,1044962122311065775),(1208,1139547611231568050),(1211,14362320982),(1212,3514721),(1213,4169401060404111015983),(1215,3481935),(1217,3514703),(1219,3449143),(1221,4169450602750603173935),(1224,2064579),(1225,707150362641645626),(1227,1134987379708313691),(1229,1139534415615557826),(1230,9298240007366338158752),(1231,1139531664957218976),(1233,2398324453952576495638),(1236,3449175),(1237,2810143),(1238,396364600662245398),(1239,3383639),(1240,9187573055923462873301),(1242,391843957598208026),(1243,29319845718421472788291606),(1244,3514655),(1246,9187573042176412975271),(1247,139100771721389),(1248,4169432579004432842800),(1249,1139547611231617208),(1251,12550815883),(1253,73450582433783175621877915),(1254,102816149790886),(1255,129755929600175),(1256,132504104665263),(1258,133606502359210),(1262,1540297598853333017),(1264,117660697690265),(1265,1139547611231748312),(1266,133606166454447),(1269,396364600662237198),(1271,8929061886975671803965),(1272,15503745190),(1273,292764765326065678),(1274,121508115734677),(1275,116560246309013),(1278,74962256293718162515812518),(1281,132505715417264),(1282,3481969),(1283,129753781854347),(1284,9335174031759768043704),(1285,1135039063399211180),(1287,34156139369243293977493518),(1289,1116998273120780461),(1292,1035927975893524519),(1293,12550750259),(1295,102816753819802),(1296,1139534413736288413),(1298,83568722632727),(1300,6899906536868456636566),(1301,13872496542762679066649),(1302,132504104665257),(1304,12550594707),(1305,13208332681419566800943),(1306,12987588814959610134582),(1307,15167873163),(1309,9335169496821240537242),(1310,15167774859),(1314,1396163716999209010),(1315,9335043399330477555887),(1316,102816149790862),(1317,16980344949),(1318,139104597450972),(1320,1117027414004408500),(1327,130304208887976),(1330,31133049948863736691679246),(1331,1080943079768596527),(1332,1139547611231781084),(1335,1121520016837673154),(1336,1116998273120706712),(1337,9298280542513307254996),(1338,13872496542762007986201),(1339,1121515067424448672),(1342,55616380669045303061651592),(1343,8560262142083443261511),(1344,4612122915974116999197),(1345,9150454355355659141272),(1346,1085491219483205826),(1348,1094477526070509718),(1349,1094477526070542490),(1350,1085495067505270953),(1351,75264192524140601371189414),(1353,508966138500882524),(1354,133603213631642),(1356,623993417178057513059625566343),(1358,1121530462063894697),(1359,136905573990569),(1361,16107044923),(1364,157236001456153),(1365,1094498968359362743),(1368,134156727935186),(1369,20871036942),(1371,1441220604597829661),(1372,111611974123661),(1374,7084346957107501006992),(1375,1085497268139204777),(1377,9187573055923462799541),(1378,3579064714900986707990),(1379,11806790008310522642449),(1381,3579060207452397428761),(1382,1116976276981882939),(1385,436897547735482382),(1386,53332219740177),(1387,1288077326143430681),(1389,1099011914909311159),(1390,13577312604388260847663),(1392,19193348113),(1393,1094502268303753416),(1398,623997044361407791259610415304),(1399,9150548933144977547322),(1400,436897547735875654),(1401,12617982821816877670422),(1402,12359728404784943906830),(1403,1080992019110232231),(1404,12618009843415447429145),(1405,396364600662482970),(1411,130307363135666),(1412,133603213631658),(1414,1094505015673315511),(1415,1040432681274515591),(1416,3514711),(1420,1139544312227045589),(1422,12322934004626560786446),(1423,623996742240588306150480822446),(1424,8486331036855090659496),(1425,1121529911972389045),(1426,16980345037),(1427,842272098244427930),(1428,11806425149669825175577),(1429,101167352135815),(1430,133603213615131),(1432,9335137996365679460546),(1433,134702725242923),(1437,8597223194669492920498),(1439,8486331036855090684078),(1440,396364601467551769),(1442,842273747444818089),(1443,15033909344),(1445,8486466160789045043374),(1446,9298253519815964197066),(1447,1585335794821455960),(1450,7158129430352400441490),(1451,106114214764697),(1455,66498742309027761852973196),(1456,157236001693710),(1459,133603213631515),(1460,1139532215182966941),(1464,134702725243034),(1465,132504104468625),(1466,1121529911972421813),(1469,139104395796656),(1470,1135039060043497647),(1471,9298276039463368556754),(1472,133606502359242),(1475,76170813101849437205921880),(1476,12886425664),(1477,16980517084),(1478,8855473062466562695215),(1482,11437787536557365993494),(1483,4381495706021261492624337325392006),(1485,1121529913046376658),(1487,900812295659192457),(1489,1099011913835520147),(1493,1121523315305160857),(1496,8965991420965225054342),(1497,11437373169657520111641),(1501,139104530170037),(1505,106115020071065),(1506,15436562534),(1507,9150679567226287751366),(1509,12214837302),(1512,102816284008602),(1513,133606166577322),(1515,869290946692645017),(1517,1013431425616593053),(1521,133605831155925),(1522,792729753027223687),(1523,12550791322),(1524,133606166700245),(1525,119311374639250),(1528,15167996042),(1531,106115020095641),(1532,106114483224721),(1533,1094492919300546707),(1534,990879889489027212),(1539,12550750355),(1540,157236269916174),(1541,1616854395612930118),(1546,96768768483467),(1549,8966135548799832473746),(1550,1896081971361939512),(1554,8523413684433464967302),(1557,73450729886136376067539078),(1560,1612398074918617126),(1562,1139544861177446556),(1563,16644522104),(1564,34154552728566677006131222),(1566,127008760782983),(1569,8486511180284925698087),(1570,1121528813870399654),(1572,14832722058),(1575,391843957598208014),(1576,16913006656),(1577,16913268832),(1578,1504258906229702670),(1580,16107151472),(1581,16913399920),(1582,8117382631936224346265),(1585,1085468127255675049),(1586,31132238179530654429159446),(1587,16913317990),(1588,16912924726),(1589,193521630584920),(1590,138550679658550),(1593,132506319167658),(1594,15168135338),(1601,9150454355355390812312),(1603,4464634536726975152184),(1605,1094501717406695558),(1606,133606166544550),(1607,1035945574924869696),(1608,133606233923750),(1610,101716571013289),(1612,121510397894802),(1614,65289410570967669760229511),(1618,123159598211216),(1620,1116976276981891161),(1621,129757540491467),(1622,8892375602350840627376),(1624,139104396050608),(1625,133605830647955),(1630,124258371461295),(1631,102816753770665),(1632,131947905630289),(1633,9298276039463032750258),(1634,123709286932626),(1635,15839346731),(1636,1013426478418247825),(1637,96768768532615),(1638,7158165463547868733606),(1639,1121528814205984944),(1642,9187577558973266985127),(1646,134705611301043),(1649,136902151110825),(1650,977399328988913830),(1652,963886882651439303),(1653,534854176644378894203255701640),(1654,56221839824645732097507474),(1655,139104933011687),(1659,9150422813659485626426),(1662,106115221545133),(1666,4169256925423617753102),(1667,131955691233424),(1668,96768768655499),(1672,76472675432724834878128272),(1674,136904298733721),(1675,1117024664487215299),(1676,134702725243055),(1678,157233317101590),(1679,900812294585450633),(1681,19193520150),(1683,1008925627905581208),(1685,128106460790951),(1687,1134986279256858705),(1688,124257364689052),(1690,918831641232777354),(1691,14027415690),(1692,1135033558256771143),(1697,9298276032309361516649),(1699,1062973769357050028),(1704,85772310077578),(1705,133603750527158),(1706,534854175943384603354314457224),(1707,139104396001484),(1712,124806650757288),(1714,842273747646120104),(1715,157233853964305),(1717,136902151102633),(1718,111612980969628),(1720,106665178693807),(1722,123708011577489),(1725,6899911046515666509959),(1726,18777373889419200718953653516160606242),(1727,1139547061408858292),(1728,292766964819116057),(1730,136903225057464),(1734,1135039062660751530),(1735,4929105909737559610537468450955402),(1740,1013416031379914905),(1741,1013416030842986649),(1742,1121521114201645228),(1746,102816082665619),(1753,10469466139),(1755,1139531664017686696),(1756,131951865233435),(1758,1139547611231748280),(1759,14362820694),(1761,16643981371),(1762,117659959230487),(1766,66498447125093785481150608),(1768,963872585039691799),(1769,252231818252861462),(1773,9150620988537844391975),(1774,23689814038),(1776,13087752347),(1778,1396163716999208998),(1780,133603213631661),(1783,1441214007528095791),(1786,9335169526511208825026),(1792,292764765258956817),(1796,106114617442449),(1798,138555110088899),(1799,1099011913835569335),(1801,2351385),(1806,1121530462734844057),(1807,72846377854967832542462128),(1808,1085497267669303441),(1810,1657386792259166225),(1811,1094498968627724434),(1817,1121529912375124149),(1829,139104933011676),(1833,123708011618457),(1834,4464621029226963206169),(1844,13557440685),(1849,1085497264984948905),(1856,16644022392),(1857,16913465464),(1869,1121528812326486185),(1870,9187564022882530304145),(1871,1121529912039489715),(1874,112713499369645),(1878,436899197539819542),(1882,10201571352),(1883,8597191663976556691608),(1884,75264635291046463315312792),(1888,16912678936),(1889,132506319282349),(1890,157236001628185),(1891,824254950418817166),(1893,1139547609419391129),(1896,9335174031210079502548),(1918,9334561461385602465839),(1923,1080969470195408960),(1928,12550815917)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2084367 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17bc2db806d1a6d 0x19e15885c504da 0x9ac03683fb0b6d 0x12dc25a803a80d3) (w 0xfcc39d80af00b2 0x10746b681d9079a 0x14e400d838700f6 0x12fc08781d680b3)) (q (w 0x190c39d83250802 0x3a9473484f50756 0x82c021806700b2 0xb246b083c10ab6) (w 0x19a417082e50c06 0x14e400d802d070e 0xa42ff805301fa 0xa46b0824500c2))) (q (q (w 0xb60148d611e22 0x1f1a021c6870705 0x19d43d7402d805a 0x3584030875280a7) (w 0x1e32016c02d0052 0x29404c81930246 0xc8c6c7827e80b3 0xf040fa8ec7110a)) (q (w 0x19e01682a50052 0x19aa036c2a517c9 0x18413f80818b5a 0x29e01682a50052) (w 0x1c0c1bb891110ad 0x1ccc5a387a31216 0x29f2065cbc51712 0x114c06540cd824e)))) (q (q (q (w 0x12fa065cb471216 0x1ce44838bc51862 0x65433586a90b8e 0xa02066c127019a) (w 0x334049866b0b5a 0x14e42ab83c10196 0x1b40ee848300c2 0x32c411281eb0782)) (q (w 0x29c11382231b7a 0x305403380290ab6 0xf046b8802d054a 0x19e01682a50052) (w 0xb41528b7d0f8d 0x16b421940a780ce 0xab2065c5ef0be2 0x2f443e340cd89be))) (q (q (w 0x3ec25f80f101bb 0xfa403381dd0906 0xdcc0a2806d079e 0xa42ad80a70782) (w 0x38e01682a5182a 0x126c30482e50f8d 0x29c1b9814501c6 0xf0403681dd0906)) (q (w 0xb41528c150052 0x2a743b8406780ce 0x18430a8a69019a 0x1b601680290782) (w 0x214c0b9829b0d15 0xcbc06a40a7909a 0x228445188a70536 0x2e2405386571066))))) (q (q (q (q (w 0x156c2d683830e8a 0x1b4334866b0bfe 0x19c29c802900c2 0xcc35c8ad2814f) (w 0x1b8c30181630256 0x92c1e0838317ce 0x1f6c3dc825d01ab 0x195c2ac867510b2)) (q (w 0x23243cd80990536 0x314c01680290c9e 0x10ea071c53900ce 0x1df4377865d12f2) (w 0x1f32079c29b0746 0x974079839901aa 0x194433a884b0f5a 0x228c3c680990536))) (q (q (w 0x314c63480e31152 0xa401680a718a2 0x1bd2053c0670a72 0x3560fa8b450452) (w 0x246c18e822d082d 0x7d40f183c11b3a 0x1eb410688a681c7 0x156c32b80f39142)) (q (w 0x14e407b8aa30052 0x21440e1885281f7 0x2e2407d8857042a 0x4b406a8b4701c6) (w 0x156c01680f7014e 0x29e29c80670052 0x318c66685ad1ce5 0x38e15383c103ea)))) (q (q (q (w 0x12fc26087490299 0x1f1c526893b0c1a 0x16045a3824b00c2 0x2b42f68ccb0066) (w 0xa0c12585ad0b62 0x3ee29c827f1a12 0x12fc0878ab30625 0x31a406e82c90c06)) (q (w 0x11b45aa8093080a 0x16b42e180e10502 0x7dc65885ed12b2 0xf0407d81eb044e) (w 0xa9c07180cb194a 0xa42ad802d014e 0x106a033c53900ce 0xa41e0859b0182))) (q (q (w 0x19a060c02d054e 0x38c06580c10892 0x156c01680a7054e 0x2b1c4aa40678052) (w 0x29e11c872f0de2 0x30611e874315a5 0x6c07e80a5127e 0x129206ec7c70a72)) (q (w 0x38641a87af1886 0x32c42f685ad01ba 0x6c3d1855b01fa 0x30746ed40e38a72) (w 0xa2435480e505e2 0x1a3c69181d70d3e 0x7b405280c1014a 0x1f1c06e8371046e)))))) (q (q (q (q (q (w 0x1e8c07e8c5101c2 0x16746fa85390036 0x8441e080e30b02 0x19c014855b005a) (w 0x16b458487c68183 0x38e65885ed01bb 0x167437a8df50f8d 0x30407182270462)) (q (w 0xa42ad802d0782 0x17fc52687c68183 0x8a42ad881f167e 0x31440f689f281c7) (w 0x29407187a31716 0xb403080c1050e 0x3f429c801b0052 0x1cc2db40c180ce))) (q (q (w 0x17ac1c2892b02c6 0x17fc27a85c30f8e 0x8a43228649014a 0x166c01483c1050e) (w 0x1ce036802d019a 0x12fc0878e0112a9 0xf4c54f83fd0bfa 0xc942e885c309ea)) (q (w 0x1cc20d85f10bda 0x3f401483c118a2 0xb4066859b00ce 0x372039c0c100da) (w 0xb403984491062 0x8b42f540c18052 0x286c0eb40cd8bde 0x166c3e381ed0f46)))) (q (q (q (w 0x14e4033801b01fa 0x30401485ad1062 0xb40398449019a 0x1154053878481bb) (w 0x1922053c7a301c2 0xae43e380a709ea 0x30406e85f10452 0x112441880cd0b86)) (q (w 0x156c01683c100e6 0x19c00d80fd0052 0xa4462c40738a72 0x262a053cc5101b6) (w 0x30662c877d0cc2 0x33642086750f71 0x3ad2029c0531069 0x1cbc51a40dd8cea))) (q (q (w 0x20b43f085150046 0x3042b180dd1066 0x314405380cd00a6 0x29e2298c5a8047) (w 0x218c456829100a5 0x29429c8023014e 0x14142b083168047 0x25ec4e08559039a)) (q (w 0xa4422980f30cbe 0x14c157881480a7 0x1e8c15580a501c2 0x184011865900da) (w 0x6c07e80290ab6 0x8e039853900ce 0x214c3628b670351 0x231c4788657067e))))) (q (q (q (q (w 0x29e05288a30f66 0x85a029c0a500a5 0xb8433282150b76 0x14c192834d0bfe) (w 0x29c148845301e6 0x14e40128061014a 0xb8401840538cb2 0x14c4568b47014a)) (q (w 0x1cc00d80290ab6 0x3f429c8023004a 0x3392012c06d00ce 0x26f2018ca9f19aa) (w 0x17fc37b831d096e 0x78c0148d9d0062 0x93c5034031805a 0xf442ea87c70d5a))) (q (q (w 0x12ec44286090c5e 0xc4016802503c6 0xa42ad80730046 0x704011802d124e) (w 0x6aa011c023004a 0x37742a340258676 0x3f4070879103da 0x17c42d6844904fe)) (q (w 0xc941118231157e 0x156c15b85390756 0xa41e0802d05ea 0xb42c380230056) (w 0xd7451640318046 0xc6011802d0062 0x14e400d835d0dc9 0x32a2029c023005a)))) (q (q (q (w 0x25fc3928c6b0eea 0x114c0ca86ab11be 0x31ac566887080cf 0x8a039c8df0e4a) (w 0x3252053c02d0dca 0xb403080a70102 0x29403340818052 0x14e4029890b168e)) (q (w 0x1f440ed40678062 0xc9469181a905f2 0x3dc052814900e6 0x18342dd890b168e) (w 0x2a0c334866b036a 0x14e4029806100ce 0xa42ad806d0062 0x204011802b01fa))) (q (q (w 0x19ac2ff8b0680cf 0xa403080670cd2 0x192411683aa80cf 0x24c4b2406d86be) (w 0x3f449782a31492 0x13042a388d10e5e 0x76c41987c700da 0x3952039c7ad0056)) (q (w 0x1cc45380818666 0x22844518cc10f5a 0x3f2039c02b1066 0x130446880a79ad6) (w 0x45404088cf00da 0x210446487b91186 0x14c01880730c9e 0xb403380230056))))))) (q (q (q (q (q (q (w 0x19c62980290ab6 0x14e462940238a72 0xa601180611776 0x233a016c669119d) (w 0x1f6a018c6190c3a 0x2b54756879b036a 0x1ee41d6885b022a 0x130425784eb16ea)) (q (w 0x38cc1ac88a91082 0x14e014802303fe 0x374c46181ef01f9 0xe0c0b1855b0496) (w 0x216416d83850c0e 0x22a419981150cae 0x1e6c0dd8e0880cf 0x6c5e185190752))) (q (q (w 0x22a442080670f72 0x14e4029802d0cd2 0xb6014802300c2 0x6ec28c83a90f35) (w 0x1462029c8a91786 0x244c6438d2f036a 0x14c3dc86d50666 0x18740188841075a)) (q (w 0xb430686190606 0xb601480230a72 0x23ec3278a2b0f59 0x196411c8c690e4e) (w 0x9dc59981948063 0x1eec3978685125e 0xaec07e8519014a 0xa1c1d682a9036a)))) (q (q (q (w 0xc4029c3030756 0xc630c860d0cb2 0x6c033cd190f8d 0x196401485390062) (w 0x1562018c023005a 0x1f643cc80f70132 0x6c5e181bb13a2 0x24bc6b3406d875a)) (q (w 0x14c11c87990e5e 0x229c41f806d0f6e 0x14e430c83030062 0xb432c80290046) (w 0x65c59687c68063 0x3f446888a280a7 0x14640da85db16e6 0x45426c864f00a6))) (q (q (w 0x2f2c7408eb50cb2 0x1eb46b3878c80a7 0x1cbc497864f1066 0x14e32c80530472) (w 0x38cc2578b750f8d 0xa4011853900a6 0x212a029c02d0cb2 0x1ce16d806d8ca2)) (q (w 0x120c040c1470f8d 0x8c5e180730c12 0x14c016864f0cb2 0x1874033402d8062) (w 0xb6c10986088063 0x19a43e340538046 0xc4029806100cf 0xc629c801b0046))))) (q (q (q (q (w 0x14e01184831745 0x247407e84210709 0x314439786f1125e 0x1f1c3c882db0a86) (w 0xb43d180290046 0x383429c85190062 0xa601180611776 0x14c3e382db028d)) (q (w 0x8c014861903fe 0x7bc6368a188053 0x7ac214802d98ce 0x6a435586cd04f6) (w 0x92c0f080fd014a 0x58c0bc8991046e 0x1f1c4e383850706 0x1f1c16d80290046))) (q (q (w 0xa603080231776 0x3f2018c17f0339 0x1e411b8201057e 0xefc0f381e501a6) (w 0xb5c25d832303d6 0x19a029c0230052 0xb5c25d831f0606 0x14c014802300c2)) (q (w 0xc7c18186690102 0xb5c03084bb0906 0x1f1a029c0290046 0x18747068bfb008a) (w 0x14c3048b230606 0x8e011802905ae 0xa62d98a5f0b71 0x1162aa8cab0b65)))) (q (q (q (w 0x26da029c1211071 0x19e22980618236 0x278a039c0510d81 0xf1c03cc0270786) (w 0x3582040c599079a 0x30616a897105f6 0x13e4765836302a5 0x34e5378648819b)) (q (w 0xb7a06ec45714c9 0x9c3e386150ab6 0xfbc07580cc81c3 0x38422540cd879a) (w 0x38601380231b7e 0x13dc071cb691869 0x211c765849909f2 0x39601387c70c2a))) (q (q (w 0x1e84030845310a5 0x213475c8d9d0e66 0xb7c0118dbf0a1e 0x1c0c01387c70c2a) (w 0x1cfc2b4406181ca 0x1ccc2c088430042 0x278c71987c3064a 0x15242958a090656)) (q (w 0x17cc0f28061052e 0x211442380231b7e 0xb7c2ad88510aae 0x18601387c70c2a) (w 0x3ae46ce80670e65 0x8c6df850f0e06 0x38a033c02705be 0x214c426806709f2)))))) (q (q (q (q (q (w 0x2a7c35a84990a92 0x211c075806102a6 0x38401387c70c2a 0x3f477e8b8880c3) (w 0x16b41928c9506be 0x9c30a82df0986 0x11d44868af880cf 0x367439980670182)) (q (w 0x33445187031d72 0x143c5b480eb0102 0x195c44e80231b7e 0x7c416f84c100c2) (w 0x126461a80270c2a 0x228a033c0270c2a 0x130c3d085bb1526 0x227403389e30b02))) (q (q (w 0x185403086570a1e 0xd843814067804e 0x1bc4497849315ae 0xf6c2c085690e7e) (w 0x28244f187cd064a 0x2f1403385490a56 0x195c0118dbf0ab6 0xb7c2ab81f100c2)) (q (w 0x302030c0270c2a 0x19e30a89c3153e 0x2062ad87130051 0x3a6a030c0610f8d) (w 0x24044b340c1854e 0x38601480cd8c32 0x9c0308e4b0f8d 0x38e53288bc80c3)))) (q (q (q (w 0x30da072c4a718d5 0x22ac0f940eb80c2 0x219c4348c8f1056 0x243a079c7a310da) (w 0xb6c01340f7854e 0x48e1aa8e1c81f7 0x49e14980a514c9 0xc3474f838901d5)) (q (w 0x270c03385ad1b3a 0x148c31885c91da2 0x13bc039899a80cf 0x148c29581e506ba) (w 0x130c013412b8a4e 0x1e32099c269025b 0x20ca06ec7f101ba 0x6fc4cf4139859e))) (q (q (w 0x1ce0398694828b 0x29fa0a4c2db0c95 0x2e40a18581007a 0x2814348897f1c4a) (w 0x62a01ec29b08ae 0x1aac0d581a916ce 0x162c4258027007a 0x109a05cc0990536)) (q (w 0x2a5451488370266 0x43c0c581630b1e 0x14ac0ca81ab0352 0x15242a6854b0a46) (w 0x51a0a6c8770a72 0x1b040b089f70202 0x1dec310802682bb 0x103c2f586630b9e))))) (q (q (q (q (w 0x212c192815d00a2 0x264143858b074a 0x1f3443080b91146 0x5ce40d802682db) (w 0x237c374816d16f5 0x26405c88a3029a 0x15342a585230a72 0x14ac43087cd0a92)) (q (w 0x122a05cc8771336 0x388406b80d90b9e 0xe340ae884a82db 0x5fe1d283a3064a) (w 0x237c374816d050e 0x152c2938523029a 0x21843e685490a9a 0x2e43c6804d0a56))) (q (q (w 0x1f320a6c8771336 0x28ea0b6c86102fe 0x57c2c78a2906aa 0x6a4087818b02c6) (w 0x124a0bfc1950356 0x79c6d286c1064a 0x1ac054809103be 0xa4406b80d91032)) (q (w 0x237c374816d050e 0x14e40a688a302fe 0x15342a585270a46 0x13429588610a92) (w 0x21dc4cd80b90f1a 0xb5c4a887328153 0x187430481490592 0x229c0f58181004e)))) (q (q (q (w 0x3b2c24282850dd2 0x1dec005806f02da 0x99c69a8287054a 0x29406880d71032) (w 0x1e3402680a90126 0x21dc430899b0172 0x149c291852b0a72 0x2a62a4854d0a96)) (q (w 0x2e60af830102b1 0x234a0a4c52b0ec1 0x355408788df0a56 0x34406b8d350016) (w 0x149c291852b0126 0x6542a4854d0a96 0x4da0a6c8df0a56 0x15a42ab881b0cc6))) (q (q (w 0x99c114801082db 0x35c0af80b91aaa 0x69c049810f01a2 0x5b20bfc16b1812) (w 0xc9c3e9858107b6 0x5fc3e4899b12b6 0x148c2958539004e 0x15242a6854b0a4e)) (q (w 0x23740a688df0152 0x5340bf87ca829b 0x152c291852b0a72 0x237c05485490a9a) (w 0x1b045848a12829b 0x5b60f3813304c2 0x1ce0aa822900e5 0x16da0bfca31028d)))))))) (q (q (q (q (q (q (q (w 0x312404880cf04c6 0x1ae293852b00d6 0x5d43e18a1f164d 0x246114816302d6) (w 0x9a067c74f19d5 0x4ec07a818d8c12 0xd1c17d8303005e 0x15242a685390172)) (q (w 0x1de03b8c488327 0x64c1d287eb1cd2 0x1ac06c82870452 0x534374854d0a96) (w 0xd1c09d406b864a 0xc005800d1aaa 0x35c11482671a6a 0x14ac29c806b01a2))) (q (q (w 0x15342a585270a46 0x12140c6400d8a92 0x1b0418289f70202 0x14e4006806b82c2) (w 0x15242a685230a56 0x32f46ab82c2801b 0x5404c858b108e 0x3c00983bd10ba)) (q (w 0x34614383c10012 0x574429803d0f05 0xe941d18325071a 0x302435588df0dd2) (w 0x5b412e82c6829b 0x194c3cb82c30e8a 0x1534291814d0132 0x3444cd82870a92)))) (q (q (q (w 0x3429380a90a56 0x256c647414d8a96 0x194c38a886b0327 0x5343c2886908ae) (w 0x34068816b0a72 0x15a20a6c5270152 0x155c2c08867191e 0x355c598873912b6)) (q (w 0x26460486a90c22 0x149c29185390f0a 0x1e820cbc99b0a96 0xc940b086c1060a) (w 0x302446f86e9074a 0xe340ae81d2835b 0x1ba41d283a3064a 0x2e408781a711be))) (q (q (w 0x3f415382a103d2 0x5340cb81ad014a 0x149c291816b01a2 0x14ac05485490a9a) (w 0x1d1a0a6c00d050e 0x6b61d2832502ba 0x5b4039810f0171 0x237c013814909d2)) (q (w 0x14e42a4854d0a46 0x343bc87c91336 0x1ba40d640738a56 0x148c0a687c500e6) (w 0x14ac05485490a9a 0x27d41c24073850e 0x2e60ac80b913ee 0x15242a6852300d5))))) (q (q (q (q (w 0x23ba035c5390a56 0xa0c14082230482 0x331c05a41498602 0x63205ac54b0bde) (w 0x1aac36680b50cc6 0x2d629580a5032a 0x312405a814901f9 0xc0408680ef0016)) (q (w 0x20a205ac5230a56 0x37943e0882b0ece 0x43619281eb0632 0x3f45c48e010189) (w 0x261c374810d0506 0x43c25986a911be 0xc9406780b502b2 0x148c29c8dbf00d6))) (q (q (w 0x3405485490a9a 0x16f2035c0730a56 0x115c435897f0326 0x302443486530d56) (w 0x21743e28785032e 0x3f4052852b0a72 0x146c1188154816b 0x299c2f785f10b9e)) (q (w 0x31607e8325074a 0x58c0138a950f81 0x6ac0d487cb0242 0x31437488df1812) (w 0x14e407e80a5016a 0x63a05ac52b0a96 0x9240ae80b91aa2 0x2d41418281047e)))) (q (q (q (w 0x148c039806b02ba 0x3405485490a9a 0xd441e2406b8a56 0x27dc0c64073868e) (w 0x12140b086c1060a 0x1524006806b0092 0x14e429585230a9a 0x1cc734827e8173)) (q (w 0x2b403a80b90632 0x1dc6aa802f0276 0x3403580af0092 0x1534291852b0a72) (w 0x2cc4429400d8a92 0x2b8404c86ab007a 0x14ac3e4899a807b 0x1ce423899a80d7))) (q (q (w 0x103c026803d0f05 0x1f0c421807302d6 0x152c291852b108e 0xf600680a90a92) (w 0x149c2f880d11335 0xf2039c06b0a96 0x1a9a01ec0a90cae 0x97c768868906ce)) (q (w 0xe1c1c289f704a6 0xf04007801302fa 0x14e402580411336 0x15242a685230a56) (w 0x106054800d007a 0x21ec43f897f1639 0x26418580730d56 0x15400a823315c2)))))) (q (q (q (q (q (w 0x24007801310e6 0x5ac29385230a72 0x2a4020899b00d6 0x77c0aa4015801a) (w 0x27d45d8404183c2 0x297c08986491afe 0x36946038abd016a 0x153429381551462)) (q (w 0x13420780a90a92 0xf1c02880470082 0x14ac006803d002a 0xc0c186818c80ab) (w 0xb64518815b070a 0x14e402080550202 0xf42a4854d0a56 0x540238051078e))) (q (q (w 0x4ec0894041801a 0x51c4fb8d6505f6 0x69409d405583ce 0x55412181990226) (w 0xf1c023800b00aa 0x14e429185270a9a 0xf400a852b00a2 0xd542df406b801a)) (q (w 0x54295805102aa 0x1ce006814b007a 0x1cc13a89e306cd 0x1540aa824300d6) (w 0x14ac29c80410016 0x15242a685270a46 0x103c02883c7007a 0x360068015008e)))) (q (q (q (w 0xebc17789bf1215 0xf14368809901fa 0x4ac72985231662 0x355200ac00d0a9a) (w 0xac00880070276 0x199c4ea8628800f 0x168c1d7868704d2 0xeb41b0800711ca)) (q (w 0x14ac29c8015081e 0x4ac72985490a46 0x564cd854d001a 0x313c3c182c90085) (w 0x1e343c080a50cae 0x1c3688bf901fa 0xac00c83ad064a 0x5c40f78792800f))) (q (q (w 0x3f410483250afa 0x1bcc09086d113c2 0x13402384030f02 0x14ac00a8007081e) (w 0x6472985490a46 0x3409585390056 0x252a003c99b0a9a 0x58c07680159b66)) (q (w 0x394c2a6852b000e 0xd740144007801a 0xef409d819902b6 0x1c1e080090026) (w 0x394c2a4854d0a56 0x1e29c800d0056 0x79c1d781331505 0x29dc54140098056))))) (q (q (q (q (w 0x1c0c5778b40801b 0x182432584750cae 0x1c00c8091004e 0xc0c17d83af0a56) (w 0x14e42a683ad06b2 0x168446940138056 0x64304864b08ea 0x58c2fb403d8056)) (q (w 0x229409c884b070a 0x20cc45387ad007a 0xbec18180130f9a 0x641d6832506b2) (w 0x1534003802b1b8a 0x1a52009c5390a56 0x24009802b001a 0x14e42a68549000e))) (q (q (w 0x1a41364009804e 0x17242868245137e 0x3601385390d2a 0x2aa009c5931335) (w 0xc7c59086a30482 0x130c333836f0bfe 0x1c0a01ec55b0b92 0x37140d380eb0566)) (q (w 0x114333803d0c1a 0x15242a6854b0b92 0x9c34a80070012 0x3400a85391b7e) (w 0xf4022400d8a56 0x1a542a6854b0b92 0xc944e187a30a72 0x2400380270a92)))) (q (q (q (w 0x185454f400d801a 0x121407a8a88807b 0xba2020ce0f03fa 0x1140bf81470ab6) (w 0x15342a5852b0cc6 0x3401380d50a92 0x383c0208b4a8087 0x148c29c80d50086)) (q (w 0x1c1a020c00d004e 0x12142d68773192a 0x206c304866712b6 0x9c291853903e2) (w 0xfac2084043801a 0x8bc11482311996 0x11e0fa831d0646 0x1c0c5e284cf10a9))) (q (q (w 0x11c07e804d81d6 0x1144a4855b1336 0x1046df80430cc6 0x9c29c80070a9a) (w 0x1062a5800d0a92 0x27c2021c04d1b7d 0x34013895b03fa 0x133c08b80a0808b)) (q (w 0x1140758703178a 0x1041708dbf002a 0x9c29580070a72 0x133c14a80e68083) (w 0x1c0c32b825b136a 0x124c5c4873301d6 0x242c47d89a90dd2 0x5446986a911be))))))) (q (q (q (q (q (q (w 0x152c41882110a56 0x1c3d18dc50032 0xf429c80410012 0x1162a48027001a) (w 0x323c1eb87f90599 0x29d44d6863b07b6 0x1dac37784cf0c6a 0x247459480fc808f)) (q (w 0x221c43688c7107e 0x1363778019008e 0x1e9c3d9891d05a5 0x156c68b40518f52) (w 0x1524013803d12b6 0x1562a5800d1062 0x1360d38e130099 0x3ca012cec50049))) (q (q (w 0x36e45f380fd1282 0x1bbc028804d02c6 0x1363d180190cb2 0x348c0b18be701f9) (w 0x15402689b9034e 0x20c40208dc5008a 0x9c2f9800d007a 0x242a4854b0a72)) (q (w 0x1882006c52b000e 0x3429c80270c3a 0x1c0c34c80468083 0x234c35489b901d6) (w 0x19646e287a3002a 0x133c5a040459b7e 0x11d400a80eb0e06 0x18746df82d70c12)))) (q (q (q (w 0x2042022c5f3008a 0x7c44ad804500ce 0x152429585390c3a 0x1040068009000e) (w 0xcfc0754007804e 0x1f643b388568013 0x19a4725860d14ea 0x1c00483a113de)) (q (w 0x237c37486a911f6 0x5429c8dbf1552 0x362f980268013 0x263818b890012) (w 0x10645082cb114d 0x1d12022ccc90df9 0x1145c4890b057a 0x171c003861b0b76))) (q (q (w 0x19ac004801504e6 0x170401380070cd2 0x320a004c0070cd6 0x19ac015814504d2) (w 0x10c07e4015800e 0x10441f5833d0506 0x8c42e3833107a6 0x154c2a8822f0446)) (q (w 0x354c6cd83af0756 0x1a54335802b0c36 0x2eec29c8615002a 0x10a023c0070012) (w 0x3f41d681bf0662 0x11c15182210452 0x354c33580150d2a 0x14e430a80071776))))) (q (q (q (q (w 0x27f2004c0090056 0x562ad8d4703f2 0x19a2021ca6f0079 0x2601380070012) (w 0x1dec33483050339 0x24c0db8ec70a7e 0x13a40d580fd0f1a 0x58c0ba88331d8a)) (q (w 0x2429c8dbf000e 0x1e1476380fc808f 0x136049882b014a 0x2aa2028c02b1505) (w 0x14e46df8117008e 0x6e47258050808f 0x11a02ac0071776 0x2e2407587030d66))) (q (q (w 0x15429c8dbf000e 0x1d4a023c009004e 0x171c0214067800e 0x2c92021c00714d2) (w 0x10645e24069800e 0x29d42678763135e 0x14e46df8dc30e06 0x170458c880c80d7)) (q (w 0x19bc525806a80e7 0x1a541848d530086 0x1540038bbb00ce 0x36fc0238a250012) (w 0x5c407e406b8a72 0xde419881eb03f2 0x1cc035855b002a 0x1a54021866f00d2)))) (q (q (q (w 0x2eec02a8d5300ce 0x28941848009000e 0x5629c8dbf008e 0xeb411483590789) (w 0x10e51081b9075e 0x11e3d6832d10c1 0x2aa200ac015004d 0x85419b86b30a12)) (q (w 0x210c0308cf710ae 0x212c3d28dbf000e 0x5629c80151ba2 0x10c334830300a1) (w 0x1c00a81b9075a 0x12c00840158012 0x3c4135808f02b2 0xc40ce81a30016))) (q (q (w 0x18ac52883d1020e 0x344404580448023 0x540d980070346 0x121c60d40318012) (w 0x3fc66285390ab6 0x2400a81b31a22 0x10e00386690c36 0x2ae4047806f0b71)) (q (w 0x255a025c1c5033e 0x12c2c184570aae 0x17042e383db1216 0x10c0758bc50e8a) (w 0x16ec6df8d1101fe 0x4429c80670d2a 0x540d9866b0cd2 0x112021c0070012)))))) (q (q (q (q (q (w 0x5400385c704e6 0x19a4008861b0086 0x540d980070cd6 0x189c01840118012) (w 0x317408286691bc2 0x540d9800703ce 0x18400840098012 0xf40a940098012)) (q (w 0x566db803e8023 0x1c4098011004d 0x1c32086688023 0x18540f88a088063) (w 0x460088031004e 0x6a2018cae10099 0x348c090818b026a 0x7ea01fc0a50032))) (q (q (w 0x6a2021c3a11bde 0x16a018c7ed0062 0xcd2022c4470a0e 0xfa025c093014a) (w 0x10e02186e911be 0xf5464785971209 0x1e2437e87a6809b 0x50c1db84490f0a)) (q (w 0x48457a8447088a 0x5c6628b0d1056 0x218429c885f000a 0xf4c1f687e910ca) (w 0x9bc493401790ba 0x25fc022882b05c2 0x1f140b580310d56 0xf4c02680170dc6)))) (q (q (q (w 0x17042e3804b10d2 0x5430d860d0cd6 0x218400486690c3a 0x1c42f802710ba) (w 0x5e008886d0a72 0x142018c2b51ae9 0x540088b570372 0x2401386690c3a)) (q (w 0x5ac177404b800e 0x20cc3c087c11076 0xe0c2ff8d30809b 0xeac0b78b8c80a3) (w 0x1a3c34f828703de 0x16b4015804d0242 0x3f40528051046e 0xc40258b8b148e))) (q (q (w 0x19ac29c802b0032 0x9c334861d002a 0x249a018c0070012 0x72a025c2e102fe) (w 0xa44463883b03de 0x1b3413b827b073e 0x64021803f0d56 0x10e29c80a50096)) (q (w 0x20ec02f850900b5 0x228c45a87fd03f6 0x20fa025c3db014a 0x283c34785830242) (w 0x12e052804b0522 0x24142bd80390dc5 0x1a3c2c080530616 0x20ea026c291141e))))) (q (q (q (q (w 0x13446381fb0396 0x2940c283710096 0x16b432c85390032 0x8dc12580fd0086) (w 0x5401880170b82 0x16ec334860d0c3a 0x2400880270cd6 0x272c54a404b800e)) (q (w 0x3f4021804b05c2 0x14e411b824b0b5a 0x187400a860d0022 0x5c00480270cd2) (w 0x1c33585c10062 0xe0c2ff8c748023 0x19a40048011002b 0x1e0338027000e))) (q (q (w 0x49a004c023004d 0x219c415801188ae 0xf4a00bc78510d2 0x3592018cbe907fe) (w 0x29c419083230462 0x2a52021c02b0642 0xb845558e2701f2 0x23bc6b08c448097)) (q (w 0x166c5468648809b 0x14e16b8e2680a3 0x2df202ac0931491 0x24d202dc24b1b1a) (w 0x73a017c035005e 0x24bc0124035899e 0x19e0bb81a680bf 0x4e725801313c5)))) (q (q (q (w 0x14ea034cc8d004d 0x261c145406b800e 0x6ac34f86a9046e 0x46c41d406f83de) (w 0x29403740738f66 0xf6c22a8ac480df 0x1de648802680eb 0x22e18887ab0db5)) (q (w 0x20ec3ca809b01c5 0x26e29c8dc48123 0x3632050c60b004d 0x156c2d240a98ab6) (w 0x2b615b8d9a8157 0x422057c971004d 0x26458e40b599de 0x174561804c8173))) (q (q (w 0x1760038c50809b 0x17602e80230a75 0x7ac0d388f50add 0xb8418f86f5021e) (w 0x45c08e87ac818b 0xc9412b82c500b2 0x1c0258557018a 0x166011888d07b6)) (q (w 0x20cc0c5832f0589 0x31402c87c6818b 0x166003805d0046 0x237c23e84d70355) (w 0x2adc01086e90e36 0x2a54419818b065e 0x5a41a2816702ca 0x229c1ed805902c6))))))))) (q (q (q (q (q (q (q (q (w 0x21d43f9888d1142 0x8c2f983990c9e 0x322010c67300ba 0x15a407e855700ca) (w 0xe8c2c0828708d6 0x1ce437486490686 0x237c26087c7064a 0x2bec16287ad0d52)) (q (w 0x1c02e8d81098e 0x22841ed818b1066 0x3f202cc0230032 0xd144508be700de) (w 0x20cc0c5805902c6 0x8402e83990c9e 0x1372010c6730046 0x247438e832f065a))) (q (q (w 0x110407e800107ea 0x11dc052809f0146 0x12b4022850708f6 0x1f1c4d4897f0dd2) (w 0x2bec35486ab11be 0x34e40b581210fda 0x22243ed88a91082 0x17401088091116)) (q (w 0x8c00c80070a7a 0x41258b088003 0x841378c2a8043 0x1f1c0008a950cda) (w 0x12c3e34001800e 0x42ad80070046 0x4dc2f282808043 0xf441268a3d1252)))) (q (q (q (w 0xb7440d81e1079e 0x7e42ad809d05fe 0x1160118c8b1a56 0x1662ad84150231) (w 0x1a52032c0070f8d 0x8c3448ec30b22 0xecc13b409d8ab6 0x1a4c35582370d9a)) (q (w 0x8c09780a5007e 0x279407e855b000e 0xbf41108150807f 0x3b0c04e86951922) (w 0x8c0328689007e 0x17400080210ab6 0x86011806a8003 0xf0407081e30179))) (q (q (w 0x20439d86171992 0x8e2328469000e 0x1c4664807b0335 0xfe22f83bd083a) (w 0x1761ad86251c39 0x206016809718cd 0x185c2c081230032 0x1ef42f68ccf014a)) (q (w 0xf1408885c501fa 0x17422480070a72 0x1762a78d0705da 0x190c04bc617004d) (w 0x153c683805d0bd2 0x9c42f388da80bb 0x39a403d8d36813f 0xd8c34a8267033e))))) (q (q (q (q (w 0x1efc32483430002 0x152c29c800714e6 0x1ee02e854f0aa6 0x10ac1168e69058d) (w 0x27c68a840708de 0x2cea03dc07b00ba 0xc6c2bf409f8bfe 0x494662809f0c16)) (q (w 0x14e458783e70aca 0x27e20385530a9e 0x2bdc18e85ff11b5 0x174003862d013e) (w 0x11bc21a83550246 0x2e5a04fc1bd080e 0x79417f83051656 0x2a142f189488147))) (q (q (w 0x101c051809f018b 0x154c0de812306aa 0x20204fc05d0a9e 0x4ec66580fd014a) (w 0x8cc0b0815f01fe 0x1c57685a50002 0x154c03d87210892 0x192406285811b0a)) (q (w 0x14e404f80190a9e 0x10d45c0408180ba 0x1924062846f0856 0x153c0408d8500ba) (w 0x56c68f81608147 0x2eac051862d060a 0x1c70e8d850102 0x20602e85530a9e)))) (q (q (q (w 0x14e431f855b1035 0x28c2ad82fc8147 0x20429c805d004e 0x2440168d048147) (w 0x3f405288d5002e 0x14e400c80070192 0x246327888a802f 0x1c00b89911509)) (q (w 0xd8c05183250892 0x1c8404f808106b6 0x1762a9805d00f6 0x387430b89911991) (w 0x1ee013805d000e 0xd84000803f0045 0x174013834300f6 0xfe2a785530a96))) (q (q (w 0x2a7c39d80a900ad 0xf4c001807d0c2e 0xef469b808300e2 0x11a4232845f0046) (w 0xfc2a78553000e 0x15e47283648047 0x9b40cf82470305 0x21c074405d97fa)) (q (w 0x46f4805d04c6 0x17a42e280570056 0xfc2a9854b1a0e 0x2a7c34a86430046) (w 0x2aa02bc54f0a72 0x101c02b881b150a 0x14e40f88643153e 0x91400a40578a9e)))))) (q (q (q (q (q (w 0x42a02ec065002b 0x10dc6e6808f0016 0x29dc000807b96be 0x15c30b805d0d2a) (w 0x153c2a9854b0a72 0x8e0138023007e 0x30c07c803b03b1 0x15cc2b880850176)) (q (w 0x181c30481a3033a 0x9c2a9854b0002 0xbec1ac84690e76 0x14e41a480b10602) (w 0xc0c3218407007e 0x9a01dc54f0046 0x10dc0d180578002 0xd642a9854b08de))) (q (q (w 0xc0c32184070602 0x17601d854f0046 0x17422e8dcd00ad 0x79c1ac83010076) (w 0x8e2a9854b0046 0x192432380970189 0xeb201dc0230a9e 0x11ba02ec0230aa6)) (q (w 0x1a545af808d0112 0xfc2a9854b0a72 0x185c30c803b1b0a 0x42a780230c8e) (w 0x3322040c02700ba 0x191c01386171292 0x78c505854f0046 0x1ec003803b0102)))) (q (q (q (w 0x174000808103c6 0x191c01386190c2e 0x153c2a5803f0046 0xf6457140238aa6) (w 0x2e7c191403b8ab6 0x255201fc58f02b2 0x484636405d800e 0xf6c62a8af500f7)) (q (w 0x9c01d8c668103 0x264040803b88c6 0x112429c801900ba 0x2bd42224083800e) (w 0x319c2d58058810f 0x34da044c007004e 0x319c044855b025e 0x19404383d5004e))) (q (q (w 0x8c02e80990102 0x1c22485390032 0x14e400c807b0106 0x24bc5b0407b800e) (w 0xec62a80818e1e 0x20cc04c80190892 0x3f400888a08077 0x5a041c9cf1702)) (q (w 0x79c0f185ab065e 0x2674505826910c2 0x104c01d88a30106 0x229c00c8449000e) (w 0x17403d8833004e 0x154c03280230a72 0x5c0408442802f 0x112404c807b1066))))) (q (q (q (q (w 0x5e02e85390032 0x1db44ee863314e9 0x9c17088f90e36 0x200c545403b867e) (w 0x4a409281d90e02 0x118c5428107007e 0x38342a9854f0a96 0xac00080070046)) (q (w 0x14e4032804b05c2 0x33144a9403f802e 0x2a540bc817b08b2 0x1c000803f1a0e) (w 0xac03280230a72 0x314201fc027002e 0x15dc2be405d8056 0x8c29c804312da))) (q (q (w 0x10e00b820300ca 0x1e2c3cc803b0eed 0x34e4043407b8a72 0x12c44d81170ab6) (w 0x264013864f1d82 0x5c02e806500f6 0x1c29c84490046 0x1243fa407b807e)) (q (w 0x10c68482831996 0x3f414388a10406 0x27ac70089f307b6 0x133c19f8099022e) (w 0x2234453878d0f5a 0x14e401f805d00f6 0x5e00b8023000e 0x45f884ff0f8d)))) (q (q (q (w 0x236c05e899d04ca 0x5c2348553000e 0x14e403f4001804e 0x104446403f800e) (w 0x233c69c87188083 0x319c020864f1136 0xa1c52480fc8083 0x31542f085bd0126)) (q (w 0x10e44d8d431a72 0x160c60584cd00c5 0x21d43f983db003e 0x193c44688a7113e) (w 0x260c58887510086 0x319c020873d11ba 0x1f1c62d85f30ab6 0x33242448557004e))) (q (q (w 0x5c23480010782 0x1c29c84490046 0x2dfc30f8ab08003 0x7e4ea8026802f) (w 0x9a011c55b0199 0x1864013404385ba 0x17630280268093 0x9a031c55b004d)) (q (w 0x1854013407b8bfe 0x20623f802680ff 0x9a041c481004d 0xb8c01340878906) (w 0x23e4de80268113 0x9a049cb7f004d 0x241401340999362 0x28e3fd8026813f))))))) (q (q (q (q (q (q (w 0x9a054c7ff004d 0x2f1c01340ab9702 0x2ee5f180268163 0x9a05ec967004d) (w 0xffc01340c3969a 0x33e6618026818b 0x9a068cae3004d 0x2b6c01340e1903e)) (q (w 0x39e706802681c7 0x9a074cdbd004d 0x306c01340eb96ea 0x3c6725802681db) (w 0x9a079ce27004d 0x32cc01340f597a6 0x3fe29a802681f3 0x9a080cd53004d))) (q (q (w 0x1a5401341059d3e 0x4267688026820f 0x9a086c1f1004d 0x279401341138d12) (w 0x47654a80268233 0x9a091c25f004d 0x4c401341259736 0x3360668026824f)) (q (w 0x9a01ec03d004d 0x14c01340d581aa 0xc6018802680a7 0x9a025c04b004d) (w 0x2d401340138026 0x1360268026816b 0x9a022c045004d 0x274013405980b2)))) (q (q (q (w 0x860108026813b 0x9a00ac015004d 0x8c0134017802e 0x9e2298af08047) (w 0x862094c00718d1 0x18c02d412b80b6 0x78c11f820e825f 0x3be07780a08263)) (q (w 0x230c4378c650f71 0x36e06d81339082 0x79c1a48d7b0531 0x4e6004853a826b) (w 0x1c444864f10e9 0x86c0d5413b8272 0x50e378892f074a 0xb9a063c135018d))) (q (q (w 0x4d617f8787002a 0x2c420e809d09e5 0x4d40b983cf07a2 0x89c031800901e6) (w 0x1a41028207013e 0x3ca058c003000a 0x2c405e8539026a 0x1404f822700c6)) (q (w 0x112058c069040e 0x18c07680f3020a 0x387c02c40458202 0x9f402180230152) (w 0x2c0938bf1078a 0x1c08c8101008a 0x18c61280090002 0x2c4034809f044e))))) (q (q (q (q (w 0x3e407781a08047 0x31240ea81c70112 0x13cc5f883bd083a 0x205a021c0090096) (w 0x1622022ccc51932 0x1660cf81a10366 0x28c5ed85930c5d 0x1c4022805d00b2)) (q (w 0x2c51b80530052 0x1c02b8043001e 0x27c11380630012 0x8c101802b0162) (w 0x1724049400f80d2 0x7f418a878701a6 0x10bc1e9872b003e 0x134095402380c6))) (q (q (w 0x3b400380930e26 0x2c07984850046 0x10041f0841d02e6 0xc407a83d307fa) (w 0x3c1dd8063085e 0x7140d080568047 0x125c07184090056 0x25c0098083020a)) (q (w 0xc400f8099024a 0x2a400783bb085e 0x4e03180230146 0x17540f185a901a1) (w 0x107400183e68053 0x3c21780f50102 0x10e0318023079e 0x31cc54c800907cd)))) (q (q (q (w 0xf3c007842f003e 0x10c00b80630046 0x2401440178026 0xf3c217801f002e) (w 0x1c00980630046 0x5e2588ce88027 0x24c29c863d01a1 0x3c031801700ba)) (q (w 0x18fc6764017800e 0x2840028039006e 0x33a41f380d1002a 0x1c4c29c810702e6) (w 0x5c0078063019a 0xf9404381e0800b 0x24c3988ce9019e 0x18c09b83cd000a))) (q (q (w 0x1f4003800f0776 0x4da00bc0130156 0x5e031801707a2 0x179404e828309e5) (w 0x3440018c3d0072 0xf3c007800907ce 0x16bc00383d10186 0xe0318013002e)) (q (w 0x14049800919d1 0x160018007001e 0x3cc025800b04a1 0x88413e87870432) (w 0xf840618cad02e6 0x18c1e6872b0802 0x16bc003800f0776 0xc009801704ca)))))) (q (q (q (q (q (w 0x265c4c94003800a 0x160bd817906e2 0x29402089310e7d 0x632005c00718b6) (w 0x169c1e78485163e 0x16b400380010016 0xc004804b0aae 0x31c04a81630272)) (q (w 0x92c07e82450246 0x2e0bd8179034a 0x3f2007c32d02e1 0x25406a8861051e) (w 0x1eb2009c0610056 0x12ac27b871b00be 0x130444683db0a76 0x184004818b002f))) (q (q (w 0x88c00982270c92 0x31424f401f9142 0x25c00f812f0006 0x88c07486490c8a) (w 0x1842eb8009044e 0x8e2ca8076803f 0x268c62882b501b9 0x103408d8235050e)) (q (w 0x6c24f8a190f5a 0x20cc450888d01fa 0x16c03d83828053 0x175c00480290496) (w 0x13dc04d80168053 0x5c04b8028802f 0x2400980e90c8a 0x7c01188a100c2)))) (q (q (q (w 0x20cc50c8c38802f 0x1eb408d8cbf01fa 0xd4c1b188611066 0x5c324402986be) (w 0x18400f80230052 0x87200bc009111a 0x3f405283750316 0x20cc2c0822d139a)) (q (w 0x8c4508013002e 0x244468061003e 0x43a580508027 0x1c342f840178b36) (w 0x268c36e828712f2 0x2864023811b0622 0x1eb426588611066 0x106c070806c803f))) (q (q (w 0x7c1a980e91152 0xbd42cd8009111a 0x206443b80131146 0x18c1798712803f) (w 0x7a014c59b0012 0x228c00b889d0036 0x228c01488770026 0xe5c06f401b8026)) (q (w 0xc3c454838f0726 0x1b7c03c83a1027e 0x151c39786f10d3a 0x1eb402384cb0236) (w 0x421a889d100a 0x3042f688330892 0x218400d82a71236 0x4c45182f50b36))))) (q (q (q (q (w 0x227c43b87f30422 0x2f6a009c009111a 0x13dc32485550b3e 0x2ca00dc36300ae) (w 0x35c06c8033010a 0x2f6c027859f0822 0x2a7c2aa80970a52 0x24400d401f8002)) (q (w 0x8b46cc80570366 0x1c00084f70c92 0x6e00983630272 0xa608783211b89) (w 0xd4c0fe8a8f0af9 0x7140ce40338b2a 0x22404a8cdd0216 0xc00d81e5063a))) (q (q (w 0x1544322822100ae 0x8b432484ed0a92 0xa9407e40378452 0xdc3278b870266) (w 0x8b401486490982 0x4c14382210452 0xc00480070036 0x6dc02a801e8053)) (q (w 0x13042838955088e 0x25fc25584ad0172 0x316c35486ab1352 0x34e408b8017004a) (w 0x3b04633888b1136 0x6c00980610c9e 0x15c0018009000e 0x4442040178052)))) (q (q (q (w 0x193c633895518b6 0x3f40c380070023 0xd7c49680191ad6 0x400180170056) (w 0x13ea00bc0130012 0x62450182f50796 0x113c459401f856e 0x42012c64f1d82)) (q (w 0x338c11082b50046 0x7c01580190026 0x46004801b002e 0xd7c00880b50755) (w 0x2400d8017003e 0x2ec0844011814e 0x1264078401f8012 0x1cc0454029807a))) (q (q (w 0xde45e89331076 0xc3c23a82c9015d 0xe64d781810952 0xe408d8a330f61) (w 0x10e46e80090032 0x28140218add1069 0x16ec4a086e90dda 0x3c1c2a34043825a)) (q (w 0x22ac41580390e4a 0x155c01b804310c6 0x18201bc0090032 0xd4c01b80fd197e) (w 0x13ec20580e9064a 0x7c1e180310052 0x1fc2608d27021a 0x5c00d8009007a)))))))) (q (q (q (q (w 0x46c06d401f8022 0x3f43278ec11082 0x640098061197e 0x4340188011003e) (w 0x6c00b8d270c82 0x2ecc42040298012 0xde3278ec1005a 0x17b42d6827f01fa)) (q (w 0x4c05e80310052 0x6400d80171a4e 0x8c4192801f0012 0x190408682290446) (w 0x35f446440298302 0x4fc3ef83f705ee 0x144c28884490282 0x151c08d83a1074a))) (q (q (w 0x22cc3dc886f0a86 0x193c09d88091176 0x6400b801b0026 0xc94008801f0012) (w 0x20d45a788408023 0x1ba434b87250022 0x7c00986410052 0x4a008c0170982)) (q (w 0x349c01840298c9e 0x7c014888b0012 0x316a018c01b002e 0x2b2c4aa84531d3a) (w 0xc44618d3900ea 0x22cc44587b90236 0x640088c6d0052 0x5c00d80130012)))) (q (q (q (w 0x9a008c4c1003e 0x182013c0e50a0e 0x166c20d80f701c2 0x4c69c80271192) (w 0x22cc00883530982 0x226c461888b002e 0x24019801f0012 0x46009864f0022)) (q (w 0xd4c047829900c1 0x34e2013c01103c6 0x11241118acb0046 0x8e2cd80510c92) (w 0x2b2c69c80630e25 0x210401188c908a6 0x2400c88b30f72 0x5c00f8011004e))) (q (w 0x46009864f0036 0x4e4678b95019d 0x22a409e853d0049 0x54405401b9136) (w 0x44c0098011017a 0x46c18487c7001a 0x139136 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1843409),(1,1892577),(2,1135009920971923590),(3,2072801),(4,215),(5,102816619405467),(6,115),(7,2398324453402820681750),(8,16711491698),(9,93701049197078082505596953),(11,136904298537074),(12,14362787926),(13,1135024762163830809),(16,253),(18,1135030261600968791),(21,1581239),(22,1135033562148757543),(23,102816082485383),(26,12618117929805699014681),(27,6288170968431767590363381857976367),(29,6899906508825473589273),(31,1843286),(32,108208159131541626537517154),(35,864774697379110967),(36,16712114357),(43,15101067420),(48,2039994),(49,1892579),(50,1843386),(51,389297983337239243640005395209081587908614),(53,2072790),(55,842229758858485782),(63,16980582645),(86,1085491218207809689),(91,10552798666439797186579),(92,1504264404861640721),(95,9298239956233342238746),(100,8486322028006434267304),(101,72846267156486791007436975),(115,16913465539),(117,136903292051637),(125,12550840499),(126,1425454),(127,102816082624666),(129,8117409665079062012051),(131,117659825176744),(136,16174669997),(142,12550856858),(143,10552551026191699206158),(148,15100985398),(152,8486344547104082747565),(156,224),(157,67),(161,15975668589031089176598),(167,76473745668175471400386712),(171,3800470679780097130543),(216,869290946961055897),(263,8486322025807343861928),(271,19194560534),(404,873804443132747949),(438,12550815919),(447,9298122867041077305433),(495,1288079524898250777),(611,157236001693722),(621,138553498271835),(628,19193315345),(654,15168135343),(694,108203030283585266032975910),(749,106114617417873),(845,3514649),(850,56630687752239),(870,3481903),(924,3449191),(946,68009198638803042557984921),(957,98967590600794),(995,2064570),(1029,1135006073687965820),(1066,463919145969639449),(1138,132504104575136),(1140,9187577545776241746090),(1169,3481959),(1175,3547423),(1194,16912613392),(1211,14362320982),(1215,3481935),(1224,2064579),(1237,2810143),(1244,3514655),(1293,12550750259),(1295,102816753819802),(1305,13208332681419566800943),(1314,1396163716999209010),(1335,1121520016837673154),(1344,4612122915974116999197),(1401,12617982821816877670422),(1416,3514711),(1440,396364601467551769),(1451,106114214764697),(1455,66498742309027761852973196),(1456,157236001693710),(1464,134702725243034),(1505,106115020071065),(1515,869290946692645017),(1523,12550791322),(1525,119311374639250),(1531,106115020095641),(1576,16913006656),(1578,1504258906229702670),(1581,16913399920),(1587,16913317990),(1614,65289410570967669760229511),(1662,106115221545133),(1676,134702725243055),(1678,157233317101590),(1692,1135033558256771143),(1857,16913465464),(1882,10201571352),(1883,8597191663976556691608),(1888,16912678936)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2084367 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x176c437832d0285 0x15bc3ed895503d6 0x24bc49183df09d2 0x56454871b0e2e) (w 0x324150829f017d 0x233c07580111016 0xd423a85090a0e 0x344548015095a)) (q (w 0x230c08d83090f8e 0x24bc08f40159a72 0xa1c39f886f0762 0x294519800f064a) (w 0x209c016803702ae 0x155c00d88b3002a 0xc24454813d0026 0x3e461889b0236))) (q (q (w 0x248c00a8a33104d 0x18c461800f0db6 0x3e004889b0aae 0xc69c8af31a39) (w 0x1474413801b1166 0x4c36e89b91622 0x2444d811b001e 0x2f9a007c7c71152)) (q (w 0x19a009c4c702c6 0x24bc00940158276 0x6e09084ab0e36 0xac08e800b00ad) (w 0x7400a400b80ca 0x2c440a080b70956 0x291436e869b1372 0x841bf4015822a)))) (q (q (q (w 0x7675a80090f5e 0x132c010897706fd 0x136a00ec009003a 0x7600e889d0042) (w 0x7e50f8b710c8d 0x861258d1911d1 0x3a0a011c03f0039 0x740038023099e)) (q (w 0x2102013c0610047 0x3e003864f001e 0x843bd40298016 0x2e43c640318222) (w 0x41c451897f053e 0x8401886ab041e 0x1bc07e80130496 0xa4419800318ce))) (q (q (w 0xfc0038009022e 0x9c00bc00b002e 0x3400e84c10046 0x7600e80071d82) (w 0x20ca010c013043d 0xec032400f801e 0x3c003802b18a2 0x4e401f80071d06)) (q (w 0x844d580348047 0x1c3e38c6707b6 0x8c0018e830236 0x8609c8007007e) (w 0x8e09c80071d81 0x9e03080218042 0xa6004803f0a75 0x1912005c00b0271))))) (q (q (q (q (w 0x7c50f84911d6e 0x3ac23a8b4102c6 0x12400e800900c2 0x40c5f5401f8042) (w 0x5c07585490aa2 0x2400f805700c2 0x7e014800d0042 0x84004807f029d)) (q (w 0x2a0450d80148063 0x227441988a9008e 0x9412287f310c2 0x7403083710062) (w 0xd9400481070052 0x34008800b003e 0x264453740158042 0x15442768b5f011a))) (q (q (w 0x15c01380170a92 0x7c0838015000e 0x3401080090022 0x3f41ed801a802b) (w 0xe0018138802f 0x1846338855002d 0x4e40038003001e 0xac00c8021003a)) (q (w 0x41a007c009002a 0x3c011401591ca 0x5e1508130801f 0x640528b610251) (w 0x6c4083401b8012 0x7600780091786 0x39a00fc0fb06d9 0x3c67e832906c2)))) (q (q (q (w 0x72010c00900d6 0x4e200ec00f16ae 0xa9c083402380ca 0x400480170196) (w 0x10462d40178272 0x155c3548739002e 0x64003851d0026 0x7c00581290012)) (q (w 0x4e00180230272 0x6441e9802f1939 0x14942948991000a 0x13dc008855501fe) (w 0x6cc00380010026 0x3409c8057001e 0x1a9463340018046 0x2c0948019000e))) (q (q (w 0x3f400180090272 0x843b240018002 0x3c0df8bd7003a 0x2b400a40058272) (w 0x4e400781bf0012 0xf6c2b68c548017 0xb46338c5b04f2 0x1aac39c86cd12fe)) (q (w 0x2c00d80a50d52 0x2fdc001800501fa 0x401581bf0032 0x4e4003800f0012) (w 0x46 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h39 h55 h59 h61 h79 h94 h95 h109 h114 h117 h119 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2084367 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4011,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z960,(R u98 Z1828 98),Z2948⟩,⟨⟨(R Z270 u2 2),Z4097,(R Z270 u2 2),(R Z270 u2 2)⟩,(R (R Z1179 u95 95) u119 119),Z2100,Z3335⟩,⟨Z488,(R u82 Z1328 82),(R u61 Z2284 61),Z3644⟩,⟨(R (R Z668 u79 79) u109 109),Z1490,Z2647,Z3901⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4030,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z997 82),(R u34 Z1910 34),Z3003⟩,⟨⟨(R u15 Z317 15),(R Z4127 u109 109),(R u15 Z317 15),(R u15 Z317 15)⟩,Z1212,(R u98 Z2163 98),Z3452⟩,⟨(R u15 Z531 15),(R (R Z1392 u95 95) u123 123),Z2354,Z3745⟩,⟨(R Z722 u94 94),(R (R (R Z1629 u16 16) u31 31) u64 64),(R Z2694 u114 114),Z3922⟩⟩,⟨⟨⟨Z172,Z4049,Z172,Z172⟩,(R u117 Z1053 117),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3113⟩,⟨⟨Z388,Z4156,Z388,Z388⟩,Z1231,Z2223,Z3506⟩,⟨(R Z590 u16 16),Z1414,(R (R Z2456 u47 47) u64 64),Z3794⟩,⟨Z823,(R u98 (R u65 Z1695 65) 98),(R u117 Z2781 117),Z3944⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4069 u109 109),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1103 82),Z2053,(R u61 Z3187 61)⟩,⟨(R u1 Z417 1),Z1274,Z2253,Z3582⟩,⟨Z617,Z1439,(R u34 (R u18 Z2557 18) 34),Z3854⟩,⟨(R u82 Z903 82),Z1780,(R (R Z2884 u55 55) u64 64),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4015,(R u65 Z27 65),(R u65 Z27 65)⟩,Z964,(R u98 Z1838 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z287,Z4101,Z287,Z287⟩,Z1184,Z2117,Z3353⟩,⟨Z501,Z1341,(R u61 Z2295 61),Z3683⟩,⟨(R Z694 u16 16),(R (R Z1498 u94 94) u125 125),Z2671,Z3905⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4034,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1007 82),(R u34 Z1923 34),(R Z3013 u114 114)⟩,⟨⟨Z332,(R Z4132 u109 109),Z332,Z332⟩,Z1216,(R (R Z2193 u47 47) u59 59),Z3463⟩,⟨Z546,Z1398,Z2370,Z3761⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R (R Z1653 u94 94) u95 95),(R Z2699 u114 114),Z3927⟩⟩,⟨⟨⟨Z177,Z4054,Z177,Z177⟩,Z1063,Z2011,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z396,Z4164,Z396,Z396⟩,Z1235,Z2229,Z3536⟩,⟨Z598,Z1424,(R u111 Z2462 111),Z3813⟩,⟨(R Z828 u79 79),(R u98 Z1731 98),(R u117 Z2788 117),Z3948⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4075,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1115 82),Z2057,(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨(R u65 Z434 65),Z1285,Z2258,Z3614⟩,⟨(R u15 Z621 15),Z1443,(R (R Z2615 u55 55) u59 59),Z3862⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R Z1795 u103 103),Z2904,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4019,(R u65 Z31 65),(R u65 Z31 65)⟩,Z970,Z1850,Z2978⟩,⟨⟨(R Z298 u66 66),Z4116,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1191,(R u98 Z2145 98),Z3395⟩,⟨(R u15 Z513 15),(R (R Z1366 u31 31) u59 59),Z2330,Z3706⟩,⟨Z704,Z1512,Z2680,Z3910⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4039,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1011 82),(R u98 Z1938 98),Z3071⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4139,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,Z1223,Z2198,Z3488⟩,⟨Z558,Z1403,(R Z2376 u109 109),Z3765⟩,⟨Z815,(R (R Z1657 u95 95) u128 128),(R u117 Z2745 117),Z3934⟩⟩,⟨⟨⟨Z187,Z4059,Z187,Z187⟩,Z1070,(R u39 Z2017 39),(R u63 (R u61 Z3128 61) 63)⟩,⟨Z401,Z1260,Z2235,Z3543⟩,⟨Z607,Z1428,(R u111 Z2468 111),Z3826⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1739 98),Z2795,Z3953⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4081,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1135,(R Z2061 u103 103),Z3319⟩,⟨(R u65 Z443 65),(R u18 Z1297 18),Z2265,Z3619⟩,⟨(R u15 Z632 15),Z1447,Z2623,Z3868⟩,⟨Z938,(R u34 Z1801 34),(R (R Z2910 u119 119) u128 128),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z4024 u109 109),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u18 Z981 18),(R Z1877 u53 53),Z2995⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z4122,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,Z1200,(R u98 Z2154 98),Z3434⟩,⟨Z521,Z1375,Z2339,Z3722⟩,⟨(R Z718 u94 94),Z1516,Z2690,Z3916⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4044,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1025,(R u98 Z1948 98),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R Z378 u16 16),Z4149,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1227,(R u111 Z2207 111),Z3495⟩,⟨(R Z563 u79 79),Z1410,(R u127 (R u111 Z2414 111) 127),Z3787⟩,⟨Z819,(R u34 (R u1 Z1669 1) 34),(R (R (R u117 Z2752 117) u119 119) u125 125),Z3939⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4064,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u18 Z1087 18),Z2026,Z3177⟩,⟨Z405,Z1267,Z2242,Z3575⟩,⟨Z613,Z1433,(R Z2513 u53 53),Z3831⟩,⟨(R u82 (R u65 Z866 65) 82),(R u39 Z1752 39),Z2878,Z3959⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4086,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1154 u31 31) u55 55),Z2076,Z3325⟩,⟨(R u65 Z450 65),(R u18 Z1306 18),Z2269,Z3635⟩,⟨Z650,(R u61 Z1465 61),(R (R Z2641 u119 119) u123 123),Z3896⟩,⟨Z950,(R u34 Z1813 34),(R u61 Z2930 61),Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4012,(R u65 Z24 65),(R u65 Z24 65)⟩,Z961,(R u98 Z1829 98),Z2958⟩,⟨⟨(R Z272 u2 2),Z4098,(R Z272 u2 2),(R Z272 u2 2)⟩,(R (R Z1180 u95 95) u119 119),Z2106,Z3337⟩,⟨Z491,(R u82 Z1329 82),Z2285,Z3651⟩,⟨(R (R Z670 u79 79) u109 109),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2652,Z3902⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4031,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z998 82),(R u34 Z1911 34),Z3004⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R Z4129 u109 109),(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,Z1213,Z2166,Z3458⟩,⟨Z536,(R (R Z1393 u95 95) u123 123),Z2367,Z3756⟩,⟨(R Z723 u94 94),(R (R (R Z1630 u16 16) u31 31) u64 64),(R Z2695 u114 114),Z3923⟩⟩,⟨⟨⟨Z173,Z4050,Z173,Z173⟩,Z1057,(R (R (R u39 Z1982 39) u47 47) u55 55),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z392,Z4157,Z392,Z392⟩,Z1232,Z2224,Z3517⟩,⟨Z592,Z1418,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3799⟩,⟨(R Z825 u79 79),(R u34 Z1723 34),(R u117 Z2782 117),Z3945⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4070,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1108 82),Z2054,Z3220⟩,⟨(R u1 Z421 1),Z1277,Z2254,Z3591⟩,⟨Z618,Z1440,(R u34 (R u18 Z2560 18) 34),Z3858⟩,⟨(R u82 Z906 82),Z1781,Z2897,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4016,(R u65 Z28 65),(R u65 Z28 65)⟩,Z965,(R u98 Z1839 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z288,Z4102,Z288,Z288⟩,Z1186,(R u34 Z2119 34),Z3355⟩,⟨(R Z509 u66 66),Z1349,(R u61 Z2296 61),Z3684⟩,⟨(R Z695 u16 16),(R (R Z1499 u95 95) u125 125),Z2673,Z3907⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4035,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1008 82),(R u98 Z1932 98),(R Z3015 u114 114)⟩,⟨⟨(R Z347 u79 79),Z4135,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1217,(R (R Z2195 u47 47) u59 59),Z3464⟩,⟨Z547,Z1399,Z2371,Z3762⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R (R (R Z1654 u94 94) u95 95) u128 128),(R u117 Z2732 117),Z3929⟩⟩,⟨⟨⟨Z184,(R Z4055 u109 109),Z184,Z184⟩,(R u117 Z1064 117),(R u39 Z2013 39),(R Z3123 u128 128)⟩,⟨⟨Z397,Z4165,Z397,Z397⟩,Z1236,Z2230,Z3539⟩,⟨Z599,Z1425,(R u111 Z2463 111),Z3816⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1732 98),(R u117 Z2789 117),Z3950⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4076,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1121 82),(R Z2058 u103 103),(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨(R u65 Z437 65),Z1286,Z2259,Z3616⟩,⟨(R u15 Z622 15),Z1444,(R (R Z2616 u55 55) u59 59),Z3863⟩,⟨Z917,(R Z1798 u103 103),(R (R Z2906 u119 119) u128 128),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4020,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z971 18),Z1852,Z2990⟩,⟨⟨Z300,Z4118,Z300,Z300⟩,Z1192,(R u98 Z2148 98),Z3397⟩,⟨(R u15 Z517 15),(R (R Z1367 u31 31) u59 59),Z2331,Z3716⟩,⟨Z706,Z1513,Z2681,Z3912⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4040 u109 109),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1012 82),(R u98 Z1942 98),Z3091⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4140,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1224,Z2200,Z3489⟩,⟨(R Z559 u79 79),Z1404,(R Z2377 u109 109),Z3773⟩,⟨Z816,(R u34 (R u1 Z1663 1) 34),(R (R (R u117 Z2747 117) u119 119) u125 125),Z3936⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4061,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1076,(R u39 Z2019 39),(R u63 (R u61 Z3136 61) 63)⟩,⟨Z402,Z1262,Z2236,Z3559⟩,⟨Z608,Z1429,(R u111 Z2470 111),Z3828⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2799,Z3955⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4082,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1150 u31 31),(R Z2062 u103 103),Z3321⟩,⟨(R u65 Z446 65),(R u18 Z1299 18),Z2266,Z3620⟩,⟨(R u15 Z633 15),Z1455,Z2624,Z3875⟩,⟨Z941,(R u34 Z1802 34),Z2912,(R Z3997 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4025,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z983 18),(R u117 Z1888 117),Z2997⟩,⟨⟨(R u39 Z310 39),Z4123,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1202,(R u98 Z2157 98),Z3437⟩,⟨Z522,Z1381,Z2342,Z3724⟩,⟨Z719,Z1525,Z2691,Z3917⟩⟩,⟨⟨⟨Z139,Z4046,Z139,Z139⟩,Z1037,(R u98 Z1949 98),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z383,Z4151,Z383,Z383⟩,Z1228,(R u111 Z2209 111),Z3496⟩,⟨(R Z564 u79 79),Z1411,(R u111 (R (R (R Z2430 u79 79) u103 103) u109 109) 111),Z3789⟩,⟨Z820,(R u98 (R u65 Z1689 65) 98),Z2753,Z3941⟩⟩,⟨⟨⟨Z194,Z4065,Z194,Z194⟩,(R u18 Z1089 18),Z2031,(R u61 Z3184 61)⟩,⟨(R u1 Z408 1),Z1268,Z2247,Z3577⟩,⟨Z614,Z1436,(R u117 Z2525 117),Z3832⟩,⟨(R u18 (R Z900 u2 2) 18),(R u39 Z1763 39),(R (R Z2880 u55 55) u64 64),Z3960⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4092,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1155 u31 31) u55 55),Z2077,Z3327⟩,⟨(R u65 Z452 65),(R u82 Z1316 82),Z2271,Z3637⟩,⟨Z652,(R u61 Z1466 61),(R (R Z2642 u119 119) u123 123),Z3898⟩,⟨Z951,(R u34 Z1814 34),(R u61 Z2931 61),Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4013,(R u65 Z25 65),(R u65 Z25 65)⟩,Z962,(R u98 Z1836 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z275,Z4099,Z275,Z275⟩,(R (R Z1181 u95 95) u119 119),(R Z2112 u109 109),Z3339⟩,⟨Z497,(R u82 Z1334 82),(R u61 Z2286 61),Z3661⟩,⟨Z671,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2665,Z3903⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4032,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z999 82),(R u34 Z1917 34),Z3007⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R Z4130 u109 109),(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,Z1214,Z2170,Z3460⟩,⟨Z541,Z1394,Z2368,Z3758⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R (R (R Z1631 u16 16) u31 31) u64 64),(R Z2696 u114 114),Z3924⟩⟩,⟨⟨⟨Z175,Z4051,Z175,Z175⟩,(R u117 Z1058 117),(R (R (R u39 Z1983 39) u47 47) u55 55),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z394,Z4162,Z394,Z394⟩,Z1233,Z2227,Z3521⟩,⟨Z594,Z1421,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3800⟩,⟨(R Z826 u79 79),(R u34 (R Z1729 u2 2) 34),(R u117 Z2783 117),Z3946⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4071,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1109 82),Z2055,(R (R Z3224 u125 125) u128 128)⟩,⟨(R u1 Z423 1),Z1280,Z2255,Z3602⟩,⟨(R u15 Z619 15),Z1441,(R u34 (R u18 Z2561 18) 34),Z3860⟩,⟨(R u82 Z907 82),Z1792,Z2898,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4017,(R u65 Z29 65),(R u65 Z29 65)⟩,Z966,(R u98 Z1840 98),Z2965⟩,⟨⟨Z293,(R Z4114 u109 109),Z293,Z293⟩,Z1187,(R u34 Z2128 34),Z3375⟩,⟨(R Z510 u66 66),(R (R Z1363 u31 31) u59 59),(R Z2298 u47 47),Z3686⟩,⟨Z698,Z1503,Z2678,(R Z3908 u109 109)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4036,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1009 82),(R u98 Z1936 98),(R Z3016 u114 114)⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4137,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1218,(R (R Z2196 u47 47) u59 59),Z3465⟩,⟨Z548,Z1400,Z2374,Z3763⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R (R (R Z1655 u94 94) u95 95) u128 128),(R u117 Z2733 117),(R Z3930 u109 109)⟩⟩,⟨⟨⟨Z185,Z4056,Z185,Z185⟩,(R u117 Z1065 117),(R u39 Z2014 39),(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨Z399,Z4166,Z399,Z399⟩,Z1247,Z2231,Z3540⟩,⟨Z603,Z1426,(R u111 Z2465 111),Z3817⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1735 98),Z2793,(R Z3951 u109 109)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4077,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1126 u94 94),(R Z2059 u103 103),Z3317⟩,⟨(R u65 Z440 65),Z1288,Z2261,Z3617⟩,⟨(R u15 Z630 15),Z1445,(R (R Z2619 u55 55) u59 59),Z3864⟩,⟨Z922,Z1799,(R (R Z2907 u119 119) u128 128),Z3992⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4021,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z972 18),(R u39 Z1854 39),Z2992⟩,⟨⟨(R u15 Z302 15),Z4120,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1197,(R u98 Z2151 98),Z3424⟩,⟨(R u15 Z518 15),Z1369,Z2332,Z3719⟩,⟨Z710,Z1514,Z2682,Z3914⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4041,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1021,(R u98 Z1943 98),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z353,Z4145,Z353,Z353⟩,Z1225,(R u111 Z2201 111),Z3491⟩,⟨(R Z560 u79 79),Z1406,(R Z2378 u109 109),Z3774⟩,⟨Z817,(R u34 (R u1 Z1666 1) 34),(R (R (R u117 Z2748 117) u119 119) u125 125),Z3937⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4062,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1081 18),(R u39 Z2020 39),(R u63 (R u61 Z3137 61) 63)⟩,⟨Z403,Z1264,Z2240,Z3560⟩,⟨Z610,Z1430,(R Z2487 u128 128),Z3829⟩,⟨(R u82 (R u65 Z862 65) 82),Z1746,(R Z2805 u114 114),Z3957⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4083 u109 109),(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1151 u31 31) u55 55),Z2064,Z3323⟩,⟨(R u65 Z447 65),(R u18 Z1303 18),Z2267,Z3632⟩,⟨(R u15 Z634 15),(R u61 Z1456 61),Z2630,Z3881⟩,⟨Z948,(R u34 Z1810 34),(R u61 Z2919 61),(R Z3998 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4026,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z984 18),(R (R Z1900 u103 103) u109 109),Z2998⟩,⟨⟨(R u15 Z314 15),(R Z4124 u109 109),(R u15 Z314 15),(R u15 Z314 15)⟩,Z1210,(R u98 Z2160 98),Z3439⟩,⟨(R u15 Z524 15),(R (R Z1389 u95 95) u123 123),Z2344,Z3729⟩,⟨(R Z720 u94 94),Z1606,Z2692,Z3918⟩⟩,⟨⟨⟨Z141,Z4047,Z141,Z141⟩,(R Z1048 u53 53),(R u98 Z1950 98),Z3111⟩,⟨⟨Z385,Z4154,Z385,Z385⟩,Z1229,(R u111 Z2214 111),Z3500⟩,⟨Z565,Z1412,Z2435,Z3791⟩,⟨Z821,(R u98 (R u65 Z1692 65) 98),Z2768,Z3942⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4066,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u18 Z1093 18),Z2051,(R u61 Z3185 61)⟩,⟨(R u1 Z411 1),Z1271,Z2249,Z3578⟩,⟨Z615,Z1437,(R Z2538 u114 114),Z3848⟩,⟨(R u82 Z901 82),(R u39 Z1765 39),(R (R Z2881 u55 55) u64 64),Z3981⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4095,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1156,Z2089,Z3328⟩,⟨Z455,(R u82 Z1322 82),Z2275,Z3639⟩,⟨(R (R Z666 u79 79) u109 109),(R u61 Z1467 61),(R (R Z2645 u119 119) u123 123),Z3899⟩,⟨Z952,(R u98 Z1826 98),Z2946,Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4014,(R u65 Z26 65),(R u65 Z26 65)⟩,Z963,(R u98 Z1837 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z281,Z4100,Z281,Z281⟩,Z1182,(R Z2115 u109 109),Z3341⟩,⟨Z498,(R Z1337 u94 94),(R u61 Z2293 61),Z3680⟩,⟨Z681,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2670,Z3904⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4033,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1000 82),(R u34 Z1922 34),Z3010⟩,⟨⟨Z329,(R Z4131 u109 109),Z329,Z329⟩,Z1215,(R (R Z2191 u47 47) u59 59),Z3462⟩,⟨Z542,Z1395,Z2369,Z3760⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),Z1649,(R Z2697 u114 114),Z3925⟩⟩,⟨⟨⟨Z176,Z4052,Z176,Z176⟩,(R u117 Z1059 117),(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z395,Z4163,Z395,Z395⟩,Z1234,Z2228,Z3524⟩,⟨Z597,Z1423,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3810⟩,⟨(R Z827 u79 79),(R u98 Z1730 98),(R u117 Z2787 117),Z3947⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4073,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1114 82),Z2056,(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨(R u1 Z426 1),Z1282,Z2257,Z3613⟩,⟨(R u15 Z620 15),Z1442,Z2594,Z3861⟩,⟨(R u82 Z910 82),(R Z1794 u103 103),Z2901,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4018,(R u65 Z30 65),(R u65 Z30 65)⟩,Z967,(R u98 Z1841 98),Z2977⟩,⟨⟨(R Z296 u66 66),Z4115,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1190,(R u34 Z2137 34),Z3378⟩,⟨Z512,(R (R Z1364 u31 31) u59 59),Z2329,Z3688⟩,⟨Z701,Z1504,Z2679,Z3909⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4037,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1010 82),(R u98 Z1937 98),(R Z3017 u114 114)⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4138,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1222,(R u111 Z2197 111),Z3467⟩,⟨Z554,Z1401,Z2375,Z3764⟩,⟨Z814,(R (R (R Z1656 u94 94) u95 95) u128 128),(R u117 Z2736 117),Z3931⟩⟩,⟨⟨⟨Z186,Z4057,Z186,Z186⟩,(R u117 Z1069 117),(R u39 Z2016 39),(R u63 (R u61 Z3127 61) 63)⟩,⟨⟨Z400,Z4167,Z400,Z400⟩,Z1248,Z2233,Z3542⟩,⟨Z605,Z1427,(R u111 Z2466 111),Z3823⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1736 98),Z2794,Z3952⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4078,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1129,(R Z2060 u103 103),Z3318⟩,⟨(R u65 Z441 65),(R u18 Z1293 18),Z2262,Z3618⟩,⟨(R u15 Z631 15),Z1446,(R (R Z2620 u55 55) u59 59),Z3866⟩,⟨Z935,(R u34 Z1800 34),(R (R Z2909 u119 119) u128 128),Z3995⟩⟩⟩,⟨⟨⟨⟨Z88,Z4023,Z88,Z88⟩,(R u18 Z973 18),(R u39 Z1867 39),Z2994⟩,⟨⟨(R u15 Z308 15),Z4121,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1198,(R u98 Z2152 98),Z3432⟩,⟨(R u15 Z519 15),Z1370,Z2333,Z3721⟩,⟨Z715,Z1515,Z2683,Z3915⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4042,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1023,(R u98 Z1944 98),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R Z377 u16 16),Z4147,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1226,(R u111 Z2203 111),Z3493⟩,⟨(R Z561 u79 79),Z1407,(R Z2379 u109 109),Z3784⟩,⟨Z818,(R u34 (R u1 Z1668 1) 34),(R (R (R u117 Z2750 117) u119 119) u125 125),Z3938⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4063,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1083 18),(R u39 Z2021 39),(R u63 (R u61 Z3140 61) 63)⟩,⟨Z404,Z1265,Z2241,Z3572⟩,⟨Z612,Z1432,Z2488,Z3830⟩,⟨(R u82 (R u65 Z864 65) 82),(R u39 Z1751 39),Z2859,Z3958⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4084 u109 109),(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1153 u31 31) u55 55),Z2065,Z3324⟩,⟨(R u65 Z449 65),(R u18 Z1305 18),Z2268,Z3633⟩,⟨Z643,(R u61 Z1457 61),Z2636,Z3895⟩,⟨Z949,(R u34 Z1812 34),Z2922,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4028,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z985 18),Z1905,Z3001⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R Z4125 u109 109),(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,Z1211,(R u98 Z2161 98),Z3445⟩,⟨(R u15 Z529 15),(R (R Z1390 u95 95) u123 123),Z2345,Z3733⟩,⟨(R Z721 u94 94),Z1617,Z2693,Z3921⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4048,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1051,(R u39 Z1971 39),Z3112⟩,⟨⟨Z387,Z4155,Z387,Z387⟩,Z1230,(R Z2220 u123 123),Z3505⟩,⟨(R Z588 u16 16),Z1413,Z2446,Z3792⟩,⟨Z822,(R u98 (R u65 Z1694 65) 98),(R Z2778 u53 53),Z3943⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4068,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1094 18),Z2052,(R u61 Z3186 61)⟩,⟨(R u1 Z414 1),Z1273,Z2252,Z3579⟩,⟨Z616,Z1438,(R u34 (R u18 Z2551 18) 34),Z3849⟩,⟨(R u82 Z902 82),Z1770,(R (R Z2883 u55 55) u64 64),Z3982⟩⟩,⟨⟨⟨Z244,Z4096,Z244,Z244⟩,(R (R Z1177 u95 95) u119 119),Z2093,Z3333⟩,⟨Z486,(R u82 Z1323 82),(R u61 Z2282 61),Z3641⟩,⟨(R (R Z667 u79 79) u109 109),(R Z1468 u31 31),(R (R Z2646 u119 119) u123 123),Z3900⟩,⟨Z953,(R u98 Z1827 98),Z2947,Z4010⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
