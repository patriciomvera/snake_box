import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2561602 : Store4 := (node (node (node (node (node (lf 90119) (lf 133602945179827) (lf 58830449360938) (lf 90119)) (node (lf 14161240211) (lf 499765) (lf 3162411) (lf 14161240211)) (node (lf 6936696433977169445004) (lf 14832771277) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 58827831894059) (lf 1777753) (lf 58827831894059) (lf 58827831894059))) (node (node (lf 84122371432583) (lf 12685058227) (lf 129757943038128) (lf 84122371432583)) (node (lf 5838921751) (lf 1679561) (lf 3162451) (lf 5838921751)) (node (lf 270353) (lf 1728595) (lf 270353) (lf 270353)) (node (lf 3288703019) (lf 120960977617098) (lf 3288703019) (lf 3288703019))) (node (node (lf 13624500363) (lf 828762948696850582) (lf 958517) (lf 13624500363)) (node (lf 6789122479188201341064) (lf 5973286983) (lf 3187075) (lf 6789122479188201341064)) (node (lf 10847144907794660253702) (lf 133605361344659) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 26391433494542) (lf 121510263619740) (lf 26391433494542) (lf 26391433494542))) (node (node (lf 7674566190327676371080) (lf 1531963) (lf 3260675) (lf 7674566190327676371080)) (node (lf 102814874558603) (lf 12175328519691929477130) (lf 128655075131446) (lf 102814874558603)) (node (lf 3825541159) (lf 9003002018649834406036) (lf 3825541159) (lf 3825541159)) (node (lf 11879702697) (lf 127558852821190) (lf 11879702697) (lf 11879702697)))) (node (node (node (lf 1204359) (lf 133603213631667) (lf 129758144315562) (lf 1204359)) (node (lf 99516071190675) (lf 103916399599773) (lf 3162419) (lf 99516071190675)) (node (lf 8117414157133615890572) (lf 14832738445) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 10994736881380184383498) (lf 119311441764505) (lf 10994736881380184383498) (lf 10994736881380184383498))) (node (node (lf 1812062219) (lf 16443187381) (lf 63779392733234) (lf 1812062219)) (node (lf 100615582834823) (lf 1630279) (lf 3318163) (lf 100615582834823)) (node (lf 1417385) (lf 63228026216531) (lf 1417385) (lf 1417385)) (node (lf 7315267629) (lf 990912328639266970) (lf 7315267629) (lf 7315267629))) (node (node (lf 112710479126669) (lf 101167352037526) (lf 7785480248) (lf 112710479126669)) (node (lf 7969822190145161560200) (lf 14564270279) (lf 100065222246416) (lf 7969822190145161560200)) (node (lf 127005338443943) (lf 5973385299) (lf 127005338443943) (lf 127005338443943)) (node (lf 96768768655502) (lf 194621209362531) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 1812127763) (lf 32989308600346) (lf 3350935) (lf 1812127763)) (node (lf 120409073868939) (lf 129207314768011) (lf 128655343566906) (lf 120409073868939)) (node (lf 12416524455) (lf 48384350765126) (lf 12416524455) (lf 12416524455)) (node (lf 1466419) (lf 1908841) (lf 1466419) (lf 1466419)))) (node (node (node (lf 2617434119) (lf 1089971177462849682) (lf 7315742765) (lf 2617434119)) (node (lf 954862087519248530) (lf 4094042145) (lf 3178821) (lf 954862087519248530)) (node (lf 1812127759) (lf 5369315342) (lf 1812127759) (lf 1812127759)) (node (lf 129205167038635) (lf 1794139) (lf 129205167038635) (lf 129205167038635))) (node (node (lf 10403029131) (lf 31339772796951) (lf 133605898215603) (lf 10403029131)) (node (lf 118209782145159) (lf 5839052807) (lf 3342691) (lf 118209782145159)) (node (lf 1368103) (lf 12470512451469814947858) (lf 1368103) (lf 1368103)) (node (lf 12685025453) (lf 6241869901) (lf 12685025453) (lf 12685025453))) (node (node (lf 122891) (lf 3825655849) (lf 7785513052) (lf 122891)) (node (lf 3959644179) (lf 15638143177) (lf 1245208) (lf 3959644179)) (node (lf 127005875364007) (lf 14564368595) (lf 127005875364007) (lf 127005875364007)) (node (lf 3288719401) (lf 16242262243) (lf 3288719401) (lf 3288719401))) (node (node (lf 5570256915) (lf 103366643826858) (lf 3195173) (lf 5570256915)) (node (lf 981886983751221386) (lf 5436448843) (lf 1917034) (lf 981886983751221386)) (node (lf 12416524425) (lf 119311441748167) (lf 12416524425) (lf 12416524425)) (node (lf 32439284424723) (lf 15638257865) (lf 32439284424723) (lf 32439284424723)))) (node (node (node (lf 13355835527) (lf 7852171315) (lf 130307900154029) (lf 13355835527)) (node (lf 3691175955) (lf 4026925088) (lf 3244363) (lf 3691175955)) (node (lf 1745010702) (lf 1513254010118275088) (lf 1745010702) (lf 1745010702)) (node (lf 129205167022219) (lf 50583642456090) (lf 129205167022219) (lf 129205167022219))) (node (node (lf 11476787339) (lf 30790016974870) (lf 133605831098546) (lf 11476787339)) (node (lf 84122774184073) (lf 127007083520135) (lf 3342697) (lf 84122774184073)) (node (lf 30239724199943) (lf 133605361361107) (lf 30239724199943) (lf 30239724199943)) (node (lf 8707709976289488486540) (lf 121510733389981) (lf 8707709976289488486540) (lf 8707709976289488486540))) (node (node (lf 96216999387275) (lf 101717107974297) (lf 3162371) (lf 96216999387275)) (node (lf 6107389979) (lf 7181393995) (lf 102266795671606) (lf 6107389979)) (node (lf 1035923583082487942) (lf 14832836821) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 11215841098488869093392) (lf 57181517660230) (lf 11215841098488869093392) (lf 11215841098488869093392))) (node (node (lf 10403111059) (lf 1548349) (lf 3326245) (lf 10403111059)) (node (lf 103914386186381) (lf 7315628109) (lf 103914386186381) (lf 103914386186381)) (node (lf 32438747504683) (lf 118761685926038) (lf 32438747504683) (lf 32438747504683)) (node (lf 11289920813158069854226) (lf 58830516477995) (lf 11289920813158069854226) (lf 11289920813158069854226))))) (node (node (node (node (lf 155655) (lf 102816485367955) (lf 129758144512202) (lf 155655)) (node (lf 14161436819) (lf 499757) (lf 3244331) (lf 14161436819)) (node (lf 8117288054694580748428) (lf 15906513101) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 58827026554891) (lf 5973401685) (lf 58827026554891) (lf 58827026554891))) (node (node (lf 92919001325703) (lf 16443154611) (lf 1990771) (lf 92919001325703)) (node (lf 84023517546404981246148614) (lf 1745097) (lf 3293523) (lf 84023517546404981246148614)) (node (lf 88521223381137) (lf 50033618231379) (lf 88521223381137) (lf 88521223381137)) (node (lf 4094009387) (lf 990912328639266970) (lf 4094009387) (lf 4094009387))) (node (node (lf 7453250302387237781643) (lf 101167352135846) (lf 134706483601589) (lf 7453250302387237781643)) (node (lf 7969714099905612644488) (lf 7047094345) (lf 3219847) (lf 7969714099905612644488)) (node (lf 10847144912192706764806) (lf 981902380739747986) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 25841342136334) (lf 1859683) (lf 25841342136334) (lf 25841342136334))) (node (node (lf 7674638256168252850316) (lf 33539064422427) (lf 3285391) (lf 7674638256168252850316)) (node (lf 120407060603019) (lf 129207314784459) (lf 119859250413626) (lf 120407060603019)) (node (lf 3825606697) (lf 1761367) (lf 3825606697) (lf 3825606697)) (node (lf 11879702673) (lf 127558852821158) (lf 11879702673) (lf 11879702673)))) (node (node (node (lf 1204363) (lf 133602945163411) (lf 129207784521898) (lf 1204363)) (node (lf 117108257235091) (lf 103916332548268) (lf 3277107) (lf 117108257235091)) (node (lf 2214813719) (lf 8707854109071898132620) (lf 2214813719) (lf 2214813719)) (node (lf 102816082665643) (lf 119311441666201) (lf 102816082665643) (lf 102816082665643))) (node (node (lf 2885902347) (lf 16443220149) (lf 63779392602162) (lf 2885902347)) (node (lf 118207768879239) (lf 5839069255) (lf 3162467) (lf 118207768879239)) (node (lf 1482921) (lf 50033618214931) (lf 1482921) (lf 1482921)) (node (lf 7315365933) (lf 120410617757850) (lf 7315365933) (lf 7315365933))) (node (node (lf 1171471) (lf 100617260679318) (lf 7785349176) (lf 1171471)) (node (lf 1269787) (lf 15638012103) (lf 1179664) (lf 1269787)) (node (lf 100616656707719) (lf 6241820755) (lf 100616656707719) (lf 100616656707719)) (node (lf 96218677297294) (lf 133606435250403) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 3422740499) (lf 103916399648939) (lf 3211543) (lf 3422740499)) (node (lf 981870491076804746) (lf 119860459298954) (lf 1753174) (lf 981870491076804746)) (node (lf 11342766217) (lf 48384350765078) (lf 11342766217) (lf 11342766217)) (node (lf 32439284441139) (lf 7047274569) (lf 32439284441139) (lf 32439284441139)))) (node (node (node (lf 4764917767) (lf 1089973376486105234) (lf 1639370194860736556) (lf 4764917767)) (node (lf 1237015) (lf 3825606689) (lf 3195205) (lf 1237015)) (node (lf 2147696662) (lf 5369282574) (lf 2147696662) (lf 2147696662)) (node (lf 102816082649227) (lf 51133398278219) (lf 102816082649227) (lf 102816082649227))) (node (node (lf 11476770955) (lf 31339772698647) (lf 134156727894226) (lf 11476770955)) (node (lf 819738705199775878) (lf 6912794631) (lf 3178857) (lf 819738705199775878)) (node (lf 30239724216359) (lf 12470512453668838203410) (lf 30239724216359) (lf 30239724216359)) (node (lf 15906250925) (lf 6241869853) (lf 15906250925) (lf 15906250925))) (node (node (lf 3154239495) (lf 466997) (lf 7785513020) (lf 3154239495)) (node (lf 6107127827) (lf 8560262142083443769480) (lf 100066027552796) (lf 6107127827)) (node (lf 127005338427527) (lf 14832804051) (lf 127005338427527) (lf 127005338427527)) (node (lf 3288719377) (lf 1892455) (lf 3288719377) (lf 3288719377))) (node (node (lf 5570453523) (lf 103366643826842) (lf 3227941) (lf 5570453523)) (node (lf 1286173) (lf 6241755211) (lf 1982578) (lf 1286173)) (node (lf 15637881001) (lf 119311441649815) (lf 15637881001) (lf 15637881001)) (node (lf 63225878470707) (lf 15638257833) (lf 63225878470707) (lf 63225878470707)))) (node (node (node (lf 11208417415) (lf 4094107701) (lf 130307833036972) (lf 11208417415)) (node (lf 5838659603) (lf 3758489632) (lf 3342667) (lf 5838659603)) (node (lf 1318945) (lf 14027432081) (lf 1318945) (lf 1318945)) (node (lf 837765199746654346) (lf 50583642390554) (lf 837765199746654346) (lf 837765199746654346))) (node (node (lf 13624270987) (lf 30790016876566) (lf 2007157) (lf 13624270987)) (node (lf 101715094462601) (lf 127008023044231) (lf 3244397) (lf 101715094462601)) (node (lf 56628540203047) (lf 133605361377491) (lf 56628540203047) (lf 56628540203047)) (node (lf 1433647) (lf 121510666338508) (lf 1433647) (lf 1433647))) (node (node (lf 96216999387271) (lf 101717107875993) (lf 3187075) (lf 96216999387271)) (node (lf 85232590957988797898440714) (lf 6107521035) (lf 119858981978166) (lf 85232590957988797898440714)) (node (lf 1035927981128999046) (lf 16443449557) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 97318524526737) (lf 57181517660198) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 12013723795) (lf 499771) (lf 3162407) (lf 12013723795)) (node (lf 121508719730843) (lf 14027432139) (lf 121508719730843) (lf 121508719730843)) (node (lf 58827026571307) (lf 972895731106496662) (lf 58827026571307) (lf 58827026571307)) (node (lf 11289920815357093109778) (lf 59380809351242) (lf 11289920815357093109778) (lf 11289920815357093109778))))) (node (node (node (node (lf 141838208024582) (lf 133603213615283) (lf 129758144512170) (lf 141838208024582)) (node (lf 7748434236364146507923) (lf 499741) (lf 3309867) (lf 7748434236364146507923)) (node (lf 8117414157133615939732) (lf 14027432077) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 10994520702001000833034) (lf 5973401673) (lf 10994520702001000833034) (lf 10994520702001000833034))) (node (node (lf 92919001391241) (lf 12685090997) (lf 64329148424243) (lf 92919001391241)) (node (lf 100615582834835) (lf 1745101) (lf 3342675) (lf 100615582834835)) (node (lf 10805772432) (lf 63227757764691) (lf 10805772432) (lf 10805772432)) (node (lf 7315234859) (lf 120960977617050) (lf 7315234859) (lf 7315234859))) (node (node (lf 86321394720907) (lf 101167352135830) (lf 16443408564) (lf 86321394720907)) (node (lf 7969822190145161576596) (lf 7047159881) (lf 83572547584016) (lf 7969822190145161576596)) (node (lf 100617059377319) (lf 1089988771796639890) (lf 100617059377319) (lf 100617059377319)) (node (lf 96768768688294) (lf 63229100089443) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 7674638256168252833928) (lf 32989308665898) (lf 3293443) (lf 7674638256168252833928)) (node (lf 120409073885339) (lf 120410282221707) (lf 1523770) (lf 120409073885339)) (node (lf 7046832169) (lf 48934106587159) (lf 7046832169) (lf 7046832169)) (node (lf 11879686289) (lf 127558852591782) (lf 11879686289) (lf 11879686289)))) (node (node (node (lf 9799024774) (lf 133603213598867) (lf 1941613) (lf 9799024774)) (node (lf 99516339658901) (lf 103915929829532) (lf 3309875) (lf 99516339658901)) (node (lf 2214813711) (lf 5033746447) (lf 2214813711) (lf 2214813711)) (node (lf 129204361732267) (lf 119311374647496) (lf 129204361732267) (lf 129204361732267))) (node (node (lf 5033385995) (lf 9002857885867424759956) (lf 63228495937586) (lf 5033385995)) (node (lf 118209782161559) (lf 56630687899719) (lf 3228003) (lf 118209782161559)) (node (lf 1482925) (lf 63227757748243) (lf 1482925) (lf 1482925)) (node (lf 11879686315) (lf 1810525) (lf 11879686315) (lf 11879686315))) (node (node (lf 139279) (lf 1515577) (lf 6980042808) (lf 139279)) (node (lf 3959660571) (lf 13490512009) (lf 85772107743256) (lf 3959660571)) (node (lf 127005875314855) (lf 7852433491) (lf 127005875314855) (lf 127005875314855)) (node (lf 1450033) (lf 15705358563) (lf 1450033) (lf 1450033))) (node (node (lf 5570224147) (lf 103916399583387) (lf 3244315) (lf 5570224147)) (node (lf 981886983818403986) (lf 128656552321162) (lf 1785946) (lf 981886983818403986)) (node (lf 15637749927) (lf 48384350666774) (lf 15637749927) (lf 15637749927)) (node (lf 63225610018867) (lf 7047274537) (lf 63225610018867) (lf 63225610018867)))) (node (node (node (lf 10134610055) (lf 1482805) (lf 15906726093) (lf 10134610055)) (node (lf 3691192343) (lf 4026990640) (lf 3227973) (lf 3691192343)) (node (lf 2147696654) (lf 4966629390) (lf 2147696654) (lf 2147696654)) (node (lf 129205167055019) (lf 51133398278171) (lf 129205167055019) (lf 129205167055019))) (node (node (lf 13624254603) (lf 30239992635415) (lf 134156727894194) (lf 13624254603)) (node (lf 963870385950048390) (lf 127008023060679) (lf 3211625) (lf 963870385950048390)) (node (lf 56628003282983) (lf 133605092925651) (lf 56628003282983) (lf 56628003282983)) (node (lf 12684992653) (lf 12839352759550854397980) (lf 12684992653) (lf 12684992653))) (node (node (lf 122887) (lf 466985) (lf 7785381948) (lf 122887)) (node (lf 3959644171) (lf 1663051) (lf 1277980) (lf 3959644171)) (node (lf 127005875298439) (lf 16443416787) (lf 127005875298439) (lf 127005875298439)) (node (lf 3288702993) (lf 57731273482279) (lf 3288702993) (lf 3288702993))) (node (node (lf 10403094675) (lf 103366643761306) (lf 3260709) (lf 10403094675)) (node (lf 103914654638235) (lf 6241787981) (lf 128658296356966) (lf 103914654638235)) (node (lf 8560118009301034123400) (lf 118211661586583) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 63225610002451) (lf 1925227) (lf 63225610002451) (lf 63225610002451)))) (node (node (node (lf 13355901063) (lf 7852204085) (lf 1941681) (lf 13355901063)) (node (lf 3691175943) (lf 696397) (lf 3211601) (lf 3691175943)) (node (lf 270365) (lf 14027399313) (lf 270365) (lf 270365)) (node (lf 1053937981860438154) (lf 50033282596890) (lf 1053937981860438154) (lf 1053937981860438154))) (node (node (lf 11476885643) (lf 30239925518358) (lf 958579) (lf 11476885643)) (node (lf 119307280507017) (lf 117661167575174) (lf 3285391) (lf 119307280507017)) (node (lf 56628003266567) (lf 120410953375891) (lf 56628003266567) (lf 56628003266567)) (node (lf 26941189316623) (lf 121510666338460) (lf 26941189316623) (lf 26941189316623))) (node (node (lf 79174434898054) (lf 101717040857256) (lf 3195139) (lf 79174434898054)) (node (lf 102814874558611) (lf 7181262859) (lf 1490998) (lf 102814874558611)) (node (lf 1384489) (lf 14564368533) (lf 1384489) (lf 1384489)) (node (lf 11879702701) (lf 56631426072614) (lf 11879702701) (lf 11879702701))) (node (node (lf 14161207443) (lf 4094124077) (lf 3211559) (lf 14161207443)) (node (lf 121508719763613) (lf 14832738507) (lf 121508719763613) (lf 121508719763613)) (node (lf 58827831877675) (lf 118761685827734) (lf 58827831877675) (lf 58827831877675)) (node (lf 102816619602099) (lf 59380809351210) (lf 102816619602099) (lf 102816619602099))))) (node (node (node (node (lf 1138823) (lf 102816619585683) (lf 1062978719843958954) (lf 1138823)) (node (lf 86321931657363) (lf 103916399665309) (lf 3211569) (lf 86321931657363)) (node (lf 8117414157133615939724) (lf 15906611405) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 10994736874783114616842) (lf 5973401625) (lf 10994736874783114616842) (lf 10994736874783114616842))) (node (node (lf 110511187435657) (lf 12416622741) (lf 63779392733266) (lf 110511187435657)) (node (lf 118207768879251) (lf 14228750536) (lf 3244381) (lf 118207768879251)) (node (lf 160532187676712) (lf 63228026200147) (lf 160532187676712) (lf 160532187676712)) (node (lf 4094042157) (lf 120960977551514) (lf 4094042157) (lf 4094042157))) (node (node (lf 95118293082253) (lf 828762948696850582) (lf 7785480280) (lf 95118293082253)) (node (lf 7969822190145161576584) (lf 14027399367) (lf 85771570872336) (lf 7969822190145161576584)) (node (lf 96218610196615) (lf 1089990970819895442) (lf 96218610196615) (lf 96218610196615)) (node (lf 96768768688270) (lf 194620672491619) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 1204243) (lf 32989308665882) (lf 3326211) (lf 1204243)) (node (lf 120409073868947) (lf 129206375243915) (lf 126456320278586) (lf 120409073868947)) (node (lf 11879653543) (lf 47834326425623) (lf 11879653543) (lf 11879653543)) (node (lf 11879653521) (lf 127008761233574) (lf 11879653521) (lf 11879653521)))) (node (node (node (lf 1543626759) (lf 837769598330101906) (lf 7315742797) (lf 1543626759)) (node (lf 117108525703317) (lf 4094107681) (lf 3350935) (lf 117108525703317)) (node (lf 2214780943) (lf 5369315398) (lf 2214780943) (lf 2214780943)) (node (lf 102815948431499) (lf 119311240331416) (lf 102815948431499) (lf 102815948431499))) (node (node (lf 5033517067) (lf 1499191) (lf 134706483716307) (lf 5033517067)) (node (lf 118209782145171) (lf 6912925767) (lf 3309923) (lf 118209782145171)) (node (lf 12081004712) (lf 12470404365078758055954) (lf 12081004712) (lf 12081004712)) (node (lf 12684992683) (lf 6241869909) (lf 12684992683) (lf 12684992683))) (node (node (lf 3154239499) (lf 466999) (lf 7852630109) (lf 3154239499)) (node (lf 6107144219) (lf 14564335817) (lf 100065759117336) (lf 6107144219)) (node (lf 100617059360903) (lf 6241853525) (lf 100617059360903) (lf 100617059360903)) (node (lf 3288719405) (lf 16242229475) (lf 3288719405) (lf 3288719405))) (node (node (lf 3422773267) (lf 102816351084699) (lf 3178789) (lf 3422773267)) (node (lf 981886983818403978) (lf 128657491845258) (lf 1884262) (lf 981886983818403978)) (node (lf 12416589993) (lf 47834259308566) (lf 12416589993) (lf 12416589993)) (node (lf 63225878454323) (lf 1621353597059530792) (lf 63225878454323) (lf 63225878454323)))) (node (node (node (lf 11208351879) (lf 4094074931) (lf 15906726061) (lf 11208351879)) (node (lf 5838675991) (lf 4026990624) (lf 3342661) (lf 5838675991)) (node (lf 2147663886) (lf 1712209) (lf 2147663886) (lf 2147663886)) (node (lf 129204361715851) (lf 50583642456138) (lf 129204361715851) (lf 129204361715851))) (node (node (lf 10403045515) (lf 30790016974886) (lf 134156727763122) (lf 10403045515)) (node (lf 1253401) (lf 118210990497927) (lf 3309929) (lf 1253401)) (node (lf 56628540153895) (lf 118211795902611) (lf 56628540153895) (lf 56628540153895)) (node (lf 15906349229) (lf 121510733455517) (lf 15906349229) (lf 15906349229))) (node (node (lf 385039) (lf 466969) (lf 7248511036) (lf 385039)) (node (lf 6107127819) (lf 6107537483) (lf 1425454) (lf 6107127819)) (node (lf 819750800968704134) (lf 14295916693) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 3288670225) (lf 56631493189671) (lf 3288670225) (lf 3288670225))) (node (node (lf 12013707411) (lf 102816283967642) (lf 3309861) (lf 12013707411)) (node (lf 121506840682651) (lf 7315529805) (lf 121506840682651) (lf 121506840682651)) (node (lf 1400875) (lf 118761685926086) (lf 1400875) (lf 1400875)) (node (lf 11289668611578937106450) (lf 59930564976683) (lf 11289668611578937106450) (lf 11289668611578937106450)))) (node (node (node (lf 13356032135) (lf 12416622771) (lf 1908913) (lf 13356032135)) (node (lf 5838659591) (lf 178126521466952) (lf 3342673) (lf 5838659591)) (node (lf 270361) (lf 114912656949392) (lf 270361) (lf 270361)) (node (lf 1053944578930204810) (lf 121510733439179) (lf 1053944578930204810) (lf 1053944578930204810))) (node (node (lf 13624369291) (lf 101717107957911) (lf 7852679253) (lf 13624369291)) (node (lf 119307280490633) (lf 126457260597382) (lf 3252619) (lf 119307280490633)) (node (lf 56628540137479) (lf 133605092909203) (lf 56628540137479) (lf 56628540137479)) (node (lf 26391433527310) (lf 121510666272924) (lf 26391433527310) (lf 26391433527310))) (node (node (lf 6493974569610265067656) (lf 101716906541208) (lf 3227907) (lf 6493974569610265067656)) (node (lf 120407060603027) (lf 58829979607051) (lf 126456051843126) (lf 120407060603027)) (node (lf 3288670247) (lf 16443482325) (lf 3288670247) (lf 3288670247)) (node (lf 97318524493969) (lf 127008828350631) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 12013756563) (lf 4094124061) (lf 3309863) (lf 12013756563)) (node (lf 121508719730829) (lf 15906480331) (lf 121508719730829) (lf 121508719730829)) (node (lf 32438747488267) (lf 118211594469526) (lf 32438747488267) (lf 32438747488267)) (node (lf 100617462112403) (lf 59380809154602) (lf 100617462112403) (lf 100617462112403))))))
set_option maxRecDepth 65536 in
private def p2561602 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa9a27bc33b06ed 0x36408944f9859e 0x13f606c84e489f7 0xa9a27fc3cb07c1) (w 0xf7c12545018716 0x72a281c20b0872 0x8241384505832a 0x142604982448a0f)) (q (w 0x6fa285c0d90229 0x484265450d8302 0x14460a983e48a1f 0x1222289c20d0019) (w 0x7e423784898982 0x93c11b4515824e 0x145e13d8294846f 0xdf228cc2290889))) (q (q (w 0x83a28dc2c7059e 0x12fc24a451d843e 0xed61da829f094e 0x11e414f8469092d) (w 0x125e1c48500892b 0x3b6077800b01d9 0x92a077c1e904cd 0x93c26e44a782a2)) (q (w 0x7ec231848a8a03 0x11a423c446388ea 0x6542044469824e 0x5241f983e488eb) (w 0x147e0a881ca88f3 0x13c2290c2850531 0xcdc1bc4523878a 0x13b2293c3890a4b)))) (q (q (q (w 0xb4a294c4d50766 0x604134452b87e2 0xe402f427f84fe 0x4b412e40338066) (w 0x5cc169452d8252 0x87c112827285a7 0x14c626084588a5f 0x14ce093800508de)) (q (w 0x70a29ac17b0306 0x116400245378302 0x10f4215445988b6 0x14e60d6819e88b7) (w 0x14ee01e803f0815 0x14f601c803b0815 0x71a29fc0e70749 0x71a2a0c1af0362))) (q (q (w 0x7cc133416782ce 0x128626084a08a87 0xa9a2a2c33b0755 0x146c1bc854786b2) (w 0xb241bc45498602 0x153617e83a48a97 0x5622a7c12904bd 0x92c0acc24502d2)) (q (w 0x1429884908aa3 0x7c42994491853e 0x8ac22241f183d6 0x154e104824a8a63) (w 0x49a2aac20904ed 0xa941df4495892a 0xd7c21943bd877a 0x155e19c83a5077f))))) (q (q (q (q (w 0x49a2a5c54b06fd 0x15341d5446388c6 0x156610484388a9b 0x112a2adc3df079d) (w 0xb6c248455d887a 0xfc176455f85ae 0xa5a2b0c3a50742 0xc1c20d4285850a)) (q (w 0xdd41b983608837 0xcac191849086c3 0x59e0b381ca86e7 0x10a2b1c2090869) (w 0xfcc1f14043808a 0x840604565829a 0x15a615f83768acf 0x15ae1bb801d06f1))) (q (q (w 0x7412445698ad2 0xabc1b4456d803e 0x15be050811286d3 0xaf22b8c07d0489) (w 0x15ce1f083e3003e 0x1822bac22b04e5 0x88c22245778042 0xeaa2bcc4330872)) (q (w 0x28411c457b81d2 0x100c02082ea8afb 0x13408a457f880a 0x160e1af85308b03) (w 0x12293c0a70a4d 0x119c002446588ca 0x117622e800488cf 0x1222fc45f0009)))) (q (q (q (w 0x11bc093400588c2 0x11be238812688c3 0x49a238c473024d 0x124c14f412788ee) (w 0x11ce26084aa853f 0x120223bc4c108f5 0x130c22e447b8982 0x11be261846e88bb)) (q (w 0x12b214fc4c3053d 0x12fc22f4481897e 0x11c625f847088bf 0x128a002c4bd0009) (w 0x12a423244938952 0x119e247846688cb 0xe741b781110629 0x8fe11f851c891f))) (q (q (w 0xe5a251c2d90739 0xfb424a44a985b2 0x1f42a844ab87d6 0x6bc0ce44ad8012) (w 0x123225ec27704e6 0xd4c1df448d88ca 0x10d41aa8438877f 0x11a6141846886ab)) (q (w 0x12fe15882ab0921 0x12920cec0390339 0xc8421b44c188ce 0x147615d837e8987) (w 0x14222c2c0170019 0xaac2af450983d2 0xfba2c4c2b10b0f 0x12b225ac46f096a)))))) (q (q (q (q (q (w 0x641bf44ad8106 0xddc03e83468b17 0x12ec209458d86fa 0xad41f883e08b1f) (w 0x12ba2c9c3cb0b23 0x16561e483310926 0x100a2cbc3cb0af1 0x2b41be45998796)) (q (w 0xbd4179830e8b37 0x38c17483a68b3b 0x105417184028b3f 0x1476058851c8b43) (w 0xbce17c82f307f5 0xf8a0bac02502e9 0x15fa165c3e70596 0x168e1e5859905fa))) (q (q (w 0x8422d2c2bb06f9 0x169e13b82750442 0x114a2d4c0e104e9 0x9ec14c45ab84f6) (w 0x16be04f855e8b5b 0x2042d8c2ed074d 0x16ce2b083450016 0xa9a2dac2090485)) (q (w 0x61a2dbc3b9076e 0x84a0c3c4710906 0x120e1258249043e 0x16e61f082c90ae5) (w 0x13e61ac830109f1 0xe922ddc27b052d 0x11f40a045bd81be 0x9d403f82108283)))) (q (q (q (w 0x9406345bf84e2 0x170e19483688b83 0x17a2e2c20904e5 0x11bc24345c7808e) (w 0x22c04241d983b2 0x121e21e84548117 0xf6e1f6813707b5 0xe321f6c0a1022d)) (q (w 0x5021c6c2a1054a 0x122c0fb414182be 0x16f61a085bc8b93 0x9ca2e5c32906d5) (w 0x54c1e645cd8a26 0x71a2e7c1950392 0x9d22e8c409083a 0x65413b45d38326))) (q (q (w 0x175e1e5840a8bab 0xa5a2ecc2d90735 0x11522edc2530502 0x17761408297043a) (w 0x177e0e781d108c1 0x178606980d708c9 0x178e0e781d1024d 0x179613a822104ed)) (q (w 0xd461ad83510865 0xea21adc05b0391 0x9ec24343a981be 0x17a60f181c68bcf) (w 0xd422f5c19504e9 0x108c2ad45ed8796 0x72429c81ca8ab7 0x17be0f181c88a73))))) (q (q (q (q (w 0x10022f8c14907c5 0xbfc17545f385b2 0x9ca2fac40b080a 0x1d408445f7841a) (w 0x5b40ad4075820e 0x16e416882a68bf3 0x7122dcc3cb0bda 0x1fc13845fb8292)) (q (w 0x88414645fd84ea 0x180603d800c8bff 0x10e42198223041d 0x88e2088452841f) (w 0xdfc1bc82c9057d 0x10e2302c33d0c07 0x68c29946078676 0x18260c985a68347))) (q (q (w 0x55a305c1510491 0x55e1f083e702da 0x4d609e81350a65 0x5b616a840d0811) (w 0xf8600b801907cd 0xdf2299c43d0891 0xd4c1a2460d856a 0x184609d84ee8c1f)) (q (w 0x102a309c07d086d 0xc4a17fc40505fe 0x15c08b4615855e 0x184630884dc8c2f) (w 0x99230cc4170809 0x1194242461b84f6 0xdc2c24185830a 0x17f42c2c1c7038a)))) (q (q (q (w 0xd5428c45fd84ea 0xb2c15e461d886a 0x18861e583e68c3f 0x9c2311c3cb07c5) (w 0x5a40e24625844a 0xaa41f3462782de 0xeac2a682ec8c53 0x62c2a0827485db)) (q (w 0x189610f86248a83 0xc3a18fc2a5063d 0xcfc301430f85b2 0x18b615483148c57) (w 0x137a317c14f0495 0xec2a24631878a 0x18d61f483e28c67 0x130a2fac1950be9))) (q (q (w 0x15ac05944c38876 0x51c1ad40b386f2 0x5400d81c88c6f 0x18ee07183a68c73) (w 0x67a18fc2a3063d 0x4a431381c90072 0x30a31ec16f02d2 0xc74153463f804e)) (q (w 0xb4416484fe863b 0x19061f9842085a3 0x3c2321c2a505d5 0xf141ee4645807e) (w 0x191e01c81c487bb 0x924121807b0425 0x8c05580c68c93 0x191e32381c88047))))))) (q (q (q (q (q (q (w 0xe3a325c08d0191 0x18ba1aec35d011a 0x2c304462f8162 0xd5422284348c13) (w 0x162e00a858a8c9b 0x66a327c431079d 0x66e20284030082 0x3aa30fc61f07cd)) (q (w 0x6340e2465180f2 0x195605682448ca7 0x16d4326814d0799 0x7f409746578412) (w 0x196e19d84328cb3 0x196232ec0e5074d 0x197e13b82750512 0x8242da801b0489))) (q (q (w 0xdfc16485468cc3 0x54412142c986f2 0xe6426184548a8f 0x198e07385848987) (w 0x189e3128627025d 0x15122bac5750ac5 0x90a332c03d0082 0x6041ff466783fe)) (q (w 0x19a616c84ec87ff 0xe92335c31b054d 0x19b619d854d0592 0x13de16382cf09ed) (w 0xde2337c0a10475 0x193c13b46718c02 0x15ec07481990816 0x19ce20e84048c9f)))) (q (q (q (w 0x32309c6010c25 0xa6a33ac0a70156 0x82421b4677849e 0x19ee03d83788cf3) (w 0x11a22a7c12d0a9d 0xba420544698502 0x192621186488cfb 0x9ca2f8c3f30be1)) (q (w 0x109a33fc0dd0406 0xba432746818642 0x153c0c986268c9f 0x1a1606a84588d07) (w 0xd0a238c4710b1d 0x7221a1c43906aa 0x27422c458f8096 0x17e600b85f88d0f))) (q (q (w 0x1a1a342c0d10d09 0x4cc0f846878132 0x7c60bc817f0272 0xf1a0c0c18104c9) (w 0x13c232426588e6 0x634204468980a6 0xc7618d831c8d17 0x90c32386390c01)) (q (w 0x91a121c1510c16 0x96432542478262 0x7ee24681fa8c03 0x16a2246c5e1024d) (w 0x11b406d45a98326 0x11942f140db88be 0x7ee03781fa88db 0x10660c884190811))))) (q (q (q (q (w 0x133a325c04d022d 0x702267c24f04ae 0x79c097468d8276 0x18b41bd468f83ca) (w 0x4c4126824886f7 0x1242316c1c10536 0x63c13a469181a6 0x1c00480ea8d27)) (q (w 0x1a5606c84d8800f 0x1d618580750c89 0x19161db808f0205 0x170234bc08d0181) (w 0x11ac05145c184b6 0x96410086548147 0x1a6606e800c88d7 0x114030469b81c2))) (q (q (w 0x18a61e186288d3b 0x11c0c884170371 0x1d603a81068373 0x6d614581b50205) (w 0xe72192c3250921 0x4ba16fc0d705be 0x542a941ad835a 0x1a8618083ba8d3f)) (q (w 0x1a8e05780b10019 0x162a205c1990815 0xa1c33f46a58676 0x15d60fe85748cff) (w 0x6e2309c0090c25 0x4ac32b41b983ca 0x10ce1e584328257 0x16c20dcc2890371)))) (q (q (q (w 0xbb41a28353054a 0x16c600285c8868b 0x50a2e4c33b0741 0x11bc28a847d0006) (w 0x71c2c286328007 0x5642a9446f8cca 0x2bc2a841598412 0x20c241447d840e)) (q (w 0x5dc0df45518496 0x81c006463384ee 0x48c060465784e6 0x65c33e40c1810e) (w 0x65410382768ccb 0x1a9e02c85e88cfb 0x14f629e8673038d 0x3223ec47d0019))) (q (q (w 0x65c29e46738cfa 0x7840a281c48a7b 0x174e2e98656828b 0x14522b8c0830ae1) (w 0x20421c45158342 0xf42e8465780fe 0x15a22e8c03f006e 0xf142f9467d86b2)) (q (w 0x1aae1df83ba8d53 0x191403180270cd5 0x1a9c02280590066 0xcb4192466b83c6) (w 0xcb600f837c864b 0x1812356c1cb09ad 0xb941d04605815e 0xd5e1ab80c28743)))))) (q (q (q (q (q (w 0x135a1d0c3a10ac1 0x175426b4561832a 0x7b60f682368d5f 0x30c06382270121) (w 0x6400a837c8123 0x48408e84c68d63 0xc7e18f86a0898f 0x1332350c0570d19)) (q (w 0x3bc26144cd823e 0xa8415183ba81df 0x3be06c80ee8987 0x1aaa359c13b0385) (w 0x168e2d183cb060e 0x13b41d6827b01dd 0x111610a844481df 0x1aae12881370475))) (q (q (w 0x15da03dc07b047d 0x474266423f8d62 0x15de25484f0899b 0x30a35ac11d09a9) (w 0x56235bc087014e 0xe3a0acc553065a 0x4ba196c4c306b2 0x2ca35cc2050316)) (q (w 0x169428940b38cf6 0x16a413986758cea 0x169233dc12509ca 0x16a42e646bb8c72) (w 0x78c35d84e50b9b 0x3dc07e80ef0cf6 0x11e4097467b877a 0x17340c582050576)))) (q (q (q (w 0x6fa35ec27504e6 0x4ba35fc4d7039a 0x19d40c7841b0c82 0x9cc0bb82050d7e) (w 0x49402b84e504ea 0x3dc07e80ef063e 0x15da092c4d7077a 0x824059831f8642)) (q (w 0x49409184e504e6 0x3dc07e80ef075a 0x2ce276867b077a 0x3f407786bd09c9) (w 0x132a092c3bd01ee 0x5dc0df857783a6 0x15c26b84e504ea 0xcb4091812509ae))) (q (q (w 0x3dc07e80ef0166 0x3bc27240b3877a 0xc84049837a81ef 0xb6402684a90c96) (w 0x1762092c4f10996 0x75c04e8441091a 0x192c1c0844b03aa 0x137428081250cee)) (q (w 0x9ca092c4f10996 0x4920eac2750d72 0x1a0c00641d7875a 0x92c2da80af015a) (w 0x75c10481510c5e 0x54c1ad41d781ee 0x3419f8436865b 0x5242fd864704d6))))) (q (q (q (q (w 0xa241438583025e 0x78c196869b0b9a 0xef407b81d706b7 0x75c1ad850e83af) (w 0x75e27683bd01ee 0x82431980cb0b01 0x15c265812503a6 0x3bc1d684e509ae)) (q (w 0x1774236412583ae 0x454038809d01ae 0x15c33b84a90c2e 0x75c26b84f109ba) (w 0x2c42a941d3875a 0xf434c40b182aa 0x17a1adc5070b8a 0x67409581e702e2))) (q (q (w 0x3fc1448277025e 0x2c41ad80fb050e 0x2cc1de81d30412 0x13b407b812503ae) (w 0x7ec1ac8444824b 0x7a409c8377086e 0xc5411c823b0552 0x176402b810b01ae)) (q (w 0x140416c84a90642 0x108c1d684f109ba 0x75c09280ef09ae 0x143c0b88032833b) (w 0x9dc097812b02de 0x3ec1438289097a 0x67410480b106b6 0x75c09280b309ca)))) (q (q (q (w 0x2c627680ef077a 0xf341df831f0af1 0x1372058c3ad0162 0x13b2059c4ef0d42) (w 0xaec28840b18162 0xaec0a983e681df 0x16a434c85cc824b 0x6760c9800c8257)) (q (w 0x17f20e9c3530cf9 0x75e14b81cd04f2 0xc7e18382fd08e9 0x168c18f81d30775) (w 0xc7e07b80b10986 0xa5c0e680630a1d 0x8c2674359852a 0x3f40978359049a))) (q (q (w 0x1ac41398279050e 0x10c41cc800d0196 0xeb42b48321067e 0x10840e680b28047) (w 0x1374127844d07d2 0x100c0cc80230702 0xc2417e84190812 0x74c1dd8301060e)) (q (w 0x135c26180f7077a 0x8e05885a3063e 0xe3c0a5846b025d 0x11f435181590aa6) (w 0xbf420c84090332 0x130c0e983bb060e 0xc7c01180b10b46 0xa6a011c4ed01ee)))))))) (q (q (q (q (q (q (q (w 0x120425d40b183ae 0x171401e85068167 0x18bc057800c81ef 0x93414b414b8496) (w 0x74e0e384d682b3 0x71a0adc01702b5 0x40a0ebc1c50bf2 0x6341e842fd808a)) (q (w 0x76c19681c50c3e 0xc260578524831b 0x197a18fc0570625 0x1c4248435981ca) (w 0x5840d1435b8696 0x6fc034802b0022 0x86c08b81150382 0xfcc12d817482c3))) (q (q (w 0x58414c4175829a 0x15c08c41618536 0x30c27c80648347 0x40c05f80648437) (w 0x6540b3437b8092 0xe3e0a883e682cf 0x9a21dec2590489 0xbaa0d5c1ab034a)) (q (w 0xca41cc42eb8016 0xefe194836e8733 0xbee20182fb0afd 0xf62058c1950161) (w 0x25c1b542ad855a 0xd9c18a4097870e 0xb7c34843678232 0xaac1d883af073a)))) (q (q (q (w 0xb6424784a90562 0xc341b742ab8652 0x19216fc39d0232 0x40a186c0490636) (w 0x15c08a431b810e 0x71c0ad81c4870f 0x71e041821082b7 0x12d2108c21708c5)) (q (w 0xabc1b643e782ca 0x102613d84568807 0x148220cc43d08a1 0xbe42384431823a) (w 0x106a222c4530883 0x10f4214441b836e 0x118e0f085fa88a3 0xdb41b783490665))) (q (q (w 0x6a60d4844086db 0x402220c1230c7d 0x15c18a446b81ba 0x9640fe824488db) (w 0x11f613c829888eb 0x714240c1dd025d 0x13420fec1fd028a 0x148c277448d823e)) (q (w 0xefe15783be891f 0x1ad428780e105f9 0x65420244b58236 0x5a4297812e880b) (w 0x12f606581028977 0x130e089850904cd 0x7e00f801d0aa5 0x12ea00bc0170d3d))))) (q (q (q (q (w 0x92c2e28555035e 0x198a0d7c209048a 0x2c30944bb84da 0x14260c8861889f3) (w 0x5d2290c0090c09 0x48c1bd417583ce 0x148e091866a86f7 0x148a237c00b08dd)) (q (w 0x1341f6452381c6 0xf960b983e4809b 0x88a292c1cd0b1d 0xc4084422384fa) (w 0x412018c0f101da 0x36425140ed836a 0xde01b80f0836b 0x3c6004800b00b9))) (q (q (w 0x9f608d81070d69 0x16ea251c24f09b1 0x29c0604579849e 0x160e24b86b68183) (w 0x412042c0a70109 0x78424040318062 0xe9c30783aa8903 0x168e02583148b1f)) (q (w 0xde41d280790019 0x172419d856b05d2 0x61e0d081868ad7 0x11aa2d4c2f90769) (w 0xb64188446b810e 0x31c11380c28b93 0x2842c084c8844f 0xec18544c98226)))) (q (q (q (w 0x1fc03b81028b03 0x1a5426d40778426 0x173600f82bc8427 0xf960a683e50b69) (w 0x15c16c83670739 0x17762a2802286cf 0xfea2fcc0090c55 0x129a17bc2f105ee)) (q (w 0x195a2fdc20b00f2 0xd4433846058796 0x13821a8c33506aa 0x12140c4460f8c62) (w 0x184e28985d4890b 0x7c613381f104d1 0xb462f682d1054d 0x92412581730cb1))) (q (q (w 0x92612c869682e7 0xd0c040807d035d 0x10822acc2090ab2 0x17aa183c301060e) (w 0x135a2eac5d50bfe 0x15c1f645ed8c72 0x72420f83e28bff 0xdfa30cc15307c2)) (q (w 0x109a281c33f0a06 0x157c257843f078e 0x10fe16d82d908ca 0x12a2315c5d909e1) (w 0xe72191c3af0646 0x18c6069811300da 0x5600d80150a09 0xb7e195809b05bd)))))) (q (q (q (q (q (w 0xa5a195c21f094d 0x6c43134505849e 0xdb6252836c8c67 0x7142a3863304e1) (w 0x2942a744a582a2 0x12020cfc19f001a 0x153e2a382430402 0x16e2319c0d90231)) (q (w 0x10aa2dcc3cb0b42 0x7cc2438543072a 0x18842794395887a 0x102620684088c43) (w 0x15aa303c60709e5 0x10e4279456b85a2 0x18ce02b86328873 0xfec254844f084d))) (q (q (w 0x17e4279444f85b2 0xd5429885f68953 0x17de1068657086a 0x47e090811f0989) (w 0xca4262c43d084d 0x36413d82668bf3 0x35c16d839c8c73 0xb7e06982de85b7)) (q (w 0x10ca188c5890621 0x194a219c5970886 0x164021444383ba 0xcee19d84f28087) (w 0x13ca100c20109e5 0x10d42794205840a 0x10de21b84f2886b 0x13ca1e5c3cb09e5)))) (q (q (q (w 0x108c1e845138a26 0x10be21784f287a3 0x13ca1a3c423068d 0xce42794335866a) (w 0xd061a084f28673 0x13ca19fc33f09e5 0x83427942098412 0x82e10584f2841b)) (q (w 0xf3a2a2c54509e5 0x155c27943cf8846 0x154e2a984f28aaf 0x16322c4c59709e5) (w 0x164c279458d8846 0x13fe27f84f28b27 0x13ca1aac35509e5 0x108c2d945978b32))) (q (q (w 0x16ce2de84f28b33 0x1822241c4230905 0x187427945bd8846 0x187632684f28c13) (w 0x13ca31fc65b09e5 0x158c27946418cc2 0x141e28384f28ac7 0x13ca2dac5b509e5)) (q (w 0x83c279464b8cf2 0x15d62ba84f2841f 0x13ca27bc4f709e5 0x13e4279464d8cda) (w 0xd0e1a184f289f3 0x15422ebc5d709e5 0x11bc27945518846 0x8e01184f288df))))) (q (q (q (q (w 0x13ca095c12b09e5 0x75427940f781ee 0x15562aa84f283ab 0x16fa1a2c4230689) (w 0x108c0c645bf8846 0x188e31184f2831b 0x13ca2e2c5c509e5 0x108c2d341af835e)) (q (w 0x5e00b84f28b4f 0x163a00fc01f09e5 0xf94279458f8846 0x17762ee84f287cb) (w 0x13ca03bc42300ed 0x181427945cd8b9a 0x140e28184f28c0b 0x13ca168c2d109e5))) (q (q (w 0xd4427946138c26 0x17ee2fd84f286a3 0x13ca0e3c423038d 0x1a9427944238ab2) (w 0x153e2a784f28ab3 0x13ca2dcc5b909e5 0x17dc279456b8ad6 0x10ce21984f28bef)) (q (w 0xbb21d9c3b30bb1 0x76c09744f38676 0x7cc11c41db83be 0x195e02a81188ca7) (w 0x10f424385a908a5 0x196e05f80608b53 0x972145c1b10515 0xb8c32e425d844a)))) (q (q (q (w 0x4a40c5815a85c7 0x79402380648253 0x197612685ba82b7 0x18b2156c2c30559) (w 0x2cc20942c38126 0xe141f340b3878e 0x101620284d687cf 0x40a209c24d0985)) (q (w 0xbf201ac035007e 0xd435a403f8246 0xd1c01141238236 0xbb217ec2a50772) (w 0xf0c21a43418682 0x130419943fd87fa 0x100c1b7834900e2 0x44c0148055055e))) (q (q (w 0x14042be4333822e 0xc461888312886b 0x15aa189c2330535 0x168431f82a706be) (w 0x165a1afc3cb0b26 0x105c34544098812 0x105c0a2812e882f 0x7860f081c8882f)) (q (w 0x130e14d8525022d 0x199433980e70019 0x35c08a4525829e 0x5240f0456b80a2) (w 0x78612c812e8293 0x5c402f811f052d 0x4bc126825b02de 0xa2434d80170c82))))))) (q (q (q (q (q (q (w 0x9e407a80f9050e 0x179409740f58a0e 0x3e60ca81670a82 0xb22045c3370115) (w 0x187208fc3bb06a6 0xb4430641678796 0x14042264171854e 0x18840aa84ff07d2)) (q (w 0x5562d282bb0702 0x2c19f83510b11 0xcd41bc41958796 0x165a0b8c2d102e2) (w 0x6540068041082a 0xf2c0b882ff02aa 0x65602b816082e3 0xfac1ec82c1088d))) (q (q (w 0xa42ce849084b3 0x157c18a8397073a 0xa619483850706 0x192212dc413052d) (w 0xaec31043378cce 0x16fa0aac1550036 0xfba15dc2890322 0x29c16443518972)) (q (w 0xcfe19f80848593 0x8e207ac0f50aa9 0x2bc28143bb83d2 0x4b609682ba87b3) (w 0x98e14c8263037d 0xc841b742bb822a 0x7d60fa823c87d7 0x612209c33b0749)))) (q (q (q (w 0xb642f983fb034a 0x12460658386834b 0x93c22584250471 0xa0c12a8460884b) (w 0xa0e2ed82990536 0x44a14dc05b0bdd 0x1822118c2670462 0xf2c10744b98796)) (q (w 0xa7c24e8318841f 0x12761578314853f 0x135a195c32b0c15 0x117405144ff8486) (w 0x15ac28584fb00aa 0x2ac01082268147 0x8a410f843689f7 0x8a63438118843f))) (q (q (w 0xde221bc0ab0acd 0x8a2048c09106ae 0x4cc09c84610d0a 0x6fc0e0817f02f2) (w 0x13c428684e482f3 0x4bc15b82d282ff 0x8a60248047054e 0x1234287811b047d)) (q (w 0x30c0478228847f 0x143c01084fb018e 0x46c11f848d0156 0x2ac01080908453) (w 0x46c11484cd098e 0x97408440918012 0x4bc0468249086e 0x194055815b03ce))))) (q (q (q (q (w 0x125c024811b0042 0xbf4048850f0d6a 0x8403080090b16 0x1ad424b80490236) (w 0x24624680910a1e 0x8a628780210919 0x7240e5816f0359 0x30c047831c835b)) (q (w 0x1ad411480910236 0x2ae24680ab0a1e 0x143c061c3890639 0x246048848d0156) (w 0x32055c33d0751 0x1ad404880ab0c76 0xa4c0bc84d68157 0x11543298043043a))) (q (q (w 0x186c086810b02ee 0x1ad413d81f304ce 0x244006850f09ca 0x146c0ad812e8087) (w 0x137405682490b82 0x125c1d6811b0086 0x12342db80270772 0x38c05585dd0a1e)) (q (w 0x10e35a8091001a 0x21c2db84970881 0x2ac1dc8043014e 0x10e28786b5091a) (w 0xfc083808d0515 0xe7c1bb40ab808a 0x18402f82c70156 0x191424b82a7004e)))) (q (q (q (w 0x46c022803b05ca 0x17e28786b5091a 0xee42db80270b05 0x41411080ec820f) (w 0x21c19e8085020e 0x24408d805f001a 0x17e28786b5091a 0x17c07180df0019)) (q (w 0x10e04886b50086 0x17e13d84870045 0x2162a1828f0ca5 0xc04182831b068d) (w 0xfc00640df854a 0xa9c08f8309011e 0x1ad4048811b01be 0x37e24680ad0a1e))) (q (q (w 0xf428f831f09ad 0x37c040800d006e 0xc5c18784f102e2 0xafc154804309da) (w 0x123405682c70122 0xc5c18740df86e2 0x3b6154804309da 0x92c24181ff00ed)) (q (w 0x13c40b882fb07be 0x125c182830301da 0x2b406f83790a92 0x10c35a848d0236) (w 0x1de1638091057e 0x30e28780c30919 0x5c419081f308b5 0x9ec1ca40df86f2)))))) (q (q (q (q (q (w 0x37c0538375041e 0x10c27684e5091a 0xb1c04882bf09ba 0x13c203bc0770186) (w 0x13b418b8077061e 0xdda03bc2a90086 0x12f404240df866a 0xdf41bb809306a6)) (q (w 0xc7404780df0236 0x114246859b09ba 0x244006850f0d6a 0x21603b80c309ca) (w 0x30c04280a706f9 0x140203bc48d00ee 0x13e2042c24d0caa 0x10f42d540c38a62))) (q (q (w 0xa9415f858c81db 0xf3c048857f0542 0x139402180ed081a 0x12ac0428448820b) (w 0x10a419381e903de 0xf142078411089e 0x66a042c43d09e2 0xfa421081e303ca)) (q (w 0x1dc0828381088e 0x103421e850f079e 0x13b427780ed010a 0x21624684e50086) (w 0xc2a082c0a70951 0x47e1738107882a 0x125c08f81b509e1 0x2aa08fc50f008a)))) (q (q (q (w 0x56e0328061006e 0x47c1be82bf059a 0x1dc08d86030642 0x10c27684e50046) (w 0x1234082800d008a 0x143c04286b50122 0x12c34684d6823f 0x19403081cd03b6)) (q (w 0x5e6022808d0172 0xb642788107054d 0x13b41908335073a 0x41c05e8568820f) (w 0x32c01b8061004e 0x13740bc8103006a 0x34022811f015a 0x24408d850f09de))) (q (q (w 0x10c01186b500ee 0xd62468085020a 0xfc145803700c5 0x56a01fc0450062) (w 0x17c2724085808a 0x1102082c3ad0086 0xd2c2ca41078716 0x10341cd839d07f6)) (q (w 0x13c417782d90616 0x19c00583d30c0a 0x3b2033c4ed0196 0x150c26e411f881a) (w 0xb5423684d7094e 0xaa4033811f0616 0x1fc13c84e506fe 0x40c08480cb0102))))) (q (q (q (q (w 0x41c15381050092 0x1dc021811b06c6 0x21c01a8527014e 0x135a033c6b50a1e) (w 0xeb4243407f8d4e 0xc4112803e820f 0xde41a3808f018a 0x1dc021811b015a)) (q (w 0x19c006850f0d6a 0x150a01fc1050122 0x40c01880cb04f2 0x21605c808482b7) (w 0x46c047834706f2 0x244033800d00ee 0x10c082850f0d6a 0x46c01f84dd02b6))) (q (q (w 0x3402284e50086 0x143c35a809100ce 0xd8406f403f820a 0x37e0f184d68173) (w 0xc2c0adc40d07fe 0x89406280b9054e 0x13c409782d90456 0x175c01280270362)) (q (w 0xdc01e806100c6 0x46c08181230062 0x10c27684e500ee 0x19c0068045006a) (w 0x41428786b50122 0x46c0424031807e 0x19c006804300ee 0xc4082850f0122)))) (q (q (q (w 0x5bc063403d8d6a 0x18a01fc02500ca 0x4bc14581b70b02 0xdf415a82a7007e) (w 0xd403b811b007a 0x244033800d008a 0x23c04681050a1e 0x1d201ec6b50062)) (q (w 0x9c09782a70366 0xdc0308063004a 0x234047803d04fa 0x3402281050062) (w 0x24408d86b50a1e 0xc603380770086 0x9f408480370cb5 0xf628786b50236))) (q (q (w 0x1dc01e83ad00bd 0x34022804309ca 0x143c35a809100ce 0x2ac1bd403d8062) (w 0x143c35a811b020e 0x13c40e6850c807f 0xfc01185d706f6 0xe402c803709ae)) (q (w 0xd403b804b0076 0xe2c153804309ca 0x244033800d0712 0x9e4018850f0d6a) (w 0xb640ad4037807a 0x5c409184f10616 0x1ad402284ed0046 0x48c18540398a1e))))))))) (q (q (q (q (q (q (q (q (w 0x16628786b5008a 0x47c02c80fb007d 0x18c05e80bf0072 0xf413c803700c2) (w 0x139400682a7008a 0xe241c586b50a1e 0x24408d80670062 0x123401a80770086)) (q (w 0x13dc01d869c8063 0xb242db800d004e 0xcec20985450a9a 0x1234048811b01ca) (w 0xd6018850f0d6a 0x144c06e8087067d 0x12340188091001a 0x79c03240378d6a))) (q (q (w 0x23c0978025063a 0x9f425a8289050e 0xd4246811b0046 0xdc022803101c2) (w 0x402011c50f0d6a 0xca01ac08d050e 0x384349403783ce 0x11c144846b001a)) (q (w 0x123401880910236 0xc3201cc50f0d6a 0x9408d849703ce 0x143c2468039025e) (w 0x169c011403d8d6a 0xc435a80e10016 0x2c05685c08017 0x12342878039025e)))) (q (q (q (w 0x38401a803d0236 0x46c018848d0d6a 0xd40978025006e 0x1234018811b01c2) (w 0x2e01c850f0d6a 0x94060816f0435 0x21c01a8103025e 0x2c00680dd014e)) (q (w 0x123401880910236 0x2e01c850f0d6a 0xa9c09782030115 0x29c0438441004a) (w 0x3424b858301ba 0xe400580450092 0x46c24686b50a1e 0xb82005c0310122))) (q (q (w 0x1002011c45f0932 0x178a012c02b005a 0x77426b40318bc2 0xde0c584d6806b) (w 0xdaa01cc0f909ad 0x2c426b403d884a 0x10e232847e807f 0x4a2022c4fd09d9)) (q (w 0xaac26d404783ba 0x6b4305404989c2 0x17e0e6829880b3 0x1860cf820b094d) (w 0x162031c2930cdd 0x12c02cc1510656 0x19e08981150126 0x15e426e4075808a))))) (q (q (q (q (w 0x1d603a807789ca 0x3b42fc81ab0165 0x3640da839d05ae 0x13ac27684e50652) (w 0x2161e980750016 0x21e26b8045070d 0xf1c2fc408b810a 0xb6c04f84670962)) (q (w 0xca416f8633036a 0x22c00584eb09ca 0x13b404284d707a6 0x5c403d8608810b) (w 0x186415e407b8796 0x153c1c782cb00f6 0x21a03dc3cb02a2 0x50411d407580ea))) (q (q (w 0x140422e827b052a 0x28408c865700a2 0x13ac16f80d909ba 0x5dc13440878016) (w 0x21c0a881c504f6 0x143c1e981bb03c6 0xbfc175408781b2 0x7a40bb83430bae)) (q (w 0xf2c13d863904d2 0x21c26b836709e2 0x2c27584e501b2 0x1d6276808500ea) (w 0x16602c80f10905 0x5d4121818d03c1 0x32042c1e302a2 0xcb40e2807b00c2)))) (q (q (q (w 0x78c0a8854f0c8e 0x8403e80b480c3 0x135a03ec0c9018a 0x91a043c38700ce) (w 0x15c0d181c10126 0x99c0f4854709ae 0x22e126828f0526 0x144202cc15100b1)) (q (w 0x65c006841f0ada 0x93428f81c9066e 0x24c08b84c30096 0xaea02cc15100b2) (w 0x16426b80570aee 0x1974121405989ca 0x1114243408d83c6 0x73c13d843d0bb6))) (q (q (w 0x23e02b826303a2 0x139404684d7010e 0xe1a02cc3f500b2 0x16403b408d811e) (w 0x50c01581c280b3 0x1a1412985de811f 0xe1c15d8297013e 0xa5a048c0570c2e)) (q (w 0x135c03d80a78a02 0xd7c275827b0122 0x166272805900ea 0x83a01ec0a10079) (w 0xf2c2ab83390c0a 0x2ae1d685e680f7 0xdbc1b58383097d 0x35406883a50642)))))) (q (q (q (q (q (w 0xf9a058c1a30196 0x157414a844903de 0x42c04582670356 0x121c22982f90162) (w 0x135c055827b087a 0x13ac03a83d3010a 0x2c28784e5091a 0x284329408b80b2)) (q (w 0x22c055c4dd0a02 0x16400584e509d6 0x16241cf84088117 0x2c635a83ad076e) (w 0x1804097868f0b8d 0xf2c1f0802102ea 0xc7415c852a8167 0x1684059807b054e))) (q (q (w 0x3401083cb0b72 0x1d4058859f0b66 0x1ad4272848d0236 0x22c02c800b0a1e) (w 0x1661c784d68043 0x1ee1d685e709c9 0x22e15185910b31 0x14e2058c3750aa1)) (q (w 0x50a020c51f0082 0x14340af80110086 0x185c29b80d501a2 0xf4c046808700ae) (w 0x168c0204043845e 0xaa405883a305aa 0x19c1c781510196 0x1ec1e8804309ae)))) (q (q (q (w 0xaf2020c02100ea 0x135c126838f0ada 0x15cc1f480430a66 0x8427283d10082) (w 0x104150808a8083 0x1ec01083d100ea 0x18d4299404180ee 0x5fc29b82930262)) (q (w 0xf4404284d700ae 0x2ac27540438016 0x13c4021800b09ca 0x10424684e50a1e) (w 0x5642a740418042 0x34071864c8087 0x87c12f83d9015a 0xcec28e854f0c7a))) (q (q (w 0x16cc1d0800c80cf 0x10c13f84d680f7 0x10e13d84d5019a 0x15c2a58093022d) (w 0x19c03d84d70b6e 0xcec28e84f10086 0x139402080750042 0x73412684fe8087)) (q (w 0x9ec2d685bb0122 0x10e272804309d6 0x11541e182f30769 0x112c1c183850c3a) (w 0x7a400182150432 0xa4c0e881cf0302 0x15c0bf85370522 0x8bc1e9806109ae))))) (q (q (q (q (w 0x13c408e800b09d6 0xe4402184e50a1e 0xe03a80410042 0x13aa021c09d022d) (w 0xc03b40618c9a 0x104421d83fc80cf 0x1a1203ac17d0446 0x76423081f10272)) (q (w 0x9ec28b815f00ea 0x8e40f581e90242 0x13ac272866f0142 0x13c428084dd0016) (w 0x104010800300ce 0x8631584ec8007 0x115422982550351 0x9ec2dd85ad0bb6))) (q (q (w 0x1061fa84e5087a 0x58c179834b0929 0x121c2ed82590446 0x9ec2d68427052e) (w 0x13c427284ef087a 0x1060018041091e 0x182033c137046d 0xef2030c0930142)) (q (w 0x130419840758402 0x16e02d84d680f7 0x114272827b04b5 0x9a412a8186810b) (w 0x139413d85ad0b76 0x176c1fa838700a2 0x7ea043c045022a 0x19bc2be80d7027e)))) (q (q (q (w 0x138c26c84a30ade 0x22e020800309ce 0x18c41ce83af00f5 0x3c02882d90bb2) (w 0x114007c113022a 0x10404384e309d2 0x84411c407b86c6 0x19c23040878d56)) (q (w 0x21c04e868703f6 0x84a033c0d701a6 0x28c26d408d8af2 0x44c133823100d6) (w 0x16ec26780b7011a 0x2141b1807b04f6 0x22e2ed808a80f7 0x22c046856f09b9))) (q (q (w 0x1ee042807b09d6 0x1a2422c85e30505 0x8a042c5db009e 0x185418a82f1005a) (w 0x134412b82968047 0x22e065864d015a 0x13ba011c09f0045 0x684093408d8666)) (q (w 0x119424581f90c36 0x58c046809f000a 0x9ec14b82530b5a 0x34406a8391045e) (w 0xc13d808b09d6 0x16272807b0082 0x58c129806b0a29 0xa5c089826704d2))))))) (q (q (q (q (q (q (w 0x1413d822f0b5a 0x1603b804109ca 0xb7c1df809f0051 0x115a014c5c3055e) (w 0xdca020c39b02da 0x1540288403070a 0x13ac1ce849d021e 0xe142d740778016)) (q (w 0x1dc1c9836906de 0xabc16f83b1075e 0x8203dc00b09d6 0x9a40bb807b0082) (w 0x1da020c4ed04f6 0xabc2ec82d90b3a 0x13ba03bc00b09d6 0x11427280030082))) (q (q (w 0xbc414f4041800a 0x185424e83850706 0x43400584eb0806 0x11627781210216) (w 0xdbc02883850649 0xabc08c84030cae 0xfdc20384f080f7 0x1ec087849d05aa)) (q (w 0x121c22982f9081a 0x2c27583cf087a 0xdb203dc17709de 0xdbc028807308ce) (w 0xab2028c1190cae 0x127c170831907f2 0xbc401784670936 0x27c04d8615093a)))) (q (q (q (w 0xabc03d8051021e 0x13bc090800b09d6 0x11413d826904ce 0x14020839109ca) (w 0x15402140038006 0xbe05784a8800b 0xcba020c38d05a1 0x10e2168429069a)) (q (w 0xe1c06580610c2d 0x14605081a2808b 0xac0d084650909 0x27408886b30d1a) (w 0x53c26b40618132 0x22e0a984d680f7 0x135a046c14709ad 0x71426b40918a22))) (q (q (w 0x27e0c984d68137 0x135a051c15109ad 0x6ec25640ab83be 0x2be23c84d6815b) (w 0x135a058c5cf09ad 0x6ec0ab40b38b7a 0x2e62fe84d6816f 0x135a05ec58509ad)) (q (w 0x18bc26b40bf8bea 0x3162f484d68183 0x135a064c62709ad 0x198c26b40cd8be2) (w 0x3560a284d681a3 0x135a06cc46f09ad 0x174426b40e38ba6 0x3e629e84d681db))))) (q (q (q (q (w 0x135a07dc52309ad 0x75426b41018256 0x41609284d68207 0x135a083c32d09ad) (w 0x3bc26b41098d76 0x42e0a584d681df 0x135a087c1d709ad 0x118c26b41118bd6)) (q (w 0x48625d84d6823f 0x135a091c54709ad 0x120426b412583fa 0x4ae31b84d68253) (w 0x135a09bc61309ad 0x175426b413f8bf6 0x51630c84d68283 0x135a00ac01509ad))) (q (q (w 0x110c26b4147894a 0x53e0ce84d68297 0x135a023c04709ad 0x149426b4151882e) (w 0x5260a484d682a7 0x135a0abc1ad09ad 0x2c275415b8536 0x58e0b4812e82bf)) (q (w 0x31e06382270a5a 0x163a0b4c46906a1 0xa056c3ab015a 0x71c176416d84c2) (w 0xc2f282770166 0x5e6101800282df 0xa0bec2050005 0x644001417f850e)))) (q (q (q (w 0x61e0cc80028303 0xa0c5c5610005 0x3a4001418d8a26 0x39e073800281d3) (w 0xa072c0e50005 0x384001419184de 0x37606e800281c3 0xa0c9c2710005)) (q (w 0x9cc001419784ea 0x66e13b80028333 0x7da0c4c16d0311 0x824001419d82da) (w 0xde01b8002833f 0xa04fc09f0005 0x81c00141a1841a 0x6ae13580028353))) (q (q (w 0xa0c7c18f0005 0x9b400141ad8512 0x6ce2a980028363 0xa058c0b10005) (w 0x15ec00141b58a7e 0x2ce0598002836f 0xa0c2c16d0309 0x2fc00140b98172)) (q (w 0x6ee2978002817f 0xa0e2c6250005 0x158c00141c78cb2 0x72e28380028393) (w 0xa0eac5b50005 0x193c00141d78c96 0x76e2ba800283b3 0xa064c0c90005)))))) (q (q (q (q (q (w 0x34400141dd8cfe 0x36e0b680da81a3 0xa0dcc1b90005 0x38c00141df8d36) (w 0x406080800281c7 0xa07bc0f70005 0x102c00141038206 0x78e2aa800283c3)) (q (w 0xa088c1110005 0xd6400141e58d5e 0x7ae202800283cf 0xa0f7c5c50005) (w 0x49400141218242 0x6be0d78002824b 0xa0f8c5a70005 0x11d400141f38a12))) (q (q (w 0x5e00b800283ef 0xa00fc01f0005 0xfc00141f987ca 0x7ee2e68002807f) (w 0xa0b9c1730005 0x5b42d84137826e 0x5060a0800283fb 0xa0ffc4230005)) (q (w 0x17dc0014015802a 0x51e0a380028403 0xa101c5e50005 0x11c001414f829e) (w 0x8161718002808f 0xa0a9c1530005 0xe400140f581ea 0xe09680028073)))) (q (q (q (w 0x21a096c16d0349 0x5b4030408782da 0x19e0b6806680c3 0x10b20b6c16d0421) (w 0x264035806d0c1e 0x181c0c884f2834b 0x2ae055812a840f 0xabc17680a107d5)) (q (w 0x82630784c48257 0x664105c279014d 0x83e0e68676841b 0x394280828509a9) (w 0xc8422d4211841a 0x7a404f818b05da 0x132a109c2110322 0x81c27584dd009a))) (q (q (w 0x84c0c681030156 0xf3410881910356 0x482026c18b013e 0x7ac0c9819b083a) (w 0x3f40324207879e 0x502032c28d01fe 0x5ac032831d076e 0x4a409781b50136)) (q (w 0x7c410180f10106 0x34201cc0390222 0x7ac1038039083a 0x1960268047079e) (w 0x66c13c805f0241 0x76409b405f8326 0x4bc04d80bd011a 0x17c0be81a10252))))) (q (q (q (q (w 0x196026804700ca 0x5bc068820f09b9 0x1342041c065009a 0x3f404b82cf018e) (w 0x106c15383c10842 0xe9c1908339060e 0xec27580b5036e 0x2340b5800d01b2)) (q (w 0x2f405c81d3021e 0x684094812f0136 0x194041805f02fa 0x4da01dc047009a) (w 0x31402d81e50072 0x1ad428780e501f6 0xe6023818b091a 0xf1421e868105d9))) (q (q (w 0x39407d812a808f 0x123435a850f09de 0xec0af84dd0072 0x4941e781528073) (w 0xee0c581e503c6 0x3400a807b0481 0x71c0c9828d038a 0x3a407380d1006a)) (q (w 0x62c06a81e70076 0x3040f4845a802b 0xbb41908521029e 0x15c201dc015013e) (w 0x24071827902b2 0x27c176803b068a 0x123c228403b802a 0x5401d819b03d2)))) (q (q (q (w 0x67c0ed861c8077 0x541e6803b009b 0x13bc07d80468077 0x13c424686b50a1e) (w 0x541e6804d0076 0x17b412540158072 0x2f40c8814f00f6 0xe601c801501ce)) (q (w 0xe40e6843109a9 0x2fa00ac01501ca 0x2cc05f40398a76 0x2fa01dc3cf0072) (w 0x140401f404781f2 0x16c0ef8136807f 0x1ad4287807f018a 0x540c5803b007e))) (q (q (w 0xa04033800e8077 0x61435480870142 0x19dc002856b034e 0x29c33485010c62) (w 0x137427784ed09e2 0x1da002c03b002a 0x13b416c849d021a 0x140af84f109de)) (q (w 0x11a002c0150076 0x54201dc015079e 0x75c11285190c86 0x343288081048a) (w 0x72c07a800701da 0x62c01d819f03c6 0xc5201dc005002a 0x15ac09680550566)))))))) (q (q (q (q (q (q (q (w 0x19a4014815f0c62 0x13bc27684f1091e 0x3da01fc0150076 0x304017800d0a62) (w 0x67c0ff81c906aa 0x5401d83cd007e 0x6b40974005800a 0x2ac097401582fe)) (q (w 0x1372017c037029e 0x14a4243403b886a 0x134c06783b2807f 0x53a023c4e109b6) (w 0x4bc0bc804d828a 0xdc00283d1019a 0x4ba02ac18b041a 0x41c066814f03ba))) (q (q (w 0x15435a850f01be 0x140c5803707a2 0x16e35a80a680ab 0x80c13c812f0006) (w 0x154002811f0222 0x4bc0d6803e8007 0x47c0cb820304f2 0xc002805502de)) (q (w 0x52400c80ae8007 0x6ac0c68103007f 0x13b202ac09f000a 0x18741a083c30be6) (w 0x13c4287817f005e 0x1540cc820d0d6a 0xc0bb818b013e 0x4bc0d6805a8007)))) (q (q (q (w 0x47c0cb820304f2 0x132001c0050006 0x62c1e8800301ce 0x14a4010402f800a) (w 0x4140a780dd0043 0xf4400180cb000a 0x122026c02f0316 0xbc02684eb0ade)) (q (w 0xbe0c580030196 0x37406f8107029d 0x1401786b50a1e 0x107c058402f8006) (w 0x1260a2855901de 0x56c02484c909d5 0x32c073814f0116 0x126002802f0006))) (q (q (w 0x10bc116824d0899 0x2c41c0835d0b16 0xfa41f8841f0212 0x51401f80ef025e) (w 0x6440d880370202 0x84002802f0006 0x1240c580030196 0x22c0ad84c8807f)) (q (w 0xc0d880cb0202 0xfc2758005005e 0xc06580490042 0x56c28740218316) (w 0x8435a81010116 0xc00281b1005e 0x1e4040837e8043 0xfe20f8090805f))))) (q (q (q (q (w 0x22c00cc6ad0032 0x39c07480d1001a 0x12600280210006 0x1ab404d80df00b9) (w 0x3b4075802f0ab6 0xe62017c03903be 0xbc27584ed0a52 0xc02480cb03be)) (q (w 0x7a4228402f8042 0x52c097817f0326 0xf0c017808b000e 0x47c00180490072) (w 0x2e2003c0050042 0x374023850504f2 0x1c0108003017a 0x19dc023402f8092))) (q (q (w 0x1ab402581148073 0x374070800d0116 0x12401781cd0072 0xc0658005000e) (w 0x37405e40078042 0x1c28786b501be 0x2e2003c0210006 0x64a017c0210416)) (q (w 0xd4097817d08fa 0x1408f802f039a 0x2f2003c021000e 0x14004808b0032) (w 0x1c0ef86b48013 0xe00180210012 0x7ec00682a30185 0x4bc0ab81f9002e)))) (q (q (q (w 0x7540d981ef0376 0x28c0cf810b006e 0x42c30f4007813e 0x1640e38173003a) (w 0x27c1e8856507c6 0xc051818b006e 0x3240914009800a 0x2404d8125006a)) (q (w 0x2600280030146 0x3400f803f0bd9 0x51c04f8007027e 0x28c004819f0366) (w 0x452001c0050006 0x66a002c11700c2 0x15c002400782ee 0x5e1fa80030013))) (q (q (w 0x112400cc2c502d1 0x93c282815d0aba 0x7cc00b812f087a 0x642254017879e) (w 0x6612785050892 0x4d41eb802d08d9 0x70c0158188803b 0x12240ce8429003a)) (q (w 0x1a40e785df08f6 0xfd408b811502c2 0x10f42ed801d80ae 0x5e001801709be) (w 0xf1423283db024d 0x69404e818302f6 0x7b408b86b3000a 0x1600180570276)))))) (q (q (q (q (q (w 0x12dc25085e1065d 0xd2416283ef0966 0x8d42ae84490856 0x27421e81330466) (w 0x9440b28448803f 0x7b40e081c30a6a 0x4540d2809d003e 0x10f427a811707da)) (q (w 0x16001800500ae 0x121c22982f906b5 0x7e03981fd042e 0x7c09e801307b9) (w 0x10a408b8115004a 0x138402b801f84b2 0x137c104860f087a 0xc00b80050043))) (q (q (w 0x261fa8008802f 0x7a402b80070d65 0x284001813b047a 0x13bc00b815f09ba) (w 0x5e0bb8202800f 0x10a016c1950005 0x45404c82350bc2 0x4e40de811707da)) (q (w 0x1a1c0fa402f8926 0xbc0e1804f0d12 0x178c2ef8473078e 0x1c10a8003005a) (w 0x24003801707ea 0x85400e40098006 0x137c003843d0006 0x8400280078012)))) (q (q (q (w 0x13ba002c003000e 0x1e26e80030d42 0xc277813b00c5 0x1c00284dd02be) (w 0x1e0018491000b 0x702004c43d0031 0x74400440178626 0xf4c0018117002e)) (q (w 0x1e0018057000e 0x1372004c5350385 0xb0c30b4007800e 0x604097401780ae) (w 0x92c0cd81bb029a 0x176c0184019848a 0x7e00f8426803b 0x177c23b81430011))) (q (q (w 0x994214400983a2 0x7a42ed843d0bbe 0x5c04980cb0032 0xfd41e98617070e) (w 0x119423b808e8033 0x860e885e30bbe 0x10a200cc0190005 0x67423681c307f2)) (q (w 0x2424480130022 0x10f427880098bbe 0x1a41e9822f0bb6 0x5c02b8617070e) (w 0x4e00380030032 0x4400bc1890385 0x177c010847b0002 0x22000c1cf00d2))))) (q (q (q (q (w 0x1bc22d400980ae 0x45c029808500e2 0x1b421540118226 0x176c000401980d6) (w 0xabc011400182c2 0x11c420c402180d2 0x116c197829d0696 0x177c2498489033a)) (q (w 0x5840e781d10bc6 0x8bc01080238bb6 0x185c1c3806900ae 0x4d423d80168043) (w 0x5e0b081cf0bbe 0x42ed80210ad6 0x15c30b838700d2 0x61fa8003045e))) (q (q (w 0x10a41b283d5088d 0x8c0e1819d08b6 0x177c06b802b0912 0x176c08a8161002e) (w 0x582008c0110032 0x1a402b84f50012 0x7a004c617070e 0x2421e8011078a)) (q (w 0x402b843d0bb6 0x1c11780030026 0x4cc0b485a88003 0x14cc3378383070a) (w 0x4741e98501007a 0x41c8815f09ba 0xbd41cb40078006 0xac425f85870622)))) (q (q (q (w 0x35c1b783830013 0x46419485cb01a6 0xc02b800709da 0x40af84dd0142) (w 0x1374028815e800f 0x1c00280cb0006 0xd3c1cb40058002 0xb041588009087e)) (q (w 0x1e19485cb06de 0x71c0c0818f0689 0x540f381990352 0x1ad424680e502ea) (w 0x7dc09740098016 0x1c27880930372 0x1ad424681750556 0xb7c19482db07a6))) (q (q (w 0x143c004815f09da 0x14000800300ae 0x127416a80ac800f 0x13bc35a80e500ae) (w 0x14000815f0016 0x13b2002c003000e 0x140af84ef0052 0x6ba000c001000e)) (q (w 0x185c08a80930196 0xc02b80010006 0x1e30b8002800b 0x185c26e809509a1) (w 0xbda004c48d0006 0x4625784bf0792 0x2624680050011 0x782009c3b90409))))))) (q (q (q (q (w 0x4c411e401585d2 0x4bc0f483f30c46 0x2dc1ba84330872 0xc0b881550126) (w 0x5e00083cb03e6 0x5c00cc5ff09d5 0x8da00bc4dd0006 0x744277813b02da)) (q (w 0x19dc14b8099039e 0x4001824f000e 0x1e002801709ba 0xb2c013801b018d) (w 0x155c10082a7001a 0x240728013002a 0xf2c28786b50236 0x4003800b0082))) (q (q (w 0xd0c044807c8027 0x240b384b90872 0x4c1dd80010796 0x2c08d80410a02) (w 0x57c050850f0002 0x19ba005c00709ba 0xc00586110a02 0x2e003815f09ba)) (q (w 0x2405280a90019 0x91403a8162801b 0x61c0c0800d0366 0x24000819f01ea) (w 0x1e00386b50016 0x137400180010089 0x13b400e800e8017 0x185c04e867709e2)))) (q (q (q (w 0x1c00580010006 0x1374001801906c6 0x18a42364005800a 0x1bc06d82dd004a) (w 0x4c409c86110346 0xe44127803b0cde 0x28435a80f309e2 0x57c26e80070006)) (q (w 0x1784008400b800a 0xb7c2e4846d01ae 0x15c33483670646 0xc278815f0002) (w 0x4ec00284ed000e 0x2c127866f0272 0x140af84dd0006 0x2ec019800c800f))) (q (w 0x4c40e681b303aa 0x400181c3037e 0x3d402b81770012 0x46c35a850f000e) (w 0x8003000a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2561602 : (runProg 5 (evenMask 217) (s2561602,get4 s2561602 0) p2561602).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  intro h31 h32 h39 h48 h55 h56 h59 h61 h62 h79 h95 h96 h112 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3972 u48 48) u79 79) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u120 := (R (R (R Z4137 u48 48) u56 56) u112 112)
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u124 := (R u128 (R u127 (R u120 Z3295 120) 127) 128)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u60 := (R (R (R Z4139 u48 48) u112 112) u124 124)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2561602 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1265,(R (R (R Z2726 u55 55) u61 61) u181 181),(R u1 Z8 1)⟩,⟨(R u65 Z450 65),(R u62 (R u32 Z1513 32) 62),Z3517,(R u65 Z450 65)⟩,⟨Z718,(R u98 Z1942 98),Z718,Z718⟩,⟨Z1038,Z2223,Z1038,Z1038⟩⟩,⟨⟨Z172,(R u82 Z1319 82),(R u120 (R Z2908 u119 119) 120),Z172⟩,⟨(R u15 Z531 15),(R u98 Z1735 98),Z3697,(R u15 Z531 15)⟩,⟨(R u32 (R u15 Z785 15) 32),Z2064,(R u32 (R u15 Z785 15) 32),(R u32 (R u15 Z785 15) 32)⟩,⟨(R u18 Z1077 18),(R (R Z2323 u111 111) u125 125),(R u18 Z1077 18),(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1388 u95 95),(R u62 (R u60 Z2978 60) 62),(R u65 Z239 65)⟩,⟨Z612,(R u34 Z1801 34),Z3866,Z612⟩,⟨(R Z940 u17 17),Z2109,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R Z2381 u112 112) u126 126),(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z401,Z1447,Z3323,Z401⟩,⟨Z652,(R Z1877 u33 33),Z4045,Z652⟩,⟨(R u18 Z972 18),Z2166,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u120 Z1215 120),(R (R Z2641 u119 119) u123 123),(R u120 Z1215 120),(R u120 Z1215 120)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1274,(R (R Z2750 u119 119) u125 125),(R u65 Z25 65)⟩,⟨Z488,Z1534,Z3553,Z488⟩,⟨Z723,(R u98 Z1949 98),Z723,Z723⟩,⟨(R Z1048 u17 17),Z2253,(R Z1048 u17 17),(R Z1048 u17 17)⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1329 82),(R (R (R Z2934 u59 59) u61 61) u185 185),(R u1 Z205 1)⟩,⟨Z546,Z1746,Z3756,Z546⟩,⟨(R u82 Z906 82),Z2076,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u18 Z1089 18),(R Z2327 u125 125),(R u18 Z1089 18),(R u18 Z1089 18)⟩⟩,⟨⟨Z288,(R (R Z1392 u95 95) u123 123),(R (R (R u60 (R Z3093 u59 59) 60) u64 64) u188 188),Z288⟩,⟨Z617,(R u98 Z1827 98),Z3901,Z617⟩,⟨Z950,(R u34 Z2119 34),Z950,Z950⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R (R Z2512 u17 17) u33 33) u50 50),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z417 1),(R (R (R Z1471 u31 31) u61 61) u157 157),Z3328,(R u1 Z417 1)⟩,⟨Z664,Z1898,Z4060,Z664⟩,⟨(R u82 Z998 82),(R (R (R Z2191 u47 47) u59 59) u171 171),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1235,Z2647,Z1235,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1285 u81 81),(R u62 Z2762 62),(R u1 Z102 1)⟩,⟨(R Z510 u66 66),(R u32 Z1620 32),Z3632,(R Z510 u66 66)⟩,⟨(R u15 Z735 15),(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1058,Z2276,Z1058,Z1058⟩⟩,⟨⟨(R u65 Z225 65),Z1344,Z2958,(R u65 Z225 65)⟩,⟨Z558,(R u39 Z1764 39),Z3774,Z558⟩,⟨Z917,(R Z2088 u33 33),Z917,Z917⟩,⟨(R u82 Z1113 82),(R u62 Z2337 62),(R u82 Z1113 82),(R u82 Z1113 82)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R u60 Z1403 60),(R (R (R u62 (R Z3198 u61 61) 62) u64 64) u190 190),(R u39 (R u15 Z315 15) 39)⟩,⟨(R u15 Z630 15),(R u98 Z1839 98),(R (R Z3931 u48 48) u112 112),(R u15 Z630 15)⟩,⟨Z961,(R u98 Z2145 98),Z961,Z961⟩,⟨(R u32 Z1187 32),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u32 Z1187 32),(R u32 Z1187 32)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z1495 u95 95) u125 125),Z3489,(R u1 Z424 1)⟩,⟨(R Z670 u79 79),(R u34 Z1906 34),(R (R Z4136 u48 48) u112 112),(R Z670 u79 79)⟩,⟨(R u82 Z1010 82),Z2198,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z1247,(R u120 Z2679 120),Z1247,Z1247⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u18 Z1297 18),Z2789,(R u65 Z127 65)⟩,⟨(R u15 Z524 15),(R (R (R u32 (R Z1630 u31 31) 32) u64 64) u160 160),Z3665,(R u15 Z524 15)⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R (R Z2037 u48 48) u56 56),(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨Z1069,(R (R (R Z2299 u47 47) u61 61) u173 173),Z1069,Z1069⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R Z2964 u123 123) u125 125),(R u65 Z232 65)⟩,⟨Z593,Z1782,Z3800,Z593⟩,⟨Z934,Z2096,Z934,Z934⟩,⟨Z1126,Z2364,Z1126,Z1126⟩⟩,⟨⟨Z329,Z1423,Z3317,Z329⟩,⟨(R u15 Z634 15),(R u39 Z1866 39),Z4034,(R u15 Z634 15)⟩,⟨(R Z966 u81 81),(R u98 Z2154 98),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R Z1205 u56 56),(R (R (R Z2615 u55 55) u59 59) u179 179),(R Z1205 u56 56),(R Z1205 u56 56)⟩⟩,⟨⟨(R u65 Z443 65),Z1500,Z3496,(R u65 Z443 65)⟩,⟨Z705,(R u34 Z1922 34),Z705,Z705⟩,⟨Z1025,(R (R Z2219 u111 111) u123 123),Z1025,Z1025⟩,⟨(R Z1259 u17 17),Z2719,(R Z1259 u17 17),(R Z1259 u17 17)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1267,(R (R Z2747 u119 119) u125 125),(R u1 Z9 1)⟩,⟨(R u65 Z452 65),(R u62 (R u32 Z1515 32) 62),Z3521,(R u65 Z452 65)⟩,⟨Z719,(R u98 Z1943 98),Z719,Z719⟩,⟨Z1039,(R u60 Z2226 60),Z1039,Z1039⟩⟩,⟨⟨Z175,(R u82 Z1323 82),Z2912,Z175⟩,⟨Z536,(R u98 Z1736 98),Z3704,Z536⟩,⟨Z814,Z2065,Z814,Z814⟩,⟨(R u18 Z1081 18),(R Z2324 u111 111),(R u18 Z1081 18),(R u18 Z1081 18)⟩⟩,⟨⟨Z244,(R (R Z1389 u95 95) u123 123),Z3001,Z244⟩,⟨Z613,(R u34 Z1811 34),Z3868,Z613⟩,⟨(R Z941 u17 17),(R Z2112 u97 97),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),Z2488,(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z403,Z1455,Z3324,Z403⟩,⟨Z653,Z1886,Z4055,Z653⟩,⟨(R u18 Z981 18),Z2170,(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R u120 Z1218 120),(R (R Z2642 u119 119) u123 123),(R u120 Z1218 120),(R u120 Z1218 120)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1277,(R (R Z2752 u119 119) u125 125),(R u65 Z28 65)⟩,⟨Z489,(R (R Z1548 u96 96) u126 126),Z3559,Z489⟩,⟨(R u15 Z725 15),Z1955,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1051,Z2258,Z1051,Z1051⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1332 82),(R (R (R Z2935 u59 59) u61 61) u185 185),(R u1 Z211 1)⟩,⟨Z547,(R u39 Z1751 39),Z3765,Z547⟩,⟨(R u82 Z907 82),Z2077,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u18 Z1094 18),(R (R Z2328 u111 111) u125 125),(R u18 Z1094 18),(R u18 Z1094 18)⟩⟩,⟨⟨Z300,(R (R Z1393 u95 95) u123 123),(R (R (R u60 (R Z3094 u59 59) 60) u64 64) u188 188),Z300⟩,⟨Z618,(R u98 Z1828 98),(R (R Z3909 u48 48) u112 112),Z618⟩,⟨Z951,(R u34 Z2122 34),Z951,Z951⟩,⟨(R (R Z1181 u95 95) u119 119),Z2525,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z420 1),Z1478,Z3424,(R u1 Z420 1)⟩,⟨(R Z666 u79 79),(R (R Z1900 u97 97) u103 103),(R (R Z4115 u48 48) u112 112),(R Z666 u79 79)⟩,⟨(R u82 Z999 82),(R (R (R Z2193 u47 47) u59 59) u171 171),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1236,(R u60 Z2655 60),Z1236,Z1236⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1286 u81 81),(R (R Z2776 u50 50) u56 56),(R u1 Z103 1)⟩,⟨Z512,(R u32 Z1623 32),Z3633,Z512⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143)⟩,⟨Z1063,Z2281,Z1063,Z1063⟩⟩,⟨⟨(R u65 Z226 65),Z1349,(R (R Z2959 u123 123) u125 125),(R u65 Z226 65)⟩,⟨(R Z559 u79 79),(R u39 Z1765 39),Z3793,(R Z559 u79 79)⟩,⟨Z922,(R Z2089 u33 33),Z922,Z922⟩,⟨(R u82 Z1115 82),(R u62 Z2339 62),(R u82 Z1115 82),(R u82 Z1115 82)⟩⟩,⟨⟨(R u15 Z317 15),(R u60 (R u32 Z1407 32) 60),(R (R (R u62 (R Z3199 u61 61) 62) u64 64) u190 190),(R u15 Z317 15)⟩,⟨(R u15 Z631 15),Z1850,Z3944,(R u15 Z631 15)⟩,⟨Z962,(R u98 Z2148 98),Z962,Z962⟩,⟨(R u32 Z1190 32),Z2594,(R u32 Z1190 32),(R u32 Z1190 32)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z1496 u95 95) u125 125),Z3491,(R u1 Z426 1)⟩,⟨Z671,(R u34 Z1910 34),(R (R Z4138 u48 48) u112 112),Z671⟩,⟨(R u82 Z1011 82),Z2205,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1248,(R u120 Z2680 120),Z1248,Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u18 Z1299 18),(R (R Z2804 u114 114) u126 126),(R u65 Z128 65)⟩,⟨(R u15 Z525 15),(R (R (R u32 (R Z1631 u31 31) 32) u64 64) u160 160),Z3670,(R u15 Z525 15)⟩,⟨Z777,(R u120 Z2053 120),Z777,Z777⟩,⟨(R Z1070 u81 81),(R (R (R Z2300 u47 47) u61 61) u173 173),(R Z1070 u81 81),(R Z1070 u81 81)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z1366 u31 31) u59 59) u155 155),Z2965,(R u65 Z233 65)⟩,⟨Z599,Z1792,Z3813,Z599⟩,⟨Z935,Z2102,Z935,Z935⟩,⟨Z1129,(R (R Z2376 u112 112) u126 126),Z1129,Z1129⟩⟩,⟨⟨Z332,Z1428,Z3318,Z332⟩,⟨Z643,(R u39 Z1867 39),Z4040,Z643⟩,⟨(R Z967 u81 81),(R u98 Z2157 98),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z1211,(R (R (R Z2616 u55 55) u59 59) u179 179),Z1211,Z1211⟩⟩,⟨⟨(R u65 Z446 65),(R u62 (R u32 Z1504 32) 62),Z3498,(R u65 Z446 65)⟩,⟨Z707,(R u98 Z1932 98),Z707,Z707⟩,⟨Z1027,(R Z2220 u123 123),Z1027,Z1027⟩,⟨(R Z1260 u17 17),(R (R (R Z2721 u55 55) u61 61) u181 181),(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1268,(R (R Z2748 u119 119) u125 125),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z455,(R u62 (R u32 Z1516 32) 62),Z3524,Z455⟩,⟨Z720,(R u98 Z1944 98),Z720,Z720⟩,⟨(R Z1044 u17 17),(R u60 Z2231 60),(R Z1044 u17 17),(R Z1044 u17 17)⟩⟩,⟨⟨Z184,(R u82 Z1325 82),Z2922,Z184⟩,⟨Z541,(R u98 Z1739 98),Z3706,Z541⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),Z2067,(R (R (R Z828 u79 79) u96 96) u112 112),(R (R (R Z828 u79 79) u96 96) u112 112)⟩,⟨(R u18 Z1083 18),(R (R Z2325 u111 111) u125 125),(R u18 Z1083 18),(R u18 Z1083 18)⟩⟩,⟨⟨Z275,(R (R Z1390 u95 95) u123 123),(R (R (R Z3017 u114 114) u124 124) u126 126),Z275⟩,⟨Z614,(R u34 Z1813 34),Z3895,Z614⟩,⟨Z948,(R Z2114 u97 97),Z948,Z948⟩,⟨(R (R Z1177 u95 95) u119 119),Z2499,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z405,(R (R (R Z1469 u31 31) u61 61) u157 157),Z3325,Z405⟩,⟨Z654,Z1887,(R (R Z4056 u48 48) u112 112),Z654⟩,⟨(R u18 Z983 18),Z2174,(R u18 Z983 18),(R u18 Z983 18)⟩,⟨(R u120 Z1224 120),(R (R Z2645 u119 119) u123 123),(R u120 Z1224 120),(R u120 Z1224 120)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1280,Z2753,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z497,(R (R Z1552 u96 96) u126 126),Z3560,Z497⟩,⟨(R u15 Z726 15),(R u39 Z1971 39),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1053,(R (R Z2270 u112 112) u124 124),Z1053,Z1053⟩⟩,⟨⟨(R u1 Z212 1),Z1337,(R (R (R Z2938 u59 59) u61 61) u185 185),(R u1 Z212 1)⟩,⟨Z548,Z1754,Z3769,Z548⟩,⟨(R u82 Z910 82),Z2080,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u82 Z1103 82),Z2329,(R u82 Z1103 82),(R u82 Z1103 82)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1394,(R (R (R u60 (R Z3096 u59 59) 60) u64 64) u188 188),(R u39 (R u15 Z309 15) 39)⟩,⟨(R u15 Z621 15),(R u98 Z1829 98),Z3918,(R u15 Z621 15)⟩,⟨Z952,(R u34 Z2125 34),Z952,Z952⟩,⟨Z1182,(R (R (R Z2537 u81 81) u97 97) u114 114),Z1182,Z1182⟩⟩,⟨⟨(R u1 Z421 1),Z1481,Z3445,(R u1 Z421 1)⟩,⟨(R Z667 u79 79),(R (R Z1901 u97 97) u103 103),(R (R Z4124 u48 48) u112 112),(R Z667 u79 79)⟩,⟨(R u82 Z1000 82),(R (R (R Z2195 u47 47) u59 59) u171 171),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1239,(R u60 Z2656 60),Z1239,Z1239⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1288,(R u120 Z2782 120),(R u65 Z125 65)⟩,⟨(R u15 Z518 15),(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),Z3635,(R u15 Z518 15)⟩,⟨(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143)⟩,⟨Z1064,Z2283,Z1064,Z1064⟩⟩,⟨⟨(R u65 Z227 65),Z1355,(R (R Z2960 u123 123) u125 125),(R u65 Z227 65)⟩,⟨(R Z564 u79 79),Z1780,Z3794,(R Z564 u79 79)⟩,⟨Z924,Z2093,Z924,Z924⟩,⟨(R u82 Z1119 82),(R Z2351 u48 48),(R u82 Z1119 82),(R u82 Z1119 82)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R u60 (R u32 Z1412 32) 60),(R (R (R u62 (R Z3200 u61 61) 62) u64 64) u190 190),(R u39 (R u15 Z318 15) 39)⟩,⟨(R u15 Z632 15),Z1852,(R (R Z3952 u48 48) u112 112),(R u15 Z632 15)⟩,⟨Z963,(R u98 Z2151 98),Z963,Z963⟩,⟨(R u32 Z1196 32),Z2598,(R u32 Z1196 32),(R u32 Z1196 32)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z1497 u95 95) u125 125),Z3493,(R u65 Z437 65)⟩,⟨Z700,(R u34 Z1916 34),Z4153,Z700⟩,⟨Z1021,Z2211,Z1021,Z1021⟩,⟨Z1251,Z2700,Z1251,Z1251⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u18 Z1303 18),(R u128 (R u120 Z2900 120) 128),(R u65 Z129 65)⟩,⟨(R u15 Z529 15),(R u34 Z1723 34),Z3690,(R u15 Z529 15)⟩,⟨(R u32 (R u15 Z780 15) 32),(R u120 Z2056 120),(R u32 (R u15 Z780 15) 32),(R u32 (R u15 Z780 15) 32)⟩,⟨(R Z1072 u81 81),(R (R (R Z2302 u47 47) u61 61) u173 173),(R Z1072 u81 81),(R Z1072 u81 81)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z1367 u31 31) u59 59) u155 155),(R u62 (R u60 Z2966 60) 62),(R u65 Z237 65)⟩,⟨Z600,(R (R Z1794 u97 97) u103 103),Z3823,Z600⟩,⟨Z936,Z2103,Z936,Z936⟩,⟨Z1135,(R (R Z2378 u112 112) u126 126),Z1135,Z1135⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R Z1442 u96 96) u124 124),Z3319,(R (R Z348 u79 79) u103 103)⟩,⟨Z650,(R u39 Z1868 39),(R (R Z4041 u48 48) u112 112),Z650⟩,⟨Z970,(R u98 Z2158 98),Z970,Z970⟩,⟨(R u120 Z1212 120),(R (R (R Z2620 u55 55) u59 59) u179 179),(R u120 Z1212 120),(R u120 Z1212 120)⟩⟩,⟨⟨(R u65 Z447 65),(R u62 Z1509 62),Z3500,(R u65 Z447 65)⟩,⟨Z713,(R u98 Z1936 98),Z713,Z713⟩,⟨Z1032,(R (R Z2221 u111 111) u123 123),Z1032,Z1032⟩,⟨Z1262,(R (R (R Z2722 u55 55) u61 61) u181 181),Z1262,Z1262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1273,(R Z2749 u119 119),(R u65 Z24 65)⟩,⟨Z486,Z1532,Z3546,Z486⟩,⟨Z721,(R u98 Z1948 98),Z721,Z721⟩,⟨(R Z1046 u17 17),(R u60 Z2233 60),(R Z1046 u17 17),(R Z1046 u17 17)⟩⟩,⟨⟨Z185,(R u82 Z1328 82),(R (R (R Z2933 u59 59) u61 61) u185 185),Z185⟩,⟨Z542,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3745,Z542⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2070,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u18 Z1087 18),(R (R Z2326 u111 111) u125 125),(R u18 Z1087 18),(R u18 Z1087 18)⟩⟩,⟨⟨Z287,(R Z1391 u123 123),(R (R (R u60 (R Z3092 u59 59) 60) u64 64) u188 188),Z287⟩,⟨Z616,(R u98 Z1826 98),Z3896,Z616⟩,⟨Z949,(R Z2115 u97 97),Z949,Z949⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R (R Z2511 u17 17) u33 33) u50 50),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z406,(R (R (R Z1470 u31 31) u61 61) u157 157),Z3327,Z406⟩,⟨Z663,Z1888,Z4059,Z663⟩,⟨(R u82 Z997 82),Z2185,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u120 Z1227 120),(R (R Z2646 u119 119) u123 123),(R u120 Z1227 120),(R u120 Z1227 120)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1282 u81 81),(R u62 Z2761 62),(R u1 Z99 1)⟩,⟨Z498,(R u32 Z1618 32),Z3613,Z498⟩,⟨(R u15 Z729 15),(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1057,(R (R Z2275 u112 112) u124 124),Z1057,Z1057⟩⟩,⟨⟨(R u1 Z213 1),Z1341,Z2946,(R u1 Z213 1)⟩,⟨Z554,(R u39 Z1763 39),Z3773,Z554⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z2086 u33 33),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1107 82),(R u62 Z2335 62),(R u82 Z1107 82),(R u82 Z1107 82)⟩⟩,⟨⟨(R u15 Z314 15),(R u60 (R u32 Z1401 32) 60),(R u62 Z3194 62),(R u15 Z314 15)⟩,⟨(R u15 Z622 15),(R u98 Z1836 98),Z3923,(R u15 Z622 15)⟩,⟨Z960,(R u34 Z2128 34),Z960,Z960⟩,⟨(R u32 Z1184 32),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u32 Z1184 32),(R u32 Z1184 32)⟩⟩,⟨⟨(R u1 Z423 1),Z1490,Z3488,(R u1 Z423 1)⟩,⟨(R Z668 u79 79),(R (R Z1904 u97 97) u103 103),(R (R Z4135 u48 48) u112 112),(R Z668 u79 79)⟩,⟨(R u82 Z1007 82),(R (R (R Z2196 u47 47) u59 59) u171 171),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1242,(R (R Z2670 u50 50) u56 56),Z1242,Z1242⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u18 Z1293 18),(R u120 Z2783 120),(R u65 Z126 65)⟩,⟨(R u15 Z519 15),(R (R (R u32 (R Z1629 u31 31) 32) u64 64) u160 160),Z3641,(R u15 Z519 15)⟩,⟨(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),Z2011,(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143)⟩,⟨Z1065,(R (R (R Z2297 u47 47) u61 61) u173 173),Z1065,Z1065⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R Z2961 u123 123) u125 125),(R u65 Z231 65)⟩,⟨Z565,Z1781,Z3799,Z565⟩,⟨Z926,Z2094,Z926,Z926⟩,⟨(R u82 Z1120 82),Z2362,(R u82 Z1120 82),(R u82 Z1120 82)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R u60 (R u32 Z1413 32) 60),(R (R (R u62 (R Z3201 u61 61) 62) u64 64) u190 190),(R u39 (R u15 Z320 15) 39)⟩,⟨(R u15 Z633 15),(R u39 Z1854 39),(R (R Z4025 u48 48) u112 112),(R u15 Z633 15)⟩,⟨(R Z964 u81 81),(R u98 Z2152 98),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u32 Z1199 32),Z2610,(R u32 Z1199 32),(R u32 Z1199 32)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z1499 u95 95) u125 125),Z3495,(R u65 Z440 65)⟩,⟨Z701,(R u34 Z1917 34),Z701,Z701⟩,⟨Z1023,(R (R Z2217 u111 111) u123 123),Z1023,Z1023⟩,⟨(R Z1256 u17 17),Z2710,(R Z1256 u17 17),(R Z1256 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u82 Z1316 82),(R u128 (R u120 Z2903 120) 128),(R u65 Z130 65)⟩,⟨(R u15 Z530 15),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3696,(R u15 Z530 15)⟩,⟨(R u32 (R u15 Z783 15) 32),(R (R Z2059 u103 103) u112 112),(R u32 (R u15 Z783 15) 32),(R u32 (R u15 Z783 15) 32)⟩,⟨(R Z1074 u81 81),Z2307,(R Z1074 u81 81),(R Z1074 u81 81)⟩⟩,⟨⟨(R u65 Z238 65),Z1370,(R u62 Z2971 62),(R u65 Z238 65)⟩,⟨Z606,(R (R Z1795 u97 97) u103 103),Z3854,Z606⟩,⟨Z937,Z2106,Z937,Z937⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R Z2379 u112 112) u126 126),(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z400,(R (R Z1446 u96 96) u124 124),Z3321,Z400⟩,⟨Z651,Z1872,Z4044,Z651⟩,⟨(R u18 Z971 18),(R u98 Z2160 98),(R u18 Z971 18),(R u18 Z971 18)⟩,⟨Z1214,Z2636,Z1214,Z1214⟩⟩,⟨⟨(R u65 Z449 65),(R u62 Z1510 62),Z3505,(R u65 Z449 65)⟩,⟨Z717,(R u98 Z1937 98),Z717,Z717⟩,⟨Z1037,(R (R Z2222 u111 111) u123 123),Z1037,Z1037⟩,⟨Z1264,(R (R (R Z2724 u55 55) u61 61) u181 181),Z1264,Z1264⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2561602 ok2561602)
