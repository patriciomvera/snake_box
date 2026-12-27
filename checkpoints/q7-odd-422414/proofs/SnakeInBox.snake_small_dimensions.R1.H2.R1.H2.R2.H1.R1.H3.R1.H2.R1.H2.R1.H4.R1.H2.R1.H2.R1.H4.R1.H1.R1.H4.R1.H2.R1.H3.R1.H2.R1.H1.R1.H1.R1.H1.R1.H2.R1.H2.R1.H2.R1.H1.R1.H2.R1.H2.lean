import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2522281 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 128657491050586) (lf 155659) (lf 155659)) (lf 35737416622121) (lf 16443416787) (lf 3359023)) (node (lf 11745222791) (lf 1414163272302936090) (lf 123709890978005) (lf 3424615)) (node (lf 120409073868947) (lf 56630151028807) (lf 132506789159081) (lf 12482723864)) (node (lf 3288670247) (lf 12322785372643846045710) (lf 8389566579) (lf 15369355310))) (node (node (node (lf 9597689991) (lf 16108003440) (lf 9597689991) (lf 9597689991)) (lf 106114751783057) (lf 118761350283414) (lf 3473723)) (node (lf 1204243) (lf 33539064438813) (lf 9298154428528259072156) (lf 3482023)) (node (lf 8117414155484147122316) (lf 14027399367) (lf 68727060930667) (lf 102265050841116)) (node (lf 32438747488267) (lf 44535523123217) (lf 25233784920) (lf 16107044918))) (node (node (lf 5033287691) (lf 32439284424723) (lf 51133398278219) (lf 3293509)) (node (lf 117108525670547) (lf 139100906021021) (lf 15101305041) (lf 3375485)) (node (lf 352291) (lf 50033081278475) (lf 139104396091597) (lf 1335350)) (node (lf 3288703019) (lf 114912858284177) (lf 3195139) (lf 113262583201856))) (node (node (lf 43431850270731) (lf 16443187381) (lf 120410617757850) (lf 3359067)) (node (lf 32437539397643) (lf 12953559217) (lf 2007269) (lf 102264245534736)) (node (lf 1876149) (lf 6241755211) (lf 13577312604388730732592) (lf 15704342563)) (node (lf 26941189316623) (lf 63228026183699) (lf 3490065) (lf 16107044931)))) (node (node (node (node (lf 1335431) (lf 15033213024) (lf 1335431) (lf 1335431)) (lf 62125695688721) (lf 16443482325) (lf 3522863)) (node (lf 7600842263877932630150) (lf 102816351084699) (lf 139103053766869) (lf 3391851)) (node (lf 51131384569883) (lf 13893181639) (lf 59930565173291) (lf 15033171992)) (node (lf 10920940892388331929608) (lf 114912858300615) (lf 68727329415221) (lf 11677876270))) (node (node (node (lf 13355835527) (lf 16913309820) (lf 13355835527) (lf 13355835527)) (lf 132503030833297) (lf 5973385241) (lf 3350935)) (node (lf 3422773267) (lf 35738221912093) (lf 6376087631) (lf 3391859)) (node (lf 10335993998) (lf 14564335817) (lf 68726792478765) (lf 119857237147676)) (node (lf 102816082665643) (lf 62128917192781) (lf 1711436585663037500) (lf 12482797626))) (node (node (lf 11476770955) (lf 102266662445218) (lf 12765570287955624935450) (lf 3260743)) (node (lf 30238247673875) (lf 7084401006900703232156) (lf 63229100089443) (lf 3359103)) (node (lf 1400995) (lf 120410416455883) (lf 8855504637150434525356) (lf 12886237248)) (node (lf 7315267629) (lf 132506252353741) (lf 3326211) (lf 15369502784))) (node (node (lf 43433863536651) (lf 170427993702438) (lf 68725987057755) (lf 3211615)) (node (lf 50031738707979) (lf 614467) (lf 1612345848116297798) (lf 123154966773776)) (node (lf 56628003282983) (lf 7315628109) (lf 132506990739632) (lf 933923)) (node (lf 1360112928808026126) (lf 14295916691) (lf 3490073) (lf 123159127523406)))) (node (node (node (node (lf 89070240874630) (lf 131956428636256) (lf 89070240874630) (lf 89070240874630)) (lf 62126769446953) (lf 1777875) (lf 3408183)) (node (lf 10035389073414974177288) (lf 846779546229620890) (lf 139103322218709) (lf 3178861)) (node (lf 10478164998020038606868) (lf 113263121064070) (lf 1630362445917274154) (lf 15704342552)) (node (lf 11879653513) (lf 114363102478534) (lf 139104664330421) (lf 548918))) (node (node (node (lf 7305658333200028598407) (lf 16912449638) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7084346957107568115856) (lf 5973286937) (lf 3473729)) (node (lf 12013723795) (lf 95509714816837451367415836) (lf 53332690051153) (lf 3252619)) (node (lf 1581201) (lf 14564270217) (lf 110016382146554406048989228) (lf 10469818396)) (node (lf 129205167055019) (lf 53331750363153) (lf 139104127525053) (lf 12483076154))) (node (node (lf 11476885643) (lf 7852171315) (lf 121510733439131) (lf 3359055)) (node (lf 1237127) (lf 9298023808193998979228) (lf 1876069) (lf 3473791)) (node (lf 1384611) (lf 120410416439435) (lf 62129722695761) (lf 14631067738)) (node (lf 11879686315) (lf 132506252353681) (lf 3482023) (lf 12885835840))) (node (node (lf 9731956871) (lf 12886417588) (lf 68725718605853) (lf 3473761)) (node (lf 14698127515) (lf 1679561) (lf 1908841) (lf 131951059927056)) (node (lf 56628003266567) (lf 14832771277) (lf 64329148555315) (lf 11677384750)) (node (lf 96218744414351) (lf 1744981) (lf 3195173) (lf 128656685744206)))) (node (node (node (node (lf 4764852231) (lf 1876070) (lf 4764852231) (lf 4764852231)) (lf 106114751783085) (lf 1728711) (lf 3522871)) (node (lf 11879456911) (lf 35738222026797) (lf 139103322218653) (lf 3285391)) (node (lf 14832345243) (lf 5973352521) (lf 129758144512170) (lf 10469269532)) (node (lf 8560118009301034123400) (lf 113813011087502) (lf 7852597337) (lf 827446))) (node (node (node (lf 110510650499207) (lf 16107061360) (lf 110510650499207) (lf 110510650499207)) (lf 32439284441139) (lf 1794139) (lf 3178821)) (node (lf 14161436819) (lf 139101174472891) (lf 1585320401457348688) (lf 3449251)) (node (lf 15101075613) (lf 58829174317131) (lf 132507057873101) (lf 138548935098396)) (node (lf 8633859947400709554314) (lf 132505178595533) (lf 139104060407996) (lf 131953878499386))) (node (node (lf 24740957921293) (lf 12416622771) (lf 990912328639266970) (lf 3490127)) (node (lf 1261056275853262856) (lf 175926223011888) (lf 958565) (lf 85771570872336)) (node (lf 1482921) (lf 1053955576194228362) (lf 1657386792527921232) (lf 1335397)) (node (lf 15906250925) (lf 8855446076609772716176) (lf 3391755) (lf 15033172035))) (node (node (lf 113811198713999) (lf 33539064487979) (lf 53332555702301) (lf 3309923)) (node (lf 14698111123) (lf 1876173) (lf 7047274537) (lf 286744)) (node (lf 95668787273890) (lf 44535523139655) (lf 1666395641519816754) (lf 113261375242286)) (node (lf 96218677297294) (lf 6241853525) (lf 3162407) (lf 123159932829786))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 131956025983066) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 26941189333009) (lf 14295916693) (lf 3408175)) (node (lf 13892706439) (lf 1414162721943142426) (lf 123709890977997) (lf 3457383)) (node (lf 8043618171440365453450) (lf 56630151012359) (lf 131957033566376) (lf 12885426200)) (node (lf 7046766631) (lf 12322848423588720623630) (lf 7852679253) (lf 11677777966))) (node (node (node (lf 11208302727) (lf 933989) (lf 11208302727) (lf 11208302727)) (lf 132504104607919) (lf 1777753) (lf 3506491)) (node (lf 1812127763) (lf 68723570860061) (lf 9298167940976408625308) (lf 3506545)) (node (lf 1269911) (lf 14564270279) (lf 62129722712141) (lf 105563585773596)) (node (lf 58827831894059) (lf 62128917192783) (lf 2072701) (lf 933942))) (node (node (lf 5033385995) (lf 63225878470707) (lf 52232909905995) (lf 3342661)) (node (lf 116560313360530) (lf 139101174472885) (lf 15101272273) (lf 3391869)) (node (lf 417827) (lf 58829174300683) (lf 139104396091565) (lf 12482723875)) (node (lf 4094009387) (lf 132506252353743) (lf 3219847) (lf 119859653066816))) (node (node (lf 25839664226311) (lf 12685058197) (lf 1810525) (lf 3391835)) (node (lf 50029725442059) (lf 12953526449) (lf 57731273482311) (lf 105562780467216)) (node (lf 1026919682631073954) (lf 7315497035) (lf 132507057856689) (lf 15704809578)) (node (lf 1360113478899417126) (lf 12470404363979179180050) (lf 3277079) (lf 933955)))) (node (node (node (node (lf 1204363) (lf 15369764960) (lf 1204363) (lf 1204363)) (lf 35737416605713) (lf 14832803989) (lf 3211569)) (node (lf 26939175854093) (lf 103366643826858) (lf 139103053766861) (lf 3441003)) (node (lf 51131384569877) (lf 113812943986823) (lf 59930564976683) (lf 827416)) (node (lf 11879653543) (lf 114912858300559) (lf 8389566549) (lf 138550143057966))) (node (node (node (lf 11208417415) (lf 15704342630) (lf 11208417415) (lf 11208417415)) (lf 132504104607913) (lf 6510288969) (lf 3375425)) (node (lf 5570453523) (lf 68723839311917) (lf 1576312652513886286) (lf 3424627)) (node (lf 1286289) (lf 15638077641) (lf 68727060930637) (lf 123155772080156)) (node (lf 129204361732267) (lf 53331750395921) (lf 1711436585662906428) (lf 113262180548666))) (node (node (lf 10403045515) (lf 98968060313746) (lf 12765561280206010400794) (lf 3342663)) (node (lf 30238247673863) (lf 9298023808194401697948) (lf 106993846205060452603936802) (lf 3383707)) (node (lf 1466531) (lf 129206509478091) (lf 9298226494919463764140) (lf 13825064995)) (node (lf 7315365933) (lf 123709085556881) (lf 3350935) (lf 12885737536))) (node (node (lf 43433863536647) (lf 170427993702422) (lf 53332555816989) (lf 3318163)) (node (lf 10537361555) (lf 680003) (lf 1612345848116297766) (lf 15369109520)) (node (lf 56628540153895) (lf 14027432139) (lf 132506990543024) (lf 1335410)) (node (lf 97318524510375) (lf 120410819158163) (lf 3375389) (lf 13825253454)))) (node (node (node (node (lf 1105927) (lf 15033319520) (lf 1105927) (lf 1105927)) (lf 62125695639569) (lf 1777863) (lf 3424567)) (node (lf 10035389090457605750796) (lf 102816283967642) (lf 123709890928797) (lf 3244397)) (node (lf 10478164998020038606860) (lf 1646665) (lf 1630361895557480490) (lf 16107044888)) (node (lf 15637815465) (lf 936862535504150670) (lf 138554908639412) (lf 13825065014))) (node (node (node (lf 13745036271623) (lf 131957099724906) (lf 13745036271623) (lf 13745036271623)) (lf 8855234388183685070992) (lf 15101272277) (lf 3506497)) (node (lf 14161207443) (lf 106115557187765) (lf 53332555800657) (lf 3375481)) (node (lf 1843345) (lf 8560262142083443769480) (lf 110016824868412175078228012) (lf 128653330300956)) (node (lf 129204361715851) (lf 62127843385361) (lf 139104597410012) (lf 15369453626))) (node (node (lf 13624369291) (lf 7852236853) (lf 121510733373595) (lf 3408207)) (node (lf 13745439023113) (lf 1581121) (lf 827491) (lf 3506559)) (node (lf 1417379) (lf 129206509461643) (lf 62129722695729) (lf 15033172003)) (node (lf 12684992683) (lf 8265082710607389065360) (lf 3514795) (lf 138551351017536))) (node (node (lf 113809185431687) (lf 12416614568) (lf 68725987057749) (lf 3490145)) (node (lf 120407060603027) (lf 1745097) (lf 7584161895) (lf 9664610320)) (node (lf 56628540137479) (lf 15906513101) (lf 64329148424243) (lf 102266258800686)) (node (lf 96768768688294) (lf 5973385299) (lf 3260709) (lf 131955220676686)))) (node (node (node (node (lf 2617434119) (lf 15704342629) (lf 2617434119) (lf 2617434119)) (lf 132503030849709) (lf 14161600663) (lf 3359035)) (node (lf 14026940559) (lf 35738222026781) (lf 139103053717661) (lf 3375473)) (node (lf 14832345237) (lf 7047094345) (lf 129758144315562) (lf 10940022812)) (node (lf 1400875) (lf 1712209) (lf 206715971502168) (lf 1876022))) (node (node (node (lf 92368641532038) (lf 138554572243056) (lf 92368641532038) (lf 92368641532038)) (lf 63225610018867) (lf 52233044189267) (lf 3195205)) (node (lf 7748434236364146507923) (lf 139100906021045) (lf 1585320401457315920) (lf 3539321)) (node (lf 123158188490896) (lf 58829979623499) (lf 132507057873069) (lf 11677319203)) (node (lf 8633913990596238000266) (lf 114912858316945) (lf 3129438) (lf 12483182650))) (node (node (lf 918828892453707914) (lf 12685058227) (lf 120960977617050) (lf 3162451)) (node (lf 1269787) (lf 21475369008) (lf 1876195) (lf 10939924496)) (node (lf 1876137) (lf 1053962173263995018) (lf 1657386792527921200) (lf 1876131)) (node (lf 15906349229) (lf 1728595) (lf 3211535) (lf 1876035))) (node (node (lf 11745222795) (lf 32439015923739) (lf 68725987057693) (lf 3342691)) (node (lf 12550627467) (lf 1876181) (lf 7584161865) (lf 1335320)) (node (lf 92370185240710) (lf 52232238784587) (lf 1666395641519685682) (lf 119858445107246)) (node (lf 1450033) (lf 7852499029) (lf 3375401) (lf 14630559834))))) (node (node (node (node (node (lf 1138823) (lf 14630666330) (lf 1138823) (lf 1138823)) (lf 35737416622097) (lf 14832836821) (lf 3440943)) (node (lf 113811198697607) (lf 103916399648939) (lf 139103322218715) (lf 3211625)) (node (lf 1286173) (lf 12027628456416746422278) (lf 128108407095464) (lf 13825064984)) (node (lf 7046832169) (lf 12322848423588720590862) (lf 7852679221) (lf 128654538260526))) (node (node (node (lf 10134610055) (lf 1876082) (lf 10134610055) (lf 10134610055)) (lf 132503030849681) (lf 6510288981) (lf 3522875)) (node (lf 3422740499) (lf 35738221977629) (lf 6510338139) (lf 3539313)) (node (lf 1269903) (lf 15638012103) (lf 62129722712109) (lf 10469531676)) (node (lf 58827026554891) (lf 53331750412305) (lf 68727329366077) (lf 16912449590))) (node (node (lf 5033517067) (lf 63225610002451) (lf 12765570287955625001034) (lf 3162439)) (node (lf 116560313417877) (lf 139101174472877) (lf 123709823844560) (lf 3416479)) (node (lf 811043) (lf 99739700883462732043010058) (lf 139104127393965) (lf 12483584058)) (node (lf 7315234859) (lf 123709085573265) (lf 3285391) (lf 123158187999296))) (node (node (lf 43431850270727) (lf 16443220149) (lf 53332555817045) (lf 3490139)) (node (lf 50031738724379) (lf 106115490054320) (lf 57731273482279) (lf 113259361976336)) (node (lf 1368103) (lf 6241787981) (lf 132507057660081) (lf 16107044899)) (node (lf 1360113478899417102) (lf 12470512450370236071954) (lf 3375385) (lf 16912449603)))) (node (node (node (node (lf 1335435) (lf 15033221216) (lf 1335435) (lf 1335435)) (lf 62126769446957) (lf 9003002018649834406036) (lf 3391797)) (node (lf 44533509398543) (lf 103366643826842) (lf 121510733389981) (lf 3457387)) (node (lf 51131384569869) (lf 13490512007) (lf 1630362445917470794) (lf 1875992)) (node (lf 12416524455) (lf 114912858267791) (lf 8389566517) (lf 12482723894))) (node (node (node (lf 13355901063) (lf 16107044966) (lf 13355901063) (lf 13355901063)) (lf 132503030800529) (lf 53332287234073) (lf 3408193)) (node (lf 10403094675) (lf 68723839311901) (lf 1843297) (lf 3539315)) (node (lf 1581213) (lf 14027399305) (lf 68727060930605) (lf 10469810204)) (node (lf 129205167038635) (lf 62127843418129) (lf 1711436585126035516) (lf 119859250413626))) (node (node (lf 11476787339) (lf 1482805) (lf 12765570287405265141786) (lf 3424585)) (node (lf 1252013892092182534) (lf 9298023808194401632412) (lf 106994141370980030466244642) (lf 3408255)) (node (lf 1859747) (lf 129207314784459) (lf 9298240007367613317292) (lf 13825761358)) (node (lf 7315234829) (lf 132506252353737) (lf 3416479) (lf 128655746220096))) (node (node (lf 9961593089371192508422) (lf 170427993604118) (lf 51133398294557) (lf 3375457)) (node (lf 10537361547) (lf 811075) (lf 1612345848116068390) (lf 9664512016)) (node (lf 30239724199943) (lf 14832738507) (lf 132506722107568) (lf 16912449571)) (node (lf 97318524510351) (lf 14698569875) (lf 3391773) (lf 15369617486)))) (node (node (node (node (lf 4764803079) (lf 138553498501216) (lf 4764803079) (lf 4764803079)) (lf 62126769446929) (lf 14564253847) (lf 3473719)) (node (lf 10035389090457605750792) (lf 1548349) (lf 139103322218701) (lf 3309933)) (node (lf 10478164998020038557708) (lf 5973286983) (lf 130307900137643) (lf 933912)) (node (lf 12416524425) (lf 114363102478478) (lf 134705476960436) (lf 14630469686))) (node (node (node (lf 22541666230281) (lf 15704408170) (lf 22541666230281) (lf 22541666230281)) (lf 8855301943827363070096) (lf 15101272265) (lf 3522881)) (node (lf 12013756563) (lf 106115557187757) (lf 12986944728738600517712) (lf 3408249)) (node (lf 1843393) (lf 1663051) (lf 110016824881924623227781164) (lf 131951865233436)) (node (lf 129205167022219) (lf 62128917192721) (lf 139104597409980) (lf 12483084346))) (node (node (lf 13624500363) (lf 7852171285) (lf 120410684874907) (lf 3440975)) (node (lf 48929945346057) (lf 175926223011888) (lf 860261) (lf 3539327)) (node (lf 1482915) (lf 129207314768011) (lf 62129722499121) (lf 15033720928)) (node (lf 15906218155) (lf 8855378520966094717072) (lf 3547567) (lf 13825065027))) (node (node (lf 11745239183) (lf 12886417576) (lf 53332555767837) (lf 3514795)) (node (lf 120407060603019) (lf 1876169) (lf 62129454243913) (lf 138548129792016)) (node (lf 88859811084653856798556166) (lf 15906611405) (lf 63228563054643) (lf 105564793733166)) (node (lf 96768768688270) (lf 6241820755) (lf 3309861) (lf 13825359950)))) (node (node (node (node (lf 4764917767) (lf 15705350250) (lf 4764917767) (lf 4764917767)) (lf 106114751783081) (lf 1728663) (lf 3391803)) (node (lf 14027202705) (lf 68723839311931) (lf 139103053652125) (lf 3441009)) (node (lf 14832607389) (lf 7047028745) (lf 129207784521898) (lf 95667980976156)) (node (lf 58827026571307) (lf 53331750412365) (lf 25233883240) (lf 835638))) (node (node (node (lf 109962438246537) (lf 16912449650) (lf 109962438246537) (lf 109962438246537)) (lf 63225878454323) (lf 52233044189259) (lf 3227973)) (node (lf 15944596496403) (lf 103916399599773) (lf 1585320401323098192) (lf 3187075)) (node (lf 1335331) (lf 58829040082955) (lf 139104127639757) (lf 11678277678)) (node (lf 8633913991695749628042) (lf 123709085573321) (lf 3162371) (lf 138550948364346))) (node (node (lf 1171471) (lf 16443154611) (lf 120960977551514) (lf 3277139)) (node (lf 32437539397651) (lf 175926223011888) (lf 1908965) (lf 95667175669776)) (node (lf 1482925) (lf 1679437) (lf 1657386792527724592) (lf 835619)) (node (lf 1433647) (lf 63228026200147) (lf 3375377) (lf 835651))) (node (node (lf 13892706443) (lf 1414163272303001642) (lf 68725718556701) (lf 3359079)) (node (lf 14698111115) (lf 125358554317000) (lf 7584161833) (lf 11677319192)) (node (lf 95668720124038) (lf 52232104534087) (lf 1666395090623021106) (lf 123156980039726)) (node (lf 35737416622125) (lf 14564368595) (lf 3375405) (lf 15369715802))))) (node (node (node (node (node (lf 1204359) (lf 138553095848026) (lf 1204359) (lf 1204359)) (lf 62126769446959) (lf 16443449557) (lf 3457327)) (node (lf 13892968591) (lf 103916399583387) (lf 123709890977949) (lf 3359083)) (node (lf 51129237069845) (lf 12027736542807803314182) (lf 1925227) (lf 14630469656)) (node (lf 7046766601) (lf 12322848423038629232654) (lf 68727329415253) (lf 131953073193006))) (node (node (node (lf 11208351879) (lf 16912449637) (lf 11208351879) (lf 11208351879)) (lf 132504104607917) (lf 53332287332377) (lf 3277117)) (node (lf 5570224147) (lf 68723839311925) (lf 6510338127) (lf 3359091)) (node (lf 1237135) (lf 13490512009) (lf 68726792478797) (lf 113260167282716)) (node (lf 58827831861259) (lf 62127843434513) (lf 1711436585663037532) (lf 105565599039546))) (node (node (lf 80396297311661228071944203) (lf 102816485367955) (lf 12765570287955625000986) (lf 3211591)) (node (lf 1237015) (lf 139100905906333) (lf 1859683) (lf 3539325)) (node (lf 1368227) (lf 99740291179273090748661770) (lf 9298240007368016167116) (lf 12885426211)) (node (lf 4094042157) (lf 132505178595473) (lf 3293443) (lf 12885729344))) (node (node (lf 43433863553039) (lf 9002857885867424759956) (lf 53332555817037) (lf 3539291)) (node (lf 50031738707987) (lf 581699) (lf 56631493189671) (lf 119856431841296)) (node (lf 30239724216359) (lf 7315529805) (lf 132506990739664) (lf 16107462768)) (node (lf 1360113478899384334) (lf 14698586323) (lf 3424537) (lf 119860592590926)))) (node (node (node (node (lf 1335443) (lf 128657893703776) (lf 1335443) (lf 1335443)) (lf 35737416572945) (lf 14564352199) (lf 3359031)) (node (lf 10035244958226898321416) (lf 103366643761306) (lf 139103053766813) (lf 3506539)) (node (lf 10478020865789331144716) (lf 13893165191) (lf 1630362445917470762) (lf 835608)) (node (lf 15637749927) (lf 113813078204559) (lf 112434676543674628493180980) (lf 12885426230))) (node (node (node (lf 13356032135) (lf 933990) (lf 13356032135) (lf 13356032135)) (lf 132504104607889) (lf 6510288921) (lf 3440961)) (node (lf 10403111059) (lf 68723570810909) (lf 53332690051161) (lf 3309941)) (node (lf 1843357) (lf 15638143177) (lf 110016824881924623630630988) (lf 15369207836)) (node (lf 102816082649227) (lf 62128917192777) (lf 139104664395965) (lf 123157785346106))) (node (node (lf 13624270987) (lf 4094074931) (lf 121510733439179) (lf 3162443)) (node (lf 1237139) (lf 9298010295745849426076) (lf 15302680738) (lf 3441023)) (node (lf 10773348927599370633250) (lf 129207314800843) (lf 1974385) (lf 14630469667)) (node (lf 90673421238059478307651596) (lf 123709085524113) (lf 3449251) (lf 131954281152576))) (node (node (lf 113809185431691) (lf 1396146124410372118) (lf 51133398229021) (lf 3440993)) (node (lf 12550643867) (lf 11953940565911115726914) (lf 1612345298024710182) (lf 128652524994576)) (node (lf 56628540203047) (lf 15906480331) (lf 1085497268139327664) (lf 16912769148)) (node (lf 97318524477583) (lf 119860996235410) (lf 3178789) (lf 13825261646)))) (node (node (node (node (lf 1543626759) (lf 835685) (lf 1543626759) (lf 1543626759)) (lf 91882494582086001678942224) (lf 1777815) (lf 3506487)) (node (lf 10035389090457605734408) (lf 35738222026805) (lf 123709890863261) (lf 3342701)) (node (lf 12684861595) (lf 7047028807) (lf 129758144512202) (lf 16912449560)) (node (lf 15637881001) (lf 114363102445710) (lf 1135041811574325428) (lf 15033172022))) (node (node (node (lf 40133852274697) (lf 138554169589866) (lf 40133852274697) (lf 40133852274697)) (lf 1466419) (lf 123159866671304) (lf 3547567)) (node (lf 14161240211) (lf 106115557187741) (lf 1585320401457348696) (lf 3424633)) (node (lf 15100780689) (lf 50033081294923) (lf 139104396091627) (lf 10469916700)) (node (lf 6862972516324592599178) (lf 123709085573325) (lf 139104597278908) (lf 128655343566906))) (node (node (lf 15944059559947) (lf 11363716799950764785684) (lf 120960977617098) (lf 3457359)) (node (lf 1261056275853262868) (lf 21475369020) (lf 893029) (lf 9663873040)) (node (lf 1417385) (lf 981897982156300426) (lf 62129454063665) (lf 1876003)) (node (lf 12685025453) (lf 8855446076609906966672) (lf 3383707) (lf 14630469699))) (node (node (lf 13892722831) (lf 1531963) (lf 68725987057741) (lf 3162467)) (node (lf 12550627475) (lf 1745101) (lf 7047274569) (lf 10469212184)) (node (lf 96218610196615) (lf 1695823) (lf 1666395641519816786) (lf 11677491246)) (node (lf 96768768655502) (lf 7852433491) (lf 3326245) (lf 138552290541646)))) (node (node (node (node (lf 4765048839) (lf 16107044965) (lf 4765048839) (lf 4765048839)) (lf 132503030849705) (lf 1630359) (lf 3440955)) (node (lf 7674638247921714299016) (lf 33539064504349) (lf 8265136760400524181660) (lf 3457393)) (node (lf 121508719730837) (lf 99135754527527676485877768) (lf 1941613) (lf 10469425180)) (node (lf 58827831877675) (lf 53331750412361) (lf 25233883224) (lf 15704342582))) (node (node (lf 1138699) (lf 63225475784723) (lf 52233044189211) (lf 3260741)) (node (lf 29139004497941) (lf 139100906021037) (lf 15101305049) (lf 3219847)) (node (lf 319523) (lf 58829979639883) (lf 139104127639725) (lf 442403)) (node (lf 1417261) (lf 132505178595529) (lf 3187075) (lf 12885450816))) (node (node (lf 25839664226315) (lf 12685090997) (lf 990912328639266970) (lf 3342675)) (node (lf 50029725442067) (lf 12953559225) (lf 1941733) (lf 9664118800)) (node (lf 1876141) (lf 5436448843) (lf 1657386792259289136) (lf 1335398)) (node (lf 26941189349391) (lf 63227623530515) (lf 3457297) (lf 15704342595))) (node (node (lf 113811198697611) (lf 1414163272303001626) (lf 68725718491165) (lf 3408231)) (node (lf 14698373275) (lf 1630279) (lf 108807456308923179341512744) (lf 442392)) (node (lf 1384489) (lf 12322848423588720623686) (lf 2007157) (lf 11677769774)) (node (lf 26941189365777) (lf 14832804051) (lf 3391789) (lf 14630568026))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20fe37482090ef9 0x1dd2420c4d70a65 0x1b8a421c209042a 0x210e42186dd040e) (w 0x211617382ed09d1 0x211e09f814509d5 0xe52424c32905f9 0x157a425c3990642)) (q (w 0x1b2c33e484d9086 0x214635c8604909f 0x1c3a429c4f31019 0x215e2798855885e) (w 0x1c4a42cc6cb0c55 0xe5242dc811085e 0x175431a43bb8776 0x203242ec2db0c6b))) (q (q (w 0x1ae435b485590aa 0x1a72430c62f10bf 0xb6a431c6b70d72 0xca421b4865842a) (w 0x21a6365860090cf 0x1ae4337486b8d66 0x21be25d886d8d6e 0x16ea438c4f30b35)) (q (w 0x1aca439c5d70d92 0x1b2c36448758d96 0x21e62dd866d10ef 0x1b2c30d487b8976) (w 0x1bb243fc66d10fb 0x1a0a440c82d076a 0x221627788838ba2 0x180243bc8770d65)))) (q (q (q (w 0x7a416d888790b2 0x21d43074889840e 0x222e1a7845690eb 0x1a6a446c36b1091) (w 0x2246364888f8d96 0x224e1c5832d0061 0x14cc31e86b10d25 0x19d42f0453385de)) (q (w 0x225e0d881f8912b 0xa3a44cc16f03c5 0x21a434d489b8336 0x1df410382da913b) (w 0x200c2358734913f 0x1b4e36985ba9143 0x12ea451c29b0e69 0x13cc42648a5876a))) (q (q (w 0x229e0d181e4909b 0xb52454c3250a09 0x218c2ad42d5853a 0xee417e48ab8b42) (w 0x16d2456c3210622 0x18aa457c1d303aa 0x12143e948b190fa 0x159a459c7c30f8a)) (q (w 0xd3c39948b58a6e 0x145a45bc7290e4e 0x21c3c948b98a6e 0x175c36048bb8ee2) (w 0x19ce33a8672917b 0x1a8432b48bf8c66 0x196633a86589183 0x18b2461c5cf0c25))))) (q (q (q (q (w 0xb64462c6c30d8a 0x3cc07a8010918f 0x2326365866081e7 0x174c31148cb8cda) (w 0x233e362861c919b 0x42466c8cd0cc9 0x1dbc00848d18ea2 0x23563a4801091a7)) (q (w 0x4246bc7550021 0x172c32148d98e8a 0xbf246dc5f705de 0x4246ec483077a) (w 0x1b3c2dd48df87da 0x125424882fc8d9f 0x1dec04387e691c3 0x234403e87e691c7))) (q (q (w 0x239e2e8860691cb 0x1fa2474c63103ce 0x1df2475c8d700fa 0x1182476c7e9010e) (w 0x107c1cc48df91be 0x23c61db82fc91df 0x42479c7c90f82 0x23d617e875b8eb6)) (q (w 0x23de07c80fd0021 0x23e640584a50ff9 0x23ee40a84a5100d 0x167a47ec6cb0c1d) (w 0x23f431548ff90c2 0x16ca481c26d1203 0x42482c4df09c2 0x1a8436849078e82)))) (q (q (q (w 0x79c303c5bb0c0e 0x18262ea86089213 0x1b0a485c48b05f9 0x21c094490d8d8a) (w 0x244610c8162921f 0xbba489c08703e9 0x13842da49158c72 0x1dbc0b1491789be)) (q (w 0x172c2fb49199052 0x87448845cb829e 0x244615c828c8bef 0x4a245fc8bf05b1) (w 0x1f446a491b81fe 0x1f403d8778923b 0x3ec07b88d0923f 0x6c40f9492181fe))) (q (q (w 0x247648e87c09247 0x249607d80f70021 0x1842493c22305c9 0x1acc2cf4929919e) (w 0x24b636586509257 0x1b14331492f8cda 0x24ce18483969263 0x2144309493591c2)) (q (w 0x195249bc1e710a3 0xa6c39c49398d72 0x2164364493b853a 0x1cc249ec5bb05b2) (w 0x1eea49fc7b50536 0x1e2a4a0c7370536 0x20da4a1c71d055a 0x13b24a2c733055a)))))) (q (q (q (q (q (w 0x1cf4008494789e6 0x252e3a680109293 0x1412456c8ad0ad9 0x25362b585690656) (w 0x253e194832f0ad9 0xe64194836b07b1 0x174434f4951872e 0x205423887f892a7)) (q (w 0x76c28d49558e56 0xdcc2a6495783a6 0xbdc1ec495989be 0x214c2ac495b85e6) (w 0x257e365868692bb 0x218c2d049618d66 0x214c4b2c55912c7 0x68c14049678a42))) (q (q (w 0x9d40ac827092d3 0x55c0ae827284e3 0x25ae10282da84eb 0x23a610288e905b5) (w 0x1aaa4b6c3db0841 0x7542a5496f8d72 0x15b42b481f306e6 0x5940b788110efa)) (q (w 0x167413484f110a6 0x175c2e686b30c22 0x202c2bc86a70d52 0x1604407880d0992) (w 0xdac1ad4971902a 0x25d61cb89738732 0x7dc254802f0fd2 0x3fc49281250ff2)))) (q (q (q (w 0xb8c3aa82750372 0x1ebc146828b00a2 0xb7c4b882370486 0x204c3cb827105c6) (w 0x2044111877c92ef 0x1674134885302de 0x175c2e686b30c22 0x15e44b886a70d52)) (q (w 0x1604407880d0992 0x15a44084979902a 0x25f636586a692f7 0x147c2b4497f8c56) (w 0x15a41b9854a9303 0x260e0ad81970ada 0x1f9c4c2c30f072d 0x129407f892511c6))) (q (q (w 0x25ca4c3c1dd094e 0x248447187e7061e 0x6e40ee898701fe 0x52425384a500a2) (w 0xb5c42c8686930f 0x26261b6835890b3 0x21c4c5c45b08c2 0x263e0ee88e3131b)) (q (w 0xc20c6c18d02f1 0x23a43734991861e 0x1f0c471807702de 0x17425384a50fce) (w 0x265604180109327 0x16ac4cbc8c505ad 0x11ec4cdc2ad1333 0x1e540b787fe933b))))) (q (q (q (q (w 0x26860b788e8933f 0x1b02462c8c50b55 0x1b1430849a392be 0xa2a4d3c6a9134b) (w 0x9a414a819b046e 0x180c30885ab03d2 0x1aa42eb85cd0d82 0x22f435349a98d4e)) (q (w 0x90c15185790b56 0x26ae1878398917b 0x22f24d6c86d0979 0x55413949af88f6) (w 0x1f400889b182a2 0x101421049b38106 0x116c1a4838f0946 0x33c07c83ed08c2))) (q (q (w 0x8dc0dc828a936b 0x26a42bc827505be 0x132423d88bd0f5a 0x2014394816f0b02) (w 0x200447187950ffe 0x25dc25384a5136a 0x21c03e805d04e2 0x9c409689b3001e)) (q (w 0x26ce35985a09353 0x118422d804d1311 0xf6c3d580ff0526 0x15e42bb82370486) (w 0x26de21787049313 0x175c35989b98b3e 0x13244c486a71377 0x1e4c3f787f50b02)))) (q (q (q (w 0x12944d487e70fe2 0xa324d4c977094e 0x90c3d580ff05be 0x175c3538579046e) (w 0x1c14217859f0d66 0x1fbc3fa85810992 0x12943f387f10f26 0x33c00849bd894e)) (q (w 0x4a41a889bf81a2 0xe6c1cb49c188c2 0x4423d830f097a 0x3fc07c80fd0e42) (w 0x15dc12183db1382 0x22024e1c4c90af2 0x12f428f839b0ad6 0x2716398847b0b4e))) (q (q (w 0x16ac07f82a30f19 0x1c7c1ed847b1382 0x271426489c30aee 0xed42b588329387) (w 0x169c25e851f0736 0x271639986ef08f6 0x14841cd856b1071 0x11ec2d384bd0a3e)) (q (w 0x19bc4e289c30e6e 0x17342e786a70d86 0x1acc35a86b70bae 0x137445449c38b3e) (w 0x20e44c1856d1153 0x27161cd8397076a 0xee44e3c4df0a95 0x25924e4c56d0ad2))))))) (q (q (q (q (q (q (w 0x152a4b2c52109e6 0x1374282894d05e2 0x20d24e4c9831392 0x20bc4e4883912ca) (w 0x270c2c086f3138a 0x4c4171812d04ea 0x25dc13889a9137a 0x270e4bb842f1353)) (q (w 0x271612c825f0519 0x272e2d3890d0d69 0x215c29089cd8b3a 0x26a44e484af10b6) (w 0x9d438a858105c6 0x26f44d889c30e22 0xa2a257c97704e2 0x1eb416f828d130e))) (q (q (w 0x1a9c2bc82370486 0x10bc2cf86b30bae 0x13242c0870704ea 0x20043ca87ff100a) (w 0x9c44bb84a5095e 0x5bc0fb878a895f 0x175c33e84eb02ca 0x20ec27985a10d66)) (q (w 0x1c5c171842f1392 0x1e9425387f704ea 0x20dc41e88310992 0x261e09689b490af) (w 0x215c03e808311a6 0x129c25788fb0fee 0x42257c27112ee 0x215e03e8083130e)))) (q (q (q (w 0x25de094841d1381 0x261e4a884550841 0x9fa4d4c62b05ad 0x9a24d8c2d71162) (w 0x26f60f4885190a2 0x2706146819b046e 0x26f612181a31379 0xa4c4e1c1d30371)) (q (w 0x20c49289c9851a 0x1344e149cf80fa 0x1fe24e1c28d0526 0x3fc4e8c7e90952) (w 0x274e3aa89c3139e 0x17bc4eac6bd0b79 0x6944ebc14f0006 0x274c3d749d9833a))) (q (q (w 0x77402e8813137a 0x160c2cf49d3846e 0xcf417784270b07 0xc06681a50a26) (w 0x171431c85c10bc6 0x191c32485bf0b86 0xc5c00e83050c8a 0x13ac27784d505ce)) (q (w 0x1a24309868104da 0x175c2e685cf0d66 0x129c30086030c0a 0x1dc37040cd8992) (w 0x1c4373433d8f56 0xcf414980ff1242 0xa4a2e2c4a7094a 0x178e0cd8237024a))))) (q (q (q (q (w 0x1eb43d3874510ad 0x192625384a50f56 0x66c2e288e90bc6 0x26f412280cd03d2) (w 0x33611b814300ba 0x215c37988e90fa1 0x1dac3fa880500ee 0x274c25284a7019a)) (q (w 0x273c3db40cd80ba 0x20d425382430fe2 0x774066880f0ec6 0x10bc2cf40cd846e) (w 0x7ec4b888128b8b 0x184c2e7860503ce 0x178e02e80cd04d2 0x53a4b8c38b0ad9))) (q (q (w 0x196c2df85ef0b0a 0x13641fb818507c6 0x15f42bc84eb05d6 0x215c3e849cf8992) (w 0x28416b89cf100a 0x52c14a825b0496 0x20c4908293051e 0x16042648988939f)) (q (w 0x273c3fb87f50fce 0x1aa430785d70c56 0x174434186110b9a 0x7040cd81410c2a) (w 0x178c25384a503ce 0x184c2e7860503d2 0x70602e80cd04d2 0x215c37788e90f99)))) (q (q (q (w 0x1d8c3f8880100ee 0x262625384a500ba 0x70419e88e90c91 0x18140f489890346) (w 0x33413486130b9e 0x3362f184a700ba 0x262a0e0c6c50d51 0x235c07c85e387da)) (q (w 0x12a403d80810ff2 0x1926476877d06ee 0x252c07c83ed131d 0x247c47187790102) (w 0x167c43a82689313 0x1bf405d842f046e 0xfb44da845b0236 0x442c080f9019e))) (q (q (w 0x20c3c4873d0f16 0x238c48f8989010e 0x33432484a5094e 0x15e44be86b2819b) (w 0x2ec21782370b3e 0x26d422d811b0dfa 0x160407c80cf07da 0x1cf43c580110992)) (q (w 0x21c04187850f12 0x129c471891f1312 0x9aa43ac649094a 0x21d24c7c579134e) (w 0x2034066c0cd02de 0xb6c42a88fe90eb 0x1e0c37687cb040a 0x1ffc043807710ae)))))) (q (q (q (q (q (w 0x129c25287ef0ebe 0x20c243ac0cd10ea 0x33441788750b02 0x175c3538578819b) (w 0xb6c05d862b046e 0x26d4102845b0236 0x1e3c07c80cf07da 0x160426486df0022)) (q (w 0x1f403b808310ae 0x1e7c45d879d0f46 0x1d043d287950f26 0x46e25384a5019a) (w 0x1e5a43ac1a303d1 0x9ba066c0cd0236 0x1c1a08dc579134e 0x1c0c0968705136a))) (q (q (w 0x235437d8856936b 0x1f438246fb9296 0x1bee4da88e50df6 0x215e0f2888705b1) (w 0x221e2df85bd0005 0xe5a33fc8cf0cfd 0x2f444349b5805a 0x17c0a7810f0bde)) (q (w 0x7a40ff82030116 0x16042bd408b83c6 0x183c2eb89a8939f 0x276e0e881ba93a7) (w 0x6224eec6c50c05 0x7da0c4c4f9006a 0x7e24efc1f913b6 0x277c4f0c1470292)))) (q (q (q (w 0x1f2c4b287ce93bf 0xa024f1c7cd0fa6 0xa7416b88b19162 0x279e2c0899c93cb) (w 0x27a64f287bb0e42 0x132414d88590a25 0x20c441e87390f7a 0x21664f189e9106e)) (q (w 0x205440789671021 0x7544a682e510b2 0x66c0dd89db03a6 0x88c4a84967895e) (w 0x259c0fa809d0276 0x219c17d89df02ee 0x11541cd84210846 0xc3c1cc8397066a))) (q (q (w 0x3fc07c80f10022 0x25dc09180db01fa 0x5e2433c0cd13c2 0x16044d74951828e) (w 0x1dac38d87450992 0x443b187410ebe 0xf24b3c8d311ae 0x25464a88991065a)) (q (w 0x56411582cf05c9 0xf1c4a842cf82ae 0xc3c1cb82cf01a2 0x3f407f80f912ce) (w 0x3340968867095e 0x52c1498966895f 0x344067800d0292 0x26be066812912ee))))) (q (q (q (q (w 0xc3c1cc8131130d 0x3e4257896701a2 0x4b44d780fd01fe 0x25943c344af819a) (w 0x25943dc49878f06 0x25964c381a30f6a 0x20d43e689e70e65 0x27924c3c85912ca)) (q (w 0x203c3e287af12ca 0x68c42c4965930e 0x205441b87bd0f16 0xf1c210842312ca) (w 0x4ec19a84550736 0x3441878399072e 0x3fc07c80f112ce 0x219c06680db01fa))) (q (q (w 0x90c08d44af895e 0x5bc26485810e8a 0x1d7c3b5873d0526 0x52c3b787630e82) (w 0x4a44bb80c70292 0x46e0668867095e 0x129c3e0899d0e4d 0x129c3fa44af8b02)) (q (w 0x129c3c9476f9026 0x129c40a48598f2e 0x3fc22d48678fee 0xf6c23187af12cb) (w 0x15e42bb85ab0486 0x175c2e686a70d86 0xab416b862b0c5a 0x1f14406872b0992)))) (q (q (q (w 0x160442c84af101e 0x90c4c749678ede 0x20343d789878992 0x261c3d549af901e) (w 0x26bc25387f10fde 0x12341ac8055051e 0x107422d8461023a 0x259c0788129018e)) (q (w 0x12363b7858110b2 0x5bc02a81f90ef1 0x9b44a5846102ca 0x31c06880cf083a) (w 0x3fc2eb81290c1e 0x22f42cf87ab0d66 0x1c14264847b085e 0x129c3f887ef0e4e))) (q (q (w 0x15423049678b02 0x33c20e88d7130f 0x3fc149812901a2 0x25e411b82430f5e) (w 0x219c246812d12ce 0x33408d876f10b2 0x129425387e68237 0xc3c490448d93a2)) (q (w 0xa541cd828d072e 0x1ca423d85ab097a 0x8dc12187ad025a 0x1a9c361866f0af2) (w 0x1adc2eb85cd0b9e 0x10bc2cf86b30d6a 0x20142c087950e0e 0x1541494967894a)))))))) (q (q (q (q (q (q (q (w 0x263c1cc88d1046e 0x31c20f80d1019e 0x20143ca80ef0252 0x36c30f827e92f3) (w 0x31c35581290b9e 0x90c14e898f0af2 0x267439489790f5a 0x13242c089670f86)) (q (w 0x20043ca87ff100a 0x4b43e24967894a 0x25e6151829d0e56 0x25e42d5843f04fd) (w 0x175c2e786c10c3e 0x90c2bc86a70d56 0x33c12d824a887f 0x66c094828f0526))) (q (q (w 0x10f44aa851301de 0x160421f87af0eaa 0x1fe4406880f0992 0x12344b387971026) (w 0x10f6066811b11f6 0x1e5c09480c7131d 0xee41ad49799026 0x3ec1878399072e)) (q (w 0x14844088979124a 0x1b04345843d0b4e 0x1a9c35585d70b9e 0x10fc3d787550af2) (w 0x203440784c90b02 0x259c3cb88130ff2 0x33408d88fb091a 0x25d61878974887b)))) (q (q (q (w 0x235a4bcc92501f6 0x344067839900aa 0x25e40948293083e 0x10fc3d7843d046e) (w 0x204c3fc84c90b02 0x1d544078797101a 0x46c47d848d12ce 0x268c28940cd819a)) (q (w 0xa4c14a819b0b56 0xa5444d411b851a 0x1b0434585ab0a26 0x1a9c35585d70b9e) (w 0xcd408d82370af2 0x46e22d846108c6 0x9b221ec4230b3d 0xefc17e443f82de))) (q (q (w 0xdd41c8854d1137 0x118422e841907ce 0x25e6121828292cf 0x18924cec16f03d1) (w 0x147c2d645d58baa 0x268e2c085aa8c4b 0x219c393847b0546 0x3c400889ab135f)) (q (w 0x1ca24e8c4a701f2 0x23442d480eb0546 0x145c18785810a3e 0x23ec24684cf0732) (w 0x129406689d111f2 0x11ec15185aa93a3 0xc3c21e842093b7 0x1ca407588d101a2))))) (q (q (q (q (w 0x16042bd83db13b6 0x90c25288fb091a 0x186c2eb86c10d66 0x278e30f85cf0d56) (w 0x278c1a780f1135d 0x129c066805113a2 0x186c2eb86c10292 0x27464bb8726935f)) (q (w 0x26bc09480c704d5 0x18742e686110486 0x238c4ce87fe935f 0x20437d49e380ba) (w 0x1294433877913ca 0x20c46f46fb894e 0x16042e248df869e 0x33446f88670df6))) (q (q (w 0x186c2eb86b30292 0x180c4d789e3009a 0x129c0cd861d0b9a 0x20c3bc46fb894a) (w 0x1bec07c80110102 0x26bc4f1804d0292 0x66c30e85cd0c06 0x145a37dc4a5094e)) (q (w 0x1fbc0ea84cf069e 0x7a40b781b71032 0x3344f186fb03ba 0x66c0a484a7094a) (w 0x18742e6860304ee 0x1bee4d7804d00ba 0x237c43385811371 0x13437d89e301b6)))) (q (q (q (w 0x17343598603135e 0x33430d861d0bae 0x66c0a484a7094a 0x1c9c09687c08df7) (w 0x237c43382a3053a 0x52425380cd009a 0x10744c38010935f 0x4a406880cf13cf)) (q (w 0x1f0a4d7c149135e 0x27a614e8729025a 0x12944d788fb0546 0x1bec4bc827d01b6) (w 0x12ba37dc19b0486 0x6c404481310256 0x4a446f88670f56 0x334003800b019e))) (q (q (w 0x12be0a486fb094e 0x5bc0f489bb0c01 0x1fbc04085810ef2 0x13446f801110ce) (w 0x129c066812900ba 0x26be25781490336 0x12bc4d780d113cd 0x20c4d544af8292)) (q (w 0x3e43d58011069e 0x33425780ff00a2 0x12be0a486fb094e 0x1c1c21789ad0b89) (w 0x1ca41cb847b0736 0x24840778083061e 0x4a24d6c4a50b02 0x278c13689af818e)))))) (q (q (q (q (q (w 0x1acc2eb86010c1e 0x5bc4d687070b8a 0x1eb42c081b10ef6 0x12bc47d848d0ffe) (w 0x129c25280cd0df6 0x21c4d544af8336 0x14407c81b70022 0x145c0ea896701fe)) (q (w 0x1e4c37dc4cf069e 0x12bc3ca81490f36 0x12be25384a5019a 0x3343fa88250df5) (w 0x20142578149094e 0x1472257c4a5095e 0x20943b5834f099e 0x5bc27746fb8fea))) (q (q (w 0x33437d88049377 0x1bee25784a7094a 0x279e0a684db099d 0x1b0c2e686b51371) (w 0xa743e049eb894e 0xa3c39387ab025a 0x16a42d3829508f6 0x160428c851f13d6)) (q (w 0x14741a78867094e 0x1bec06684af13ce 0x9fc43e86c093d7 0x90c15189db13db) (w 0x3fc07887ab0e4e 0x219c2c089eb01b6 0x279c28e834f10b2 0x1bec25784a7019a)))) (q (q (q (w 0x1ad42e2870690cf 0x12942c086c30b9a 0x16a44ed89e893d7 0x16044d687ad13d6) (w 0x11ec2d349ad894a 0x4b42e687290d86 0x1c1c2e289930d6a 0xd4c4df89ad0252)) (q (w 0x146428e85810a3e 0x1d443ca84cf0ffe 0x219c47c88fb091a 0x33425284af0df6) (w 0x1bee2e88614895f 0xa8c28c89c10f5d 0x169c2d5851f052a 0x20542c089e7019a))) (q (q (w 0x1e5c406816f1026 0xa4c3d74867895e 0x66c47dc2370486 0x180430781e904d2) (w 0x1cac43386c10bae 0x23a43e2812d12aa 0x1dc47686e902de 0x12341bb812900ba)) (q (w 0x12bc409880d0f2e 0x23ac1a9839890cf 0x107c06880cf137e 0x14724d6c3770eaa) (w 0x16aa4e0c05100a6 0x1cac4edc2a313da 0x90c46b80eb12aa 0x20543aa89250f5e))))) (q (q (q (q (w 0x3bc3d749e981b6 0x112c2bd89550486 0x1ad421e842107b6 0x175c2e686610d4e) (w 0x36c3fc86c10d86 0x279c4e089e9061e 0x20542c089ad10ce 0xcd425787971026)) (q (w 0x1462330c0cd091a 0x27942d4819b0a3e 0x4b43d787c5053a 0xe6433080db01de) (w 0x279c4e089e9061e 0x160406689ad10ce 0x12bc3cb8813102a 0x25b422549eb891a))) (q (q (w 0x17343598663087a 0x25b630786110bae 0x11c30186c50bb1 0xc02f805703d2) (w 0x16f44b68269048a 0x5fc0a785ef0b7e 0x1df44a886e902de 0x1f140cd81b10262)) (q (w 0x72c15782ad0a32 0x40c2d385ab0a3e 0x19844f589550e56 0x1d4c1cc8397066a) (w 0x20343fc88090fb2 0xc3c009800701b6 0x219c4f389c113d2 0x20542c080cd135a)))) (q (q (q (w 0x123425787971026 0x219c4e089e90106 0x279c4098581135a 0x2054066848d0f2e) (w 0x13941344047895e 0x15e440682af8b3a 0x173c35986110d56 0x187430f85d70b9a)) (q (w 0x12bc121827f0c36 0xe622ecc4af1026 0x16044094661869e 0xa8c3cb85d910cf) (w 0x3fc07887af0e56 0x36c02384af102a 0x145c0ea89668bb3 0x259e4f3834f0a3a))) (q (q (w 0x1ba43be89a10f89 0x128c0388081025a 0xfb41f3837511ae 0x174230845d0a2e) (w 0x17643cb89e7101a 0x25b625780cd008e 0x7ec09682db0f89 0xe6c179856d0946)) (q (w 0xbfc01483810622 0x13c442984211022 0x18b435a859d087a 0x1b0c2eb85cd0ca2) (w 0x118c22785a70d82 0x26fc40a886700ba 0x17644b387e90eaa 0xd3419a84af1016))))))) (q (q (q (q (q (q (w 0x10f602380cd12da 0x23ee40988fb0f2d 0x23ec13489a70af5 0x235c040877d02de) (w 0x10f422d83db07da 0x2054433851f0a2a 0x17643cb8813101a 0x25b425780cd008e)) (q (w 0x20440f68568887b 0x7a427888530efa 0x173c35986050b3a 0x17430786130bae) (w 0xb844bd49a78336 0x16743e284f110a6 0x175c31586b305ae 0x1df414a81e90c02))) (q (q (w 0x90c3d781b1051a 0x1744d38269046e 0x1e5c409881510ce 0x10f428c819b0bb2) (w 0x25ee25789e7019a 0x15a42b5832b07a5 0xe04273857893d3 0x1acc2eb86510d4e)) (q (w 0x20441d388530b3a 0x1ba43d7824313d2 0x1df403a81b103da 0x10f428c897b02de) (w 0x1744b68335069a 0x20343cb881510ce 0x259c3f489e71026 0x33440580470bb2)))) (q (q (q (w 0x13c28e443d895e 0x279c21e896d809a 0x1074094443d819a 0x1764230843d12f7) (w 0x107423049eb808e 0x27ac1aa89be93db 0x11c2ec843d0252 0x11e06684af0eaa)) (q (w 0x1584066c89d03cd 0x1de410483b502de 0x129c03880810dca 0x2404134443d80ba) (w 0x4c43e0820705b6 0x12be3bc808902de 0x174433889b70979 0xed42ac85618d3e))) (q (q (w 0x90c25780750dca 0x118c2d8828f0f56 0x10f44a583ed08b6 0x147c29b87f309e6) (w 0x10f625387ef0a32 0x1682257c4a70ac1 0x10bc2b0c4bd10da 0x1fcc27983b50e0a)) (q (w 0x1d40f686e513d2 0x13cc4d945d9894e 0x10bc3f985d70ce3 0x7a4382856b0c02) (w 0x2240b780990136 0x116c23185d90ef2 0x1fbc42c894b07da 0x17660cd805d094e))))) (q (q (q (q (w 0x22761da82090abd 0x1c142da857f0b89 0x13cc2d049eb85c2 0x27a421787f313df) (w 0x23a43e089eb0e0a 0x7a430085d70d66 0x204372877902de 0x66c28a85d900e2)) (q (w 0x26fc094805d087a 0x11c253874d0fde 0x21641a6835513ce 0x1eba21ec34f0ede) (w 0x176611b82431222 0x20444f5c5370a31 0x79c0f4883f0336 0x9a430985cf0c0a))) (q (q (w 0x27c6023877d02de 0x14dc40883a712b9 0xa5413e495d8a3e 0x6c42bf87af0b6a) (w 0x257428c819b134e 0x175c2e6869b0c3a 0x11c134860f0c22 0x6640b149a793ce)) (q (w 0xc9419382c305be 0x108c2bf84210b6a 0x15e216fc5a10b3a 0xa5427385b50afe) (w 0x1944353827d0702 0xb7c35985d70c36 0x27a440883a710a6 0x6c40f681ab0f5e)))) (q (q (q (w 0xcd4023819b0a2a 0x59440587550ede 0x203402e89f1134e 0x21643f486e913ce) (w 0x168406a809485bf 0x183c35b85e104d6 0x214c2eb85cf0ba6 0x1a6c34e86a3074e)) (q (w 0x14dc4ae81fb1022 0x59416f851903e6 0x116c24482fd134e 0x27c404088d707da) (w 0x279c02387090bb2 0x1fa4405876f069a 0x26fc094805d101a 0xd3c42c83550eaa))) (q (q (w 0x4ea16fc43d0dd2 0x235c1f6845b091e 0x1f144d0877d0102 0x203402386e905be) (w 0x1d544df812900ba 0x10f41a7885906aa 0x139e2e8863085bf 0x15ac0cd88891021)) (q (w 0x81c49b45d38a32 0x14dc47d881104d2 0x1df40b785d30a2a 0x1d404c809b0f8a) (w 0x4a402e82df0262 0x10f43aa880d137e 0x11c1aa834f10b2 0x17643e242df93ce)))))) (q (q (q (q (q (w 0x5bc4f886e911d2 0x174476808700ee 0x203440989ad0252 0xddc4f380470f2e) (w 0x1eb221ec2df091a 0x174e11b82431222 0x7ec2f0c56d1005 0x16840f384f109e6)) (q (w 0x175c2e786b30c0a 0x174c134860f0c26 0xe2c471899302de 0x1c1c094842f00ba) (w 0x20143a887ff137e 0xd4c21e84a50f2a 0x11c16f848d06ee 0x1c404089f085bf))) (q (q (w 0x235c40689e700ba 0x1ebc121805301f2 0x204c3cb82df01fe 0x174e2bf85b2887b) (w 0x1a6c359895d0b3e 0x66c0fc46a3808e 0x2226134828302ca 0x7da474c60f0c36)) (q (w 0x16e421082e1005e 0x1a6c351895d0846 0x27c4351c8e90bae 0x279c02386e90276) (w 0x11544df880d01b6 0xd3c3f480f108a6 0x90c02980f911ae 0x204c16f80ff0f5e)))) (q (q (q (w 0x24de3cb8755087a 0x1df24d3c29b1361 0x24dc37480670d46 0x10f44d387c50262) (w 0x1ebc46b872b0486 0x3fc07c80f10fd2 0x11c1a7845508a6 0x26fc409879701b6)) (q (w 0x10f616f80530eaa 0x1a8e2dc8409093d 0xb8c2fb851504ce 0xb8e0fb81f905c2) (w 0x17340cd861d12f1 0x9a410e861103ea 0x11c171816502f6 0x1e5c405875501b6))) (q (q (w 0x494246834b1026 0x40c05680b5000e 0x9dc21e8053025a 0x6240a742e385be) (w 0x16f42df85ef03be 0x62602f80630006 0x9fc0e1829f13e2 0x18442e6861d0506)) (q (w 0xb8c3be816f04d2 0x40c38486e90142 0x279c09681310e56 0x1d4c16f805301b6) (w 0x20343cb88090fb2 0x20420e1c277087a 0x16e43748537042a 0x1cac14a81190256))))) (q (q (q (q (w 0x1f144d382db05ae 0xb7c06d80470386 0x7d20e1c62b0bf6 0x8143be82e38362) (w 0x26422fbc2db03f6 0xb8c4a8818d032a 0x636187839705ca 0x6560c581911321)) (q (w 0x204428f88530ab5 0x25440d882230a32 0x26fc4f381fb032a 0x2494187839700a6) (w 0x10f424682df0eaa 0x63615c818c926f 0x1ba42fb87c5126e 0x123402989bf008e))) (q (q (w 0x1a6c3158125087a 0x17de16f8755124a 0x1f1440882e3113d 0x17dc09883c7013a) (w 0x1d54492830f072e 0xb7c092843d091a 0x90c0e145f78c56 0x204c3cb85f70f5e)) (q (w 0x9a40b7877c8387 0x17de307824311d2 0x5940b788970ef9 0x14fc15d8162913f) (w 0xb8c28c828b032a 0x139c34f49378362 0x157434fc2db09cf 0xae440887c5040e)))) (q (q (q (w 0x1464145851f0a6e 0x1a8c2da49b1808e 0x26c428a82870d47 0x9a411b89370efa) (w 0xc3c1cb839b113e 0x17dc3d7892501de 0x4940e185d70c1e 0x202c06d89e7008e)) (q (w 0x26fc409880d0f2e 0xd2c16f80530eaa 0x1d420e1c43d091a 0x16da21ec74d069e) (w 0x9fc44fc57f052a 0x1734359861d0b8a 0x26c630786110bae 0xc419881910079))) (q (q (w 0x14542dc49e98826 0x1de40fb81f905c2 0x26c4134816502de 0x90c4d387c10e0a) (w 0x3fc07887ab0e4e 0x21643b787ef08a6 0x129c06d8047091a 0x27ce16f81250386)) (q (w 0x200c27983b50abd 0x1f0c09882230dce 0x175c315869b05b6 0x6c43d6824311d2) (w 0x1dec0fb81f903f6 0x27d6252816502de 0xed44b1c9630abd 0x7ec111880309e6))))))))) (q (q (q (q (q (q (q (q (w 0x24a413449f7894a 0x66c494c24312f2 0x27dc17181f50f5a 0x13c42f049f7894a) (w 0x12f42d0839b076a 0x175c231866d0d66 0x90c134860f1362 0x24822f0c42f094a)) (q (w 0x36c2f087ad031a 0x63625286e70e0e 0xc3c0ca8951072d 0x1614150818893f3) (w 0x171413f828303ce 0x17ec359861d0c0a 0x184c2eb85cd0b9e 0x90c134860f0c22))) (q (q (w 0x248446887ad0142 0x1dec0c681fb13f2 0x1c1c373842f13ee 0x1d3c09681310e52) (w 0x1ffc4fa87fb0fae 0x62606d8125094a 0x224c1ec819b13d5 0xe5c0bc81e3013a)) (q (w 0x24dc18781950ef6 0x8dc12187ad1242 0x175c300860f04d2 0x279c0fd82db0c56) (w 0x1ffc4fa88f90696 0x6243e180db024a 0x10f44df8795100a 0x11c16f8053094e)))) (q (q (q (w 0x27cc1a781c3094a 0x63629b85b282f3 0x1c1a2fdc0ef0275 0x1b9c2fd87ad0bc2) (w 0x36c09287ff13ea 0x26fc3ca88050312 0xb7c02984a7087a 0xd3c0e184a5008e)) (q (w 0x269a2fdc17913e6 0x81c4b148938486 0xe6c1e3880309e6 0xb8c187877b072e) (w 0x10bc44987ad1242 0x17ec09587070e52 0x1ffc0c487c302f2 0x27cc1a78795100a))) (q (q (w 0x10f44df80db008e 0x14c0e184a5094e 0x237a0bcc2df024a 0x15f20c4c97700fa) (w 0x53426741c38486 0x1ca444987ac85bf 0x4a409580db1242 0xc3c184841f07b2)) (q (w 0x1f0c4c98399072a 0x12943ca88050ffe 0x145c29e8537091a 0x11c0bc88f905be) (w 0x1ebc449872a887b 0xc3c46b892501d6 0x36c09280510732 0xb7c28e8149091a))))) (q (q (q (q (w 0x204c3cb817911f2 0x1ba2267c43d0f8a 0x17447680771342 0x26b41bb84cf0252) (w 0x1f144068797091a 0xc241ec443d887a 0x27c2267c399072a 0x17409280870bb2)) (q (w 0x20344098131099e 0x14f429b848d0f2e 0x5e447c82df0a2e 0x16822ecc43d008e) (w 0x133c21789e310d6 0x200c27981310e0e 0x176425287950ffe 0x66c29b853d087a))) (q (q (w 0xddc16f851d0a2e 0x5e402388f9091a 0x279c0a4851c85bf 0x5e409281898312) (w 0x1224485443d85be 0x23d22fdc4570bb3 0x3f407c84890916 0x10640c4830f08ae)) (q (w 0x10f41cc83950642 0x62616f8179008e 0xc3421ec8f708c1 0x12bc2ac486b8832) (w 0x1fcc37284f3076a 0x17da257c7e90fde 0x1ba43d7895d111e 0x27c25784a7101a)))) (q (q (q (w 0xca4198803103d6 0x16c0db80110842 0x3f407f80f90246 0x1dbc42c846101b6) (w 0x147c24784630312 0xbf443585370a7e 0x122c244851709be 0x279c28e8149008e)) (q (w 0x25ea02dc17905be 0xb7c02d809f88a2 0x1a6c4ae86e880b7 0x17dc3e285d70262) (w 0x203439587af1126 0x1dbc42c8047094e 0x36c0c489e70a2e 0x16c22e80f101fe))) (q (q (w 0x1562447c2df02f2 0x175c257869b0962 0x90c3e088e90262 0x1fcc3d584f31126) (w 0x223c3f487ef0e4e 0x3f407f80f1036e 0x14dc02d845d01b6 0x145c0a4851f0a7e)) (q (w 0x21643b789e70a3a 0x62416f8179008e 0x140c0ac824a80b7 0xf5c0db8333051a) (w 0xbf403880810042 0xfb41f385b10022 0x14dc29e84190822 0x52402684df0a7e)))))) (q (q (q (q (q (w 0x147428b846108ba 0x62402d89e7024a 0x16e16f8179008e 0x4040bcc3ed08c1) (w 0x5742ca88ae8313 0xf5e203859485bf 0x12be16b890104d5 0x3ce24780f308b5)) (q (w 0x26f2258c4f10665 0x147c2e9488f82de 0x6e246fc5770ba7 0xaec12548f585be) (w 0x242e4e1828f1203 0x24de231857f0b6d 0x19b435984bd0b8a 0x40422d495d885e))) (q (q (w 0x115c18485d892c7 0x1a84346497b8732 0x144c4f1c621135b 0x27ce0d1897913e3) (w 0x16ca4fac8130f5e 0x7d24fbc5b904ca 0x7d24fcc1d503b2 0x16e44fdc1d303ae)) (q (w 0x62c0fa49fd93f2 0x62c015817a93ff 0x25ea500c1f503f2 0x106407e80f90eb6) (w 0x1d6e187841f0252 0x1d463aa84a50ea1 0xb8433e86cb12b9 0x1dea2f0c5e109de)))) (q (q (q (w 0x17840b2816f13be 0x1f0c09887070dce 0x234407587291126 0x1eb43ca80db008e) (w 0x201402d88010992 0x7e43bd495d894a 0x1b9c2f0816502de 0x224c3e181310e0e)) (q (w 0x257402880ed0e52 0x20143ff87ad0992 0x11c25288010f2a 0x249406d82ff00b6) (w 0x178620f81290ea2 0x25764ef805103f1 0x13bc13486fb0d05 0x25ee4ae877c8df7))) (q (q (w 0x1bec501c16502de 0x204c3d784c90486 0x17844078797101a 0xe6c3ad8751124a) (w 0x16c023830f072a 0x178620f812905fe 0x202c502c86b05f9 0x1fb45024a078eaa)) (q (w 0x122c50384a70e9a 0x178424684570912 0x16522f0c419008e 0x1d362dc85b304ca) (w 0x114c17b8a0586de 0x11c24683590fda 0x2812503c05300b6 0x23e41ad82f706da))))) (q (q (q (q (w 0x25e247cc05b008e 0x68c277867f8cfe 0x1cf43a284c902de 0x1d043af876b13c2) (w 0xc3c49080110ec6 0x16c25284a7140e 0x23e407c80db05fe 0x107c09485e100a6)) (q (w 0xbc4fa897a940b 0x203440988d70992 0x281407f880f0f2e 0xcd402988f901f2) (w 0x107c09480db0bc2 0xb0c2db45e180b6 0x5dc2cf81630afe 0x1f144ae89fd0d66))) (q (q (w 0x224c211877d0bae 0x132421089f50bee 0x1ebc46b872b137e 0x203c3cb880d1026) (w 0x36c2f0805b0eaa 0x241407880f901fe 0x90c13f45f7808e 0x17443b986210eab)) (q (w 0x6ec2b2868d03ea 0x147c0ed85490a1a 0x101c2db85b3052a 0x240688421111a) (w 0x241407f80db00b6 0x281c1cb8349008e 0x114c22a85f7094e 0x178419a805311f2)))) (q (q (q (w 0x444f0894892f7 0x14c47c80f912f6 0x2944ec808a92f7 0x167c13682690b0a) (w 0x17ac35986030c22 0x25442eb85cd02fe 0xf1c34386890dc2 0x147c0ed85490a1a)) (q (w 0x1c042db85b3052a 0x1084211888d080e 0x1ea400889bf0026 0x1d1439087430f62) (w 0x25ec0ee816f13e6 0x3e407f80db00b6 0xd24023890501e2 0x17dc2538a07072e))) (q (q (w 0x14c47c845308aa 0x1e12045c5e1066a 0x6ec2b2816f03ea 0x26c40ed854904d2) (w 0x101c38885b70b66 0x26fc1218421111a 0x22c3b189b18f6e 0x241407f80db00b6)) (q (w 0x281c1cb8349008e 0x114c22a85f7094e 0x178419a805311f2 0x1ed44f9897a8117) (w 0xcd402d808b1056 0x14c47c80ff01b6 0x1a340d185108117 0x18840fa85d10f06))))))) (q (q (q (q (q (q (w 0x152413f81bb0aca 0x16cc14a851f03b6 0x108444684070b6e 0x1d7c3da89bf0486) (w 0x3fc06d805b0992 0xe5c1a48047120a 0x11542fb84a7140e 0xcd402988f908a6)) (q (w 0x20aa045c08b0bc2 0x16c04587631362 0x11c48280ff01b6 0x129c50383970692) (w 0x23e422984550bee 0x22e2f0833500a6 0x68c28889e30501 0x6ec2b281f50f12))) (q (q (w 0xa5428f81db0a92 0x223420385b70b66 0x1dac3dd89bf0842 0x3fc06d805b106a) (w 0xe5c1a48047120a 0x11542fb84a7140e 0xcd402988f908a6 0x18844b4497b8bc2)) (q (w 0x1a340fa85d10ee2 0x152428681bb0aca 0x16cc14a851f03b6 0x108444684070b6e) (w 0x1e743c689bf0992 0x25ec045879f0e82 0x129c5038349072e 0x114c22a89050bee)))) (q (q (q (w 0x36c02988f901fe 0xcd42f0805b008e 0x17de25287948117 0x1d0442c879712ee) (w 0x143423185d28c43 0x1acc34484bd0b8a 0x18442eb85cd0cda 0x5bc1cd826d0c1e)) (q (w 0x1dec1cb84c9085e 0x200440287ff0e0e 0x178402d8047091a 0x544ec45d3894a) (w 0x13bc12a80bd030e 0x3642e285a10a26 0x1acc344868301ae 0x175c2e685d10bca))) (q (q (w 0x9b430786110c2a 0x1de4264842f02de 0x1f543f587ef0e0a 0x27443b787f10e96) (w 0x129c2e9897701e6 0x31c19a805b008e 0x1545008621083a 0x4a406880cf0022)) (q (w 0x240414940158116 0x147c0d185b50f5e 0x1734344850d0a26 0x9ac4c786110afe) (w 0x204c47d877d0992 0x280400a880f101a 0x16c023801100aa 0x34406780c7066a))))) (q (q (q (q (w 0x5604586210252 0x18440c3c6c50d11 0x5bc0d1826d0a26 0xa4c26489490e8a) (w 0x1d8c3af876b13c2 0x5400681490296 0x31c06780d10c42 0x16c19a808b0252)) (q (w 0x22e4f68128802b 0x95646b84a71295 0x161427c819f029d 0x17142d089790bde) (w 0x1914359861d0b7e 0x184418285d70b9a 0x59413486fb0c1e 0x1c1418983310062))) (q (q (w 0x1014245842305fa 0x1d2c00984570842 0x13243f687eb0faa 0x90c1cc84a70fde) (w 0x16dc2bf89b88b8b 0x1acc30f827f052a 0x1a9c35585d70b9e 0x17141ed809f0afa)) (q (w 0x1fbc3d584c90486 0x16c02384a70fe2 0x3fc06d876f10b2 0x3f407c825501a2) (w 0x541cc848d0116 0x15fc2da42558bc2 0x14342bc82950a3e 0x187434486a904fe)))) (q (q (q (w 0x1bec308837d0b9a 0x13241218a0304d2 0x203c40687e90f5e 0x22c06d80ff04aa) (w 0xe6424688590ede 0x178402d8047002a 0x9561df8396802b 0x16e22e2c5650a91)) (q (w 0x178614a85d38a3e 0x1a222f2c5d504f9 0x187e28981e513ba 0xa3c16082b90275) (w 0x13cc34d889c8c43 0x8240f286010bae 0x1bee03b813a8d1b 0xa3c16087ef0572))) (q (q (w 0x1ed425284a71242 0x1c00a8047101a 0x23e637d8014911b 0xae447c898b0919) (w 0x272414782c10172 0x2c0ee805b008e 0x253c21048f9801e 0x8241c785d90f72)) (q (w 0xcf41f6846108b6 0x23e43d687ab0f66 0x7ec0678015008e 0x1eb219ec4a7094a) (w 0x129419e80f91242 0x274c3e2433d800e 0x23ec14a82b904d2 0xcf43d78925051e)))))) (q (q (q (q (q (w 0x174023816f03ce 0x22340078007002a 0x1dc4928620867b 0x3c19e88590f1a) (w 0xcf600a8047000e 0x1d0442c807d1329 0x1eac25387ae8c43 0x44025807d1216)) (q (w 0x1d0600a805b008e 0x1d1442cc0ff0525 0x23923a2c14b0ea2 0xddc04188eb094a) (w 0x20c3d5448d891a 0x543d78741094e 0x3fc48547418e8a 0x16c023848d0e82))) (q (q (w 0xd623a0c745002a 0x118422d836d0df6 0x1bee005801500b6 0x543fc89930f29) (w 0x23960b782688ea3 0x1bec3a884a50f2e 0x8dc05c82b90582 0x16c02389c3051e)) (q (w 0x184c4468745002a 0x1d0419e86050b9e 0x147c28646fb83ba 0xe2c3dc83350ace) (w 0x13c427983ed08c2 0x132427587ad0f56 0x1eec0b784a5094e 0x5437d878d0f5e)))) (q (q (q (w 0x180c2e68689111a 0xcf430285cf0d02 0x1eba19ec1dd0e82 0x3e407b87ad094a) (w 0x68c3a0833d0e8b 0x20ca3a8c19b03ba 0x79c1da81fb0ada 0x173c3368605097a)) (q (w 0xcbc30786130bae 0x10bc121842104d2 0xe2c1c784630bb2 0x118422d87110f6e) (w 0x1bbc07c83ed11f2 0x20c03b89bf0022 0x5bc40087f100fa 0x20ac41a84a5094e))) (q (q (w 0x203c3b1881d0f3e 0x16c023819b0ea2 0x21423a8c01500ba 0x20d44ce816f0486) (w 0x5402e879f1056 0x1a3441c488d80b6 0x132428f86f30ace 0xcbc34485130a22)) (q (w 0x267430184370b9a 0x122419a875100ba 0x10841c58077008e 0x116c1b68359071e) (w 0x118400a800b00b6 0x159a475c3ed019e 0x12f428888810a3e 0x175c2e6866d0d12))))) (q (q (q (q (w 0x20b247cc6010c06 0x7940fd82090ada 0x1bb42ec832f11f2 0x5402e80471032) (w 0x15b247cc42308c6 0xcbc30f87a103f6 0x1b7c21b84c90d1a 0x17447c88eb0f46)) (q (w 0x11c24483350ea2 0xe3c210838b00ee 0x16c22d836d06b2 0x33c23080150016) (w 0x223c409443787da 0x10dc3cb880d0c3f 0x1d4400a805d111a 0x12944478804886f))) (q (q (w 0x187e00a805d0c3e 0x1a3640684a50ffd 0x20022fbc5f70f2d 0x17dc30f880f094a) (w 0x10de02d84370d1a 0x25e440984a51009 0x267430185cd0c3a 0x36c07c868d0bee)) (q (w 0x1d4400a805d086e 0xcf437d87b6886f 0xcf621b874500b6 0xb7c21bc4090b71) (w 0x57c0e988af03aa 0x2c007833d0372 0xb7e0ee805b008e 0x3fc4e1815d0495)))) (q (q (q (w 0x52402681bd0372 0x4404187f0837b 0x1fba19ec80f094e 0x223c2fbc80d094e) (w 0xcf400880830ede 0x6f43a0862100ba 0x77402d8015091a 0x26740b78850867b)) (q (w 0x1f43b782430bee 0x1daa2fbc01500ba 0xcf43b1875f111e 0x12340de87410bee) (w 0x7743a882df0c42 0x6f600a805d00b6 0x18e416fc6bd0cb5 0x123617783e3067b))) (q (q (w 0x12f42c1857d0756 0x173c33686b30d56 0x1294343868b0bae 0xed42798560897b) (w 0x1dcc12184bc8ac3 0xb8428f828f0a1a 0x15843c3894f0ace 0x108447a8313065e)) (q (w 0x118c24485d9085e 0x4ec19a838b071e 0x3cc230845b0dfa 0x28407c83ed0992) (w 0x1ddc3bf86dd137e 0x1e0c4a487850f02 0x21c03b873d0f12 0x238c48f88bb0106)))))))) (q (q (q (q (q (w 0x192425284a71312 0x5402d8047037a 0x11e35e864e802b 0x16e17783450c72) (w 0x1fda079c1350029 0x120446e41bd8b02 0x12261e184c4868b 0x12f604180871291)) (q (w 0x11822b0c1fb03ed 0x5244e445f7869e 0xae42db461f8526 0x19262b687ce8c43) (w 0x1bc2327c20909e2 0x81c32dc787040a 0x210c32d468783ba 0x1a2e0b2826c8cb7))) (q (q (w 0xa4a346c5210b59 0x210c2ad46ab8336 0x175c2e788e90d3a 0x147c2ce86b30d6e) (w 0x1bee2db85b90afe 0x13cc37d84c11269 0xa5415187cb0fa6 0x12a407287c104fe)) (q (w 0xaba37dc7c9002a 0x160428f85791396 0x1e3c3e889e70a32 0x1f0c1f6845b08c6) (w 0x1ec3e080110952 0x1d240438081024a 0x2352157c6a70c1e 0x115c22e80b701fa)))) (q (q (q (w 0x1d162b387ce8e83 0x4a23a8c2d10519 0x423b7c0830056 0x4a2428c053016e) (w 0x12a43e1888d88aa 0x144c1be84ee91bb 0x17342e786890d02 0x68c0f486030c0a)) (q (w 0x334426437d8992 0x14842ae40cd9086 0x238e35c86808d13 0x23ae3e083bd11e5) (w 0x1c8a479c48305f9 0x247447748f58546 0x19fa47cc377019e 0x7d427687a70336))) (q (q (w 0x62c27980db124a 0x5f40bd87d10252 0x108417f838d0f96 0x23e43c781650e92) (w 0x23ac21983c30f9e 0xbc210467f86ee 0x23ac219867f0056 0xe5233fc01506ee)) (q (w 0x23ee0be88f9810e 0xe4a480c67f0e92 0x2404485c027005e 0x12fc22b467f8cfe) (w 0x10f4015802f0842 0x129c25487c50f86 0x10f63a4867f0f82 0x247233fc3090721))))) (q (q (w 0xe62480c7c10106 0xbc1cc491d8832 0x1f04480891c923f 0xf9c1f487c30952) (w 0x242c47d491d887a 0x24743a487c111d6 0x5f403d809e91f7 0xfb43a4874111aa)) (w 0x10f447d84a90f86 0x1217 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(10,1835103),(35,3187019),(45,2028463814962558657141726528421898),(69,120410080493710),(79,121510733439118),(102,3894653490560290967935591028932622),(121,1581151),(141,4442367694539179909732254937342050),(188,120410080493715),(195,3416427),(196,120410080764051),(198,1139544862318485724),(202,7637749276568598986887),(222,1135020363647705166),(224,3416435),(225,13651108582383788974135),(298,1085481323140268174),(312,1573049),(314,1515693),(343,558102131717371236283195175447988045086770),(359,76171218835662161023672476),(362,1441220604597854256),(367,3187027),(369,1058448728581857422),(414,2777413),(418,8412728729038447321295),(446,2332742054721694262400277683683342),(477,932357836364718222),(491,134705477001396),(539,1139545411738575036),(542,7748542343647064744000),(543,1396172513025056790),(580,1085491220020134095),(582,247615211787444229074806390802),(599,292766964819312662),(600,7969930299079226622057),(606,932325396812218414),(615,72543814250580058970390670),(627,3023169),(665,2515288693821595292415957181939756),(688,96218408665137),(705,206715904262229),(738,71637488915328902368731308),(741,15089887040847405711394),(745,139102986403949),(746,3547451),(748,1139536064883155144),(752,139102985756733),(753,8634062628074497925258),(754,1950091627960090666),(763,1058466323049865370),(765,9335079442422691348680),(771,2482270),(772,3547439),(783,8633918497494601515146),(784,1139544860908855483),(786,1711498158918041660),(794,3547457),(804,8560226104488653357120),(807,515041091275786523652718452753),(812,3514703),(813,8855301942176215736369),(816,1058466322848465038),(824,226506979467352),(825,3514721),(831,114363102478537),(835,1080943079768596527),(836,13577366650333239574576),(837,170435509936150),(838,14020088508102268911676),(847,24763703344),(849,76473265962754263198695580),(853,102816283836459),(871,3440734),(873,3506270),(893,3501478356956087420056416114280501749830008861),(928,8117553791814157254720),(930,8707908152266553425984),(934,1139540463399436500),(936,623979815139066190117922373786),(938,11585073225236054728730),(941,9335038903428438352014),(951,113810661916807),(1055,8264925050529462878257),(1056,13429788191944845393964),(1057,864786795631353905),(1058,196819561537603),(1059,196819561537571),(1060,1026940026280878284),(1061,113813011112078),(1062,111228259737975696124600400),(1063,3383655),(1064,950371132678299782),(1065,123152886472800),(1066,15033221209),(1067,2398346971951317467150),(1068,120409074057386),(1069,131956428636249),(1070,29058670640),(1071,3449209),(1072,3088705),(1073,3088753),(1074,175929444278289),(1075,123153691877472),(1076,3383599),(1077,986399382559056034),(1078,3088737),(1079,1697910392141578320),(1080,1693417239149863000),(1081,3383390),(1082,11142315338119445266446),(1083,3137913),(1084,2891870),(1085,53332622901328),(1086,3383611),(1087,2892091),(1088,1080943082252017745),(1089,3481959),(1090,1914086473058533414),(1091,14351864145614343323654),(1092,777520042879238915782403833882),(1093,1058466873409683663),(1094,986404330495197326),(1095,34760565381055563520401422),(1096,3137905),(1097,4243043903368260198426),(1098,3514641),(1099,1058448728514674830),(1100,11142297321521979711530),(1101,8892357580805304344780),(1102,13577312602189237444625),(1103,139102985822269),(1104,8855419025868775497821),(1105,8855139778499468304443),(1106,12987016787982040104977),(1107,11142315338119512449038),(1108,15637995688),(1109,508966138500808752),(1110,72846340947968885637120134),(1111,139104596893867),(1112,1445688469694529562),(1113,8154325639884241059904),(1114,1139543212648366288),(1115,7490080713748104462364),(1116,1139543212648317130),(1117,78620316319790),(1118,309520072913306433269021466653),(1119,194068164870192),(1120,3481935),(1121,3449143),(1122,1445724207648047164),(1123,209461327659056),(1124,3383643),(1125,2892123),(1126,2842939),(1127,3416379),(1128,981864992377716826),(1129,1134987379708313724),(1130,864771402066083904),(1131,1008886590141939808),(1132,837749804301860922),(1133,10810242433341123526722),(1134,522472056648001260758321717312),(1135,111834973357709642949214290),(1136,1139536065151606984),(1137,3449191),(1138,1396172513025081391),(1139,3481903),(1140,123921353510468875121475610),(1141,8301989711202151415872),(1142,1008884938055467054),(1143,113813010702478),(1144,8412728724089973891272),(1145,8412728729038447345864),(1146,7084252354570109820987),(1147,120407396147334),(1148,114363102478511),(1149,68009530702711613788110912),(1150,3383607),(1151,21542895704),(1152,864771402401169472),(1153,176475307556886),(1154,16980418780),(1155,80273610948662),(1156,423364756406321166),(1157,68009530702711616405495872),(1158,3416445),(1159,113811198787734),(1160,1139516821147631770),(1161,113811266068650),(1162,14315123807345938333762),(1163,16980418748),(1164,1135006073687965820),(1165,120409073827982),(1167,932356184748441735),(1168,102814740168794),(1169,1058448728581857446),(1170,102815210102918),(1171,1085473625686343855),(1172,4243016879570600378394),(1173,27649802328),(1174,3383631),(1175,2892111),(1176,3416411),(1177,114363102470286),(1179,139100838338653),(1180,3432783),(1181,1134992872366907451),(1182,51681409073200),(1183,837755299443515453),(1184,837755300248821821),(1185,9297942725251046023214),(1186,9298212941231439749181),(1187,1612350795918393382),(1188,783706608773414958),(1189,927821796849270862),(1190,1085497267870630056),(1191,132505715417264),(1192,517521504752677636828984098951),(1193,3481969),(1194,9298167939323382202461),(1195,129206173802669),(1196,1135039063399211180),(1197,1080987070167130256),(1198,8633913992245169840270),(1199,3383659),(1200,3088747),(1201,990912328639144083),(1202,120960977617083),(1203,9298217484421070184602),(1205,175926222905361),(1206,129207784038539),(1207,3449203),(1208,8892375592454631850127),(1209,70730204169238078947442826),(1210,8634058125023820988551),(1212,11585073224686030372890),(1214,3383667),(1215,3039553),(1216,132506721845357),(1217,76171219020309195453202601),(1218,114363101986951),(1219,986403778591932555),(1221,8634062630277010899082),(1222,70730241067212230855090314),(1224,7637699726526800527495),(1227,25569009724),(1228,563013731270271036),(1229,563013731270271005),(1230,11142297321521912561678),(1231,119852807610407),(1232,3800322043399670734862),(1233,1711436585595797564),(1234,3399991),(1235,292766414727782426),(1236,27649384508),(1237,113813010628743),(1238,3481963),(1239,10335928343),(1241,27649704024),(1242,936862532081139847),(1243,113256207949902),(1245,13208332681418425950255),(1246,34760565182894980355899406),(1247,10872873098),(1248,129207784136843),(1250,102816753819802),(1251,1135037413930401964),(1252,70729060331475776149078154),(1254,563013732344332380),(1255,1666400589322010674),(1258,3186947),(1259,2028404384168011861222355525255174),(1260,17780452848007417922643620327522975750),(1261,37783211921945866992328730),(1263,8633913992245169733770),(1264,11745386638),(1266,562985691508981786),(1267,227),(1268,65590756609175737089507463),(1269,1139543212648317098),(1270,120410080493719),(1271,206715770167384),(1272,1418692713071067178),(1275,139104060407989),(1276,130303873360014),(1277,103915594293390),(1278,1139531663749259406),(1279,788223404620963982),(1280,788223404151070862)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2522281,get4 s2522281 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2522281 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa8c2bf85b70fa5 0x1aa413f857b052a 0x9a430885cd0c3a 0x3c43d387230486) (w 0x22c04f80db01fe 0x1f0c3e8890b004e 0x1e3c0b288fb0952 0x10f600a843d07b6)) (q (w 0x24943d389290fa1 0x1544df812901b6 0x5943a481f50336 0x5ec0c5843d0f1e) (w 0xbc3a4818b82fa 0x12142a685188d53 0xd6422d88ad13ce 0xc940f881ef02ae))) (q (q (w 0x5f40bd82f105e6 0x441f6838f0622 0x116a0f7c02f009e 0x3e40f748fb86da) (w 0x129c25487c50f86 0xe3c02787c10022 0x1d243e4802f0d52 0x12fc22d41ef887a)) (q (w 0x1f0c1f680f90842 0x1f0425384a90f8a 0x440be89bf010e 0x7bc21e8749009e) (w 0x1aa607c812882fb 0x5f63a4817d0315 0x16720c5c15d0469 0x1adc13484eb0ae2)))) (q (q (q (w 0x175c2e7860f0cfa 0x5942b8c69b0d3a 0x1ade3c787cb0fa2 0x21342af81fb05c5) (w 0x4a409781030d6e 0xf9c3e5835b09e6 0xf1421987cf0842 0x140f788eb0786)) (q (w 0x5f40158027000e 0x10f41b5839b06ee 0x14242ad46b7802a 0xe5a284c1e309d6) (w 0x5f401381ef0d6e 0x27bc27887448d6f 0xdbc2eb86b30b42 0x130c13482fd0c1e))) (q (q (w 0x90c2118433086a 0x3fc22a87a70842 0x1f0c09487d10f96 0x1f0425384a90f8a) (w 0x5f4013802b0d6e 0x5943c7843d03de 0xdf43e6417d8f92 0xd343e0816f00ce)) (q (w 0x7dc17e83970eea 0x27a419884330986 0x5f43e480310842 0x23dc3e587d10f1e) (w 0x543a481330dc6 0x7be09480ff0f4e 0x66c03381f90ee9 0x187432a89790702))))) (q (q (q (q (w 0x184430985cd0b9e 0xcc63e8878f02fa 0xa8404b80d3021d 0x16fc2f7814f00b2) (w 0xe0403080030b7a 0x187412685cd0ca6 0x17742f5897902c6 0x66c0d581fb043e)) (q (w 0x23a40fc81f70bae 0x5ac0b780c90eea 0xd64198826904d6 0x13141cd836b07aa) (w 0xc3c18684130f82 0x1e9c12181ef05fe 0x1b8c39187030026 0x14c47b845301fe))) (q (q (w 0x4a4099812f01b6 0x1efc3a387490f92 0x5419a817d0f8e 0x7be3e587d10f1e) (w 0xcc621084c3072d 0x90c3e9858113b5 0x13143d3846311c2 0x104c1c48309124a)) (q (w 0x4bc3918331061e 0x12a43e0812901b6 0x1d243e481ef0f86 0x7be3e8878f002a) (w 0x1dd4426816f0ae1 0x264401e819503ee 0x1f3c279812910a2 0xe6c1de83c3078a)))) (q (q (q (w 0x5f43a487c1072e 0x1f2c3e8878f002a 0x7bc46e81ef0832 0x15ac0c98504832b) (w 0x12a43e141ef8ace 0x10d417e43318f82 0x1604495437d8866 0x16cc30787d30bae)) (q (w 0x91c11b83d704d2 0x5bc4de87a71392 0x1f243c787d10f96 0x108c3e687750e92) (w 0xdbc1a584c5024a 0xe2c027805d06da 0x65404383771202 0x13cc1b3852e887b))) (q (q (w 0x7fc27681cf0126 0x191c0a7830500b2 0x16fc2e185ef0d22 0x32c00185bd0b82) (w 0x9a413680e30476 0x198c30986810896 0x17342e785dd0bfa 0x180430186050bae)) (q (w 0x66c0b1899d02fe 0xa4c15f82950576 0x1d1c3a487c9051a 0x5bc3e887c70f7e) (w 0x14be3c785a30f96 0x112c13489a50cc5 0x14bc3d380e50486 0x1c8c25087030626)))))) (q (q (q (q (q (w 0x214405c812f05fa 0x108423183ff07b6 0x1f2c0b7837d098a 0xd6c283878f0fa2) (w 0x1dd437180a1087a 0x21c03b80831202 0xcd43a487c90f86 0xe3c1bb804f00ba)) (q (w 0x108221ec1950716 0x15c6227852f86fa 0x1f241c7843d0692 0xdf426245bd832a) (w 0x16f43e4843d0692 0x10f600a81950716 0xe9c2dec51f0e89 0x194436183810b4e))) (q (q (w 0x1acc35a85d70b9a 0x90c14987a68703 0x1b042eb82af046e 0x159c28f85150b4e) (w 0xe042ce84f30f9e 0xd6437180890b02 0xc9409984631166 0xc4422d82f10642)) (q (w 0xbfc20c802911ee 0x13c02e83350e92 0x1f0c25387c5032a 0x1f2c3e8878f0952) (w 0x15c2157c43d0f82 0x49422d438186da 0x3343e745718702 0xbf43ba83cd02de)))) (q (q (q (w 0xe6c1b5809b0102 0xf9c1f684c511aa 0xabc1c085710822 0x1f143e1878f0f96) (w 0x10f43e084a70952 0x1f240ca805d009e 0x1d040928030819b 0xbf4262845d065a)) (q (w 0x3340be87c906fa 0x1dd4033888e832b 0x3f407f87a713be 0x145c37187cd024a) (w 0x279c47583730796 0x131422e878f0f96 0x1f441f3817d0822 0x115c06683e7032a))) (q (q (w 0xe420cac015019a 0xe6448083e911d6 0x1f0406684a50f8a 0xabe0ca87c30952) (w 0xabc29783b70721 0x12a425287c10f8a 0x3343e481950f86 0x23ac1ff852e832b)) (q (w 0xbf2157c3710f92 0xabc00a432d87fe 0x3343e08391032a 0x13c427985bc855f) (w 0x1acc360859d0b4e 0x6c44ce87748703 0x1f343d3851d0336 0x15dc2bd84c90486))))) (q (q (q (q (w 0xe042eb86010d4e 0x1f2c02e84c10b02 0x27c3e889e70f1e 0x22cc241852f07b6) (w 0x129c25487c50f86 0x118c06687c9055e 0x12044794195832a 0x13b40fd864e855f)) (q (w 0xf2e300867d03ce 0x12a43e1886b055d 0x65406687490f92 0xf2c2eb8380855f) (w 0x1f443e9816f0b02 0xc2447087cb0f1e 0x1b8c23182ff0f92 0x17447c80770eea))) (q (q (w 0x33415787c1072a 0x104c26242af832a 0x115a157c195055e 0x3360ca80cd0832) (w 0x1a6c42685610abd 0x90c37d861b0bae 0x4bc27987a70e46 0x1f2c3c787d1124a)) (q (w 0xf0c18781290f9e 0x12a43e0838d078a 0x5f43a480cd0f86 0x1304157839b032a) (w 0xe3409440cd855e 0x336066801482fb 0x6563e584c90f99 0x1432157c749137d)))) (q (q (q (w 0x13143e2438191be 0x18143418508871b 0x175c2e785d10d36 0x9b430786130c2a) (w 0xf2e104816f09e6 0x66c28e8353137d 0x1a6c2eb860103c6 0x1b8c3e78209109a)) (q (w 0x3343a483c50786 0x5bc0ee89e7002a 0x10f61cd878f0f96 0x23dc284c35508c1) (w 0x12a43e189bf01a2 0x14be066841d0e92 0x1f0421e8127072d 0x10f6066841f0a5e))) (q (q (w 0x46c39188bd0f4d 0x22cc24384530b02 0x12b4066841d08c6 0x1f2c264878f002a) (w 0x1f3a08dc7c30fa2 0xf141e186e30796 0x1d244df807d072e 0x33420f8015018e)) (q (w 0x10f43e687cb0f1e 0x116c08d84608797 0x12a43e180d111ee 0x10f43e683cb0f82) (w 0x46e066841d0e92 0x1441cc84610661 0x26fc03d8a0100aa 0x33420e841f0e92))))))) (q (q (q (q (q (q (w 0x1442066c11b0eea 0xef4478411b935a 0xf2e04383988663 0x10f63f684a90ff9) (w 0xbbc00189d50c71 0x8e412089d68a5f 0x5460a880108473 0x158646884a91295)) (q (w 0x1e4a2b8c3cd05f9 0x1c1a2dec7950952 0x53a2dfc7050952 0x101c2d945c391b6) (w 0x173e45f84b68b9b 0x16da2e8c34f0721 0x23ec23045d7890a 0x16ec43b859e8bd7))) (q (q (w 0x12da300c5810bfb 0x24c4366460390f2 0x11162dd84450c0b 0xcde19b83410a5d) (w 0x116c22b805306b1 0x183e15682d68683 0x152a309c8ff05ad 0x3fc146454b86ea)) (q (w 0x144c13d857c8c2b 0x106c20a840c84f7 0x18e6290850c8c37 0x7ec327c4f10ad9) (w 0x15c2328c2db0b42 0x7642a545718792 0xa2a2a5c56d0ace 0x168232ac25d04ca)))) (q (q (q (w 0x198e279842f10de 0xe5233ec9ff03f1 0x145a341c0530096 0xebc2ac46a78a7a) (w 0xa5414746b589ea 0x8be11787748d6f 0x12ea37dc3a30ab1 0xe8c3c34741873e)) (q (w 0x1b342dd47458976 0x214623d86028e93 0x11ac3c582c10e39 0x11a4301486b88d2) (w 0x21de21786fc90df 0x16ec36186c50d99 0xbba366c5a70d87 0x1f409446438c86))) (q (q (w 0x22f609983d4911f 0x16ec14185d50da9 0x21c44318558917f 0x186631b861890c7) (w 0x18de2dd826b0daa 0x23da46dc1350ee9 0xa41c8473d8e7a 0xa8c13f48dd872a)) (q (w 0x1b4636885ba91bf 0xf0c46e48e98d42 0x23c6362874891d7 0x131247bc12f0e39) (w 0x16ea47dc37506e6 0x13cc27448919122 0x18f631e82ee91ff 0xa0430ec8f10c39))))) (q (q (q (q (w 0x242e4a182d691e3 0x14ca320c64105dd 0xcf417745338392 0x199633a8664867b) (w 0x146428b805506ad 0x9fe30e827e923b 0x1a0230ec86105ad 0x21e425c46819272)) (q (w 0x195e4748656924b 0x23a62dd8605088d 0x16ec36486cb1365 0x16ec30284488d93) (w 0xf14426460581ca 0x13842ca46cb8736 0x165e27085968b2b 0x6da125c14b0495))) (q (q (w 0x5240dd41b78292 0x6e60a481b88377 0x164a0bdc14702f5 0x52c124459389c2) (w 0x152626f85488493 0x1532281c4dd0a05 0x137c2a3454d89be 0x141626e85048a8f)) (q (w 0x12f232dc2d30cb5 0x13841eb44bd80fa 0x13fe26a84fe87af 0xc1a2c7c4d90b1d) (w 0xba41a3430785ce 0x14d626b8534868f 0xf8a298c4d70a61 0xbac1f243e385d6)))) (q (q (q (w 0x5d609f817487cb 0x132a182c2e70609 0x51426644cb828a 0x171626f85c4899b) (w 0x2762494c9e11401 0x105c4f4492b8282 0xcde1748336882f 0xa437c4a510dd)) (q (w 0x172400145c78b8e 0xe2e080028b93 0x53a2e0c5ef029d 0x17cc0a745ef8be2) (w 0x53e2fa814e8be3 0x95a0e7c5ff039d 0x18ec17742578c1a 0xbbe31f82ee8be7))) (q (q (w 0x12aa18fc64d063d 0x1b542dd44ab8cd2 0x17b636285ec8b77 0x95a0e7c6c5039d) (w 0x1ae42f342578d8a 0xc7e35c831e8bcf 0x17a22efc6a10bbd 0x1af433b45e98cea)) (q (w 0x17fe35e86448beb 0xa2fcc6bd0bf1 0x1afc2f740038d7e 0x17ce35f85f28bdf) (w 0x17c2306c6b10c79 0x1a6417745f18d32 0x171e33585c685df 0x172231dc66b0c81)))))) (q (q (q (q (q (w 0x51c00845c98c52 0x5560aa8010828f 0x420a6c14d0021 0x524008413d827a) (w 0x52e0a580108293 0x420a9c1530021 0x1d7c00846298eb2 0x18fe3b580108c7b)) (q (w 0x42320c7670021 0x1d8c00846458e36 0x4636d80108c9b 0x58a004c00902c5) (w 0x3c0b1400d801a 0x58e17684ca801f 0x58a265c2ed0999 0x134c265416389a6))) (q (q (w 0x13360c788a88997 0x51a2e2c3730b89 0x14142b64669805e 0x19ae4e381d902ae) (w 0x39446f467583de 0x34004814a8cef 0x1a8607289a68d33 0x1d22358c29b05ad)) (q (w 0xcfc22246b99262 0x1af642182da888b 0x4d409986bf8eea 0x13dc27c85c28d8b) (w 0x1b6e02881b88dab 0x1c6e00580b70c3d 0x15723acc8730c55 0x210c34f475f9122)))) (q (q (q (w 0x1d8e2a081ee8d3f 0xe5c1c8804f06b5 0x15b40ec89c6809f 0x26b436847678ace) (w 0x1dae3c287870c72 0x22a62db81db0a91 0xe6c1e288430ab9 0xaae15585ca91bf)) (q (w 0x1572448c8910ab1 0x1d6416d493592a6 0x25a62e4867a9273 0x6e232bc6570705) (w 0x21842d04977809a 0x7ec278897b85b6 0x25224c4c56b0ace 0x263e006800f0012))) (q (q (w 0x116a3afc5210ebd 0x264e06d899187b6 0xe124cac36b08ad 0xcda1c2c0650606) (w 0x2314307499d87c2 0x118c09a87751286 0x1e2c2c084930e3a 0x1e0417e87890922)) (q (w 0xa2c07b824a918b 0x1d6416b49a5851e 0x26ce28f856a9363 0x16aa4dcc63505b9) (w 0x160423882ad118e 0x26fe0ea854c937b 0x266a4e1c5170a3a 0x27262c0877508e2))))) (q (q (q (q (w 0x1a6c16c85e111bd 0xf1442188730c56 0x1c7445e89c90f16 0x4d43ba88c5025e) (w 0x231426287890f0e 0x237e0138146917b 0x1e2c2db82951361 0x4d44e487751397)) (q (w 0x22f4203812f0e3a 0x1e24462878105fa 0x272629b891c917b 0x14c6298863b0d29) (w 0x183c47b41cb8396 0x4d43ba88730c56 0x1e14271850c91ef 0x15fc28f85370b3a))) (q (q (w 0xcdc2db85b906fe 0x196416b8385052a 0x1b4c31586b3030e 0x1e2c3c188730e92) (w 0xf8439d877f11ee 0xf4436e81350eea 0x1de41f884c50736 0xbf43c488c50912)) (q (w 0xc7c36743378f02 0x10c43c184f70602 0xe6c37e8337006e 0x1de426283d10dba) (w 0x13fa01bc8c50912 0x250a18fc5ef0d0a 0x1e1219bc5a3025e 0x15fc29b85770992)))) (q (q (q (w 0xcdc3c585b70b72 0x18ac0e082d7052a 0xdc3c188730e92 0x1e2446281350eea) (w 0xcde30089ca806f 0x108c20381350eea 0x1e0417e88bd006e 0x18e201bc789118a)) (q (w 0x1604264887112c2 0x1a0c46e8948870b 0xa6c4d8440788aa 0x3fc38e87750ee6) (w 0xf9c22d812f026a 0x1dec462878105fa 0x1a7c3654037806e 0x131409a81330eea))) (q (q (w 0x12a43bc84890f0e 0x1dc2271c77b0f06 0x1c743ba87731126 0x36c097813501fe) (w 0xf9c3c484e308b6 0xbf401b843309c6 0x1e2a01bc8c50f02 0x14ac2e144e38b02)) (q (w 0xa7430944ff8a5a 0x1a1615686128d07 0x24e234fc8a90b65 0x1b2e09a87751086) (w 0x24f2438c34f1385 0x139c2af48a9853a 0x4e435f48bd85b6 0x1afe13285b88273)))))))) (q (q (q (q (q (q (q (w 0x4e2462c2650b29 0x23142dc4139826e 0xdb428b48c58b66 0x25863c0898e91ef) (w 0x16e21f2c33d07c9 0xc1a435c46310d6 0x132428643078032 0x147c29b8785067e)) (q (w 0x126c24e82fc931f 0x12762e586968937 0x25822e6c4050b99 0x1e0a114c22d0452) (w 0x1734462422d931e 0x9ee13d844c8b9b 0x12ea4b0c5210b4d 0xe8c369867310ee))) (q (q (w 0x26c643b8602931f 0x8ba116c22d0f15 0xe9436e856b0ca2 0x19cc11684bb0736) (w 0x18d442f81870da6 0x11a42dd86cf0e92 0x21dc4c787871362 0xc941908566845b)) (q (w 0x15ac1958568845f 0xe0c183837e8657 0x8b61168788860f 0x159c2b4822907a5) (w 0x13c446282f305ee 0x16cc2bf82650b36 0xdbc1ac42298b72 0x270e1d1887a931f)))) (q (q (q (w 0x15e42bb80ab07c5 0x14e41a685169397 0xfb407a894893a3 0x1e2207ac45708ba) (w 0xe401849d38c02 0x1cf40688071061a 0xde436e84ef02ca 0xcd422e84bb074a)) (q (w 0xbf43c184c90a1a 0x15043c2834107ce 0x1e04114851f0a6e 0x238c23184ad06ee) (w 0x1d240c386cf10be 0x274c3c586d30ce6 0x19cc3a2822d0ef6 0x14ca01cc7890da6))) (q (q (w 0x13cc2ac855f06d2 0xda41b0850c8453 0x180c43b8038845b 0xcf619e89ca8073) (w 0xe21bcc58112c1 0x9742ca403990ee 0xa4c15f81b88a67 0x1d1615c828e8e7b)) (q (w 0xa3c4b0c25b0495 0x22d24eac29313a7 0x1802194c329065e 0x147c2b7432f8846) (w 0x18d430788da8adf 0x2e438d49d98b76 0x276e48587748e37 0x276a4eec1ad0a99))))) (q (q (q (q (w 0x277428b41398272 0x6b414749db8a3a 0xf2401b41ad856a 0x1e1a4eec4c5079a) (w 0x18d419789dd0272 0x1e2401c877d0b76 0x18d448541398f16 0x121c4a185ab0d8e)) (q (w 0xe43be813908c6 0x1e2c3c485810eea 0x7ec278856e865f 0x243416d859d0b4e) (w 0x1b3c3a4863510be 0xe43be84c10b76 0x118c3c587890b02 0x1b1e4f3891c8adf))) (q (q (w 0x1e144a1851f092e 0x24341bc85ab0b4e 0x118c2b787870e92 0x1e242c0832f0272) (w 0xe43be878b06ee 0xe43be81350eea 0xcbe2a088c48273 0xb5c2bf82950bad)) (q (w 0x236c2dd86350bfa 0xcdc2bf85fc86f3 0x4d43ba89dd0846 0x1af219bc0390efa) (w 0x1e1c2dd86350266 0x1df409a8775066e 0x1b1a19bc7890072 0x1adc16b456f8a6e)))) (q (q (q (w 0x13243ba85130336 0x3943c18773026a 0x61c31a844901b6 0x1b4c3a485bb0cca) (w 0x126438e8463067e 0x1df419b84850ef6 0x1ade3c481390072 0x18d401c86c50ef9)) (q (w 0x1e142b787870b76 0xcdc24a84850d6e 0xe43be813906ee 0x17f444f82d68073) (w 0x14741ba89be8273 0xcd41c043378a2e 0xe0622d845d07b6 0x212235bc5390a2d))) (q (q (w 0x16e235ec40506e2 0xb5a362c53f12ae 0xd3435346c7853a 0x14fc15f85b8869b) (w 0x1b3c4b785768d4f 0x99613285969093 0xb1e29f82c70b71 0x165e17982f7006d)) (q (w 0x267244fc5711169 0xa742e748db87ba 0x11ac163871c8b9f 0xe6c2b642c788c6) (w 0xdd41b7845692af 0x26fe1b882fc933b 0xb924eec5430b69 0x11402d49e1856a)))))) (q (q (q (q (q (w 0x278e0ea81b680b7 0x85e10b85ef0c15 0x1be039806f1291 0x11e48a8047068d) (w 0xd1e20484011115 0x17be2c4823b0af1 0x182e17e853d1189 0x12f235bc34b0d6d)) (q (w 0x101a4f4c88b07da 0x21b425b4407816e 0x1acc4f7878690db 0x191a4f9c78310e6) (w 0x8442e546478be6 0x5ac27549f5841a 0x26c43be44f989f2 0x27fe08084bc9363))) (q (q (w 0x2524500c3530729 0xf041cb830b00de 0xd2c1dd43c180de 0x1e041e0806f05fa) (w 0x13ac00f830480df 0xf061b785668777 0x19fa1dcc3b91135 0xdbc335467f877e)) (q (w 0xf061e087668cd7 0xcb2335c66b03dd 0x1ad402d432d86da 0x1dac0c389530a1e) (w 0x1dfc26487490da2 0x1e1c29080390eee 0x27a41cc405b8f0a 0x118c1a780f5061e)))) (q (q (q (w 0x11a43bd847b0e3a 0xe43bc877d1362 0x3d402d878281eb 0x26c4234847708e6) (w 0x16e3c587890efa 0x12ba07ac3eb08b5 0x69c28943eb8486 0x12f41df89328d6b)) (q (w 0x16c1f383ed05fa 0x11741a4845b0f02 0x118c23d871d01e2 0x11a43bd80390ef2) (w 0x16e3be89b10f16 0x145c28c8353036d 0xb1e29b82c710d6 0x1a5c1f0801f0b91))) (q (q (w 0x9ec0d384eb09d2 0x7143b984f10a6a 0x1434289886b0ace 0xe4402783350a82) (w 0x119c2d1873b0eee 0x1e14264854f0ef6 0x186c07580ba84f7 0xfa4060857f046e)) (q (w 0xe5425e85770afa 0x143417e83350882 0x13c42b3851f0a82 0x9ec17f830909d2) (w 0x70447184bb0736 0x1b3c3368665030e 0x132443986d30e92 0x279c4f982c70f0a))))) (q (q (q (q (w 0x1c743c487810f06 0x16c3be877b08d6 0xe43bc89b108c6 0x166a060c77d10ee) (w 0x1dc1cb427b8d66 0xcbe17b832e858f 0x1e1a220c0f90979 0x13a427885510ace)) (q (w 0xe6c1cb851f05fe 0x238c25d84410a1a 0x1d24367866d030e 0xcd43c284c910e6) (w 0x1df422b845b1116 0xe43bc89b108c6 0x11063c487830182 0x12ec1c0839b080d))) (q (q (w 0x1d2433681870382 0xe063c284c910e6 0x10640db89ff0731 0x1b1422e851d1382) (w 0x1de44d88463069e 0x279c02d80c10072 0x1df422083810882 0x30402d89b108c6)) (q (w 0x1e243c180390ef2 0x1bc4f484ce8703 0x6dc14385b7068e 0x145c4e080b70a6e) (w 0xd34362845d0a3a 0x1de4231888b069e 0x279c02d80c10072 0xeec274405b9362)))) (q (q (q (w 0x17fc16f89cb0b32 0x1ddc3bf842b122a 0x61c0e088e3045a 0x1e1426487490d9e) (w 0xe421c877d00b6 0xfe43c487830182 0xbf202dc9b10702 0xbdc2a4406f8ec6)) (q (w 0x16842ab82da8183 0x19cc42f862b0976 0xe0636986cf10e6 0x19c21ddc5810c25) (w 0x4bc02d43f990e6 0x10664668280880f 0x1e2a220c1350461 0x16c203871d13b2))) (q (q (w 0x1e1c09986ca880f 0x238430544bd80b6 0xdc470832e899f 0x182e02d84070f02) (w 0xbc41918329009d 0x165c19884bd0c16 0x1e0401c877900b6 0x7442204323880e)) (q (w 0x279c1cb85190132 0x14dc28083250ad6 0xc8c26288e1113e 0x1e0420385970662) (w 0xe43bc84bd00b6 0x7ec49c87748653 0x13c192856d026a 0x238424a84bd0652))))))) (q (q (q (q (q (q (w 0x165c1988323098a 0x101c3c080390ef2 0x108c1bc432380b6 0x101c1918485098a) (w 0x16c3c085970662 0x16d201cc0390ef2 0x162c27f405b83b2 0x39422343238b1a)) (q (w 0xde623485ce8653 0x241a203c42f0dfd 0xa8c2d6444181d6 0x13ec27e84fe897b) (w 0x110607684408b17 0x1a222c6c1b50525 0x10bc30144e789ce 0x182e15382d68b9f))) (q (q (w 0x186e0fe82010b81 0x124e24b849305f9 0xb5a24bc3670a69 0x8040a74671852e) (w 0x3fc230469783fa 0x1cee12d82928d97 0x344834763851e 0x16e23b5c79b001e)) (q (w 0xe9436f44918922 0x1dd611181f28ee7 0x16e23b5c0090ed5 0x8940fa42c18582) (w 0x21ae0d8828e8eff 0x7e243bc07f0731 0x16da44dc67d02f6 0x1014479489f84b6)))) (q (q (q (w 0x117405b8456919b 0x24ce11281f691e7 0xff620283fd08b5 0x25cc4a4c087072d) (w 0x3ec07b890692e7 0x14641b783569363 0x1e6c3b549d98a3a 0x27a603c81f68ed7)) (q (w 0x25ee10384f312f5 0xa2a4f9c18f02f5 0x15aa4ffc28f016a 0x1d43b94a0383ae) (w 0xe5a3b9c7711176 0x116a039c30f00e6 0x97412548bb8bb2 0x55c10d894c940b))) (q (q (w 0x282630481e4940f 0x1aa2505c6391029 0x96c16846a9819e 0x12be14d84ae84b7) (w 0x52a481c90305b5 0xffc4df4a0d8162 0x4ea4dfc46108ba 0xc844df4a0f8446)) (q (w 0x5ec0ab81ba9423 0x226c02889df1136 0x28560d789d49427 0x285e10a84e705a9) (w 0x28660a4814703f1 0x286e1ca80551135 0x29412189690995 0x13bc0d181a1002e))))) (q (q (q (q (w 0x78c0f3826d04d2 0x18ac43488fd109e 0xb624b4c16f05b6 0x8144b44a1d8536) (w 0xa4c159824a92d3 0x5bc0f34a1f851e 0x14744f185169443 0x90c14987aa93c7)) (q (w 0xbfc2774a23846e 0xe645088394944b 0x5c40b489d69423 0x16d41ba849e82d3) (w 0x13242bb41718b6e 0xb9c3238304944f 0x28a61b883d88c8f 0x78a515c1c10af5))) (q (q (w 0x90c1344a2d8c12 0x137c2b38820945f 0x16bc1324a3189ba 0x16be16b80cc84cb) (w 0x20e2519c1db0a99 0x2cc0944a35876a 0x1cf414640b381f2 0x28de0b7880c8e7b)) (q (w 0xe5a12ac30b04a9 0xc2e1df8767064a 0x201a327c39b0c9d 0x12ba51cc8050b02) (w 0x14940e744af8486 0x676154819d00b2 0x15e02b805913ad 0x147202cc4c90af1)))) (q (q (q (w 0x157a0e7c51906de 0x181c0f449d7874e 0x24260b789088c0f 0x1e5a51dc86f0f85) (w 0xab43954a37946e 0x28fe23d84b6947b 0xa3a520c53b0a31 0x28cc1474a4381fe)) (q (w 0x16ea519c1cf0a32 0x291614e85e58bca 0x291e37982210fa1 0x209400680090c7d) (w 0x87410c80089493 0x5240a381f29497 0x237a526c00d0012 0x12e0fa81f30096))) (q (q (w 0x118c23885b90f49 0x293e4ff804a91bf 0xa3a526c00f1499 0xffc1f74a4f949e) (w 0x231c3464a5188a2 0x1652346c2ad08e2 0x16e42da88c78812 0x3400788d494a7)) (q (w 0x235252ac7c90012 0xdcc4e34a578102 0x55252cc5690ada 0x295a52dc07b0102) (w 0x21b42cf4a5780f6 0x3dc07d88d490db 0x297e05c846094bb 0x1652530c2bf1349)))))) (q (q (q (q (q (w 0x6ac4ef4437886e 0x150c5034a6383f2 0x6a44fd828e940f 0x10de21b859294cb) (w 0x299e1d283b50fe5 0x29a6234846b0e71 0x1ebc07d80f711ad 0x29b621786f694d7)) (q (w 0x198a383c42f0e0d 0x11ac3904a6f876a 0x147c46f4a718f5e 0x29d629b856894e7) (w 0xe0a53bc33f06fd 0x2040944a79867e 0x26343544a7b81a2 0x3fc53d814907da))) (q (q (w 0x4a24c6c1b1035e 0x92c1464a7d8052 0x2a06506812894ff 0x29fa53ec0d114f9) (w 0x11ec4034a7f938a 0x1fd2541ca690e52 0x160441a41bd837a 0x1bd42c086f2950b)) (q (w 0x2a262c08804950f 0x1522545c4c90f39 0x6c44ec4a8d86ea 0x2a460d8851c951f) (w 0x12820ccc2710331 0x2552549c2f105e6 0x2a342db49559506 0x2a561308a8d8b6a)))) (q (q (q (w 0x96012802b03ed 0xdc447085d9093d 0x2902015c4090936 0xbdc1e943718356) (w 0x2a5e1d184b89483 0x2a660fb804d0375 0xb9254dc4f30ab5 0x1afc0c64a9d8572)) (q (w 0xac2dc46bf8a6e 0xcfc32b402b8b6a 0x15c426246578952 0x2a8619f8448953f) (w 0xde2448c5211121 0x143a1bcc4ad002a 0xd3c1ca4aa38346 0xb2c0ae82cc954b))) (q (q (w 0x132444286d08597 0xbcc17b83d4859b 0x221602681f285ef 0x7da50dc07f1435) (w 0x63c0fb4885910a 0x33c50c418f8326 0xc2e178830a954f 0x2832554c0cf0251)) (q (w 0x2aae146828f035e 0x2ab6231845b12a9 0x1a6c23185d30ab9 0x2abe16485b88ba7) (w 0x9922e2c1d90b89 0x2dc52842658812 0x2ac6017817a94a3 0x281a34cc00f0d31))))) (q (q (q (q (w 0xbac1f24a0782be 0x11e174804687cb 0x13fa50dc0051435 0x13542c544ff89ae) (w 0xc8e26b83228b17 0x1b520b4c13f02d1 0x129c54b46d589aa 0x28560058a14952f)) (q (w 0x15ba222c4a90889 0x21c4b9456f85e2 0x1a3610a868c9567 0x152255ac29b1279) (w 0x9d44f04ab783aa 0x14c229835a93c3 0x2ae64cd87bc80a7 0x13aa55dc05d135d))) (q (q (w 0xd3c5084abd8992 0x149429185c2957f 0x9d613a82e49583 0x2b0e3fb83a50de9) (w 0x2b1636c83a50e4d 0x15a24e3c2f1138d 0x1412563c4dd09be 0x14402549c7938e)) (q (w 0x2b2e27988309593 0x146428b8055036d 0x1960328094959b 0x1fa204ac08304a9) (w 0x26d212ac6e9074e 0xd3c42549b5810a 0x14640e7854c959f 0x2b46279882e8a9b)))) (q (q (q (w 0x34569c00f1431 0x2b5610c821d1496 0x113256bc3511421 0x4d44094ad9867e) (w 0x2b7619f851295b7 0xe5a56fc1b1149d 0x2932570c1f7099a 0xa32571c2b50566)) (q (w 0x1b6c14640af815e 0x150c21b89dc8db7 0x2b96214864693bb 0x2b9e41285811051) (w 0x3c46985811491 0x2ba65738009001a 0x1fd2575c00f028d 0x20e2576c6f3074e))) (q (q (w 0x189a577c83b0b02 0x100413345f18be2 0x16043d144038806 0x2bc605c828c8c4f) (w 0xa32579c4f30b39 0x15a52fc10114be 0x44c08880bd017e 0x4464fa8642817b)) (q (w 0x1652089c15d1529 0x3065468a530182 0x2a562a681d90a31 0x11824e3c9c714b1) (w 0x1b0c4d14af5866a 0x2bde1e1856c8d87 0xa3257cc24304d5 0x266c37b4afb8576))))))))) (q (q (q (q (q (q (q (q (w 0x1c54381812f0b02 0x118c57ec015026a 0x1bf44d086fe95ff 0x1c0c1cb894900ba) (w 0xc2409981350dae 0x1c3457f871711c2 0x54260870f002a 0x2bfe26080148dfb)) (q (w 0x16fc2428afd0e2d 0x1bf623180150dfa 0x1932570c08715c1 0x2074007800d0012) (w 0x2c060d489fe95fb 0x2c0e00780090291 0x2c163f7816f0f25 0x1fe2583c4c90ffd))) (q (q (w 0xa2a584c7e9067e 0xae42da4b0b8572 0x2c3e03387f4961b 0x2c463c681a30f3d) (w 0x5440985cf0e29 0x235c23588d08b9f 0x2446b4b138c8a 0x7d246bc00d001e)) (q (w 0x2c5600280270376 0x29e63cf8a790f25 0x235a58bc00d0021 0x2431e48d79016) (w 0x2c6640c800d001e 0x16ea524c00f1491 0x210c3e74a2d945a 0x1d43bf48438d0e)))) (q (q (q (w 0x2c6e1d3875e8eff 0x19ba20cc4190891 0x5dc0fb45e78bce 0x2c76239863a8cdf) (w 0x190a153c2a70555 0x1472155c47708e6 0x10ac3a0435586aa 0x2c7623b8b1c8e83)) (q (w 0x123258fc01b02e9 0x143a1fac43b07ea 0x11a425c443b935a 0x2c861a788f2891b) (w 0x23aa46ec34f11b9 0x10ec36848eb869e 0x13c44c0443b8a42 0x2c8e1f1857c9303))) (q (q (w 0x226c002802f1565 0x8544eb4b2583f2 0x66c0fd81f493af 0x16b42858448964f) (w 0x12361da848c8a17 0xcaa594c3210ad9 0xea40884b2b8b62 0xea619585d88223)) (q (w 0xca2596c02713e5 0x17e42e0432988d6 0x2cc60978014965f 0xb22599c57f0319) (w 0x90c13f4b3583a6 0x2cde15085c084ff 0x28a64258a290729 0x284259cc46b1249))))) (q (q (q (q (w 0xd3c4f180fd12da 0x253c1ba82fc9423 0x59c1344b3b8ad6 0x17960d185e4967b) (w 0x53c0b185850af1 0x18645174b3f8cf2 0x2d0e29b856a9683 0x2cea42ec85d0d59)) (q (w 0x68c13e4b3b880a 0x255e0fd8956968b 0x144a24ec49d0a69 0x2d1e2648749030e) (w 0x1ce25a4c4010681 0x1f4a5a5c7370b02 0x7dc01c4a3b9476 0x7ec02e816503c2))) (q (q (w 0x2d3610782da83c3 0x7e2158c5f10561 0xe8c3784085810a 0x1f9a2f8ca670dca) (w 0x12dc25d8469074a 0x2d3e103893c94cf 0xa2a581c00d1605 0x209452446db8db6)) (q (w 0x15428a898e9493 0x1f0403386e2931f 0x1bd423486e696a3 0x1cd4156883a96a7) (w 0x11e423a864296ab 0x1f5c22287de96af 0x172c5ab444585d6 0x136426a859a96b3)))) (q (q (q (w 0x16ac1b381ca96b7 0x3c58b41cb8b4e 0xa6c36c4b178012 0x2d7e103893896bb) (w 0x111e22488db088d 0x236e3f885210fe5 0x34004800f0c81 0x1d3c3eb85c296c3)) (q (w 0x1f842e147fb8ff6 0x29622e1c765103e 0x117a5b1c56903b6 0x11ac391445f87b6) (w 0x2d9e0e88b0296cb 0x5bc55e4b698326 0xb1616289dc96d7 0x2db63da8af30f71))) (q (q (w 0x2dbe0ae82c31519 0x2dc63dc81a31065 0x8ce0ac815d0465 0x1b5a5b0c82116c1) (w 0x12e44db83a5085e 0x2c0c5854b73896e 0x2c5e3758b1696eb 0x1c025bbc42f0e2d)) (q (w 0x11ec3fb4b79885e 0x11a45614b7b8e4e 0x1cd25bec4bb096e 0x2dda5bfc83b08f6) (w 0x2df65be8b7308d2 0x12e44db83a310b5 0x21e643c84ad096e 0xb1246dc8db0fed)))))) (q (q (q (q (q (w 0x14dc56642c582ba 0x201c3838a669703 0x299e5b98b7d16a6 0x2df63fa83a50de5) (w 0x2bae006800915d5 0x2d2202dc05b1519 0x16dc2dc85950a8a 0x29c653887ac8a8b)) (q (w 0x16244ec4f31139 0x2d2641c883315de 0x1a22542c5211509 0x14843664689876a) (w 0x2e160a4851c9707 0x2b0e561847b1589 0x2b165bb847b14d9 0x14a587cb0f0de5))) (q (q (w 0x774421405386da 0x44e12f81129087 0xca212fc4a914ed 0x2c40574329894a) (w 0x129e2538740815f 0x2532246c4a50919 0x5744ee44a5958e 0x14c626b85308e83)) (q (w 0x12721fac2eb07e9 0x2b1c456449d89ae 0x8e60a18238915b 0x2cea4a6c4a91541) (w 0x12a422349dd958e 0x29de1d28382888f 0x20b2520c2f31481 0x11ac36c4aa19692)))) (q (q (q (w 0x7545814b3b8dce 0x2dd634c8b749693 0x1ffc373889d1005 0x2e26290880e970f) (w 0x255e04789570121 0xbda5c5c4850989 0xf5c2ca84c5068e 0x1b0a1ebc4850bae)) (q (w 0x2e36409881512aa 0x1ffa5c7c1db0a99 0x12925c8c73101ca 0x11c45a549c7938e) (w 0x16a454485ad0b52 0x2e4e1d9863a9513 0x20425cac12d0e69 0x7c323483f907e))) (q (q (w 0x824376401f89d6 0xeb45c94647905a 0x2e5e536872a9727 0x9f2453c609114d) (w 0x2a640f94b998336 0x2a5c465894c9533 0x95a5cdc0e508d6 0x3f422e40bf817e)) (q (w 0x7644ac425786a2 0x1fc0fa851b072a 0x1c0a5cec1b306a6 0xa5442b4b9f885e) (w 0x215e149828d0336 0x2e8607b80ef0c89 0x2e8e07d80f70c81 0xa4a1aac1b306a9))))) (q (q (q (q (w 0x1f0a5d2c14b0292 0x123c22d4b6596ca 0x1f0c56c87c0974f 0x106c22c4ad98f9a) (w 0x11663ac896a8837 0x2e044f581d30e81 0xbe41b781ee8eb3 0x2e06027839105e2)) (q (w 0x4e6439862b0271 0x1cf25d4c11d0275 0x16c41d4473d8296 0xbec179866a8753) (w 0x2eb628f84a49757 0xa0244fc25d113d 0x213c512487f90fe 0x2ebe5d387d2944b))) (q (q (w 0x1f045d8c4c915b9 0x5a611e81689767 0xf5a11ec8b11439 0x279c4f143d78592) (w 0xeea458c005069e 0x250c1dd4a1d855a 0x16825dac7890f16 0x213c42f84e915ca)) (q (w 0xeb41d9862b0c5e 0x13cc10a88bd10ca 0x1ffc25487ee8767 0x200c25487f295cb) (w 0x2ee625486e6976f 0x28e60de84a91471 0x223a55ccab90e41 0x21c50c4bbb81fa)))) (q (q (q (w 0x2ae449d8998977b 0x2f0627988bc977f 0x2f0e00a88e10989 0xb5c4328b5d0dc1) (w 0x5740ed854496bb 0xd041f388c50a92 0xcca2a2c015090a 0x2a1a01dc5030076)) (q (w 0x13cc5e0859d042a 0x2b9c2908862978b 0x218e279881d1052 0xeea07ac0f901e9) (w 0x2f1e418882f127e 0x1be219843500dd 0xf0633584dd0781 0x19ae3b384dd0ce9))) (q (q (w 0x19aa037c3c300dd 0x2e0418481ef06ea 0x19d62c08bbe8cd7 0x234c31f81490526) (w 0x137c2b34bc98296 0x1bc5e14bcb89ba 0x1be00a83c31796 0x1eb25e6c3250621)) (q (w 0x2f463d58bcf8952 0x2f4e40384a90fed 0x1f9c39386a10f55 0x280603e8a008d43) (w 0x1b9a5eac3ed12c5 0x1dea5ebc4a9074e 0x1b923bcc7790952 0x12a4394477b9772))))))) (q (q (q (q (q (q (w 0xdcc2e64bb98e4e 0x265c2d44bd986fa 0x26564ca8340932f 0x5446288fb0a89) (w 0x1734208899c8a8b 0x151247dc01506fa 0xae42d745458ae2 0x16742bf85b7052a)) (q (w 0x1a9434e863510be 0x1a7614385b88b5f 0xd241be46a58a32 0x2064431882097b7) (w 0x2f760b7890290c7 0x2f7e3d08bc10f39 0xdf25f0c34b06f9 0x10d40f78be38a72))) (q (q (w 0x89c58144898912 0xdd61ba81ee97cb 0x20bc3988a1d1061 0x2bbc5aa8612943b) (w 0x5409a80cd025e 0x27bc4308b5c97cf 0x334099812f17ce 0x2f1c430c015026a)) (q (w 0x33409780ff178f 0x2f025f4c015026a 0x1b7c5f5c215074e 0x4cc3d087930f3a) (w 0x2fb600a8135019a 0x20e439a88930f71 0x5409a80cd025e 0x1cc444987b497df)))) (q (q (q (w 0x4d4066812f105e 0x28e43424bf1802a 0x15043a64bf397a6 0xe9c10a89348e9b) (w 0xb5c0de8a870c62 0x2f8c4c449358c26 0x262621180151796 0x133e2198905099d)) (q (w 0x267447d81ef17d1 0x116c211834105f2 0x26245e34be38822 0x4d4066812f0846) (w 0x3fc5f184cf002a 0x104600a841108b6 0x147c27982151155 0x2fcc3a685cd176e))) (q (q (w 0x2b945dc877b06fa 0x4d40668411087a 0x10cc211812f0266 0x1a143974411802a) (w 0x52219c82915ce 0x12a44004685897e 0x111622287d48e9b 0x10423a6c74d0fe1)) (q (w 0x24d2208c015097e 0x4cc1568613150a 0x16145604613802a 0x13ec2cf85830aba) (w 0x22f442f895309fa 0x21941d3862f0c62 0x209c37a87f7042a 0x20f441b876d0fca))))) (q (q (q (q (w 0x540998be70c26 0x58c4e588349157 0x265c2fa82df0a42 0x13542cc84f3122a) (w 0x160457685589313 0x2622542c59d150a 0x8ec13449898fbe 0x21941d384e69583)) (q (w 0x1c9c36c8733042a 0x52576c7350e72 0x26625e3c411098a 0x20a439782ad15ce) (w 0x120c240848705fa 0x545e3848388c6 0x2f0a5f1c0f3019a 0x545f18485120a))) (q (q (w 0x275c5434be38822 0x24d44cb8599037a 0x5249ac0150266 0x8ec05f4b8b9716) (w 0x1d3c40284ff17d3 0x10c423884fd0fae 0x2fcc2d5859d0852 0x18b448682ad1472)) (q (w 0x16f4307862f10be 0x28e44cc44ff97a6 0x118c2498bb9055a 0x10f45e18bd3178e) (w 0x104407980cd17c6 0x23944164411802a 0x1a345184bc78f42 0x2074414872f0dd6)))) (q (q (q (w 0x1a344024a318ffa 0x16045438aef106a 0x13cc4e6468d9696 0x2d5439987310a42) (w 0x1a363468999055a 0xecc427817309d5 0x219456584c90c56 0x20dc37a883b1062)) (q (w 0x1a3441e88270f4a 0xddc231866b0dfa 0x4d40668133025e 0x104c5c0466b802a) (w 0xe1437949cd8822 0x219419a86ef0dea 0x1aec5da863511f2 0x27345f389ef12f6))) (q (q (w 0x19ac2628423143a 0x4bc0998135019a 0x3321c2c411002a 0x4bc09981351462) (w 0xe4a1c2c385002a 0x25ac02e862b144a 0x23e43c3816f1342 0xdbc2e6466b8f42)) (q (w 0x1bc441684c90cd6 0x33409988391066 0x53a1b7c015026a 0x160c2c2863b033a) (w 0x20bc3c184fb09fa 0x1cc43ee875d0dda 0x167c4f78b5b0b42 0xb6c316862f10be)))))) (q (q (q (q (q (w 0x3dc509419d8cb6 0xc3c20a8a19121e 0x105604389491436 0x674415897b0f09) (w 0x334037836f082a 0x4bc099813506ba 0x23845e1842306fa 0x6761c28411002a)) (q (w 0xecc0b980cb1205 0x1c3437580cd042a 0x134400a8133026a 0xdbe264835d8f36) (w 0x209403788191042 0xddc1c2819d103a 0x11c4346406f8822 0x67639a883b1006))) (q (q (w 0x23e418785151135 0x2a221c2c0871292 0x3dc3de43b3855a 0x33c517805d0252) (w 0x20c4469816f1342 0xecc5a545cd907a 0x23f448685cd0b4e 0xece4b5862b0c5a)) (q (w 0x2a1c37a899b0db1 0x1e1606884208cd7 0x189c2d34903861e 0x243448183b30f4a) (w 0xe1401b896b0c5a 0x7bc17e851f07fe 0x2f0c3358a0106ea 0x118c09781330822)))) (q (q (q (w 0x3cc0668015098a 0x24ec3de437580de 0x5cc5a58323017a 0x21142ce8a9b09a6) (w 0x254c47f8947108e 0x18c442785ed10be 0x10c4315862d0c5e 0x21845ae84f3042a)) (q (w 0x4cc3358bf117de 0x2efa05ec015025e 0x5fc05e87a50c4e 0x36c05a82671606) (w 0x6ac0d881290596 0x226c50c82ff083e 0x4bc50080871292 0x2f6066801504e2))) (q (q (w 0x6ae41789bd0e61 0x66c0f1816f0ffe 0xecc2e6851f0a32 0x18ac47e886913ce) (w 0x26f438f426785b6 0x99c3d287950f46 0x102405e865b006e 0xdb448182fd0816)) (q (w 0x19ac1ba8337065a 0x4cc09784631402 0x131437e80f3019a 0x2f0c03789e7002a) (w 0x22643c040bd8822 0xb24434819b0362 0x8542da862b0a32 0x1bac5b084a110ca))))) (q (q (q (q (w 0x137c3cd8bcb1032 0x13840af82f905f6 0x279c05e816102b6 0x1314066812f0266) (w 0x2f6037801501e6 0x10445f084130721 0x4cc00a4267802a 0xc8e09a80cc8597)) (q (w 0x18d416586eb10ca 0x2d8440c89ef0d76 0x5840ad815f1796 0x5405e842304ce) (w 0x120c066406f80de 0x540798b8b098a 0x4941c940bd80de 0x233422b845d081e))) (q (q (w 0x1bc208801517b6 0x15b4410406f817a 0x1054264835d0462 0x57c0ad8377103a) (w 0x4d409984dd1032 0x33421984cf002a 0x1a14412812f026a 0x5405e842300de)) (q (w 0x189c3d2406f8822 0x15841868784817b 0x5421a82f307de 0x13bc2648b0e84cf) (w 0x2012165c16f1342 0x1eaa196c7f50952 0x53c049819f06f6 0x3c02e824d00ae)))) (q (q (q (w 0x87c0fc85c713fe 0x4fc0b980450336 0x143c3bc84d502ca 0x13a427784f90a1a) (w 0x213c4af85df0596 0x16c416d862b0c62 0x8bc0fd81d90a3e 0xbcc17f8325115a)) (q (w 0x13243bd85bd05ea 0x2840038ae5065a 0x288c1218bce808b 0x18d435843378b7a) (w 0x15f425486ad0f5a 0x2ee40dd83370d42 0xa340f68b2a866f 0x22450383370526))) (q (q (w 0xf6c05b80b90252 0x1c06780450842 0x2a4c00a843504ce 0x132423184451772) (w 0x1163a68ae5065a 0x5940cd807b03f1 0xb2c277850f0ef2 0xb6c315884f12be)) (q (w 0x22b411781fb0a3e 0x16f417982ff064a 0x2b9419684c90ef6 0x8145ee4267800a) (w 0x12bc5e88a150ef2 0x99c21080c70246 0x1d34022800b07de 0x2ee42de82f30ade)))))))) (q (q (q (q (q (q (q (w 0x2a4c572832d0ef6 0x3342628133025e 0x54037843501e6 0x149427c814e808b) (w 0x2e4c48e874d0992 0x1fac21485850a3e 0x21144f7859d1536 0x217c4a98bd7108e)) (q (w 0x18bc3188bc1109e 0x219410a84f30c56 0x279c1968045176e 0x16fc099877b15ca) (w 0x3cc06685bd05e2 0x2c0a022c01500de 0x14041468afb057e 0xbd445a875913d6))) (q (q (w 0x215c5c887b484cf 0xcde3ff87830896 0xd763d089a10f0d 0x38c0478033110d) (w 0x2104225871d039a 0x2b3434a84ab10ae 0x135c5c985f3122a 0x21141d684290a3e)) (q (w 0x2f044f78a9b108e 0x54256835d09e6 0x18ac42788c90a0e 0x177c4a9862f10be) (w 0x1b721bac2db0c62 0xcdc1ba86df1442 0x55c31588691192 0x99c32d803b05b6)))) (q (q (q (w 0xf6c1f780b90142 0x2a4c21085a313ce 0x1740418127024a 0x1bf40978133066a) (w 0xe441cb80cd08c6 0x3cc2628949009e 0xbcc17884350612 0x5402283770626)) (q (w 0x2bbc2d5403b80de 0x1ee2022c83b16aa 0x2662133c839095e 0x20bc41882ad0b02) (w 0x138c3c443138e62 0xcdc5ee80bc866f 0xb6c317885f0b3a 0x250c19b899886eb))) (q (q (w 0x24a41ba82050f16 0x49c5e4846100aa 0x33c068841d0246 0x4cc3358313018e) (w 0x2f221bac015025e 0x118c097807b0102 0x268405e437b802a 0x25ac48540bd866e)) (q (w 0x2f42ce86bb0c6a 0x114404f805d06f6 0x19ac1ba842107da 0x4bc23183130266) (w 0x13c419280bd802a 0x2f2219bc015086a 0x48c0938929130e 0x4bc06780d1083a))))) (q (q (q (q (w 0xc340a34375802a 0x4a421080fd12ba 0x10d448d86a9013e 0x178c1bd409f802a) (w 0xdd404f812500f6 0x275c46d409f88c6 0x19ac0228a9b09e6 0x18c44a9862d121a)) (q (w 0xc4c04f865b05b6 0x2e2c17a83370a96 0x3cc0668133025e 0x5421a84c508c6) (w 0x2f2204fc06f0076 0x34420e81230a12 0xcde00a812f019e 0x114450c830d0841))) (q (q (w 0x5421a80f9024a 0x169c1568b4a86eb 0x34c08a43858b5a 0x32c0b5805712ae) (w 0x456257829b145e 0x4543de82470525 0x209c3d28739107a 0x177c1c2876d0fca)) (q (w 0x93447e85ed121a 0x3c315862d0c62 0x14540fd821f05b6 0xc9411788ad0a3e) (w 0x2841f6842108c2 0x4a41bd805d0102 0xbcc1aa837106ea 0x19ac37e843505ea)))) (q (q (q (w 0x54097813308c6 0x3f422989e2801f 0x12c405e40a181fe 0x25b4044830d0042) (w 0x279c09980a10252 0x1314231809f066e 0x10d45c580f3019a 0x86037803b002a)) (q (w 0x2bba050c2151781 0xa3a05ec1bd17d6 0x26645df8295131a 0x1fdc5f5883a822b) (w 0x3c1ba80bd022a 0x4cc335802106aa 0xcdc097831313ce 0x3342628463013e))) (q (q (w 0x5421a8b8b01e6 0x1312007c06f0076 0xe5c0938421089e 0x5421a803b0722) (w 0x3e037800f0612 0x265a010c0b1121d 0x2f1c3c3403b855a 0x6ec0ab8ab080df)) (q (w 0xe6c050409f93be 0x2bfc0074115801e 0x85427388648613 0x28ba186c00f0736) (w 0x1f5c19e431382ca 0x135c293847112fa 0x266c31584310852 0x3343078bf30076)))))) (q (q (q (q (q (w 0x5409781351772 0x132451c8bd3065a 0x25f45914337865a 0x1d3c2e4862b0cbe) (w 0x39407082d70fae 0x224c14d80c90196 0x158219ec243095e 0x10821aac0cf01a2)) (q (w 0xc442b0837187d2 0x171434e437586aa 0xb2c3bc81f703f2 0xbfc53e8029005e) (w 0xc242de874d001e 0x12c3bc40298ef6 0x66c17482931256 0x147c2b2850f0a1a))) (q (q (w 0x13642c28237048a 0x10042bb857d0b66 0x13e4014842107b6 0x2f44427895f12fa) (w 0x2edc2b883f1067a 0x334099877b022a 0x2f640978bb9026a 0x16fc00a800f087a)) (q (w 0xcb43a684c90612 0xa600980070b7a 0x16dc33785911499 0xa540fd8081140e) (w 0x25ac16b82db0ef2 0xd541ba80290c56 0x1dec08a8bb70ae2 0x2f6409a80cd0266)))) (q (q (q (w 0x54007843d066e 0x1d3457283090b7e 0x268455d8bdc8053 0x3ec50a8779040a) (w 0xfc419e8bd10052 0x33408a8bb70ae2 0x4cc09a8bb90ef6 0x2b9426485bf025e)) (q (w 0x1d340078015065a 0x332014c5bd087a 0x2edc5728135022a 0xa41e7877b079a) (w 0x20aa014c015001e 0xf0c0ce42cb822a 0x3c00a8029078a 0x22f43468aca833b))) (q (q (w 0xe6c0ce866b042a 0x5401483c50786 0xc341654337801e 0xe6c10a88bd1596) (w 0x11c436c42cb801e 0xcdc16586e70dea 0xa41e2812f033a 0xdf20cec00f002a)) (q (w 0xedc1cd842310c6 0xb2e00780150786 0x1ee419bc4c90679 0x1e84419882d0e6a) (w 0x3c01483c31072 0x2fc219ec015025e 0x1ffc39887b501ca 0xcf21aac015025e))))) (q (q (q (q (w 0x1b821bac35509e6 0x1bbc37986d9066e 0xd541ba88bd042a 0x3c01483c50736) (w 0xcde19e8015025e 0xcdc3ce81150dbd 0x5401483c5067a 0x3944494337801e)) (q (w 0x8dc3558512867b 0x25f451380590886 0x243a02cc4c912be 0xb5c2cb82951556) (w 0x2e8c02c862b12d6 0xfc420083371206 0x15fc48284c30662 0xedc260819d0d3e))) (q (q (w 0xf1437888331072 0xf0c389882d1006 0xdd600780150052 0x18ec14a8be9029d) (w 0x147c29285230b72 0x13ec27e89530aba 0x205c41587dd0eba 0x18b43188731105e)) (q (w 0x219408a8bdf117a 0xdee007839b042a 0x21c0fa869d00b1 0x7ec32d86b30a3e) (w 0x2f042d7859d0ab2 0x1bcc37386ed09e6 0xf141cd837b0dde 0xedc1e1869f0afe)))) (q (q (q (w 0xcdc00a800f0052 0xcc41f88375025e 0x3c260819d120a 0x1b5a02cc029002a) (w 0xdd402c870f0142 0x5401483c50736 0xa600a8323001e 0x265202cc1af1135)) (q (w 0x266c39740a187ce 0x67600a8463090e 0x2bbc513897f0c1d 0x20cc41c882d0e6a) (w 0x26541ed83e70ae2 0x3c00a84c1025e 0x120405043378052 0x5419b883b0ae2))) (q (q (w 0x289a050c029001e 0x6744ca83db10ba 0x2094573881903f6 0x20744148821158e) (w 0xc8c014800f0142 0x285c3dd40a1802a 0x26220cec6f3106a 0x13ec295852108fa)) (q (w 0x2a1430989351346 0x2bb415680290872 0x153c00a8133025e 0x25f4007839b033a) (w 0x217c316890d0c56 0x183c31889530c5e 0x54099812f15da 0x2584149419d8a9e))))))) (q (q (q (q (q (w 0xd6402a83379486 0x117422d836b07da 0x54260819d01fe 0x6760508029001e) (w 0x172c11d82a5017d 0x157429285230c86 0x22f44a984fd0b32 0x854214862d0c62)) (q (w 0x1bd445588650862 0x4bc09987390e2e 0x153c007839b002a 0x209c3f2876d106e) (w 0xc8a05fc7a5107a 0x3320cec015033a 0x2fc050435981e6 0x28600a8323033a))) (q (q (w 0x26541f38bd90a89 0x540508485120a 0x52050c029001e 0x190205fc00f068a) (w 0xf9c481825701ea 0xf0c1db82fd06fa 0x2fc0078015077a 0x19341868010833b)) (q (w 0x3cc066890311a6 0x95c0ce83c50596 0xedc17e80f507ce 0x2fc0078015077a) (w 0x108207ac0290142 0xe2407a88fb0246 0xbf41f3845708b6 0xef41db8029017e)))) (q (q (q (w 0xa600780150142 0x2084524836f1031 0x5840ad815f103a 0x2841bb83c30052) (w 0x273a014c00f002a 0x135c23f897d07ea 0x2efc31580c90862 0x183c2578bf30076)) (q (w 0x90c51c8bd31772 0x4bc5e885bd065a 0x2861ac85bf002a 0x11fc21880cb0a5d) (w 0x99c05180e108fa 0x2fbc0228be70e6a 0x4bc3b287e1103e 0xb5c316890d002a))) (q (q (w 0x90c5cc4045853a 0x2f1428f882f0a32 0x3c1cd8045126a 0x21f400a81330052) (w 0x254c317885f0c56 0x279c14e82d70c62 0x1f8c4b4404597da 0x189c3aa8bf10de6)) (q (w 0x147c0fc8997006e 0xbfc1888519005e 0x279421081410336 0x116c06d81250246) (w 0xf341e4857107ce 0x18ac43e89e7008a 0x284014829d05ae 0x3c26181330612))))) (q (q (q (w 0x35404b4045802a 0x14c4136820b039a 0x272c0b18bc509ca 0x24542ce85f505be) (w 0x25f442f85df06d2 0x265c214843111fa 0x18ac31786311572 0xab430785810776)) (q (w 0x1ea437087210f76 0xe6c022878d0f62 0x10e40148507001e 0x54099812f0142) (w 0x15c405e8162808b 0xf9c33d857b0afa 0x116c2e4897d07b6 0x32c06d80e10c56))) (q (w 0xfac44982d70192 0x1ef441e829b0486 0x1db43f286f50e72 0x4bc09980450f4a) (w 0xa4283800f002a 0x22c3090142 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14499438098204019736582),(4,1026919682631073927),(6,1026919682631073931),(7,1704031),(8,657604719695413264),(10,1835103),(15,59485062437019639940388342522091995207),(16,932343540901691539),(18,96768768532615),(20,1917023),(21,9335115476167445512380),(27,1013422079767593006),(28,11677712430),(29,563013732344012829),(34,76170739278863033757605913),(35,262473514573395310948597170186),(37,792729753094414482),(39,8634058125577939419334),(41,128657693171867),(43,16616688715103144019930474951534026758),(44,842269347116310662),(45,9335151511563211866289),(50,82209907568657337390530567),(55,1396247837558046770),(57,114363102011527),(66,932341341542989959),(69,120410080493710),(74,132505044328583),(79,70729503089362892556976266),(80,1135026966690742367),(87,103366643605651),(89,120410684416142),(96,9335133493863080427692),(102,12885680192),(121,1581151),(136,153824247165813226898073070772647151149090),(137,1139542662825058485),(138,508963389117571089),(141,1914089222441615402),(156,1139531658312745025),(158,80273610948643),(163,91819019944070),(164,94018043199622),(165,98416089710726),(166,124804368777350),(167,14905419600110310195234),(168,92918531571846),(169,95117554827398),(170,99515601338502),(177,194620672491619),(180,156547004622481810268906287430199360503818),(184,76473561110659443088392348),(186,10847144907794660253702),(188,120410080493715),(189,11275657350),(190,941366134929834134),(195,3416427),(196,120410080764051),(197,8855301946026721869968),(198,1139544862318485724),(199,128104850071694),(202,1053947873639292992),(204,8560154038098053087368),(213,5755947157032001871920),(214,1058452027854921882),(219,837765199746654346),(220,1053937981860438154),(221,1053944578930204810),(222,138552290484302),(224,3416435),(225,13651108582383788974135),(229,517249969260297448407461202620828797698114),(231,129207784546474),(240,51680335159311),(247,1085497267870892232),(267,2271877479334687806636249575604240),(276,500916249433730844048614312445708524388418),(278,1630361895557636173),(279,132506990485703),(281,1080963428250927248),(284,2028404386284037923462673126735878),(286,19647258443765338347905050),(292,12483723443),(293,12081062034),(298,8265069165717538734161),(299,120960977592459),(301,9298023808193931870364),(303,12322906976431257542726),(306,16443482301),(312,1573049),(314,106115489988781),(317,226507180802136),(319,4243174508307478405146),(339,123617277192009961460531234),(341,123315045737123898500644930),(343,105563250835520),(344,2515266397298923014271456770277404),(352,1139540462862295197),(354,139104395731117),(355,114363102445713),(358,4243233078744483151910),(359,76171218835662161023672476),(362,1441220604597854256),(367,3187027),(369,1058448728581857422),(375,14794739153262386675778),(379,1080981022584717456),(386,1468216364308684806),(387,827042477460491789297842208840),(388,1810527),(389,9298244509316563935374),(393,1396207701423775799),(399,2271889873848535090615370251567138),(401,15100272704),(404,12765583798204147130397),(405,132506990485680),(406,119860592787551),(407,139104395952333),(408,1026944424327389391),(411,986391134141104274),(414,4243161000257375363101),(416,8634067138824709456076),(418,8412728729038447321295),(419,1103511116020621519),(422,1139539913509396685),(426,981886980194033719),(428,778304),(430,72541969148275188882874382),(440,972894630789169299),(444,37782510941183410327478320),(446,125359426838732),(448,508960090515767361),(454,8117540284313809715264),(468,76473450448211049077776560),(476,1085492868750647503),(480,9298244509316631060680),(485,113813011087535),(491,344405636930786668572716199077816562843792),(497,1522266157712302098),(498,34458075586179676921987090),(501,4243043903918284660758),(508,62129319952472),(510,120411087610010),(513,7859263338288086687922),(515,6510288950),(523,8006684156393119924359),(524,232760536037143348928926007322),(525,8117553791814627180695),(539,134706013634740),(541,4612194984015730294826),(543,1396172513025056790),(544,86322065752118),(547,57491443542417847953778846112267059206),(556,51681408966673),(559,990912328102002771),(580,72846451628440476129558735),(582,12987070839973862924305),(584,1139540463198052540),(585,1026944424931295389),(587,13429788193594314203180),(589,1139536064882999453),(590,307042983687456028022492430370),(594,132506990280872),(595,193520556695625),(606,14020088505352482938909),(613,194621209395299),(614,15637995687),(636,1612345298024587305),(639,5111707024241198537893214746288153),(641,16108036264),(642,15638003880),(645,63145347823023719496319548222385512474),(665,16443408563),(666,13429788193594314162220),(675,1135039063399416012),(676,1080994218401956012),(678,9298240006267967209642),(695,9335137998014477091017),(696,1085492869623087313),(705,206715904262229),(709,309519165997612314212440637474),(710,1058448728715903115),(711,13724936101522781667380),(713,16913440948),(714,16443408564),(733,3539038),(735,119860592631832),(736,14315123789751604543522),(737,594245071879327059109264850984),(738,130307833077937),(739,14942159955973048975366),(740,15089733908562725388294),(741,15089887040847405711394),(743,15033319516),(744,1058466322915647686),(745,124528694319546960622256176),(746,3547451),(747,1139544861244612796),(748,1139536064883155144),(751,3481873),(752,139102985756733),(754,3948026603128125538351),(755,2892057),(756,3514649),(757,120410617782426),(758,3416349),(759,13651153627726985224245),(760,1080977169931051089),(763,1058466323049865370),(764,3186983),(765,9335079442422691348680),(766,7785398360),(767,3187015),(768,68727195025496),(769,53332622934104),(770,3468402267055859392541),(771,423364206314962958),(772,3547439),(773,175930249584693),(774,14647165200672710262850),(775,175930249584669),(778,120409141239986),(780,3547447),(781,117269494144196338226946082),(782,25300574268),(783,8633918497494601515146),(784,1139544860908855483),(786,1711498158918041660),(788,80273610948709),(794,3547457),(795,51680737902614),(796,13356005721448725102666),(797,14942313105852063088706),(798,80273610948710),(799,80273610948722),(800,1080944184179867760),(801,15052993570294320398402),(802,702641815480746012),(803,1080943082251624495),(804,8560226104488653357120),(806,1053922586415644778),(807,132502963167313),(808,13873392827815451885633),(810,134702725243050),(811,481935193277063182),(812,3514703),(813,1080959577744744497),(816,1058466322848465038),(817,4169428084752600662041),(818,3514715),(820,109412615340170),(824,175926223003701),(825,3514721),(826,76169189527147327024496705),(827,11585118278274758623261),(830,96218677321870),(831,132505044336841),(832,2941263),(833,563013731001835579),(835,1080943079768596527),(836,111225787599529899735777297),(837,170435509936150),(843,122105197422654854925770786),(844,1026919683100868776),(847,9335151511563212128460),(849,76473265962754263198695580),(850,76473266012298258220015771),(851,1139539913106481325),(852,14698045582),(856,175926223003677),(858,13355924648406880313355),(859,1085496717980852429),(860,2842718),(862,125359158403281),(863,1139543212648267957),(865,563013181648896060),(866,1139539913106604205),(867,175930249584699),(868,6980091992),(869,120410617757883),(870,563013732344250460),(871,3440734),(872,3473502),(873,3506270),(874,259998541189180248672323338274),(877,8633923006042299809964),(893,13577312604388730871887),(899,119853277724761),(909,1053958323832209555),(925,851283146058317978),(926,626468388938715869480406302854),(928,139104395690157),(930,1139516821147566234),(932,3407966),(936,623979815139066190117922373786),(938,11585073225236054728730),(940,9335137998015013798062),(941,9335038903428438352014),(943,4612194984015461744688),(945,102816485294234),(947,9298244509318241714380),(949,98967590600758),(951,113810661916807),(953,644068078464188462),(954,1085473624813813926),(957,981897978128883728),(959,132502896590993),(1021,539769061058762446553242501160),(1055,8855446057364291846193),(1057,1080969473349263407),(1060,522480785271013458),(1061,113813011112078),(1062,111228259737975696124600400),(1064,563003286044213277),(1065,123152886472800),(1066,15033221209),(1068,120409074057386),(1069,131956428636249),(1071,3449209),(1075,123153691877472),(1076,3383599),(1077,1058449279075868826),(1078,522470889397911640),(1079,68725987041368),(1080,76171182131347190535807180),(1081,3383390),(1082,11142315338119445266446),(1083,932356186829086859),(1084,1080977166776909916),(1085,53332622901328),(1086,3383611),(1087,1589803657770385434),(1088,1080943082252017745),(1089,3481959),(1090,96768768655499),(1091,14351864145614343323654),(1092,777520042879238915782403833882),(1093,1058466873409683663),(1094,986404330495197326),(1095,113809789468811),(1096,4612194984016132948048),(1097,4243043903368260198426),(1098,3514641),(1099,1058448728514674830),(1100,11142297321521979711530),(1101,96218677100678),(1102,13577312601639481630737),(1103,139102986346675),(1104,8855419025868775497821),(1105,8855139778499468304443),(1106,12987016787982040104977),(1107,15975362285431414972430),(1108,563001634830377008),(1111,139104596893867),(1112,8670956116773820547207),(1113,8154325639884241059904),(1114,1139543212648366288),(1115,7490080713748104462364),(1116,1139543212648317130),(1117,9335079442422691332250),(1119,423370803921633306),(1120,3481935),(1121,3449143),(1122,139104060408020),(1123,16443482292),(1124,3383643),(1125,2892123),(1127,3416379),(1128,981864992377716826),(1129,1134987379708313724),(1130,864771402066083904),(1131,1008905284121591904),(1132,837749804301860922),(1134,1058466322915647623),(1135,8707709930654252056605),(1136,1139536065151606984),(1137,3449191),(1138,1396172513025081391),(1139,3481903),(1140,423388948615282714),(1141,8892389113150192607367),(1142,1008884938055467054),(1143,113813010702478),(1144,423371354281426970),(1145,120960977551507),(1146,7084252354570109820987),(1147,1062978719844114637),(1148,114363102478511),(1150,3383607),(1151,1612350795918622790),(1152,864771402401169472),(1154,16980418780),(1155,80273610948662),(1156,3800452647788931833870),(1158,3416445),(1159,113811198787734),(1160,1139516821147631770),(1161,113811266068650),(1162,14315123807345938333762),(1163,16980418748),(1164,1135006073687965820),(1165,120409073827982),(1166,8707921672962785788108),(1167,932356184748441735),(1168,102814740168794),(1169,1058448728581857446),(1170,53332622934096),(1171,1085473625686343855),(1172,96218677174414),(1173,2170465435547780508135207559380998),(1174,3383631),(1175,2892111),(1176,3416411),(1177,1085463728604979342),(1179,139100838338653),(1180,6308765744),(1181,1134992872366907451),(1182,51681409073200),(1183,837755299443515453),(1184,837755300248821821),(1186,9298212941231439749181),(1187,1612350795918393382),(1188,114363102445743),(1189,927821796849270862),(1190,12765628834750780792858),(1191,132505715417264),(1192,517521504752677636828984098951),(1193,3481969),(1194,1135030266030686301),(1196,1135039063399211180),(1197,1080987070167130256),(1198,8633913992245169840270),(1199,3383659),(1200,12685041810),(1201,990912328639144083),(1202,120960977617083),(1203,9298217484421070184602),(1205,175926222905361),(1207,3449203),(1208,8892375592454631850127),(1209,70730204160225930346872970),(1210,8634058125023820988551),(1211,1053937981860438159),(1212,11585073224686030372890),(1214,3383667),(1216,132502963200105),(1217,76171219020309195453202601),(1218,114363101986951),(1221,8634062630277010899082),(1222,120409074032811),(1223,130305953980587),(1224,120960977158227),(1225,120960976576539),(1227,563013732344012860),(1228,563013731270271036),(1229,563013731270271005),(1230,130306826453197),(1231,119852807610407),(1234,103366643843242),(1235,292766414727782426),(1236,27649384508),(1237,113813010628743),(1238,3481963),(1239,10335928343),(1240,102814740168758),(1241,132505111232621),(1242,936862533691826311),(1243,113256207949902),(1244,238048629981232),(1245,13208332681418425950255),(1247,8412701700842472407194),(1248,129207784136843),(1249,508960090515767375),(1250,102816753819802),(1251,9298244509314483323048),(1252,76473450479738995181469900),(1253,111838108835827811588194388),(1255,1666400589322010674),(1256,1085496717980950733),(1257,842271548018737298),(1258,102815746965650),(1260,8670987648019868237962),(1261,76171182131347189529133243),(1262,1085489020795486384),(1263,8633913992245169733770),(1264,106115422879917),(1267,227),(1268,932341891634348177),(1269,1139543212648317098),(1270,120410080493719),(1272,1418692713071067178),(1273,15637733510),(1274,123616834470152191827386402),(1275,139104060407989),(1276,130303873360014),(1277,103915594293390),(1278,1139531663749259406),(1279,103366643761299),(1281,1085497266528559277),(1282,16443138194),(1283,139104395583661),(1284,1950085030084952078),(1285,896344759033901351275193958474),(1286,98416425255046),(1287,8892339547163059257488),(1288,71032804635591001771557038),(1290,102816082509963),(1291,37783101309046965024546833),(1292,788210208669253766),(1293,114363102257291),(1295,869297543829471378),(1296,11142297321521979711502),(1300,72543814313632103021019278),(1301,1878064824006098994),(1302,423364756406353958),(1303,1396179110363324454),(1305,76171182131347188388020378),(1306,1080926589241925649),(1307,123151745146919),(1308,1135026966690177119),(1309,9298140903428007329856),(1310,8264843975289668640829),(1311,12987070831177568550941),(1312,1008923428546789520),(1313,120409141239978),(1314,4612109392530448465962),(1315,797233348962942992),(1317,8412584591307564245127),(1318,8412526042313250930856),(1319,846779546095444138),(1320,14832787611),(1321,139104060145844),(1322,864790096045736000),(1323,864787345521631296),(1324,9298244509318241452204),(1325,99517547561103),(1326,864793943195304000),(1327,986399381686542483),(1328,1139513522142945450),(1329,6862977020473640075402),(1330,842269349196808334),(1331,106394770266998495117058142),(1332,1134992874514653275),(1333,1008891537675518010),(1334,85768417255452),(1335,4169428084752600211473),(1336,8265123232005697019962),(1337,6936466715207572832285),(1338,1139543212648366256),(1339,100948885029553636389298190),(1340,827014676003563426205791600654),(1341,11745312903),(1343,846779546699251858),(1344,806229005225246854),(1345,1135026963334570077),(1349,63229100056630),(1350,9335151511563211866284),(1351,71032730812578761746538634),(1352,1058470170803527855),(1354,9298240006267967250602),(1355,1585329197751697487),(1356,8633913992795529773222),(1358,1139516821147680944),(1359,8892357587952868196564),(1360,13651725653608265285682),(1361,13355929156955920621615),(1362,1058466322915647630),(1363,788212957448323206),(1364,10335969422),(1365,6936818041062713122950),(1366,9298167934925336166493),(1367,626468994619191868047584755868),(1368,13356040359),(1369,8634058125027579388042),(1370,423374103060545565),(1371,1080994218401956011),(1373,10334953487),(1374,13208386729564038815782),(1375,8670996655768945770638),(1376,1396179110094872614),(1377,76169927396920719559073873),(1378,1134992874514653273),(1379,16175112368),(1380,792729752087707787),(1381,138546787524713),(1383,1058466322848489614),(1384,7651336297),(1385,564555066033151200969620537478),(1386,8412584591307564245134),(1387,8412701699739739078795),(1388,7018293144695921616952871096942618),(1389,12952944736),(1390,13355924648408021327914),(1391,1058449279075877039),(1392,1049453076279591087),(1393,68915893012529460567990440),(1394,119860592689247),(1395,16913309813),(1396,1135006073687965813),(1397,1026919682631073959),(1400,950362888018804883),(1401,206715971575911),(1402,120410617364555),(1403,1085495068646301872),(1404,1396179110363324438),(1406,1053941280395296874),(1408,846779546028318867),(1409,1026919682631098536),(1410,113254932537383),(1411,981847947866824794),(1412,8265123242997524987979),(1413,1139516821147631786),(1414,1139544861982597307),(1416,1053944571010342955),(1417,67707889381477186628796509),(1418,70729023428980979902242951),(1419,810742502202146832),(1420,98967590600806),(1421,37783101309054662545375249),(1422,122408351372412926619615298),(1423,10847144907794660253719),(1424,1058466873409659027),(1426,8634058125026035843214),(1427,96216797290539),(1428,1085495067035623600),(1430,15637733519),(1431,10884029392041627942946),(1432,1286239),(1433,1139543212648267893),(1434,7084401006900703223964),(1435,960671695881713977011655163933),(1436,436900847009005597),(1437,8043483056850581823504),(1438,1396146124410445865),(1439,67133518563449852033142546417290903586),(1440,1950121864529895462),(1441,1139543212648169648),(1442,11585037196439035723823),(1443,4243233078744483184682),(1444,1067478468093370536),(1446,175926222856209),(1447,508958439301939247),(1448,7600923328665922953231),(1449,9298140877039728304144),(1451,123314123386407213708361757),(1452,16617317571321613030366934695485390877),(1453,25233760344),(1454,11806753962476375515201),(1455,62128715735087),(1457,9298244509318241558704),(1458,8043645193034236928064),(1459,1026919682966642856),(1460,1049464069583937707),(1461,108203104088588605979025455),(1462,1693485413769838650),(1463,9335151511563211907253),(1464,8855491099955487432747),(1465,12987435648586110189660),(1466,76472970675220451356410024),(1467,138546787393625),(1468,102261091672122),(1469,9298086840441269624910),(1470,927820695726727249),(1471,9298239962829606887517),(1472,8892384605701536342214),(1473,4612208498113751269468),(1474,8670987639219748421766),(1475,111230030823565154772009007),(1476,8634085101539662078048),(1478,76170591758937147002568764),(1479,76171182140359338062487722),(1480,981870487519322139),(1482,131954348261404),(1483,123155772022812),(1485,34156102444244244965580829),(1486,9298240006266692165771),(1487,105559626555456),(1488,842258351731556380),(1489,1080966725309087856),(1490,842257802512646278),(1491,1139531116342124698),(1492,1008927825452310672),(1493,9298244509316966645963),(1494,132502963683437),(1495,66196437121189355780538432),(1496,109412029908202684592807978),(1497,7342742365850772844723108072390698),(1499,1080983771161690207),(1500,981897978934190108),(1501,120410416005259),(1502,932341339932147846),(1509,16175112400),(1510,128106930692230),(1513,1135026966690234463),(1514,120960977428627),(1516,9335079445721897443537),(1518,3800322043399738089494),(1519,1080907895396548656),(1522,72846193216372715340259496),(1526,131955220537398),(1527,8855274886490302636058),(1529,76170370343931531317747741)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2522281 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x269c32180e10b91 0x10c41b480c90196 0x265c1f5872f0852 0x5409786831332) (w 0xa743ed875709a2 0x28e412879b0486 0x1144148ae70f66 0x273a022c0150646)) (q (w 0x269c4be80db1322 0x4bc16b86f70c56 0x1bfc1218015053a 0x1c5c380871506b2) (w 0x11618480a1008a 0x197448e84c71395 0x1f5c177897d0792 0x11c41b4862b176e))) (q (q (w 0x10c428f84d709fe 0xec4cd860f0852 0x3340978bb917e6 0xa4007801501e6) (w 0x16fc51c832d17a6 0xa4c0da81488077 0x1e0a050c02912c2 0x79436e8787022a)) (q (w 0x196c16d862b10d2 0x246c0cd81b100ba 0x15c44f3841d1466 0xa400a80ff001e) (w 0x92c3a840bd87ce 0x33405e816102be 0x3fc0978133026a 0x3fc22d83ed002a)))) (q (q (q (w 0xee022803b0612 0x254c2ae8bef0f41 0x196c28f82db0c62 0x1441a9889b0a36) (w 0xe6c06d8103024a 0x3c1e283c30052 0x5409a80cd025e 0x19142388674808b)) (q (w 0x2f6468863f11a6 0x31c5ef8bdd06a9 0x2e7409480370cb6 0xedc014839b00fa) (w 0xec1de83c50786 0x5409a80cd001e 0x4bc01d8045017a 0x11600a8135019a))) (q (q (w 0x2b9c3d980a30e19 0x5744ac40a39052 0x10341c485930a2e 0x48c05680b70842) (w 0x13041e180290206 0x5400784c3025e 0x2f60418128816f 0x5f421040bf81a2)) (q (w 0x11407ac0cf07d2 0x3c261803b017e 0x270405b4045802a 0x116014803b008a) (w 0x279c02280a305f9 0xef41db8135019a 0x11600780150076 0x18fc483833d0c89))))) (q (q (q (q (w 0x21c2051c8d111b2 0xedc014804513ce 0x3c00a803b0786 0x2de0678370808b) (w 0x5f60d88a9505c5 0x5bc3ff81ab1061 0xdc097839b17be 0xe2c0be865b077a)) (q (w 0x1144f383b713b6 0xec1e283c30052 0x5409a80cd001e 0x55c4a88152833b) (w 0x28cc2a680f70246 0x21a40ce81e30336 0xdc32d82db0c56 0x276c1c5835302fa))) (q (q (w 0xef41e283b713ce 0x5409a80cd0786 0x114014803b001e 0x21c426d89be833b) (w 0x1140ce80ff069e 0xec1db83c3077a 0xee014800f002a 0x4545db83c91391)) (q (w 0xec00789e715ca 0x334099877b0052 0x116a022c015026a 0x542428123083a) (w 0x281c164419d8076 0x1afc29b8759086e 0x6ae014803b031a 0x85456889790dc1)))) (q (q (q (w 0x14742ae85590336 0x18c422a887d12a6 0x36c5f78b5d0c56 0x4cc014800f0736) (w 0x4bc09a81ab019a 0x73601d8015090a 0x5401d83d70051 0x1bc41ae882c83c7)) (q (w 0xb6c31889530aba 0x1740f18a5b0cb6 0x10840e683ed0252 0x2314190851f0a7e) (w 0x6ac17b8bed07aa 0x4bc0078bd90736 0x3344f3834d0266 0x1214482819d026a))) (q (q (w 0x11400a803b0052 0x231428a8336833b 0x117422d83e707da 0x1214014819d01fe) (w 0x11601d8015008a 0x2db42ac897915a1 0x18c443e885f12a6 0x2fbc5ae862b0c5e)) (q (w 0x1141e283c30736 0x67600a812f001e 0x1b7c3d081150f39 0x5402283c50786) (w 0x147c0ce4115801e 0x147428b857f0336 0x2dc0568389081a 0x36c4e0810307d2)))))) (q (q (q (q (q (w 0x454097833113ce 0x3c5ec80f3019a 0xc240228029120a 0x2cd2056c0150076) (w 0x16cc2dc85190b22 0x28a0cec0290076 0xcc41c48353016e 0x3cc0668045025e)) (q (w 0x3c014890517b2 0x28e18480150076 0x49e022812711dd 0x4a4487807d036d) (w 0x14fc051851d024e 0x279c05680bf033a 0x3c09780f30662 0xec0148309120a))) (q (q (w 0xea051c015008a 0x2132056c0290d4a 0xe6c31e8ba31432 0x5402283c50786) (w 0x1c4a093c0f7001e 0x15c04b810f01a6 0x1bc5ee82450476 0x1bc439a8839105a)) (q (w 0x15743b287e1103e 0x5fc33e80370cb6 0x177c09380130012 0x18c447e85ed12a6) (w 0xaec16b862b0c5a 0x108420085b7052a 0xf0c1cd851d0712 0x4bc19883bd078a)))) (q (q (q (w 0x2f6407980cd022a 0x4944e080db0d4e 0x241400783b70246 0xec4f380ad0a3e) (w 0xde0148015008a 0xdc28a89ab0291 0x270409280f7015a 0xde022802913ce)) (q (w 0x14740508389016d 0xa44f3800f051e 0x52204bc045017e 0x2fc04b81b501ea) (w 0x2f6419880a3006e 0xc244828045001e 0xde00a803b0052 0xbc11a81f71161))) (q (q (w 0xb24330815902aa 0xd1c07985d7024a 0x95c48280ff0662 0x2cc4479845d0d8a) (w 0xf1401b834f090a 0xa401d80450786 0x21cc007c015001e 0xa635c894c802b)) (q (w 0x1ae201bc00f1151 0xa8c20c403b801e 0x181a022c00f01ca 0x203a04bc00f02de) (w 0xa600787e90052 0x2492050c7070c05 0x2e2440840a3801e 0x2de498894c815b))))) (q (q (q (q (w 0x3363f383a31005 0x34e00786370f1d 0x28600780a10ff1 0xcaa079c29b1351) (w 0x3c30140f58a6e 0x45645187ce821f 0x49e376816f0dbd 0x29ea056c0ad1029)) (q (w 0x6bc0a4417f81de 0x7ec14a8a4e833b 0x5bc3d041ab85ae 0x3c36741b7905a) (w 0x78e0078938839b 0x21e20d5c1ab05b5 0x16c4f04257801e 0x19b202dc2b9151a))) (q (q (w 0x3c4744267802a 0x8ae1158be48597 0x12ea177c00f10d9 0x3c25b42f7801e) (w 0xc3600788a48613 0x12e2190c00f0891 0x3c25a4323801e 0xcb6007844c8657)) (q (w 0xdfa19bc00f0705 0x3c1c34353801e 0xd66007860086ab 0x18da1aec00f0cc5) (w 0x3c2fe4369801e 0xdc600785ba86df 0x1b4a1bac00f0e91 0x3c368437b801e)))) (q (q (q (w 0xc1e007830686ff 0xe21c1c00f117d 0x3c43d4039801e 0xe1e0078a44870b) (w 0x22421c4c00f0c09 0x3c1664393801e 0xeb60078848859b 0x2ad21d9c00f14dd)) (q (w 0x3c53c43bb801e 0xf2600786cc877b 0x10621e6c00f0d85 0x3c58d43cf801e) (w 0xf5e007843a87ab 0x17921f5c00f0a15 0x3c3af43f1801e 0xffe007893c87eb))) (q (q (w 0x2d1a206c00f1671 0x3c516440f801e 0x104e00789088823 0x23c20f0c00f03c1) (w 0x3c5b94415801e 0x10760078b5e8833 0x9fa219c00f169d 0x3c1fc427f801e)) (q (w 0x10d60078b8287f3 0x29da21dc00f1719 0x3c51f443d801e 0x11160078a668887) (w 0x2142224c00f0d91 0x3c22c444b801e 0x11460078ad8889b 0xe0222bc00f1385))))))) (q (q (q (q (q (q (w 0x3c09c4381801e 0x4e60fa8038801f 0x11222cc12f0e45 0x3941e7404588e2) (w 0x7d4013817a879f 0x7cc59681f488fb 0x109c216864288ff 0x120e21787148903)) (q (w 0x121e1ce84670645 0x128641e82ad0e6d 0xc8a254c5431405 0x3ec2c644ab925e) (w 0x12c64868374895f 0xdc225ac00b1591 0x66c20a44b78c6a 0x12ee0d183828973))) (q (q (w 0x1f12263c8cb0641 0x16043e944cf8266 0x1f14238845889bb 0x19f4006445988d2) (w 0x10f2271c1af14ca 0x139e1d28323125e 0xe9c47f868104bd 0x13fe1b6835689f7)) (q (w 0x5ec0118ab10665 0x340048ad28a13 0x3623e81f28013 0xe223ec28b0f71) (w 0x19944a6450b83f2 0xf861f0832c8a4f 0x127224ac495065d 0x118c4a6452f838a)))) (q (q (q (w 0x2a402181688a63 0x2a623789148087 0x23820b4c20b0b95 0x16e2105c4850ade) (w 0x1ac4395453f822e 0xb5a2a2c7c50f5e 0x14dc015454b896e 0x145c1b5891c8ac3)) (q (w 0x3ce00a80f28adf 0x15e42bbc96f0399 0x163600a869a8af7 0x6c40d5455f8abe) (w 0x16942da87f68b23 0x164e14a851f0afe 0x78a281c1930a05 0x12c42d44597842a))) (q (q (w 0x169651583748b33 0x15aa2d3c8c106fd 0x8541ff45ab878e 0x16c62c880388b5f) (w 0x46c1bf45bb92d6 0xade15b828e8237 0x6a415a8219149d 0x16fe4d6837e8b7b)) (q (w 0x2b7a2ccc5210b31 0xdfa2e6c1db03b2 0x18641b845df9106 0x179605c824a8bc7) (w 0x9a22f6c3b50645 0x11ac19045f38bc6 0x17f615c86148beb 0x6a4546825d0181))))) (q (q (q (q (w 0x180e10a86888c03 0x181615d86550b69 0x181e1c2864f0891 0x78a18fc185063d) (w 0x24dc1b7461383f6 0xcfc08d4627821e 0x18b614a854a8237 0x17ca317c4690145)) (q (w 0x1acc32845f382de 0x12c42d646318c56 0x68c02587708963 0xeec14081fb0336) (w 0x175409a878f0536 0x36c3cf878d06e2 0x18de217810e8777 0x3440678a15120d))) (q (q (w 0x193e4d8890f0c8b 0x23e2328c0d1121d 0x145429b884b07b2 0xde43d285b90a7a) (w 0x1e5c3c786ff085e 0x464096812b022e 0x143ca8103025e 0x7ec0428651000e)) (q (w 0x21c44b878d03ee 0x45e14d823c810b 0x21c042830f0cc1 0x127c3108a94810b) (w 0x292c4ad865513ce 0x40c0d882e30446 0x1e6c09681350262 0xc8a11ec007000a)))) (q (q (q (w 0x36c3cb846b098e 0xe643ca839b066a 0x1944077871f0cc2 0x21c042802f1292) (w 0x5744fd89a486f3 0x2741bc83c3046a 0x8f40bb81b105c6 0x252433083990696)) (q (w 0x21c3288085005e 0x1bfc2178384847b 0x40c097879706f3 0x2524330839b047a) (w 0x1c0028085005e 0x28a042c0870ca2 0x17144fb423d88f6 0x5dc4fe876b162a))) (q (q (w 0x1e3a24fc00513be 0x4d436f87a1142e 0x8f43cb81330786 0x3c438f849f0f4a) (w 0x25244b984530736 0x1e344ef802f0732 0x1e7c0438651000a 0xc3c559449f810a)) (q (w 0x21424f80ff098f 0x226a042c0050ca2 0x107c447449f810e 0x21c24f809f00a2) (w 0x5ea028c0850c9e 0x27e0dd89df02ae 0x21c028839900aa 0x21c44d80850c9e)))))) (q (q (q (q (q (w 0x21424f4051810a 0x3e4206879482f7 0x6cc48384410e3e 0x127e042805102f6) (w 0x1e843c78215022d 0x4cc1e181350dbe 0x110438f849f0f2e 0x66c327878d01b6)) (q (w 0x45e1cd808502f6 0x241c08b80cf121d 0x214028817b0366 0x110607285f4822f) (w 0x1a8a24fc0cf120d 0x1141e787a5052a 0x1e5c3ca871f08d6 0x3ac24f890e808b))) (q (q (w 0x66c327878d008a 0x2a9404281b3120e 0xe5428a834b066a 0x1440bd8087022e) (w 0x39414d8414808b 0x4d43c7812f0e3e 0x45c5528795008a 0x1e34028817b0336)) (q (w 0x11604380850c9e 0x14607284b91135 0x4d43c7878d0536 0x26c455440858f2a) (w 0x22a042c6a9010a 0x3f4094892900aa 0x45c0288794822f 0x1e3c14d8085120e)))) (q (q (q (w 0x2852028c1350f1a 0x21448380511362 0x144068812880a3 0x45e38f8123010b) (w 0x1e3c3c6829b0b5d 0x14dc35f8aae82f7 0x12144fe817b0f42 0x2c9c20a417b8e3e)) (q (w 0xeec0bd87a5006e 0x143c681030536 0x21406d8051000e 0x1e3c09986df0e3e) (w 0x29cc2884103826a 0xcfc464895f129a 0xd2e16e878e82f7 0x15fc1ddc6d50b39))) (q (q (w 0x118c236846f0b6e 0x1056126873f0f22 0x127e28984c90f45 0x1e7c0cd833f0b7e) (w 0x14463ce82e303ea 0x158c47084bf0a11 0xaec30285b70b8a 0x1e6c3b582350caa)) (q (w 0x238425f83328577 0x86c4fe85030982 0x86e0f5879b0576 0xab44a689b90ccd) (w 0x1e7c10d87a508e2 0x2a3a10dc1fb0f1e 0xbc288821b13ce 0x143c981770046))))) (q (q (q (q (w 0x149a011c79501b6 0x127c154868f082a 0x18ac19f878f0696 0xb7210dc17b0d66) (w 0x237c05b42bb855a 0xbfc12f851f0ca6 0x1e8401883a70aba 0x86c5b3821f0322)) (q (w 0x1a6c15d87a50f3a 0x7ec3cf817b0c56 0x7dc44b819b050e 0x3fc3ca802303f2) (w 0x4d436f878f0206 0x21406d81170266 0x1143c9879b00a2 0xcfc20740238e3e))) (q (q (w 0x4d4079878e80a3 0x132456e8794810b 0x6ac3cf819b131a 0x544d6862b0b76) (w 0x1e4c3ce87a306fe 0x2143c6878f008a 0x1c7c01180750dbe 0x85401b4023826a)) (q (w 0x8e0978022810b 0x2de09886b10f1d 0x1b7c079c3a506f1 0x5431580b70207) (w 0x45e01d894c816f 0x1e54547846b0f3e 0x1e5c05b878d01fe 0x1143c989e70046)))) (q (q (q (w 0x34409480db000a 0xe941c2417b8102 0x40a10dc42f0323 0x5ec38f81038256) (w 0x1143c980230f2e 0x8c081879682f7 0x1e52081c0450f26 0x97e231846b17aa)) (q (w 0x5e43ca8a8f0779 0x19b4496843d066a 0x1d436f825f0646 0x241c094805d0ee6) (w 0x1e344d88a150c8a 0x5ec081871f016e 0x1143c981dd13ce 0x12c2011c0230f2e))) (q (q (w 0x16041e44045853a 0x40e11982e4816f 0x144a089c1130181 0x6d44e9417b8b7e) (w 0x2ab41e6425f895e 0x204c14989610172 0x10ea15dc815052a 0x2d1215dc2bb01fe)) (q (w 0x90c3be81a313e2 0x20342648797001a 0xcce0cd840e801b 0x26921a5c4c91019) (w 0xb543e2437982ba 0x205455180ad044e 0xdd42da862b030e 0x1ebc0ae8437002a)))))))) (q (q (q (q (q (q (q (w 0x75c0ec81d106f2 0x204a0e8c80f03f6 0x203c3be81d10696 0x86430987c483a3) (w 0x2a8c3be41d183a2 0x22bc2da81f30a3e 0x15e42bf8581102a 0x203a0ebc1c1030e)) (q (w 0x5940eb81d98696 0x18641ba824304d2 0x1e5c40781d106e2 0xfc4021828083af) (w 0x5940f9877d0346 0x214c467888309d6 0x1324408837506fe 0x55c40684a5001a))) (q (q (w 0x203c40487d9037e 0x74c0ed829503a2 0xaf415d400d83ae 0x5744d28a61052a) (w 0x143a006c00d0f5e 0x203425284c9015a 0x7545298375030e 0x574006819b03a6)) (q (w 0x204c0e8880f02ae 0x55c2a184a4801b 0x6fe12183828087 0xee42ec83470319) (w 0x1c6c4c541d1877e 0xd32080c00b0202 0x64c45a41d393ce 0xe8c1ae41939686)))) (q (q (q (w 0x76e35e89dc83af 0x1f12113c4c90af5 0x95440842bb947a 0xab436c42558be2) (w 0xb560d88518857b 0xe5a1a3c5650469 0x2f2a1a5c39906d6 0x89c3e8434d8786)) (q (w 0x2982113c7cd0f96 0xdf454f436b82ba 0xdac2a44379890a 0xc3c1a0436b956e) (w 0x2bc09443838842 0xef626f8b48815f 0xcba1dfc0fb1741 0x173416a432f8916))) (q (q (w 0x76e56381da881f 0xaa0f7cbcb03dd 0xf0c244402b922e 0xc7e26a831e882b) (w 0x138a1b5c36b0a8d 0x2c12f443781f6 0x10f60d8860084bf 0xde221bc07b086d)) (q (w 0x394395437987ce 0x122e0ea84a48913 0x127e196857515b9 0x1296237846d0c75) (w 0x12be15c891716e9 0x12c61c28ac3021d 0x15bc2b58b690acd 0x272425fc1cf0a72))))) (q (q (q (q (w 0x1c8415687bc89c7 0x1b5418f44eb9276 0x145c1de851c863f 0x1e3c063843e877b) (w 0x3e446a45038252 0x106c43b450981fa 0x2fc35488d506a2 0x28c23184590f86)) (q (w 0xe41cd890f010e 0x2c544fe87d28837 0x114c1cd809d047a 0x4ec01783cb072e) (w 0x3c428489df0e46 0x11663e2808701fe 0x21c1ca89b51119 0x113c160813a8a23))) (q (q (w 0x1f4c1e5809d0b8a 0x106c016802513be 0x1f140ee890f0ede 0x21c05988d50a22) (w 0x115448f89de8583 0x2cc46a82c101fe 0x106c5d742c1810e 0x25941a287c50276)) (q (w 0x26d401289df013a 0x1f2448785f70ede 0xe0a20dc08703ba 0xe5c09184590986) (w 0xbc1e584530696 0x106c07f808713be 0x66c43f83228247 0x1f4c0fc87c50546)))) (q (q (q (w 0xe6c0178463068a 0x1984445884b0bf6 0x1f24091834f154a 0x3fc3d380db010e) (w 0x48e20d80f10e46 0x21c09186a911a9 0x1a7c1fa87d28247 0xcc41e184010f9e)) (q (w 0x7ec22787cd0582 0x941e5834b0cc2 0xe6c3e4890f005a 0x21c05988d50a22) (w 0x175c43840258246 0x10040ac89e70592 0x23ac19883b7046a 0x298c04e813b0f92))) (q (q (w 0xe6401781f713be 0x3f409184550a22 0x21c07f80f10a12 0x2cc56b80248167) (w 0x19a2012c0870f92 0x142a059c89701ee 0x1f02091c16502de 0x1ee211ac7cf0746)) (q (w 0xe7c15542c18746 0x1f32198c30905ee 0x78c3e1434585b6 0xede19f83368707) (w 0x106e24c872f11c1 0xcfc1bf89ad0a19 0x13a2227c7c30f9a 0xd9c286401f803e)))))) (q (q (q (q (q (w 0x274425f435f86be 0x1edc26487b488ab 0x1266545879e88b3 0x226225fc0871649) (w 0x12fc3e044c38346 0x14464f3851c8a13 0x275401c819b012d 0x149e02e878f14ae)) (q (w 0x2a3c3e080510f99 0x1f2c04b8039121e 0xe9c29740518872 0x238c28684f906ce) (w 0x195c2c28581030e 0xdd40e6833f0992 0x142437187cd044e 0x1d1c4878075151e))) (q (q (w 0x1440cd87cb0872 0xe21b3c78f00ba 0xa4c11b83670be6 0x149c00580510336) (w 0x4a402e89e70f96 0x64c11840518f1e 0x23dc4e441939686 0x3fc4ea43678a6e)) (q (w 0x68c3e187a70202 0xcd428e87cd067e 0x77404b819b13ce 0x13cc32445098f82) (w 0x133c421451d89e2 0x12cc1c644cf846a 0x1604231859b0846 0x133c4f587d3016e)))) (q (q (q (w 0x2dac3e685190a3e 0x142419b839b0a3a 0x66c0fd87d113ce 0x23043e080970826) (w 0x54359837f1106 0x105620a87c4871b 0x133e3e580ff0a05 0x1c8c443846d0151)) (q (w 0x36c0778245088e 0x133c28187c304d2 0x1a40358a2f0f4e 0x1f1c3e0838d00ba) (w 0x5bc3e887470f7e 0x18641bd86650f1e 0x1f12054c7cb06e2 0xf1c1e287cf06ba))) (q (q (w 0x140c52e80730736 0x1f2a039c7030f96 0x10543e7435d8a06 0xc84426846316ca) (w 0x254c1ad83350736 0xd2c1cc83970cca 0x1f0c187837b06fe 0x3ec07f8a5d01de)) (q (w 0x1864039835d01b6 0x1f2c0ee87c906e2 0xdf408787c480e7 0xe3c21084630846) (w 0x5e41f689630692 0xabc52e80510f86 0x1cc03e80831202 0x1ce1bb87d10f92))))) (q (q (q (q (w 0x13b20bcc4f316d5 0x2a4441830109ee 0x1e3c3e5816f06fe 0x2d041b840a98f82) (w 0x5bc05480730f4e 0x1ce3e8878f0f96 0x204440781d91415 0x1403f80588153)) (q (w 0x28c2aa804480b3 0x19941904037806e 0x1fe0ac818a808b 0x19b41958551016d) (w 0x29c1f1418b802a 0x93c38f89cf04d6 0x16641fa81c70b96 0x18644b789cb02c6))) (q (q (w 0x2bcc27e8371039a 0xb7c00a86b30b3a 0xaac58e89150cf2 0x11dc1ac842b0966) (w 0x1c643968a6908e6 0x1cac2c085a30e4a 0x162c1278b3e82c7 0x16042ce8af309fa)) (q (w 0x25bc295863b0a5a 0x1cb40e683cd016e 0x160421a87250e32 0x540c5827a816f) (w 0x16043958163172e 0x62e21886f682c7 0x62c05b84290ded 0x2de1ac80150d66)))) (q (q (q (w 0xf141b083070e4d 0x27d436c864b0c86 0x1c8c16d85970c16 0x1c9438c872d026a) (w 0x10a41bd86590c56 0x543598af30862 0x1bdc262839b0b02 0xd6421180b708c6)) (q (w 0x2e3c28c40b782c6 0x62e207854c82c7 0x2aac21b81af0e75 0x1bbc10a87cc835f) (w 0xce019806484f7 0x5040a28add0ec1 0xaae245847e80cb 0x18d4097860f0e6d))) (q (q (w 0x152a16fc83d06e2 0x6c40c54307855a 0x20403d863e8317 0xd3c1c58baa8657) (w 0xadc25181310112 0x1d144b286cb0bd6 0x11a42e742b7826a 0x1d1441e8813100a)) (q (w 0x4d40058007056e 0x3dc058812901ee 0x173a15bc5e50496 0x201409a881308d6) (w 0xacc0968a430e6e 0x25c41742b3856e 0x29fc058812900ba 0xa240cd87a30f12))))))) (q (q (q (q (q (q (w 0x20ba15bc2b3050a 0xd263d1841102de 0xa1415b82e503f6 0xa163c482b30336) (w 0x92c12c81310205 0x2ab2081c28512c2 0x66c2f6812d0e8a 0x4c4379820903ca)) (q (w 0xdec1b886730c12 0x4d4094881300ba 0x40c07b80b10172 0x2c63c482851072) (w 0x20f2081c1310de5 0x11ac23d88050bfa 0x2c409a88130b9e 0x11a058c12d0e6e))) (q (q (w 0x43c1f983e50002 0x103419483ab0762 0x1cdc379846b0712 0x1994411812d0262) (w 0x9041f2400186f6 0xec425d810f07e6 0x11ac20683290756 0x4c439b86f301ca)) (q (w 0x19943d18823025a 0x1e24402800106f6 0x4d440980b10f76 0x10340988b7c8003) (w 0x204c1bb812d0e6e 0x640281350002 0x1c52023c4830709 0x2b6c09886f30436)))) (q (q (q (w 0x20944f38a108483 0x412087f50162 0x1eec0d183488003 0x42413e4241906a) (w 0x4b411c87370506 0x20bc04b806300be 0x233c120820303fe 0x208c3f185cf06ea)) (q (w 0x1eec41a81a30f46 0x2c43c48001026a 0x10743c440018206 0xc7a02fc0010fa2) (w 0x94c0e383fb0636 0x152c0f1836f0892 0x99c18482f706ca 0x43e887e30ed2))) (q (q (w 0x17e38a805f085e 0xe14232839f0c85 0x19cc2438481021e 0x8040f1406386f6) (w 0x40e09986f28163 0xdc431a87d112d6 0x17c40980010f12 0x118c25583368003)) (q (w 0x17e230845b066a 0x64e0c984a90e81 0xed405180150ba5 0x118c2f041ff842a) (w 0x1bcc14a81fe8407 0x2504097812b1026 0x430981f483ff 0x7fc0d8886b024a))))) (q (q (q (q (w 0x7fe41c82950002 0x173c34d82030ab9 0x7d40fd8203802a 0x1bcc41c83b50002) (w 0x1f4409a88130262 0xfb402f423983fe 0x1fd4206880500bf 0x174043832b024a)) (q (w 0x4b439b80010472 0x20e409a8813076a 0x7fc3e881310de6 0x21c10d87f48473) (w 0x10b45ac421b8002 0x80c0c885cf0426 0x1c5441187e30ed2 0xed43dd82a1053e))) (q (q (w 0x74c1ec42039026 0x80c3fa8aa5159e 0x86c1da840d100a 0x4d440982390362) (w 0x4c4379812d0e6e 0x20e438a81ff0fa2 0x24cc50741d38002 0x33c31f41ff83ee)) (q (w 0x20940d7420381a2 0x80c07d80050002 0x80e16c87d0835f 0x152a10dc1331025) (w 0x88c1014239853a 0x10bc221420383f6 0x8f2120c0150cda 0xea40c6423d8746)))) (q (q (q (w 0x80e1018000831b 0x15aa129c0f50ac1 0x854081402b8056 0x291c1118a348207) (w 0x25ca142c0010fa2 0x1eea159c39900aa 0xade00085910d8e 0x20e2153c2a70a95)) (q (w 0x16841c084f10ada 0xe6c0e6885f0906 0xb660f181fb008e 0x59417f8947105d) (w 0x1bcc03c89e9072e 0x41d183b50fea 0x10bc224431f8736 0xa142b684f10e2a))) (q (q (w 0x20e4023839b05b2 0xca602387f50746 0x13342b6831f1071 0x403c81f7072e) (w 0xa141cd81cd11c6 0x1e6194804705b2 0x20e418fcae10ad9 0xca403c86f3076a)) (q (w 0x11c1cd82d9050a 0x94c5a140478002 0x9c4f9897080f3 0x9e49182e31522) (w 0x1f44129c04715b5 0x238424984a0850b 0xb660238813104a 0x1f4441c85970de5)))))) (q (q (q (q (q (w 0x11c10d432984a6 0x263408d88048437 0x12440d5851f0336 0xa5409782df1282) (w 0x11c40980010a96 0x1fd400a862b106a 0x86c19483c30ae2 0x204c41282530fa2)) (q (w 0x80c4d9421b808e 0x238416c883d0b5a 0x11c409882508c6 0x131421186308407) (w 0x5431586c10406 0xa1402388130436 0x40e08181e28407 0x11c40982530fa2))) (q (q (w 0x204a101c2031072 0xfba081c0470206 0x10842428a5115e2 0x253c0d78325153e) (w 0x7ec14a89410ada 0x20e42b881e30a96 0x204c10182f30206 0x204c0978825008e)) (q (w 0xaac4e341af808e 0x1d9c28081e303f6 0x40c41c8571035e 0x11c4098001104a) (w 0xa1410182f305e2 0x20f403c81d28003 0x78c15b829503f6 0x1f4400a862b0a96)))) (q (q (q (w 0x61298001104a 0x1172023c56308fd 0x3943914103890a 0x8fc1ef857c835f) (w 0x1a4434988870c1a 0x6142a98535093a 0xc5c02080190392 0x182455e81e90822)) (q (w 0x7041bf888306e2 0x13240bd836306ea 0x10621184488033 0x88c5b1827514b1) (w 0x66c19a85108383 0x80e0fd8af683a7 0x3ae07680eb0291 0x90c0df89930b49))) (q (q (w 0x86e1da838481db 0x8fe26485bf0a1d 0x5c44ad80b3072d 0x2a4422984ff024a) (w 0x21ac08c89c1026a 0xc22059c6210572 0x2e42fb41199142 0x2eec05e81b90296)) (q (w 0x2f607f86151486 0x22841868b3b0611 0x2d450242538612 0x91411d892a84eb) (w 0xaae55d826e850b 0xae17885410055 0x1b6a15bc3c30729 0xb1436d42d98572))))) (q (q (q (q (w 0x96612c82e485bf 0x2162178c5e304dd 0x2c1218bc98b0172 0x189a194c12700ce) (w 0xd6437a832b885e 0x19c37486d7085e 0x2dec17743498002 0x26dc382832b037a)) (q (w 0x4b409a83490fd2 0x1ee20dec13105c2 0x66c0df4115822a 0x2c2401d832c85df) (w 0x3fc06d87f9101e 0x28405180288077 0xd2600284c6865b 0xd763e58bb30f85))) (q (q (w 0x18ac4d6834505b6 0x7ec1a4801506fe 0x7e40fb88970336 0x29ec07f80010102) (w 0xd8e19f849e86c3 0x2af4237846d0da9 0xd8c3f787d50e4e 0x127428743898286)) (q (w 0x132410a820f045a 0x1ca43ff86e7055a 0xe360e381430712 0x144c28783390939) (w 0xab42648215041e 0x1ca43ff87e70dce 0xcec1dd42ad838e 0xbac1ee85730fde)))) (q (q (q (w 0xab416583630642 0x199400a86b3071a 0xdfc4d6888306f6 0xfba165c1c70286) (w 0xac1be84210806 0x9ec4a28afd1066 0x7ac14382cb103a 0x78c2a5819b0352)) (q (w 0x18ac0b280db0356 0xae11b8001002a 0x8b422781c50da9 0x2af41ae83dd129a) (w 0x1f3422887c10992 0xac3df87cb0f86 0x9c413481430476 0x36c0bf80070266))) (q (q (w 0x5dc017816501a2 0x220c1bd866506c2 0x734461837f135a 0x3fc1a480010046) (w 0x2d944a6402b94f6 0xe0c3e287c1038b 0x7d60fa81fb0356 0xfbc17d840315d5)) (q (w 0xd9418d87fa8597 0x19b418483850712 0x220c1bd8665002a 0x61401d837f135a) (w 0x167c22485830ae6 0x9c416584210846 0xd740f1854b038e 0x7d40cd81a9050e))))))))) (q (q (q (q (q (q (q (q (w 0x1acc315817701b6 0x26b41bd8665002a 0x9a411d823706fe 0x20401783490056) (w 0x230c00380d102fe 0x59453d80ff039a 0xee000802306c2 0x1fc423584a7088d)) (q (w 0x206c40788010e66 0xac13481430076 0x36c0bf80130692 0x54336836102ca) (w 0x734461837b0cca 0x29ec07f80010046 0x27e404e83468057 0xb8c54782d51292))) (q (q (w 0xd8401781770056 0x29ec07f800513ce 0x76c210402b8102 0x2a74130862114a2) (w 0x88c56389c7149a 0xbc2de817714f6 0xcb201dc02b01a2 0xb94089809d92aa)) (q (w 0x12c14380ff01b6 0x95400385bd02fe 0x3fc1a481310076 0x44e015813514f6) (w 0xa2c13a805b0139 0x95408982e103d6 0xd2409880db0076 0xac09a8a7b01fe)))) (q (q (q (w 0xbcc1f7403b82fe 0x1c0188421007a 0xf612a809c8063 0x16e37481d909f5) (w 0x1fa204ec2550659 0x2034408880f00b6 0x16342ae405b8ff2 0x16e428f805b1142)) (q (w 0xbfc01e809d08c6 0x95400084170062 0x7fc14381fb043a 0xd2401d81f903ee) (w 0x29ec07f80db02fe 0x3440158131026a 0x9d405940318102 0x88c14589e702fa))) (q (q (w 0xc40d882e305c2 0x29ec040802b0262 0x88c585818a8057 0x3ec025814b029a) (w 0x128a018c1b101ee 0x2a3c2b68bd51482 0x244c09a814713e6 0x88c3bf8775086e)) (q (w 0xb540e7818b09be 0xc43a2876313ce 0xc601581b1025a 0x263421d82670889) (w 0x2d8c0c7847f010e 0x88c563829515c6 0xc40988135025a 0xf60ab89828077))))) (q (q (q (q (w 0x205202dc08707a5 0x2714139409d96ee 0xc401d8927007a 0x16540b8403b8446) (w 0x65c487856d1482 0x263458180cf026a 0x10c4e28a7f0262 0x4b43a282b9153a)) (q (w 0xee1118ac70076 0x1d1415c843d1221 0x2c2405440b38076 0x26b412b880f0153) (w 0x164553411386fe 0x1660158087121e 0x263450f8a15062d 0x255408941438062))) (q (q (w 0xec01880590286 0x4d4000812d0166 0x16623881168077 0x55415c81491349) (w 0xefc06d805911a6 0x252c018864d1242 0x3dc01580fb177a 0x184c02540318076)) (q (w 0x3dc0188a5d033a 0xac5d2803b8056 0xb5431288b28097 0x118c4f3833509ce) (w 0x1b8c3e18bd50d96 0x54360854b00a2 0x4a403a805d0062 0x12c4ff8295019e)))) (q (q (q (w 0xec3b182930bca 0x2cc2a587c08167 0x27fc14a890f0062 0x2ce02580cf0076) (w 0xa54059854b0f99 0x2ce025803113fe 0x76c1ac800f106d 0x2f34594400f8846)) (q (w 0x20cc00784210622 0x54315834504f6 0x7b403a890f0056 0x1f3401d80cf0252) (w 0x2cc0d8804b0062 0x44e316828c801f 0x6c43e6800f0172 0xec02580310166))) (q (q (w 0x16042ce400f8002 0x14602887c28167 0x132456e85930a1d 0x4142fc82ad02ea) (w 0xd642c282b10b82 0x543598b5b06de 0x4fc0e3837f135a 0x66434c41178302)) (q (w 0x108418882f5064e 0x9a400d81170846 0x7c411b824704d6 0x7ec1468b010336) (w 0x152c0f182950356 0x9dc0ee898b00a2 0x4a4000802b00ea 0x73446180150c56)))))) (q (q (q (q (q (w 0xec02580cf121e 0x3e018800f0a0e 0x14605c811300a1 0xc4000800f07da) (w 0x3e01d804b019e 0xc41f680510001 0x1082028c03b019e 0x243c0158bcd0082)) (q (w 0x3c02884f10076 0x2854011804b019e 0xfac140400f8076 0xae07284710546) (w 0x1403d81b31135 0x1062f1826c8077 0x26b408d8b070a1d 0xb343da404b86fe))) (q (q (w 0x13cc55e40518f6e 0x1ed45b5878c80f7 0xebc08841178f6e 0x1e3c12182268223) (w 0x50e5b5878e8237 0x51e3d78a71021d 0x50e3e581430f99 0x1ee43d784570f55)) (q (w 0x5c612184ba82af 0x5d614a851f0b51 0x104a011c0230ee1 0x1e9a0bec03900ce) (w 0x2394415417f8a96 0x18640bf824307e2 0x281c3ac803906e2 0xafc14a82c513ce)))) (q (q (q (w 0x1eda0bfc0010e82 0x200439987cd067a 0x1cc444987ca830b 0x6bc3e141979722) (w 0x67624487f88333 0x24aa0d4c61d0b39 0x1a5c0f141ab8606 0x6be03580690b8e)) (q (w 0x25c0cd862d0515 0x8ec12287b7035e 0x5bc1348a2f046e 0x186440d87df1056) (w 0xa1413441b386e2 0x13540b784c909f2 0x80416e41cf96d6 0x914145892b052a))) (q (q (w 0x76e0cd82370476 0x13bc1738303039d 0x1864264816f15ba 0x26b40e688e306e2) (w 0x15ac03741cf86fe 0x7ec103851f0736 0x6bc0f2804b076e 0xdfc46086091256)) (q (w 0x9a40b68b3d0872 0xf82025c3710c32 0xa942a5406f81be 0x24c419f806f0096) (w 0x3dc31e404b86ea 0x76c149801301f6 0x8dc40b87dd0336 0xd8c06d81128027))))) (q (q (q (q (w 0x12c3da82370026 0x73c3ee8817032e 0x41421c82d30366 0xdd449883710c6a) (w 0x4e1bf89ad00ca 0x2b7427c81ab0599 0x1e2025c4c902de 0x2c7c13440658446)) (q (w 0x63c004406f84d6 0x13ac47a87d28013 0x44e242890481bf 0x8c414e800f0f65) (w 0x57c0ad816114aa 0x63c111817c831f 0xd340fd86eb0fda 0x20840f78ac707a2))) (q (q (w 0xf340e6885f15e6 0x43cd8b1915d2 0x56c48c84df05ea 0x5f6231816102be) (w 0x73442f8af31631 0x57c0ad816115d2 0x73442f8af2831f 0x6ae0078038832f)) (q (w 0x66c07688990f66 0xbe426d8519123a 0x2c643cd800109be 0x18240b0815b02be) (w 0x12c0d540ed86e2 0x90c1a087b30ffa 0x15e41ed80ab0476 0x3b440e84c9075a)))) (q (q (q (w 0xdd4471896f030e 0x1e6c58c8ae9039a 0xd340fd87ed0002 0x5f40c78821158e) (w 0xbe40af815b02c2 0xe2025c7db09a2 0x12bc0078a550026 0x2534072879b0f66)) (q (w 0x56c0b083751262 0x118c17a841b02be 0x12c08987fd120a 0x13040274013903a) (w 0x2c6426488ff05fe 0xbe40af815b02c2 0x20840e688e3120a 0x207400987ed069a))) (q (q (w 0xe2009c04b0226 0x12bc16a8a550866 0xd341e788210f66 0x146448e83350336) (w 0x136c0b08013077a 0x106c17c815f02b6 0x13842da829505ea 0x1ff4482846309be)) (q (w 0x4e000804b0226 0x20842f68131162d 0x28c336839b1796 0x57c0ad8161002a) (w 0x241423180131016 0x12c08e82c88097 0x13842da815f02c2 0x16d2025c90509be))))))) (q (q (q (q (q (q (w 0x295426f84e10c5a 0x5840ad804b095e 0x2ba40cb404b82be 0x5840af815b0096) (w 0x2c641cd8bcb1042 0x12e0b0815f02b6 0x202c1c2842f0e19 0x28a009c04b0026)) (q (w 0x13ac3d3404b8222 0x11ac2f6404f81be 0x1e8436f87950e3e 0x5bc16640ab8f2e) (w 0x37e483863d0c9a 0x3b635b801308a9 0x10441b883291411 0x44e00982fc8223))) (q (q (w 0x176208ec01312cd 0x4c1be415b8026 0x586009849a82bf 0x22ea0bec0130bf5) (w 0x4c1dc418f8026 0x6be0098ad4832f 0x82a0d9c0130455 0x4c5b341db8026)) (q (w 0x74600981d083d7 0x2afa0f8c01306f1 0x4c27141f58026 0x7fe0098a1083f3) (w 0x1e20c6c0130319 0x4c03240798026 0x26009800880cb 0xe40d18a370821)))) (q (q (q (w 0x1ebc40781fb0446 0x221c14f8b368027 0x90c07080dd07e2 0x3760b3816d02e2) (w 0x20b3ca370071 0x230c0b3816d945e 0x1a2a0b3c797039a 0x12d4442804d135e)) (q (w 0x5940b642078376 0x734461820703e6 0x59c3cb800d801a 0x1eba009c0130f5e) (w 0x2572006c797001a 0x7344d788c30626 0x3c3d7824306d2 0x59e04387970002))) (q (q (w 0x15c2e380610125 0x3242928183029e 0xcc57c855d145e 0x230c34d824d0002) (w 0x542af88d7112a 0x87410c837b039a 0x34408825503f6 0x1fa401887af0026)) (q (w 0x1cac38486e902ce 0x1f643a9812d0262 0x363cb880f1012 0xb5c0fd829500f1) (w 0x2ccc0d4403185b6 0x3d4278829502c2 0xce29b856900f2 0x15dc17582ed0385))))) (q (q (q (q (w 0x1efa049c00100c3 0x15b40fd822303c6 0x1ea40d882d5008e 0x1ea2023c9e70126) (w 0x169c1a9406180c2 0xb542b280270faa 0xe6c4f382e905ce 0x9e000804700c2)) (q (w 0x1ddc0b785df09dd 0xbb41738027008f 0x184c2b440278fba 0x73447184e909e2) (w 0x26b4286851f05ce 0x9c3ef82ed06fe 0x1efa030c2e90fba 0x147c2b480610446))) (q (q (w 0x26b4274850d09e2 0xb9c0e6837f11c6 0x9c3ef82ed05d2 0xb9c3ee80470fba) (w 0x238c47f402785da 0x1f8417682e7039a 0x9e3c887dd004e 0x11e06880710251)) (q (w 0x1861a7875b0731 0x1c608983e702f9 0x12a049c89f0495 0x844158846b004e) (w 0x93c2e5404b841a 0xda42a580b103fa 0x58601381e300c6 0x221a0b3c41d0fe5)))) (q (q (q (w 0x1a6013806b00d2 0x7a40cd827908f9 0x294127861b00d2 0x9b413481e3046e) (w 0x207c3b287a1036e 0x7344618167083a 0x152c14a837f11ce 0x1ae1b386be80d3)) (q (w 0x27aa0b3c2ff128d 0x1ac0fc416d836a 0x419989fe80d7 0x1745d18aa882fb) (w 0x1f3c08a854a8307 0x6c611c883a8353 0x108c0af83091021 0xd5402e86a882bf))) (q (q (w 0x118c0af842105fe 0x17ac230845b066a 0x19b432c80f90fe6 0x2c506801506f6) (w 0xe20afc0b9000e 0x2dbc08a41b5921e 0x2e543e74115974e 0x45441d829d0546)) (q (w 0x6d441987b907e2 0x2c50682370492 0x3e40af85f7000e 0xa541e641158172) (w 0x57e41d81b9134a 0xad40bec17d1059 0x20cc000800b02be 0x5f20afc0f90bee)))))) (q (q (q (q (q (w 0x57a0bec833066a 0x28341b58b0d121e 0x118c2f580070016 0x91c230833512c6) (w 0x2e407c85f7022a 0x8607c802082bf 0x246c03b844d0de1 0x57c01080390f9e)) (q (w 0x454003800b141a 0x1a431585b08043 0x3e4005898b002a 0x1d144c78b0c82bf) (w 0x66c0c180968387 0x70c0c5854d0072 0x279c0af87cf035a 0x1e842308007105a))) (q (q (w 0x2e400580211316 0x231a08ac11501f2 0x1f3a0afc021048e 0x2e9c41d8387025a) (w 0x21d20c1c0f907da 0x60c39a80dd0556 0x239c46187a10486 0xe45b8837f039a)) (q (w 0x20cc000881f0eca 0x1ee407c83ed0bee 0x5941784183804e 0x243c04380c713be) (w 0x3e41f685f70016 0x43dc82430306 0x9940be41838f42 0x11844b185f70042)))) (q (q (q (w 0x860c180f907da 0x258c14a84630799 0x244441d800107da 0x60c07c8021051a) (w 0x842a587ce8043 0x60c07c828d052a 0xfb40c1896302be 0x2f5420485328043)) (q (w 0x57e07c828d022a 0x98c205811f0189 0x57c06789650176 0x259205dc3ed01f2) (w 0x2ec05c811504ca 0x132441940b982be 0x204442d81908177 0x1fcc095812f0de2))) (q (q (w 0x17a08ac021018b 0x4d402e881104aa 0x3e457c81a9135e 0x230c3dc80210fe6) (w 0x1e8400080b9039a 0x210c0f1405f822a 0x4c402f41158f9e 0x1ac4062873480bf)) (q (w 0x54315805f0f9e 0x8605c87b90042 0x28ba02fc1350f9d 0xdc430c8039036e) (w 0xbbc44d40b98f42 0x2e4487808701b6 0x33c00080070f42 0x19c40b480628173))))) (q (q (q (q (w 0x1f3c40881e3169a 0x4ac096812f0de2 0x207c3b280150c56 0x1fcc01088030e26) (w 0x17a05cc0270172 0x1cd400a862b0d62 0x216c087405f8172 0x17c062c8111142)) (q (w 0x170a02fc0210172 0x10b41ce82a50552 0x28c058854b084e 0x1cd445087cf021e) (w 0x1fcc044812b0262 0x84389800b000e 0xe406780f70252 0x2c602f87b9001e))) (q (q (w 0x454096885b0231 0x5433680b100ee 0x3dc09480211022 0x1ee40078039019e) (w 0x4540d5400f80be 0x17c3dc81350266 0x9c495400f801e 0x17e01385c68043)) (q (w 0x8a2058c0270b91 0x9c31d40b9804e 0x4660138642822b 0xa08fc027110d) (w 0x9c02b4003804e 0x57e0138b5680af 0x12920b4c0270395 0x9c198417d804e)))) (q (q (q (w 0x18e01380628307 0x37200cc0270031 0x6dc0204027804e 0xb7a020c7a10072) (w 0x27b45dd40dd8572 0x1eda07ec35101fa 0x62e41b87cd0d8e 0x2e1201ec03d059d)) (q (w 0x3f40a680fd1642 0x277c01c41c391e6 0x7e61a186b48397 0x170408f80c90e25) (w 0x1d9440f87b9052e 0x82e08f85c0840f 0x70e46e834f0385 0x15e200cc019047d))) (q (q (w 0x1afc3de421989ca 0x85a10ec46308d2 0x9a414b82990302 0x1ef210bc2d703c6) (w 0x5bc323422986b2 0x1ce405b87348457 0x8c6063826c816f 0xdc2124c16504dd)) (q (w 0x93e40787af114e 0x1082130c04f04fd 0x98e06783e90622 0x462132c0db037d) (w 0x89401c42678b96 0x9c6217871084d7 0x884419821b0ddd 0x181c419421b8446)))))))) (q (q (q (q (q (q (w 0x9c4415821b07f2 0x88609687328437 0xa5407081a10501 0x2c4310832b0f6e) (w 0x118c0af8837119e 0x112c1ba831b0afe 0xe141b78449021e 0x86c01c881b0ec2)) (q (w 0x3240658221085e 0xda2058c7110f3e 0x454357858f04a2 0xbdc2f380d881c3) (w 0x1124070831b063a 0x1e7c38880b1085e 0x11ec23c84751036 0x1c44217836f0442))) (q (q (w 0x366388842f021e 0x1d52070c6370e21 0x233c06b81070216 0x2be430b86110bd2) (w 0x1edc15c832a81af 0x38423d883701ae 0x10bc11080b101b2 0x181a058c79f0e22)) (q (w 0xebc1c240d783f6 0x1be597806e81b3 0x1eba070c243042d 0x11dc19141078702) (w 0x10040c7410b873a 0x1e407a8113031a 0x11ec1e6418d865e 0x63e3de8721009e)))) (q (q (q (w 0xa6414b821100dd 0x7440ad81c28343 0x1db441380e082b7 0x135c37d40e18f4a) (w 0x68416b421789aa 0x46421281828343 0x1fe2085c10b094e 0x12dc01840298052)) (q (w 0x1c633f80708233 0x2db421285850095 0x12e08381e305ae 0x41e47e887d1111) (w 0x1a6c212842b0171 0x129c21280b88307 0x85c1d18457152e 0x1ee402587ac8173))) (q (q (w 0x1acc31587b10e86 0x10740d0404b802a 0x1d743ce824303c6 0x54315882d102e) (w 0x5a20d0c1cd1186 0x18bc43784250856 0x5a600a86c108d2 0x85e0cf85290a1d)) (q (w 0x20ec565809d0b41 0x143a10dc0150d66 0x1a520cfc19f0392 0xc6424b8425022a) (w 0x456051810f06be 0x14dc45a832503dd 0x70e1cd81c28393 0xf0c18583c1056d))))) (q (q (q (q (w 0x88611285aa83df 0x5422b81830145 0x84610882da8307 0x20da112c2c10f55) (w 0xe1c41842518472 0x1a7c4ce85b284e3 0x15e42be857f07b6 0x1d841eb876c84e7)) (q (w 0x203a0a2c141028a 0x10ac06c40b18162 0x1b400185da81b3 0x1dc3304003802e) (w 0x130c0468096802f 0x16040b4406d8346 0x6dc2468830811b 0x17420b4c16f024e))) (q (q (w 0x7440ad8537045e 0x144c19a807082b7 0x55a038c499065e 0x66c132415796f2) (w 0x119406c801e83a3 0x1fcc26484f308ce 0x238c3f787eb0fce 0x7ec088401f839a)) (q (w 0x1ba4033824e81b3 0x1cd2088c039107e 0x894066883b0056 0x199454180a3152e) (w 0xdc42ea837b0ce6 0x51a015c0150d82 0x21c03040cd96f2 0x8a2030c9e703fe)))) (q (q (q (w 0x744288414796f2 0x23e208ec34f023a 0x7fc28b887106e6 0x74603089e7069e) (w 0x39422081d3037d 0xdec3328a6d0e0e 0xdec3398253019a 0x2820e9c12d0262)) (q (w 0x74a127cb770cee 0x23b409141d383a2 0x1ebc517880d146e 0x6fc0cd83710c32) (w 0x7440ce83770f5e 0x6760e987af025a 0xc320e8c47b0979 0x74e3dc86e116f2))) (q (q (w 0x244a132c8af0375 0x130a0d7c087035e 0xe45518b6b0aa6 0x15fc5b78265035e) (w 0xdc430484c90af2 0x61c0e6896f11c6 0x6be12180fd06ea 0x9d642a88810709)) (q (w 0x20c1328123145d 0x15e400786410afe 0x2c413a84c9035e 0x7344b783710c32) (w 0x19cc0e9824301fa 0x6be098819d06f6 0x5c419a88f90071 0x103407284410736)))))) (q (q (q (q (q (w 0x1994066870714da 0x6bc12980cd86f6 0x674058837b0ce6 0x7420d7c12d0262) (w 0xecc37a41d18a42 0x2a8413a81d10e2e 0x1b0405b81470486 0x6bc0e6896f002a)) (q (w 0x4b4098819d0162 0x68c0138410835f 0x1cac0068039107e 0x6bc40487af0ea6) (w 0x6740588131025a 0x216c05c8854804f 0x19cc2d18507136e 0xe1400a869b06f6))) (q (q (w 0x824510419d84aa 0x1cd436c873100ce 0x4c40ce41af8e4e 0x8f45bb419d804e) (w 0x2de5bd8b7f016e 0x4b40ce84b10146 0x676013813104aa 0x161402b81e10121)) (q (w 0x2bcc0b5855f01aa 0x32c406885307f2 0x20241b48a2f0192 0x22543d782430ea6) (w 0x1acc1b8861906f6 0x4c43748709002a 0x674408812d0e56 0x15e013813104aa)))) (q (q (q (w 0x1c1c13984c910a9 0x26dc42d82431736 0x2c4096815714da 0x118c1c281cd12de) (w 0x4c412a80570146 0x28c1c280b7004e 0x9c0988255025a 0x3408887e88123)) (q (w 0x9c09880570122 0x3b402d400d8002 0x2d0c07a8a750012 0x1d6403282230586) (w 0x34004c17f13ce 0x47412740278262 0x90c5bb8a6d08f6 0x255202bc3710baa))) (q (q (w 0xc241c284630386 0x15c02dc37b0ce6 0x12c4562841880af 0x51c1bd867300ae) (w 0x9c09681310002 0x181c170832a804f 0x15e006870116f2 0x5ea032c2231225)) (q (w 0x25bc2be83db15ea 0xcac3874091839a 0x36c14a80910992 0xe40d1817107e2) (w 0x5fc07e81bb00ca 0x88c18f40658486 0x5c40368b90816f 0x2cec1cd80b70072))))) (w 0x194066830905ee 0xdc4339860900ae 0x4b409880b106f6 0x2bc027001a)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,114),(1,23575307964674969264316426),(4,626470506330012827582108663863),(6,1080987068824764471),(7,16107331696),(8,657604719695413264),(9,8892384608999064420448),(10,413),(11,1058466322848465041),(12,20605366676720917908702815054700265506),(15,594277112914728060397466394702),(16,264949393471234821048244518918),(17,442414),(18,986402130733948992),(19,8670978627075375374391),(20,70730425570698803507068954),(21,5111761497233135994677617039777871),(24,1441290985154633793),(25,9335137998011658117185),(27,4612194978517769265211),(28,1425454),(29,15772016779),(30,623994626214408963447481245852),(32,131953073192982),(33,139104395591853),(34,1932094823784333338),(35,10335953031),(37,4868332967907320668412787313614906),(39,1135012671697158205),(40,8633913959253377761318),(41,128657693171867),(43,626465367362122181838876975159),(44,4612167953620597448730),(45,76170997614356407949992024),(47,1823976541990764550),(48,1139539913039536314),(49,15052993577442152669209),(52,131955220291631),(53,9335137998015014060238),(55,51509653890049695051188111275354030114),(56,60152698855654996298121489077108129834),(57,12885426223),(60,1139543212648005808),(61,13208386732862775025702),(63,1080969475833340048),(66,563012080190840849),(69,120410080493710),(70,37783175118555553999888475),(72,66194370739048437453832234),(73,139102986330258),(74,132505044328583),(75,463901001343385614),(78,138553498501209),(79,70729023424475179238113414),(80,123159932797018),(81,6510313552),(84,60152678570769512752397334941371555936),(85,106394327572168921727500342),(86,9298240005718076661856),(87,846779544618819726),(88,128657894416490),(89,206716575572072),(92,911230258961467465012020518991),(93,8855491060922825105507),(94,66196326422727009030733974),(95,13892796551),(96,9335133493863080427692),(98,1080987070502240368),(105,105557411643414),(107,132497661427761),(108,927838839681441834),(110,76473450475217251531636910),(111,70727547518295753483665455),(112,53175408002333027677478993962237018128),(117,94018781536390),(121,53331615989777),(126,14698537099),(128,8634062628076712738963),(129,1139534415481356442),(131,124828047875179847002505242),(133,15054128499942016950351),(135,6510313560),(137,14228750536),(138,60150082105389812032593164778420797484),(139,108207494769468566795665455),(140,139104396075073),(141,8633940981403917746235),(143,1751918947952836614),(145,765690008891220007),(147,79167991635984),(156,96768432914478),(158,80273610948643),(161,108207494796490164559937583),(162,138554169499683),(164,94018043199622),(165,98416089710726),(166,124804368777350),(167,14905419600110310195234),(168,92918531571846),(169,95117554827398),(170,99515601338502),(173,1139543212648259791),(175,15052993577442286829597),(176,16617317566371968456529763497272352790),(177,9298240006267967348906),(179,1612398075589746726),(180,7140032174806050096958155769896999),(182,9335137998015013806219),(184,4243233054552609906714),(186,1711498163213279348),(188,108203104115611853010690095),(190,14942313110800872046621),(191,139104395567159),(193,307043285808352090819303964751),(194,579421831927114445547595710519),(195,3416427),(196,120410080764051),(197,11807051242935957274730),(198,9335137998014543954074),(199,76169411023201242790502458),(200,53332220174353),(201,76473450479729097831727248),(202,1053947873639292992),(203,132505379938511),(204,8043645193032022056987),(207,13355924648405873598509),(208,1080927139333152827),(212,1080969476168712304),(213,1531950),(214,1058452027854921882),(215,747788326878307762868287037468),(216,1135039055009423419),(217,1085473625149415595),(218,113809789468718),(219,131948911910951),(220,1053937981860438154),(221,1053944578930204810),(222,927847637989056527),(223,517946396431958042),(224,9298244509318241591471),(226,57493532858407334707833202927762669594),(228,1139543212648169671),(229,8633913987295756763182),(230,420),(231,34760565381073157317124143),(235,508963389251903513),(236,1053965465825337440),(237,9335137998014946975950),(241,532528),(245,98967926169768),(247,9298244509317771944078),(248,9335137992516986101964),(250,1058466322848104590),(252,13355924648407215857675),(255,8670987648569691291822),(257,1085495068646301745),(259,326701979066793750471126912718056376582150),(261,247603725516224686323537100806),(264,175929444278313),(267,13356005718149585920045),(268,111829918476949987696984103),(269,138554573062268),(270,596758130190459652250454941754),(272,1085497266461335697),(274,8855364999164914704442),(275,1053947873706115122),(276,1135009368396988474),(277,8855085703966784610343),(278,1630361895557636173),(279,132506990485703),(280,170434436194342),(281,1080963428250927248),(282,8855365002463449587776),(284,8389140539),(287,517973337956999210),(288,68725986533401),(292,1396207697397170198),(293,12081062034),(296,1135035756071886907),(298,1080987069696835665),(299,131955220553820),(300,869298094323687600),(301,9298023808193931870364),(303,129205166882955),(304,623979815102064580937245974554),(305,7969952819826276851846),(307,247613398103517349159771635746),(309,132503030603822),(312,9297618416049693540394),(313,7505118023555179703296150748282930),(317,8633940996796946661425),(319,517946946456313882),(339,15089999657227778326562),(343,105563250835520),(344,2515266397298923014271456770277404),(345,70730204160225930347110542),(347,1085491219147604110),(349,8265006121920630620221),(350,5756032738067560767504),(354,139104395731117),(355,114363102445713),(358,517972787932479526),(364,76473192036149335736828076),(386,1468216364308684806),(387,8389140509),(388,193520556802136),(389,9298244509316563935374),(390,1585329197751664657),(393,1396207701423775799),(400,1558296054712582170),(401,193520556802128),(405,139100838174745),(407,139104395944141),(411,1504246261309063182),(416,8634067138824709456076),(418,1441280536504778800),(421,113813212414094),(430,896334482500707629042877595690),(440,432),(442,416),(445,428),(447,424),(450,6510280784),(457,563012083009781840),(479,102814740168732),(484,68727262249052),(485,113813011087535),(490,4612194984014454849553),(504,481918149437308975),(508,7584145496),(510,120411087610010),(511,4362567728),(515,6510288950),(518,53332421509149),(520,26391433527334),(521,463901001410535438),(524,1585380328196546652),(526,7583834159),(541,9298167939323382202428),(543,1396172513025056790),(544,12765583798203610259485),(546,12987642854858214735969),(549,68725987016733),(550,4362461201),(551,70730204092622452745166912),(556,1053944575104409658),(559,990912328102002771),(586,139104395993293),(595,193520556695625),(600,9298086840444423774296),(604,94012271190042),(606,14020088505352482938909),(607,1053962173465092266),(609,91277847448039477437923375),(613,194621209395299),(622,1135012667066310720),(636,1612345298024587305),(639,995415378242396298),(642,15638003880),(645,93469629595694),(664,12766142253354638237722),(671,1139540462862049435),(674,11806925119056243818592),(677,532540),(715,7583834129),(736,14315123789751604543522),(737,594245071879327059109264850984),(738,130307833077937),(741,15089887040847405711394),(746,3547451),(757,120410617782426),(759,13651153627726985224245),(767,3187015),(769,111225787599529899735916561),(770,1139540460647653546),(771,132502963101784),(772,3547439),(775,175930249584669),(780,3547447),(783,8633918497494601515146),(788,80273610948709),(791,68725987041360),(792,1855615551587156033),(794,3547457),(795,6510313497),(796,13356005721448725102666),(803,1080943082251624495),(806,1053922586415644778),(812,3514703),(818,3514715),(824,175926223003701),(825,3514721),(835,1080943079768596527),(843,122105197422654854925770786),(856,175926223003677),(877,8633923006042299809964),(909,1053958323832209555),(926,626468388938715869480406302854),(928,139104395690157),(930,1139516821147566234),(940,9335137998015013798062),(945,102816485294234),(1055,8855446057364291846193),(1057,1080969473349263407),(1066,15033221209),(1075,123153691877472),(1089,3481959),(1095,113809789468811),(1100,11142297321521979711530),(1102,13577312601639481630737),(1113,8154325639884241059904),(1115,7490080713748104462364),(1116,1139543212648317130),(1121,3449143),(1129,1134987379708313724),(1130,864771402066083904),(1137,3449191),(1139,3481903),(1143,113813010702478),(1150,3383607),(1151,1612350795918622790),(1160,1139516821147631770),(1161,113811266068650),(1164,1135006073687965820),(1168,102814740168794),(1183,837755299443515453),(1188,114363102445743),(1190,12765628834750780792858),(1192,517521504752677636828984098951),(1193,3481969),(1194,1135030266030686301),(1197,1080987070167130256),(1198,8633913992245169840270),(1200,12685041810),(1205,175926222905361),(1207,3449203),(1210,8634058125023820988551),(1211,1053937981860438159),(1216,132502963200105),(1218,114363101986951),(1231,119852807610407),(1234,103366643843242),(1237,113813010628743),(1240,102814740168758),(1245,13208332681418425950255),(1256,1085496717980950733),(1258,102815746965650),(1260,8670987648019868237962),(1267,227),(1269,1139543212648317098),(1275,139104060407989),(1279,103366643761299),(1282,16443138194),(1286,98416425255046),(1293,114363102257291),(1295,869297543829471378),(1300,72543814313632103021019278),(1303,1396179110363324454),(1305,76171182131347188388020378),(1307,123151745146919),(1309,9298140903428007329856),(1321,139104060145844),(1322,864790096045736000),(1326,864793943195304000),(1327,986399381686542483),(1333,1008891537675518010),(1334,85768417255452),(1343,846779546699251858),(1344,806229005225246854),(1355,1585329197751697487),(1356,8633913992795529773222),(1361,13355929156955920621615),(1364,10335969422),(1376,1396179110094872614),(1396,1135006073687965813),(1401,206715971575911),(1404,1396179110363324438),(1410,113254932537383),(1413,1139516821147631786),(1414,1139544861982597307),(1416,1053944571010342955),(1417,67707889381477186628796509),(1420,98967590600806),(1424,1058466873409659027),(1441,1139543212648169648),(1448,7600923328665922953231),(1449,9298140877039728304144),(1461,108203104088588605979025455),(1463,9335151511563211907253),(1467,138546787393625),(1468,102261091672122),(1472,8892384605701536342214),(1475,111230030823565154772009007),(1483,123155772022812),(1487,105559626555456),(1492,1008927825452310672),(1494,132502963683437),(1496,109412029908202684592807978),(1502,932341339932147846),(1514,120960977428627)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2522281 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x18240d180d71131 0x15c000406586e2 0xf4185850480af 0x1b611180870382) (w 0x2dac11f81fb1301 0x112a05bc1a30986 0x3363de872116f2 0xf423d8bad0979)) (q (w 0x1940fd8b7714da 0x1b041b886090986 0x20c201ec0cd002a 0xf439888550896) (w 0x34058806d0072 0xf60138057025a 0x1b843d58b790321 0x88c1898a9880af))) (q (q (w 0x15c1b8861902fe 0xf40138131001a 0x2dc084873080cb 0x19401c817107e2) (w 0xdc4304812d0162 0x19cc20c81cd11c6 0x3402b824306f6 0x9e01e80270262)) (q (w 0x1b645cb81910e4d 0x9e013800080af 0x15c5bb847b0831 0x19633980578962) (w 0x4c4096802706f6 0x4c40044027807a 0x8642ce40098026 0x4e1218581145e)))) (q (q (q (w 0x2054406803d8002 0x5435983710c32 0x243d781cd12de 0x9ca004c00d004e) (w 0x5dc01c400d8486 0x1b60408038804f 0xe2040c1dd0111 0x7dc01c408983e6)) (q (w 0x33610f8038816f 0xe206ac1dd0371 0x21c01c407580ea 0x35e0f68038810f) (w 0x2542076c95d0071 0xf2c01c40f583ba 0x4460ee871a8213 0xe208eca1b0071))) (q (q (w 0x77411941479292 0x5c60ee897682af 0x7fa0bbc1dd0eb1 0x77439e417b83ba) (w 0x6e60ee861e833b 0x1b6a0e0c9130071 0x77408041c383ba 0x9601280388203)) (q (w 0xe20c9c1dd0325 0x77406e41d1897e 0x74e159803881bb 0xb6205ec1dd0179) (w 0xec01c41e183ba 0x7b65de80388077 0x1020f9ca990071 0x77441f404183ba))))) (q (q (q (q (w 0x27e04f803883bb 0xe20fbc2210071 0x279c0bd4039820e 0x1e4a083c0090046) (w 0x1b7c08380f381e6 0x1e7c00487970262 0x11ac31b41078012 0x1bfc083817b8f2a)) (q (w 0x24096871f0f2e 0x1e840388000820f 0x8c2178b11061a 0x1bfc09886df0f2e) (w 0xdd40c380150cda 0x5ec00481070a0e 0x1bfc096871f0f2e 0x9043d240718012))) (q (q (w 0x1bfc096871f00e2 0x1b7c07980090f2e 0x4d400487970262 0xb1c0b781668013) (w 0xed40fd86e30382 0x147c2ac855b0736 0x34a038c4f30a32 0x9ba079c1b5018e)) (q (w 0x5bc44e80970006 0x36c07480e701e6 0x238c038819b037e 0xdc40e6869b0c32) (w 0x1f3c3e18243002a 0x1e9c3a387cb0f8a 0xe1bb89e70012 0x2da025c04b0f5d)))) (q (q (q (w 0x9a40b2816f010e 0x78c0d0861903f6 0xc025824306e2 0x2da001c0610b46) (w 0x28bc0f1816503f6 0x21c025c3710c32 0x8d40c187c080c3 0x1f1c3e587c50f9e)) (q (w 0x60c3d540718012 0x1ebc3da87b9044a 0x60c37240e78f62 0x2bcc10a84d90dd2) (w 0x1d40a48255001e 0x7ec025808900da 0x1a40f181a10076 0x5435985a30a0e))) (q (q (w 0xdc430c826902ca 0x141c03880e70486 0x14fa001c0030b46 0x1104190872308c6) (w 0x36c14186230cca 0xabc3e18243036a 0x14dc00487a70f8a 0x874184406d82b6)) (q (w 0xcc0668b7903d6 0x1eb401886330ce6 0x36c0da403382b6 0x1ebc019813a80e3) (w 0x1b429b81f70012 0x22e419a89eb0336 0xc4f381770076 0xe406380708067)))))) (q (q (q (q (q (w 0x23f4019824315f2 0x1b404380310c56 0x22e419a89eb0336 0xc4f381770076) (w 0x63406b81288067 0x1e9c15781bf01b6 0x27ac0cd803b0012 0xe64f3806b02ee)) (q (w 0xe00180330232 0x1ed43d78b7907f1 0xc00040338f72 0x1f040eb87028007) (w 0x1b63e587c50f9e 0xffa038c1c9028d 0x7241cb4075852a 0x28ea044c3c700ee))) (q (q (w 0x18ba06bc025173e 0x5c16387c30736 0x227427686e305fe 0x254c44180d702de) (w 0x1f3c3e9837f09e6 0x5e00487cb0f8a 0x5c043804b0001 0x2052025c0030066)) (q (w 0x10740d840d78472 0xc00b804b0066 0x18644b7803c802f 0x541b881cd0d66) (w 0x243d387cb0fa6 0x20c2025c003007b 0x20ec40a87f70172 0x5414e866d0d36)))) (q (q (q (w 0x5c02580330a96 0x15a200bc0030a0e 0x9c08485050a2a 0x6d40758095005e) (w 0x2dc0b2826d018e 0x7ec30c804f0382 0x240f183710a96 0x21c02580170006)) (q (w 0x19ec26589ba804f 0xe5c2e58a2f05fe 0x80430c88e3052e 0x152c1e3807703fa) (w 0x1bd40f18371039a 0x209c418844d02de 0x13a04ac7bd0eda 0x1134370854b0256))) (q (q (w 0x9c04a82390012 0x12c00b80030a0e 0x25609586e0804f 0x13c08582a7041e) (w 0x78c00a854b0cda 0x1d0c3d887bd0f56 0x2741c240e78012 0x5431580e1074a)) (q (w 0x4070c3710c32 0x39c00b854f0fee 0x8e4001804b004e 0xc025802701ce) (w 0xa7409586f4802f 0x5c226854b009e 0x12c001800901ce 0x35c3d74017804e))))) (q (q (q (q (w 0xe001804b002e 0x85400bc1330dc1 0x78c31580310f72 0x9e00487a7002a) (w 0xa025c3c300e1 0x66c0914027804e 0x6640008a2f037e 0x1c60978025010e)) (q (w 0xa5407284b90a35 0x16d4459848509fe 0xe9c2ac851f0b66 0x1c8c37180710f82) (w 0x2bcc2bf812f0266 0x1acc34d85a3095a 0x13cc1b88619002a 0xee01d87cb0f9e))) (q (q (w 0x854038c1330db1 0x78c358812f0e6a 0x9c00180090076 0x2013c0150c56) (w 0x9c018804b0072 0x9e00180150c56 0x4bc039841d0351 0x279c0bb40318012)) (q (w 0x9e01380030062 0xc62a5812f009d 0x9c0018009007a 0x136426985788007) (w 0xe627a8266804f 0x1f4c11a862f0f85 0xa640b585ca8077 0x18c2a58671145e)))) (q (q (q (w 0xdc430c80150c56 0x90c0e6896f004e 0xc201ec8070e2e 0x4fc03740318012) (w 0x28bc14c82970302 0xdc430c854b03c6 0x90c0e6896f004e 0x18e1e382c68097)) (q (w 0x1be1e181330325 0x1f1206bc0f90369 0x1324139403b8076 0x24fc14d8453116e) (w 0x3c4017827f0212 0x35c0da81ed01b6 0x72c0b2826f018e 0x2421c802501fa))) (q (q (w 0x7344b783710c32 0x21c1bb82430006 0x36c20f81b4804b 0x7440cd81d3037e) (w 0x960018087004a 0x654051846304e5 0x7344b787c5046a 0x1fc405c882a805f)) (q (w 0x1a6c336880f1066 0x25bc00640b9802a 0x95c2a2400d839a 0x13240068463091e) (w 0x5431580b90342 0x90c012802f0b46 0x3600480030066 0x82a017c4c90095))))))) (q (q (q (q (q (q (w 0x5cc053820d052e 0x2be40f1854b027e 0x9c1b88619145e 0x8440e6896f0486) (w 0x7e4025c0150c56 0x25bc2be801f014f 0xdd40c38243039a 0x170a00fc1a10992)) (q (w 0x13e42c284a7033e 0x8b400f81e30fe6 0x238c00a866d04ae 0x15f41fb8375030e) (w 0x25bc0d084c90af2 0x1fa200fc243039a 0x15f400f8811014e 0x25bc05c81a10992))) (q (q (w 0x90c1ba8187039a 0x2e60958254803f 0x94006801f00d9 0xcc00180090b46) (w 0x36c0788260801b 0x31c124401f8012 0x21c07e81b50396 0x118c22f40d78006)) (q (w 0x18e454b857d066a 0x1f3c3e087cd032a 0x5433687c50fa6 0xdd40c381cd12de) (w 0x86c00981a081cb 0xdc430c80150d66 0x35c07281cd12de 0x90c00f83710c32)))) (q (q (q (w 0xcc001800d0012 0x48403f80c28027 0x12405b895b1452 0x594067811d00aa) (w 0x31c016826f013e 0xa5402781b50256 0x74c0df827d01b6 0x2404381d10336)) (q (w 0xc1b885d50c32 0x4c00680330486 0x20c401e87f6805b 0x2d4c0958954807b) (w 0x51401e8603006e 0xec12880150d36 0x340048013005a 0x18ba01bc0330006))) (q (q (w 0x1fcc401802b0172 0xec12880371076 0x340048013005a 0x94405480330006) (w 0x34009802d0076 0xdd40c380090066 0x165c370400d8006 0x243d3800d0266)) (q (w 0x2ec41640138f72 0xbc35887328057 0x12141398195025e 0x25bc00a862b0012) (w 0x90c0068003039a 0x7c06b402d8026 0x4c12183710c32 0x84c01c401f805a))))) (q (q (q (q (w 0xe9c1ea83390726 0x85c31c85890b0e 0x1f340ca811b0dc6 0x1f2c3e987cf0f82) (w 0xbe1ba81870e8e 0xce41880850dd9 0xdd40c380a70fed 0x7344b784c90afa)) (q (w 0x94401982390486 0x7c0068133005e 0x7344b78243004e 0x4c001802d0012) (w 0x7c099802f0362 0x4c1218027005a 0xc0e6896f0012 0x94009401f801a))) (q (q (w 0x1f4c2c0811a804b 0xc00480250062 0x99a012c013001a 0x23fc27c85850602) (w 0x15f4292852307ee 0x1f340ca811b089e 0x1d1c3e587cf0f82 0x25bc121802711c6)) (q (w 0x4dc13d402d839a 0x18ac0048345030a 0xc12017c003002a 0x12c0b9831503f2) (w 0x17fc03d88ff07f2 0xdd40c388e30b82 0x543158211004e 0x7344b784c90afa)))) (q (q (q (w 0x9e14c82970486 0x5043a78bb10e95 0xcc013854a8067 0xbc1ba81870342) (w 0x7c0098025005a 0x360048003001a 0x7e457c8173040d 0x67c27c82d704d2)) (q (w 0x20cc0f187f30056 0x24016800d105a 0xdc430c80150c56 0xdd40c381cd11c6) (w 0x4c121801f0006 0x13cc3dc400d804a 0x73447187b5022e 0x2a8a009c00d0006))) (q (q (w 0x6540a184c30aa6 0x7e3e587cf0f9a 0x684012c16f145d 0x18240048013003e) (w 0x73447183710c32 0x340018375030e 0x68c0128270801b 0x3400040138486)) (q (w 0x7e18981f2801b 0x343d3800304d6 0x7ec00f40258012 0x186400487a70006) (w 0x21c07681b4803f 0x5940c887c1004f 0x34c517842f018e 0x186401286e30e06)))))) (q (q (q (q (q (w 0x34001817f06e2 0x1f1400487a70486 0xd02015c0010012 0xb6242832f03e2) (w 0x1742e08035011d 0x66c0d3850b023e 0x6fc4a682a1021a 0xb43e1819904fe)) (q (w 0x3343e08a55049a 0x59439181f3004e 0x31c097801b0192 0x9437180d3145e) (w 0x177430c801f0cca 0x5fc00a837106f6 0x90c3e687c70e8e 0x343d3802b0e06))) (q (q (w 0x1cc00080090006 0x2de4303401b8012 0x3400d81e303f6 0x5f44a6401f8f5e) (w 0x1eb419b80e30742 0x1743d5802d0686 0xfc0dd81390382 0x53c38080cb023e)) (q (w 0x1b8410782b10b82 0x9b4122823b0266 0x71c0f9816504d2 0x186432c866503f6) (w 0xdc41bd81e30a96 0x3400d817f0b46 0xc3db87b10e86 0x7ec0f9401f803e)))) (q (q (q (w 0xc13481e302ca 0xdc430c801b02fe 0x4006801f0486 0xac40b78ac0803f) (w 0x963a187b10f6a 0x94517812b024d 0x18642a5844d0b46 0x78c10081fd06e2)) (q (w 0x96082801b003e 0x57c0108115047d 0x8ec2e584f7003a 0x1c8408b8051014a) (w 0x1d0c3d887b708b2 0x5bc517826d04d2 0x342a78003127e 0x238c1b886190a96))) (q (q (w 0x7f41ba8187039a 0x942a281e30402 0x5431580090b46 0x96000801b003e) (w 0x4bc0384017802e 0x18ac22680170d62 0x6c00f8025002a 0x8a45bc87ae802f)) (q (w 0x1374113401b802e 0x38403087f6803f 0x7c2a5829d102a 0x342a7801b0486) (w 0x3600180170012 0x1ebc4b58095031d 0x6e00b80090f4e 0x6c1218013003d))))) (q (q (q (q (w 0x18ac004818b001a 0x5c1b88619002a 0x90c00f400d8006 0xc00b80090f4e) (w 0x5c018800c8007 0x8c001c0010006 0x4e358871e801b 0xc3c7841d0f41)) (q (w 0x18c2006c00d0012 0x5420383850736 0x1e5c0978012802f 0x243c7800d002e) (w 0xc00a862b0f1a 0x8fa004c2770007 0x36407880d015a 0xa009c2470005))) (q (q (w 0x3ec001401781fe 0x7e14480028037 0xa011c0ef0005 0xa2c001402581ee) (w 0xae1478002804f 0xa016c2910005 0xa4c001402f851a 0xce15c80028063)) (q (w 0xa01ac2870005 0x44400140379242 0xee0d680028073 0xa01ec9b10005) (w 0x28cc001403f93fe 0x12e50f80028093 0x29aa027c7450005 0x297400140098012)))) (q (q (q (w 0x18653f800280a3 0xa038ca5f0005 0x2c2c001407b961a 0x2160ce800280ff) (w 0xa043c3bf0005 0x2694001408f8372 0x27e3028002812b 0xa052c1c30005)) (q (w 0x97c00140a78202 0x2b65ea80028153 0xa057c0af0005 0x244400140b793aa) (w 0x2ee06e80028173 0xa061c7630005 0x78400140bd817a 0x32e0d580028193))) (q (q (w 0xa066c1890005 0x2ec43c9400382da 0xf22069c79d0f2a 0x253206bc4d909ae) (w 0xd743e640dd88d6 0x258412c824a81c3 0x34e069879e81c7 0x1f0c39180590fa5)) (q (w 0x10ea02cc7cd0f82 0x28da072c8150576 0x302073c99f02d2 0x1f32060ca5303aa) (w 0x3a63e5878f02f2 0x92c03c800b01a9 0x2e401982c50366 0x5d401540eb809e)))))))) (q (q (q (q (q (q (q (w 0x2dba076c19b0a32 0x3260ae80c904ba 0x3be1bf88e703c9 0x3ba078c1630129) (w 0x8bc1cb80f380ba 0x10240fd8113032e 0x1e4229836d09fe 0x66c01a85b90b6a)) (q (w 0x27ac29b80031172 0x1fa001c9e70196 0x7a40fd819b01c6 0x66c01f407983ce) (w 0xcc0b7809700f2 0x15e4122802081ef 0x17bc04b858109f2 0xdfc44181cd12de))) (q (q (w 0x8400e826c8043 0x5bc16681cd1186 0x17141ca81bc8043 0x24c071809f00a6) (w 0x2ec05a801f0496 0x64166401f80ba 0x640ef81e28033 0x7402f405382de)) (q (w 0x1a5c134826d048a 0x1824560805303ce 0x640d283710c32 0x2da00cc16f059a) (w 0x204540401d8292 0x66c07940538196 0xa5402fc02b015e 0x92c0ae80d4813f)))) (q (q (q (w 0x7205ac08f016e 0x2a406580811552 0x32c029808e81e7 0x27e04f83fe80a7) (w 0xb60a4814b0059 0x1a6065806900d9 0x3a036c0730195 0x107402040f9883a)) (q (w 0xb207dc88f018e 0x152c14a80fb01f2 0x2fc03680690196 0x1074062406980d2) (w 0x1a400b802300e6 0x13404540698196 0x22e05b801d00aa 0x1d743ff81610e1d))) (q (q (w 0x2c1413640c5902e 0x3e421f80c481f3 0x61c1b8861901a6 0x2a400e40c586ea) (w 0x183c31b87028153 0x2554087809d172e 0xdec33984450256 0x31204ec3710c6a)) (q (w 0x1340708129018e 0x32c05b801d0336 0x22c1ba81870152 0x1ba409582ba8117) (w 0x203c4b582d70032 0x20243e28797101a 0x18d4065808b0ea6 0x98a045c0a906e2))))) (q (q (q (q (w 0x274425182f3080a 0x3165a1809d015a 0x152c06a8295007d 0x29c04e80730086) (w 0x26c04c89e7018a 0xfe00580810256 0x1f1440a82bb0a95 0x203c0e787f88087)) (q (w 0x20340218b43014e 0x26401f87e90f2e 0x4a4040812b0136 0x32c045800b019e) (w 0x25c3e5403f80d2 0x7a409382050f1e 0x1741b880ef0c12 0x32c06880470252))) (q (q (w 0x10e00380b70336 0x814093403f807e 0x22e03980ef03d2 0x2c8403880771751) (w 0x64a038c1f5069e 0x22409488b90716 0x2a406580cf13ce 0x1f4a044c069007e)) (q (w 0x2663e387c3011a 0x81411b812704d1 0xb5c14a805f005e 0xbe1b886190c6a) (w 0x1e5204cc0990f89 0x1e643cb87a5011a 0x4a403b8099005e 0x141c2a780cb019e)))) (q (q (q (w 0x1a401f80a900e2 0x1c601f80bf0112 0x1dc031841f0251 0x1de02a88ee80c7) (w 0xac06a8171111e 0x1cc16b82950e82 0x81401786de8057 0x3f403680b5013e)) (q (w 0x2d4c31b402f8196 0x1cc22686e90dae 0x18d40158063005e 0x1c403480cb06e2) (w 0x2834047402f807e 0x1d201fc0cb01fa 0x4401688d5040a 0x27407240118196))) (q (q (w 0xbc00b80230006 0x7143e6402d80d2 0x18e3e287c10f86 0x1c4438786f90031) (w 0x3743cf40718e16 0x1e5c3c9871f0f2a 0x152c14a832a80eb 0x2032038c5a300e2)) (q (w 0x1d4c404880f0032 0x1d403185a300e2 0x5c011837b0cca 0x274014406381b6) (w 0x5c011806312aa 0xbc065802d01b6 0x234c001864c805b 0x4f458c83070032)))))) (q (q (q (q (q (w 0x18a40a8815502a6 0x32c01e808700a2 0xbc012801b00d2 0x255419180e48033) (w 0xd6c1cd86730006 0xd2c1cc839706f6 0x6c00c8083061e 0xb401780170046)) (q (w 0x13405b400380d2 0xc09880f28033 0x32412580b8805b 0xf60988002805f) (w 0x4b40cd80570019 0xbc1bd86730096 0xb401e80cb0006 0x66c09880d8801b))) (q (q (w 0x32c05d804f01c6 0x1e5c51b8230805f 0x7402680570252 0xdec339804b025a) (w 0x32c00183710c32 0xb4006802f0262 0x4c4040400d8006 0x3400580cf0252)) (q (w 0x92a006c0030196 0x2e403082e502ae 0x1940ee402d8066 0x11c01680ef06f6) (w 0x17405b819b025a 0x32c00380d10252 0x1ea016c003001a 0xbe29b80b9140a)))) (q (q (q (w 0x182402b8a3703d1 0xbc1bd83710ce6 0x4a40cd805d005a 0x11c09680b7016a) (w 0x1400180cb01a2 0x7a2002c00d000e 0x10345c3400780ce 0x1e2006c0150d36)) (q (w 0x1fa43748a3700ce 0x95405581af001a 0x279c012802300d6 0xdc4304837b0ce6) (w 0x4c400280170196 0x28dc003400d8006 0x66c20c87e90dd2 0x6c006895513b2))) (q (q (w 0xdec33989e70046 0x5c06583710c12 0x1e0018131000a 0xcc06480c10129) (w 0x267c2988b04801b 0x7c05d80790126 0xdec33280db001a 0xa2006c3710c12)) (q (w 0x2c400689550832 0xdec3398131000e 0x8c06d80030196 0x160028017004a) (w 0x182432380f70155 0xdec1b880ef0ce6 0x2f40cd801301d6 0x4c4019804f0172))))) (q (q (q (q (w 0x332003c12900ba 0x25c323400d869e 0x66c33980ef0156 0x23200fc04906f6) (w 0x141c02d8b7701ae 0x25a014c9550142 0x2054406886701da 0x5436080290f2e)) (q (w 0x3400f854f13ce 0x4c402e800713ce 0xec09680cf0252 0x2fc00180cb0152) (w 0x13243234007800a 0x2f4048805f058a 0x32c07e803f0292 0x2e411b804f0336))) (q (q (w 0x1da006c0330262 0x52400fc88f00fa 0x8ac0554029809e 0x4c02e80eb03d2) (w 0x3401480af00be 0x13c05c819b0262 0x19cc002812d0066 0x2c41b8860906f6)) (q (w 0x1082006c0030196 0x17ac251838f07fa 0x4a401c80ad019a 0xfc096808f0296) (w 0x4e05f80cb01fa 0x2fc00e801f016d 0x155c5b5401d800a 0x79c0ee86470146)))) (q (q (q (w 0x19cc00780ab01ce 0x238c1b8860906f6 0x101a00fc955039a 0x2e0426482ff1376) (w 0x43c051839b10aa 0xa605881cd11c6 0x205440681d90041 0x7c01488090f2e)) (q (w 0x33c4aa812900ba 0x4c098801d025a 0x2fc00380b1001a 0x1e00280030196) (w 0x2ba448c851f0791 0x2c4c0a6807f0a32 0x5240a8815502a6 0x94011801b0296))) (q (q (w 0x294a006c003002e 0x4e019807f0a2a 0x25541bd80450141 0x3d40ac824b0026) (w 0x4c44d58397066a 0x3404180d1061e 0x36c00280030196 0x1c00b80250046)) (q (w 0xcd41cd83908007 0x37c19080a305fe 0x36c01b80091626 0x199401280230036) (w 0x25d2004c01706f6 0x5c00180090106 0x1406580070036 0x1600c80b48007))))))) (q (q (q (q (q (w 0x1e001813301e5 0x27a004c1330005 0x32c039806f0d0e 0x96a006c0030266) (w 0x25428c80f10a76 0x22a009c0c30062 0x182400680130336 0x279c09980cb06e2)) (q (w 0x33c094805d0006 0xc09780070152 0x25ac093826c800f 0x18640c380d301c2) (w 0x40c1b883750c6a 0x4a40cd8055018e 0x2140998005016e 0x1600180cb000e))) (q (q (w 0x11342a582bd0de9 0x4e05987d2801b 0x2400cc00d00e5 0xc09780050196) (w 0x2c0048052800b 0x3a2002c007000a 0x66c20881b703c6 0x4cc01580b71086)) (q (w 0x73447183710c6a 0x3ec07480408017 0x1f4063800b03de 0x73400888e3111e) (w 0x1409980070196 0x27c074400b8006 0x4cc015800f1086 0x73447183710c6a)))) (q (q (q (w 0x3c10184128023 0x1e3c07487cb09e2 0x238c008800d0026 0x17400a81cd0d66) (w 0x32c0678129025e 0xc0028133000e 0xa002c0430016 0x160028007826a)) (q (w 0x5240aa82d1004d 0x8c00d814b02a6 0x1f2a005c005004a 0x78c3c78b510826) (w 0xd428d400f9086 0x76c1ab89f714a6 0x32c00784950a6e 0x2400280170036))) (q (q (w 0x8c00c40118006 0x1406580090022 0x29423180928023 0x1b7c14a894d02fe) (w 0x152c37786e50dce 0x1994007806d089a 0x5c01280db06f6 0x1400480cb0022)) (q (w 0x8c0068058801f 0x2400780db002e 0x1c00280cb0022 0x210c0f18072800f) (w 0x32c0378133001b 0xc09a80070006 0x32c004800c801f 0x4941ad82b68013))))) (q (q (w 0x5c00d8003092a 0x3c0048007000a 0x2612002c003026a 0xf0c002800b0106) (w 0x4d400380030012 0x10006 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h28 h31 h55 h59 h60 h61 h64 h76 h79 h80 h91 h95 h97 h107 h111 h123 h124 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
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
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u123 (R u107 Z3056 107) 123) 127)
  have u115 := (R u127 (R u123 (R u107 Z3061 107) 123) 127)
  have good : Claims4 f s2522281 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4128,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1187,(R u98 Z2151 98),Z3536⟩,⟨(R u79 Z343 79),(R (R Z1471 u31 31) u61 61),Z2356,Z3787⟩,⟨Z663,Z1752,Z2692,(R Z3924 u76 76)⟩,⟨(R u18 Z971 18),(R Z1981 u55 55),(R u60 Z2966 60),Z4027⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4146,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1216,(R (R u107 Z2218 107) u111 111),Z3594⟩,⟨Z406,Z1508,Z2380,Z3830⟩,⟨Z722,(R u98 Z1826 98),Z2755,Z3945⟩,⟨Z1037,Z2018,(R (R u60 (R (R Z3096 u28 28) u59 59) 60) u64 64),(R Z4046 u91 91)⟩⟩,⟨⟨(R u1 Z207 1),Z1247,Z2281,Z3639⟩,⟨Z492,Z1536,(R u80 Z2476 80),Z3873⟩,⟨(R u18 (R u1 Z836 1) 18),Z1867,Z2793,(R Z3984 u91 91)⟩,⟨(R u18 Z1077 18),Z2044,Z3319,Z4067⟩⟩,⟨⟨Z304,(R u82 Z1329 82),(R (R Z2328 u111 111) u125 125),Z3733⟩,⟨Z626,(R u80 Z1646 80),(R u98 (R u82 Z2587 82) 98),Z3902⟩,⟨(R u82 Z914 82),(R u34 Z1910 34),(R Z2885 u64 64),Z4007⟩,⟨Z1135,Z2083,Z3397,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4133,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1192,(R u98 Z2160 98),Z3543⟩,⟨Z349,Z1490,Z2361,Z3803⟩,⟨Z681,(R u107 Z1777 107),Z2707,(R Z3931 u76 76)⟩,⟨(R Z995 u28 28),Z1985,Z2972,(R Z4031 u121 121)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4152,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1224,(R u60 Z2239 60),Z3613⟩,⟨(R u1 Z423 1),Z1514,(R u63 Z2396 63),Z3835⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1836 98),Z2762,Z3951⟩,⟨Z1051,Z2025,(R (R Z3199 u61 61) u64 64),Z4051⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1283 u91 91) u121 121),(R Z2300 u61 61),Z3647⟩,⟨Z515,Z1547,Z2499,Z3880⟩,⟨(R u82 (R u65 Z862 65) 82),Z1880,Z2802,Z3988⟩,⟨(R u18 Z1089 18),Z2051,Z3327,Z4072⟩⟩,⟨⟨Z316,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2332,Z3752⟩,⟨Z638,(R u34 (R u1 Z1666 1) 34),(R (R Z2615 u55 55) u59 59),Z3909⟩,⟨Z924,(R u34 Z1922 34),(R (R Z2907 u119 119) u128 128),(R Z4011 u121 121)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u107 Z2094 107),Z3437,Z4105⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4137,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1200,(R u123 (R u107 Z2199 107) 123),Z3574⟩,⟨(R Z375 u16 16),(R Z1498 u125 125),Z2367,Z3810⟩,⟨(R Z694 u16 16),(R (R Z1795 u97 97) u115 115),(R (R Z2724 u55 55) u61 61),(R Z3935 u76 76)⟩,⟨(R u82 Z1008 82),(R (R Z2005 u111 111) u119 119),Z3010,(R Z4036 u91 91)⟩⟩,⟨⟨⟨Z139,(R Z4157 u115 115),Z139,Z139⟩,Z1229,(R u60 Z2243 60),Z3617⟩,⟨(R u65 Z446 65),Z1525,Z2437,Z3854⟩,⟨(R u80 (R u79 Z811 79) 80),(R u98 Z1840 98),Z2776,(R Z3955 u115 115)⟩,⟨Z1064,Z2029,Z3223,Z4057⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1297 18),Z2309,Z3680⟩,⟨(R u107 (R u79 Z556 79) 107),Z1552,Z2541,Z3884⟩,⟨(R u82 Z901 82),Z1893,Z2871,Z3998⟩,⟨(R u82 Z1103 82),Z2057,Z3335,(R Z4076 u121 121)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z1443 u76 76) u91 91) u124 124),Z2339,Z3761⟩,⟨(R u79 Z648 79),(R u98 Z1735 98),Z2647,Z3914⟩,⟨Z936,(R u98 Z1942 98),Z2921,(R Z4017 u91 91)⟩,⟨Z1167,Z2117,Z3489,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4142 u115 115),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1210,(R u123 (R u107 Z2210 107) 123),Z3579⟩,⟨(R u80 Z387 80),Z1502,Z2371,Z3823⟩,⟨(R u80 Z701 80),(R u34 Z1810 34),(R (R Z2748 u119 119) u125 125),Z3941⟩,⟨Z1021,(R (R Z2010 u111 111) u119 119),(R u60 Z3085 60),(R Z4042 u91 91)⟩⟩,⟨⟨⟨Z174,(R Z4162 u121 121),Z174,Z174⟩,Z1236,Z2276,Z3632⟩,⟨(R u65 Z452 65),Z1530,(R (R Z2459 u16 16) u64 64),Z3861⟩,⟨(R u80 Z819 80),Z1855,Z2782,Z3960⟩,⟨Z1072,Z2040,(R (R Z3227 u125 125) u128 128),Z4061⟩⟩,⟨⟨Z261,(R u82 Z1316 82),(R Z2324 u111 111),Z3686⟩,⟨(R (R Z590 u16 16) u28 28),(R (R (R Z1630 u16 16) u31 31) u64 64),(R u34 (R u18 Z2561 18) 34),Z3896⟩,⟨(R u82 Z907 82),(R Z1901 u97 97),(R (R Z2880 u55 55) u64 64),Z4003⟩,⟨(R u82 Z1115 82),Z2063,Z3363,Z4085⟩⟩,⟨⟨Z336,Z1452,Z2344,Z3773⟩,⟨(R u79 Z657 79),(R u98 Z1740 98),(R u60 Z2656 60),(R Z3920 u76 76)⟩,⟨(R (R Z965 u91 91) u115 115),Z1959,(R (R Z2934 u59 59) u61 61),Z4022⟩,⟨(R (R Z1181 u95 95) u119 119),(R u34 Z2128 34),Z3498,Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4129,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1188,(R u98 Z2152 98),Z3538⟩,⟨(R u79 Z344 79),(R (R Z1473 u31 31) u61 61),Z2357,Z3789⟩,⟨Z669,Z1765,(R (R Z2695 u115 115) u124 124),(R Z3925 u76 76)⟩,⟨(R u18 Z974 18),(R Z1982 u55 55),(R u60 Z2968 60),(R Z4028 u115 115)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4147 u121 121),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1217,Z2223,Z3595⟩,⟨(R u1 Z417 1),Z1510,Z2381,Z3831⟩,⟨(R u80 (R u79 Z751 79) 80),(R u98 Z1827 98),Z2756,Z3946⟩,⟨Z1038,Z2019,Z3177,(R (R Z4047 u91 91) u121 121)⟩⟩,⟨⟨(R u1 Z212 1),Z1248,Z2287,Z3641⟩,⟨(R (R Z509 u66 66) u76 76),Z1539,(R u80 Z2479 80),Z3874⟩,⟨(R u18 (R u1 Z838 1) 18),Z1868,Z2794,Z3985⟩,⟨(R u18 Z1081 18),Z2045,Z3320,Z4069⟩⟩,⟨⟨Z306,(R u82 Z1331 82),Z2329,Z3735⟩,⟨Z627,(R u80 Z1649 80),Z2597,Z3903⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1911 34),Z2898,Z4008⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2086 u43 43),Z3427,(R Z4097 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4134,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1196,(R u98 Z2161 98),Z3546⟩,⟨Z356,(R (R Z1495 u95 95) u125 125),Z2363,Z3805⟩,⟨Z690,Z1779,Z2710,(R Z3932 u76 76)⟩,⟨(R u82 Z997 82),Z1988,(R u60 Z2977 60),Z4033⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4153 u115 115),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1226,(R u60 Z2240 60),Z3614⟩,⟨(R u1 Z426 1),Z1515,(R (R Z2404 u15 15) u43 43),Z3837⟩,⟨(R u80 (R u79 Z805 79) 80),(R u98 Z1837 98),Z2767,Z3952⟩,⟨Z1053,Z2026,(R (R Z3200 u61 61) u64 64),Z4053⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1285 u91 91) u121 121),(R Z2301 u61 61),Z3651⟩,⟨Z520,Z1549,Z2511,Z3881⟩,⟨(R u82 (R u65 Z864 65) 82),Z1881,Z2804,Z3993⟩,⟨(R u18 Z1094 18),Z2052,Z3328,(R Z4073 u115 115)⟩⟩,⟨⟨Z319,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2333,Z3756⟩,⟨(R u79 Z645 79),(R u34 (R u1 Z1668 1) 34),(R (R Z2616 u55 55) u59 59),Z3911⟩,⟨Z926,(R u98 Z1932 98),(R (R Z2909 u119 119) u128 128),(R Z4012 u121 121)⟩,⟨Z1156,Z2097,Z3451,Z4106⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4138 u121 121),Z88,Z88⟩,Z1201,(R u123 (R u107 Z2204 107) 123),Z3575⟩,⟨(R Z377 u16 16),(R (R Z1499 u95 95) u125 125),Z2368,Z3813⟩,⟨(R Z695 u16 16),Z1799,(R (R Z2726 u55 55) u61 61),(R Z3936 u76 76)⟩,⟨(R u82 Z1009 82),(R Z2006 u111 111),(R (R Z3013 u121 121) u124 124),(R Z4038 u91 91)⟩⟩,⟨⟨⟨Z146,Z4158,Z146,Z146⟩,Z1231,(R u107 Z2250 107),Z3618⟩,⟨(R u65 Z447 65),Z1527,Z2446,Z3858⟩,⟨(R u80 (R u79 Z812 79) 80),Z1850,Z2778,Z3956⟩,⟨Z1065,Z2030,(R (R Z3224 u125 125) u128 128),Z4058⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1306 18),Z2311,Z3682⟩,⟨Z567,Z1606,(R u34 (R u18 Z2551 18) 34),Z3885⟩,⟨(R u82 Z902 82),Z1894,Z2872,Z3999⟩,⟨(R u82 Z1107 82),Z2059,Z3337,Z4078⟩⟩,⟨⟨Z333,(R (R (R Z1444 u76 76) u91 91) u124 124),Z2341,Z3762⟩,⟨Z651,(R u98 Z1736 98),(R u60 Z2652 60),(R Z3915 u121 121)⟩,⟨Z937,(R u98 Z1943 98),Z2922,Z4018⟩,⟨(R (R Z1177 u95 95) u119 119),(R u34 Z2119 34),Z3493,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4143,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1212,(R u107 Z2211 107),Z3589⟩,⟨(R u80 Z388 80),Z1503,Z2374,Z3826⟩,⟨(R u80 Z710 80),(R u34 Z1811 34),(R (R Z2750 u119 119) u125 125),Z3942⟩,⟨Z1023,Z2011,(R (R u60 (R Z3092 u59 59) 60) u64 64),(R Z4043 u91 91)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z4164,(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,Z1239,Z2277,Z3633⟩,⟨Z455,Z1533,(R (R Z2460 u16 16) u64 64),Z3864⟩,⟨(R u80 (R Z829 u76 76) 80),Z1860,Z2783,Z3981⟩,⟨Z1074,Z2041,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R Z4062 u121 121)⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1319 82),(R (R Z2325 u111 111) u125 125),Z3697⟩,⟨Z618,(R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64),(R u98 (R u82 Z2577 82) 98),Z3899⟩,⟨(R u82 Z909 82),(R Z1903 u97 97),(R (R Z2881 u55 55) u64 64),Z4004⟩,⟨(R u82 Z1120 82),Z2064,Z3384,Z4088⟩⟩,⟨⟨(R u79 Z340 79),Z1464,Z2345,Z3774⟩,⟨(R u79 Z658 79),(R u98 Z1742 98),(R u60 Z2664 60),(R Z3921 u76 76)⟩,⟨(R (R Z967 u91 91) u115 115),Z1960,(R (R Z2935 u59 59) u61 61),Z4024⟩,⟨Z1182,(R u34 Z2134 34),Z3508,Z4125⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4130 u121 121),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1190,(R u98 Z2154 98),Z3539⟩,⟨Z345,Z1478,Z2358,Z3794⟩,⟨Z671,(R Z1768 u43 43),(R (R Z2697 u115 115) u124 124),(R Z3928 u76 76)⟩,⟨(R u18 Z983 18),(R Z1983 u55 55),(R u60 Z2969 60),Z4029⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4148 u121 121),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1218,(R u60 Z2235 60),Z3596⟩,⟨(R u1 Z420 1),Z1512,(R u63 Z2385 63),Z3832⟩,⟨(R u80 (R u79 Z752 79) 80),(R u98 Z1828 98),Z2757,Z3947⟩,⟨Z1039,Z2020,Z3195,(R Z4049 u91 91)⟩⟩,⟨⟨(R u1 Z213 1),Z1251,(R Z2297 u61 61),Z3642⟩,⟨(R (R Z511 u66 66) u76 76),Z1541,(R (R Z2482 u111 111) u128 128),Z3875⟩,⟨(R u18 (R u1 Z840 1) 18),Z1874,Z2799,Z3986⟩,⟨(R u18 Z1083 18),Z2046,Z3324,Z4070⟩⟩,⟨⟨Z307,(R u82 Z1332 82),Z2330,Z3739⟩,⟨Z628,(R (R Z1654 u95 95) u128 128),Z2598,Z3906⟩,⟨Z917,(R u34 Z1916 34),Z2901,Z4009⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z2088 u43 43),Z3432,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4135 u115 115),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1197,Z2166,Z3564⟩,⟨Z363,(R (R Z1496 u95 95) u125 125),Z2364,Z3806⟩,⟨Z691,(R u107 Z1781 107),(R (R Z2721 u55 55) u61 61),(R Z3933 u76 76)⟩,⟨(R u82 Z998 82),Z1991,(R u60 Z2978 60),(R Z4034 u91 91)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4154 u115 115),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1227,Z2241,Z3615⟩,⟨(R u65 Z437 65),Z1516,Z2435,Z3841⟩,⟨(R u80 (R u79 Z806 79) 80),(R u98 Z1838 98),Z2768,Z3953⟩,⟨Z1058,Z2027,(R (R Z3201 u61 61) u64 64),Z4055⟩⟩,⟨⟨(R u65 Z232 65),Z1288,(R Z2302 u61 61),Z3654⟩,⟨(R (R Z534 u15 15) u43 43),Z1550,Z2513,Z3882⟩,⟨(R u82 (R u65 Z866 65) 82),Z1886,Z2805,Z3994⟩,⟨(R u18 Z1095 18),Z2054,Z3331,Z4074⟩⟩,⟨⟨(R Z322 u15 15),(R (R (R Z1366 u28 28) u31 31) u59 59),Z2336,Z3758⟩,⟨(R u79 Z646 79),(R u34 (R u1 Z1669 1) 34),(R (R Z2619 u55 55) u59 59),(R Z3912 u115 115)⟩,⟨Z934,(R u98 Z1936 98),(R (R Z2910 u119 119) u128 128),Z4015⟩,⟨Z1158,(R u107 Z2103 107),Z3452,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4140,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1202,(R u107 Z2205 107),Z3577⟩,⟨(R Z378 u16 16),Z1500,Z2369,Z3816⟩,⟨(R Z697 u16 16),(R u34 Z1801 34),Z2736,(R (R Z3937 u76 76) u121 121)⟩,⟨(R u82 Z1010 82),(R (R Z2008 u111 111) u119 119),(R (R Z3015 u121 121) u124 124),(R Z4040 u91 91)⟩⟩,⟨⟨⟨Z158,(R Z4159 u121 121),Z158,Z158⟩,Z1234,(R u107 Z2254 107),Z3619⟩,⟨(R u65 Z449 65),Z1528,(R Z2457 u16 16),Z3859⟩,⟨(R u80 (R u79 Z813 79) 80),Z1852,Z2779,Z3957⟩,⟨Z1069,Z2031,(R (R Z3225 u125 125) u128 128),(R Z4059 u115 115)⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1308 18),Z2320,Z3683⟩,⟨Z574,(R (R (R Z1628 u28 28) u31 31) u64 64),(R u34 (R u18 Z2557 18) 34),Z3886⟩,⟨(R u82 Z903 82),Z1898,Z2875,Z4000⟩,⟨(R u82 Z1109 82),Z2060,Z3339,Z4079⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z1445 u76 76) u91 91) u124 124),Z2342,Z3763⟩,⟨Z653,(R u98 Z1737 98),Z2653,Z3917⟩,⟨Z940,(R u98 Z1948 98),Z2932,Z4019⟩,⟨(R (R Z1179 u95 95) u119 119),(R u34 Z2122 34),Z3495,(R Z4111 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4144,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1213,(R u123 (R u107 Z2212 107) 123),Z3591⟩,⟨(R u80 Z399 80),Z1504,Z2375,Z3828⟩,⟨(R u80 Z713 80),(R u34 Z1815 34),(R (R Z2752 u119 119) u125 125),Z3943⟩,⟨Z1027,Z2013,(R (R u60 (R (R Z3093 u28 28) u59 59) 60) u64 64),(R (R Z4044 u91 91) u115 115)⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),(R Z4166 u121 121),(R (R Z193 u66 66) u76 76),(R (R Z193 u66 66) u76 76)⟩,Z1242,Z2278,Z3635⟩,⟨Z460,Z1534,(R (R Z2461 u16 16) u64 64),Z3866⟩,⟨Z830,Z1862,Z2787,Z3982⟩,⟨Z1075,Z2042,Z3317,Z4064⟩⟩,⟨⟨Z300,(R u82 Z1323 82),(R (R Z2326 u111 111) u125 125),Z3703⟩,⟨Z624,(R (R (R Z1632 u16 16) u28 28) u64 64),(R u98 (R u82 Z2583 82) 98),Z3900⟩,⟨(R u82 Z910 82),Z1905,(R (R Z2883 u55 55) u64 64),(R Z4005 u115 115)⟩,⟨Z1129,Z2070,Z3392,(R Z4091 u115 115)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z1469 u31 31) u61 61),Z2348,Z3784⟩,⟨(R u79 Z659 79),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u60 Z2665 60),(R Z3922 u76 76)⟩,⟨(R (R Z969 u91 91) u115 115),Z1969,(R (R Z2938 u59 59) u61 61),Z4025⟩,⟨Z1184,(R u98 Z2145 98),Z3527,Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4132,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1191,(R u98 Z2157 98),Z3540⟩,⟨(R u79 Z346 79),Z1481,Z2359,Z3801⟩,⟨Z678,(R Z1770 u43 43),Z2700,(R Z3930 u76 76)⟩,⟨(R u18 Z986 18),(R Z1984 u55 55),Z2971,Z4030⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4151,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1223,Z2236,Z3602⟩,⟨(R u1 Z421 1),Z1513,(R u63 Z2390 63),Z3833⟩,⟨(R u80 (R u79 Z755 79) 80),(R u98 Z1829 98),Z2761,Z3949⟩,⟨Z1043,Z2021,(R (R Z3198 u61 61) u64 64),Z4050⟩⟩,⟨⟨Z218,Z1267,(R Z2299 u61 61),Z3644⟩,⟨Z512,Z1546,Z2488,Z3879⟩,⟨(R u82 (R u65 Z859 65) 82),Z1875,Z2800,Z3987⟩,⟨(R u18 Z1087 18),Z2047,Z3325,Z4071⟩⟩,⟨⟨Z310,Z1337,Z2331,Z3741⟩,⟨Z637,(R u34 (R u1 Z1663 1) 34),Z2610,Z3908⟩,⟨Z922,(R u34 Z1917 34),(R (R Z2906 u119 119) u128 128),Z4010⟩,⟨(R (R Z1154 u31 31) u55 55),(R u107 Z2091 107),Z3434,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4136,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1199,(R u107 Z2198 107),Z3572⟩,⟨(R Z374 u16 16),(R (R Z1497 u95 95) u125 125),Z2365,Z3808⟩,⟨(R Z692 u16 16),(R u107 Z1790 107),(R (R Z2722 u55 55) u61 61),(R (R Z3934 u76 76) u115 115)⟩,⟨(R u82 Z1000 82),Z1997,Z2990,(R Z4035 u91 91)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4155 u115 115) u121 121),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1228,(R u60 Z2242 60),Z3616⟩,⟨(R u65 Z443 65),Z1519,Z2436,Z3848⟩,⟨(R u80 (R u79 Z807 79) 80),(R u98 Z1839 98),Z2774,Z3954⟩,⟨Z1063,Z2028,Z3222,Z4056⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1293 18),Z2307,Z3661⟩,⟨(R u107 (R u79 Z551 79) 107),Z1551,(R (R (R Z2538 u97 97) u115 115) u121 121),Z3883⟩,⟨(R u18 (R Z900 u2 2) 18),Z1892,Z2859,Z3997⟩,⟨Z1100,Z2055,Z3333,Z4075⟩⟩,⟨⟨Z330,(R (R Z1367 u31 31) u59 59),Z2338,Z3760⟩,⟨(R u79 Z647 79),(R u34 (R Z1729 u2 2) 34),(R (R Z2620 u55 55) u59 59),Z3913⟩,⟨Z935,(R u98 Z1937 98),(R Z2911 u128 128),Z4016⟩,⟨Z1161,(R (R Z2115 u97 97) u121 121),Z3488,(R Z4108 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4141 u115 115),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1205,(R u123 (R u107 Z2206 107) 123),Z3578⟩,⟨(R Z379 u16 16),Z1501,Z2370,Z3817⟩,⟨(R u80 Z700 80),(R u34 Z1802 34),(R (R Z2747 u119 119) u125 125),(R Z3939 u76 76)⟩,⟨(R u82 Z1011 82),(R (R Z2009 u111 111) u119 119),(R Z3016 u121 121),(R Z4041 u91 91)⟩⟩,⟨⟨⟨Z159,Z4161,Z159,Z159⟩,Z1235,(R (R Z2275 u76 76) u124 124),Z3620⟩,⟨(R u65 Z450 65),Z1529,(R (R Z2458 u16 16) u64 64),Z3860⟩,⟨(R u80 Z818 80),Z1854,Z2781,(R Z3958 u121 121)⟩,⟨Z1070,Z2039,(R (R Z3226 u125 125) u128 128),Z4060⟩⟩,⟨⟨Z249,(R Z1311 u28 28),(R (R Z2323 u111 111) u125 125),Z3684⟩,⟨(R (R Z588 u16 16) u28 28),(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),(R u34 (R u18 Z2560 18) 34),(R Z3895 u76 76)⟩,⟨(R u82 Z906 82),(R Z1900 u97 97),Z2878,Z4002⟩,⟨(R u82 Z1113 82),Z2061,Z3341,Z4083⟩⟩,⟨⟨(R u79 Z335 79),Z1447,Z2343,Z3765⟩,⟨(R u79 Z656 79),(R u98 Z1739 98),(R u60 Z2655 60),(R Z3918 u76 76)⟩,⟨Z949,Z1958,(R (R Z2933 u59 59) u61 61),Z4020⟩,⟨(R (R Z1180 u95 95) u119 119),(R u34 Z2125 34),Z3496,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4145,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1215,(R u123 (R u107 Z2216 107) 123),Z3593⟩,⟨Z402,Z1506,Z2377,Z3829⟩,⟨Z716,Z1824,Z2753,(R Z3944 u91 91)⟩,⟨Z1032,Z2016,(R (R u60 (R (R Z3094 u28 28) u59 59) 60) u64 64),(R Z4045 u91 91)⟩⟩,⟨⟨Z194,Z1245,Z2280,Z3637⟩,⟨Z471,Z1535,(R u80 Z2474 80),Z3868⟩,⟨(R u18 (R u1 Z833 1) 18),Z1866,Z2788,(R Z3983 u91 91)⟩,⟨Z1076,Z2043,Z3318,Z4065⟩⟩,⟨⟨Z303,(R u82 Z1325 82),(R Z2327 u125 125),Z3706⟩,⟨Z625,(R u80 Z1644 80),(R u98 (R u82 Z2586 82) 98),(R Z3901 u91 91)⟩,⟨(R u82 Z912 82),(R u34 Z1906 34),(R (R Z2884 u55 55) u64 64),(R Z4006 u115 115)⟩,⟨Z1132,Z2074,Z3395,Z4093⟩⟩,⟨⟨Z342,(R (R Z1470 u31 31) u61 61),Z2349,Z3786⟩,⟨(R u79 Z660 79),Z1746,Z2670,(R (R Z3923 u76 76) u91 91)⟩,⟨Z970,(R Z1979 u55 55),Z2965,Z4026⟩,⟨Z1185,(R u98 Z2148 98),Z3528,(R Z4127 u115 115)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
