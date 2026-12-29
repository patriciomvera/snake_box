import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s2577394 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 10469269532) (lf 155659) (lf 155659)) (lf 7315365933) (lf 132506252353743) (lf 16443662563)) (node (node (lf 9961593105863934033926) (lf 11677646894) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 7852204085) (lf 5973401625) (lf 3187075)) (node (node (lf 50031738707979) (lf 126458467762266) (lf 50031738707979) (lf 50031738707979)) (lf 9298010295745849426076) (lf 6510338135) (lf 3342663)) (node (lf 1417385) (lf 58829979639883) (lf 132506789159081) (lf 3309941))) (node (node (node (lf 581639) (lf 138548935098396) (lf 581639) (lf 581639)) (lf 96768768688294) (lf 63228026216531) (lf 112434676543674628493180980)) (node (node (lf 10403111059) (lf 12483076154) (lf 10403111059) (lf 10403111059)) (lf 1515577) (lf 50033349713947) (lf 3375385)) (node (node (lf 8043492070650799079562) (lf 16107044965) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 1646787) (lf 12987084341976316444752) (lf 3490135)) (node (lf 127004935774343) (lf 5436448843) (lf 129758144512202) (lf 3473789))) (node (node (node (lf 2885787659) (lf 133051511095326) (lf 2885787659) (lf 2885787659)) (lf 132503030849705) (lf 6241853525) (lf 7047159865)) (node (node (lf 47830836387863) (lf 15435874371) (lf 47830836387863) (lf 47830836387863)) (lf 1414162721943142426) (lf 53332555817037) (lf 3309863)) (node (lf 1288081172555055126) (lf 98530627489893313900199942) (lf 860261) (lf 3309923)) (node (lf 15637881001) (lf 44535523139655) (lf 139104396091627) (lf 102264245534736))) (node (node (node (lf 918828891648401546) (lf 1876003) (lf 918828891648401546) (lf 918828891648401546)) (lf 3959840787) (lf 52232775720983) (lf 139104664395965)) (node (node (lf 10330573028832560988168) (lf 128656685744206) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 68723570745373) (lf 123709890977949) (lf 3440955)) (node (lf 15100747921) (lf 7047094345) (lf 15638257831) (lf 3309933)) (node (lf 129205167038635) (lf 62128917192783) (lf 13577380161131920359472) (lf 10939990040)))) (node (node (node (node (lf 1335431) (lf 10469531676) (lf 1335431) (lf 1335431)) (lf 15906218155) (lf 132505178579089) (lf 134706483716275)) (node (node (lf 10035389090457605734408) (lf 15369355310) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 16443154611) (lf 53332287234073) (lf 3293443)) (node (node (lf 102814874558611) (lf 138553095848026) (lf 102814874558611) (lf 102814874558611)) (lf 12617973936) (lf 6376087631) (lf 3408207)) (node (lf 1876141) (lf 99740291179273090748661770) (lf 1925227) (lf 3408249))) (node (node (node (lf 10134560903) (lf 102265185058846) (lf 10134560903) (lf 10134560903)) (lf 11745444006) (lf 102157552558725185994768402) (lf 139104664330421)) (node (node (lf 14161240211) (lf 131953878499386) (lf 14161240211) (lf 14161240211)) (lf 3825541145) (lf 12765570287405265141786) (lf 3244315)) (node (node (lf 51131384569883) (lf 16912449637) (lf 51131384569883) (lf 51131384569883)) (lf 1745097) (lf 123709823844560) (lf 3440987)) (node (lf 1384489) (lf 6241787981) (lf 129207784521898) (lf 3383707))) (node (node (node (lf 2885902347) (lf 12482723875) (lf 2885902347) (lf 2885902347)) (lf 11879686289) (lf 14832804051) (lf 1693423835615526968)) (node (node (lf 47830836371475) (lf 16107044931) (lf 47830836371475) (lf 47830836371475)) (lf 102816351084699) (lf 68725718605901) (lf 3440943)) (node (lf 1302685) (lf 113812943986823) (lf 1908965) (lf 3424615)) (node (lf 32438747504683) (lf 12322848423588720623686) (lf 139104127639725) (lf 9664380944))) (node (node (node (lf 5301739531) (lf 15704342563) (lf 5301739531) (lf 5301739531)) (lf 102816485367955) (lf 52232641372183) (lf 139104597278908)) (node (node (lf 17044376608779) (lf 14630469718) (lf 17044376608779) (lf 17044376608779)) (lf 12685107373) (lf 121510733389981) (lf 3277117)) (node (lf 1335331) (lf 14564270279) (lf 15503777959) (lf 3408241)) (node (lf 129205167022219) (lf 53331750395921) (lf 132506789224625) (lf 13087473688)))) (node (node (node (node (lf 1597579) (lf 119857237147676) (lf 1597579) (lf 1597579)) (lf 15906218125) (lf 8265082710607389065360) (lf 16309182643)) (node (node (lf 1812127763) (lf 133052584837166) (lf 1812127763) (lf 1812127763)) (lf 16443154581) (lf 123709622395033) (lf 3449251)) (node (node (lf 102815008776339) (lf 128657893703776) (lf 102815008776339) (lf 102815008776339)) (lf 811075) (lf 6375989279) (lf 3539279)) (node (lf 3154452519) (lf 129207314800843) (lf 1630362445917470794) (lf 3506553))) (node (node (node (lf 13356032135) (lf 10603905054) (lf 13356032135) (lf 13356032135)) (lf 26941189333009) (lf 120410819158163) (lf 1135041811574325428)) (node (node (lf 29139004497941) (lf 704579) (lf 29139004497941) (lf 29139004497941)) (lf 1531963) (lf 120410684874907) (lf 3440927)) (node (node (lf 10478164998020038606860) (lf 133056342933606) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 1876181) (lf 106994141352965631956762658) (lf 3375457)) (node (lf 3288670217) (lf 14832738507) (lf 62129722712109) (lf 3506559))) (node (node (node (lf 13624254603) (lf 13825064995) (lf 13624254603) (lf 13624254603)) (lf 16174686377) (lf 16443449557) (lf 68727329235005)) (node (node (lf 87421443301523) (lf 16912449603) (lf 87421443301523) (lf 87421443301523)) (lf 846779546229620890) (lf 68725987057741) (lf 3359031)) (node (lf 1302673) (lf 8486430125394151096454) (lf 57731273482279) (lf 3211625)) (node (lf 58827831894059) (lf 13960339658) (lf 9298226494919463764140) (lf 15369109520))) (node (node (node (lf 3154370577) (lf 16241279011) (lf 3154370577) (lf 3154370577)) (lf 1089973376486105250) (lf 12617996332616565440534) (lf 25636634718)) (node (node (lf 50029725442067) (lf 15435874390) (lf 50029725442067) (lf 50029725442067)) (lf 139100906021037) (lf 139103322218701) (lf 3178821)) (node (lf 811043) (lf 15638077641) (lf 62129454243913) (lf 3506545)) (node (lf 8633913990596238000266) (lf 62127843385361) (lf 132506722107568) (lf 123155503644696)))) (node (node (node (node (lf 1105927) (lf 126454307012636) (lf 1105927) (lf 1105927)) (lf 3288719399) (lf 50033618231379) (lf 7852679253)) (node (node (lf 5570256915) (lf 113262180548666) (lf 5570256915) (lf 5570256915)) (lf 170428060811302) (lf 1794139) (lf 3383707)) (node (node (lf 120409073901723) (lf 15435874405) (lf 120409073901723) (lf 120409073901723)) (lf 1859779) (lf 12986944728738600517712) (lf 3342675)) (node (lf 6912532487) (lf 8043708269824413548682) (lf 130307900334283) (lf 3375485))) (node (node (node (lf 9740205152083120300038) (lf 15369224222) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 11879702701) (lf 1744981) (lf 7852597337)) (node (node (lf 954848893111279762) (lf 15033983072) (lf 954848893111279762) (lf 954848893111279762)) (lf 32439015923739) (lf 990912328639266970) (lf 3260709)) (node (node (lf 14832607389) (lf 138554169589866) (lf 14832607389) (lf 14832607389)) (lf 56630687948871) (lf 8929260084949279064226) (lf 3490145)) (node (lf 12416524455) (lf 15906513101) (lf 68727060930605) (lf 86871082516496))) (node (node (node (lf 15944059559947) (lf 14630469667) (lf 15944059559947) (lf 15944059559947)) (lf 1466419) (lf 52232775721043) (lf 14020102025498824769596)) (node (node (lf 86871620378758) (lf 123159127523406) (lf 86871620378758) (lf 86871620378758)) (lf 68723570860085) (lf 105180088500219139439820828) (lf 3506487)) (node (lf 15100780697) (lf 5973286983) (lf 1612345848116068390) (lf 3457387)) (node (lf 90068884478223274941366282) (lf 53331750412365) (lf 62129722695729) (lf 133050571571216))) (node (node (node (lf 5301854219) (lf 102266258800686) (lf 5301854219) (lf 5301854219)) (lf 3825639475) (lf 53332287348809) (lf 1056881)) (node (node (lf 50029859659795) (lf 16912449622) (lf 50029859659795) (lf 50029859659795)) (lf 16980091053) (lf 8265136760400524181660) (lf 3293509)) (node (lf 1859747) (lf 8560262142083443769480) (lf 7584161833) (lf 3424627)) (node (lf 3020251149) (lf 114912858316945) (lf 1666395641519816786) (lf 131951596797976))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10940022812) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11879686315) (lf 123709085573265) (lf 16443662547)) (node (node (lf 1187857) (lf 119858445107246) (lf 1187857) (lf 1187857)) (lf 12416622771) (lf 6510288981) (lf 3195139)) (node (node (lf 85232590957988797898440714) (lf 128657491050586) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 1548473) (lf 6510338127) (lf 3162443)) (node (lf 1482921) (lf 50033081278475) (lf 1080992019110461608) (lf 3342709))) (node (node (node (lf 2617434119) (lf 10603487262) (lf 2617434119) (lf 2617434119)) (lf 96768768688294) (lf 50033618214931) (lf 139104664576213)) (node (node (lf 12013723795) (lf 15369453626) (lf 12013723795) (lf 12013723795)) (lf 466997) (lf 12765570287955625001034) (lf 3424537)) (node (node (lf 1286173) (lf 16108003440) (lf 1286173) (lf 1286173)) (lf 1679555) (lf 15101305049) (lf 3539287)) (node (lf 127005338427527) (lf 6241755211) (lf 129758144512170) (lf 3506557))) (node (node (node (lf 221195) (lf 138549069316126) (lf 221195) (lf 221195)) (lf 11879702673) (lf 7852466261) (lf 1693423836420964440)) (node (node (lf 1677910023) (lf 15436636262) (lf 1677910023) (lf 1677910023)) (lf 103916399648939) (lf 68725987057755) (lf 3309867)) (node (lf 10671579287) (lf 98531217785703672605851654) (lf 893029) (lf 3342691)) (node (lf 15637749897) (lf 5436465227) (lf 132507057873101) (lf 9664225296))) (node (node (node (lf 918828892453707914) (lf 1335397) (lf 918828892453707914) (lf 918828892453707914)) (lf 7718002739) (lf 48934106488855) (lf 139104127525053)) (node (node (lf 7969822186296669536392) (lf 131955220676686) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11658617006051033448476) (lf 139103053766869) (lf 3473723)) (node (lf 1843353) (lf 7047159881) (lf 128108608413863) (lf 3342701)) (node (lf 102816082649227) (lf 53331750412305) (lf 132507057856721) (lf 95667712540696)))) (node (node (node (node (lf 1597575) (lf 13087506460) (lf 1597575) (lf 1597575)) (lf 12685025453) (lf 132506252353737) (lf 134706483585203)) (node (node (lf 14027202705) (lf 126455514972206) (lf 14027202705) (lf 14027202705)) (lf 12685090997) (lf 6510288921) (lf 3326211)) (node (node (lf 102814874558603) (lf 15033213024) (lf 102814874558603) (lf 102814874558603)) (lf 581699) (lf 6376087583) (lf 3440975)) (node (lf 1876149) (lf 120410416455883) (lf 59930565173323) (lf 3424633))) (node (node (node (lf 11208302727) (lf 10603749406) (lf 11208302727) (lf 11208302727)) (lf 1450033) (lf 102158438002440724053245970) (lf 1135041812513980628)) (node (node (lf 14161436819) (lf 133053390143546) (lf 14161436819) (lf 14161436819)) (lf 12416622745) (lf 121510733439179) (lf 3391773)) (node (node (lf 51131384569877) (lf 16913309820) (lf 51131384569877) (lf 51131384569877)) (lf 1876169) (lf 1859683) (lf 3490139)) (node (lf 3825541159) (lf 7315529805) (lf 1941613) (lf 3408255))) (node (node (node (lf 5033385995) (lf 12483584058) (lf 5033385995) (lf 5033385995)) (lf 16174686381) (lf 16443416787) (lf 2072701)) (node (node (lf 2080563207) (lf 16107724912) (lf 2080563207) (lf 2080563207)) (lf 103366643826858) (lf 68725718605853) (lf 3457327)) (node (lf 10671562897) (lf 127007083520135) (lf 1941733) (lf 3457383)) (node (lf 58827026571307) (lf 114912858300615) (lf 139104396091597) (lf 119856431841296))) (node (node (node (lf 2080514055) (lf 15704809578) (lf 2080514055) (lf 2080514055)) (lf 133603213615283) (lf 12617996333166656897094) (lf 139104060407996)) (node (node (lf 32437673631771) (lf 15033172054) (lf 32437673631771) (lf 32437673631771)) (lf 12685107357) (lf 139103053766813) (lf 3326269)) (node (lf 319523) (lf 15638012103) (lf 1044962122311188646) (lf 3441009)) (node (lf 6862972516324592599178) (lf 62127843418129) (lf 132506990739664) (lf 113259898847256)))) (node (node (node (node (lf 1335443) (lf 123155772080156) (lf 1335443) (lf 1335443)) (lf 8707709976289488486540) (lf 8855378520966094717072) (lf 1099011914909499570)) (node (node (lf 3422740499) (lf 138550143057966) (lf 3422740499) (lf 3422740499)) (lf 9002857885867424759956) (lf 123159866671256) (lf 3482023)) (node (node (lf 120407194820755) (lf 131956428636256) (lf 120407194820755) (lf 120407194820755)) (lf 1630403) (lf 1843297) (lf 3162451)) (node (lf 6912548903) (lf 120410416439435) (lf 1630362445917470762) (lf 3539321))) (node (node (node (lf 891803995751907463) (lf 119857371365406) (lf 891803995751907463) (lf 891803995751907463)) (lf 62125695688745) (lf 133605361344659) (lf 1990887)) (node (node (lf 46731190542357) (lf 1597526) (lf 46731190542357) (lf 46731190542357)) (lf 33539064487979) (lf 120960977617098) (lf 3490079)) (node (node (lf 10537361549) (lf 138553901154406) (lf 10537361549) (lf 10537361549)) (lf 1026937276964864194) (lf 106994141370980030466244642) (lf 3408225)) (node (lf 7046832169) (lf 15906480331) (lf 68726792478797) (lf 3539327))) (node (node (node (lf 11476885643) (lf 13825761358) (lf 11476885643) (lf 11476885643)) (lf 132503030800529) (lf 16443482325) (lf 68726792364093)) (node (node (lf 87421443301511) (lf 16913031292) (lf 87421443301511) (lf 87421443301511)) (lf 102816283967642) (lf 53332555702301) (lf 3408183)) (node (lf 1843359) (lf 1035937878814244998) (lf 57731273252903) (lf 3359083)) (node (lf 58827026554891) (lf 13960339654) (lf 9298240007367613317292) (lf 126453501706256))) (node (node (node (lf 5301854225) (lf 16241680498) (lf 5301854225) (lf 5301854225)) (lf 1089970077883973778) (lf 1777753) (lf 1056893)) (node (node (lf 32437539397643) (lf 15704342614) (lf 32437539397643) (lf 32437539397643)) (lf 139100906021021) (lf 139103322218653) (lf 3195205)) (node (lf 1368227) (lf 14027399305) (lf 7047274569) (lf 3539313)) (node (lf 8633913991695749628042) (lf 62128917192721) (lf 1990771) (lf 15369175064)))) (node (node (node (node (lf 4764803079) (lf 128653330300956) (lf 4764803079) (lf 4764803079)) (lf 3154468903) (lf 63227757764691) (lf 7852679221)) (node (node (lf 5570453523) (lf 12482953274) (lf 5570453523) (lf 5570453523)) (lf 170428060811286) (lf 51133398278219) (lf 3211529)) (node (node (lf 120409073868947) (lf 15436914790) (lf 120409073868947) (lf 120409073868947)) (lf 630857) (lf 12987084341976450695256) (lf 3359063)) (node (lf 88859811084653856798556166) (lf 8634004080183119200394) (lf 130307900334251) (lf 3391869))) (node (node (node (lf 756688309946753158) (lf 126454441230366) (lf 756688309946753158) (lf 756688309946753158)) (lf 132503030849709) (lf 5973385299) (lf 7852597305)) (node (node (lf 1237015) (lf 1876035) (lf 1237015) (lf 1237015)) (lf 1414163272303001642) (lf 120410617757850) (lf 3309861)) (node (node (lf 8117414155484147122316) (lf 133057014022256) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 47834057990151) (lf 8929278099347788546210) (lf 3514795)) (node (lf 15637749927) (lf 15906611405) (lf 110016382146554406048989228) (lf 9663963152))) (node (node (node (lf 24740957921293) (lf 14631067738) (lf 24740957921293) (lf 24740957921293)) (lf 3959857203) (lf 48934106587207) (lf 14020102025498287898684)) (node (node (lf 86871553228934) (lf 13825253454) (lf 86871553228934) (lf 86871553228934)) (lf 33539064438813) (lf 123709890978005) (lf 3522871)) (node (lf 1286289) (lf 7047028807) (lf 1612345298024710182) (lf 3539307)) (node (lf 102816082665643) (lf 62127843434573) (lf 13577380161132188991568) (lf 138548129792016))) (node (node (node (lf 3154370567) (lf 11677491246) (lf 3154370567) (lf 3154370567)) (lf 4094074931) (lf 6510288983) (lf 1056865)) (node (node (lf 32437673615371) (lf 123159932829786) (lf 32437673615371) (lf 32437673615371)) (lf 16980091037) (lf 9298154428528259072156) (lf 3342661)) (node (lf 10773348927599370633250) (lf 1663051) (lf 108807456308923179341512744) (lf 3473779)) (node (lf 7315234859) (lf 123709085573321) (lf 1666395641519816754) (lf 133051108442136))))) (node (node (node (node (node (lf 1138823) (lf 95667980976156) (lf 1138823) (lf 1138823)) (lf 12684992683) (lf 132505178595473) (lf 16443662515)) (node (node (lf 3288473609) (lf 123156980039726) (lf 3288473609) (lf 3288473609)) (lf 12685058227) (lf 53332287332377) (lf 3227907)) (node (node (lf 102815008792731) (lf 131956025983066) (lf 102815008792731) (lf 102815008792731)) (lf 1548465) (lf 6510338079) (lf 3342667)) (node (lf 1876137) (lf 58829979607051) (lf 1049465172316979368) (lf 3252619))) (node (node (node (lf 4764917767) (lf 10940039198) (lf 4764917767) (lf 4764917767)) (lf 11812593834) (lf 63227757748243) (lf 139104664576181)) (node (node (lf 14161207443) (lf 126456320278586) (lf 14161207443) (lf 14161207443)) (lf 466985) (lf 12765570287955625000986) (lf 3490073)) (node (node (lf 33537051025429) (lf 16241279077) (lf 33537051025429) (lf 33537051025429)) (lf 1745091) (lf 15101305041) (lf 3359067)) (node (lf 783718705347707014) (lf 7315497035) (lf 129758144315562) (lf 3539325))) (node (node (node (lf 352267) (lf 11677319203) (lf 352267) (lf 352267)) (lf 16174686383) (lf 7852499029) (lf 1693423836420964408)) (node (node (lf 5838675991) (lf 15704342595) (lf 5838675991) (lf 5838675991)) (lf 103916399648923) (lf 53332555816989) (lf 3326251)) (node (lf 10671571094) (lf 98531217821732469624815622) (lf 958565) (lf 3359079)) (node (lf 8560118009301034123400) (lf 5436465223) (lf 132507057873069) (lf 13087408144))) (node (node (node (lf 2080514059) (lf 15435874339) (lf 2080514059) (lf 2080514059)) (lf 7717937171) (lf 52232641470535) (lf 139104597410012)) (node (node (lf 1269787) (lf 133054732320846) (lf 1269787) (lf 1269787)) (lf 11658900734476825231388) (lf 121510733455517) (lf 3506491)) (node (lf 1843345) (lf 7047028745) (lf 15504007367) (lf 3285391)) (node (lf 129205167055019) (lf 62127843434513) (lf 132507057856689) (lf 102264782405656)))) (node (node (node (node (lf 1204363) (lf 113260167282716) (lf 1204363) (lf 1204363)) (lf 15906250925) (lf 132505178546321) (lf 16309313747)) (node (node (lf 936845489248239752) (lf 128654538260526) (lf 936845489248239752) (lf 936845489248239752)) (lf 16443187381) (lf 5973286937) (lf 3350935)) (node (node (lf 120407060603019) (lf 15369764960) (lf 120407060603019) (lf 120407060603019)) (lf 614467) (lf 6376054863) (lf 3457359)) (node (lf 1026919682631073954) (lf 129206509478091) (lf 59930565173291) (lf 3449251))) (node (node (node (lf 11208417415) (lf 13087522846) (lf 11208417415) (lf 11208417415)) (lf 26941189365777) (lf 102158438020455122562727954) (lf 1135041812513980596)) (node (node (lf 1220629) (lf 138550948364346) (lf 1220629) (lf 1220629)) (lf 12416524441) (lf 121510733439131) (lf 3359007)) (node (node (lf 10478164980977407000588) (lf 128658296356966) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 1745101) (lf 63229100089443) (lf 3244381)) (node (lf 7046766631) (lf 7315628109) (lf 68727060930667) (lf 3441023))) (node (node (node (lf 5033517067) (lf 1597475) (lf 5033517067) (lf 5033517067)) (lf 132503030833297) (lf 14295916693) (lf 68727329366109)) (node (node (lf 5838725143) (lf 16241279043) (lf 5838725143) (lf 5838725143)) (lf 103366643826842) (lf 68725987057749) (lf 3522863)) (node (lf 1302681) (lf 127007486173319) (lf 2007269) (lf 3506535)) (node (lf 58827831877675) (lf 114363102478534) (lf 139104396091565) (lf 123154966773776))) (node (node (node (lf 3154255879) (lf 16107044899) (lf 3154255879) (lf 3154255879)) (lf 133603213598867) (lf 12617996333166656897046) (lf 1139544861982818492)) (node (node (lf 50029859676187) (lf 827478) (lf 50029859676187) (lf 50029859676187)) (lf 16980091067) (lf 139103322218709) (lf 3350935)) (node (lf 352291) (lf 13490512009) (lf 1908841) (lf 3457393)) (node (lf 8633913991695816810658) (lf 62128917192777) (lf 132506990739632) (lf 10201251864)))) (node (node (node (node (lf 1597587) (lf 10469810204) (lf 1597587) (lf 1597587)) (lf 1433647) (lf 8855446076609772716176) (lf 2007157)) (node (node (lf 5570224147) (lf 12482797626) (lf 5570224147) (lf 5570224147)) (lf 3825623079) (lf 119311240331416) (lf 3514795)) (node (node (lf 102815008776331) (lf 133055940280416) (lf 102815008776331) (lf 102815008776331)) (lf 1663171) (lf 53332555800657) (lf 3277139)) (node (lf 3154436103) (lf 129206509461643) (lf 1630362445917274154) (lf 3187075))) (node (node (node (lf 1122313) (lf 123155906297886) (lf 1122313) (lf 1122313)) (lf 62125695688721) (lf 981901281160872082) (lf 1982694)) (node (node (lf 117108525703317) (lf 14631329882) (lf 117108525703317) (lf 117108525703317)) (lf 33539064487963) (lf 120960977617050) (lf 3522847)) (node (node (lf 12684861595) (lf 131957099724906) (lf 12684861595) (lf 12684861595)) (lf 1630279) (lf 133606435250403) (lf 3440993)) (node (lf 7046897705) (lf 13758980237) (lf 68726792478765) (lf 83572547584016))) (node (node (node (lf 13624369291) (lf 704547) (lf 13624369291) (lf 13624369291)) (lf 16174686353) (lf 16443416725) (lf 14020102025498824900700)) (node (node (lf 86871620378770) (lf 13825130574) (lf 86871620378770) (lf 86871620378770)) (lf 1548349) (lf 68725987057693) (lf 3424567)) (node (lf 10537345169) (lf 1646665) (lf 1612345848116297798) (lf 3391851)) (node (lf 58827831861259) (lf 13893189830) (lf 1974385) (lf 128652524994576))) (node (node (node (lf 5301985297) (lf 16912449571) (lf 5301985297) (lf 5301985297)) (lf 1089973376418857106) (lf 53332287348821) (lf 8658067569)) (node (node (lf 50031738724379) (lf 16107044950) (lf 50031738724379) (lf 50031738724379)) (lf 12685058205) (lf 139103053717661) (lf 3227973)) (node (lf 1400995) (lf 15638143177) (lf 7047274537) (lf 3359091)) (node (lf 1417261) (lf 123709085573325) (lf 64329148555347) (lf 126454038577176)))) (node (node (node (node (lf 188423) (lf 131951865233436) (lf 188423) (lf 188423)) (lf 1360113478899417126) (lf 63228026200147) (lf 8389566549)) (node (node (lf 10403094675) (lf 119859250413626) (lf 10403094675) (lf 10403094675)) (lf 170428060712982) (lf 51133398278171) (lf 3244303)) (node (node (lf 120409073868939) (lf 15704342629) (lf 120409073868939) (lf 120409073868939)) (lf 696397) (lf 12987084341976450695248) (lf 3408215)) (node (lf 96218610196615) (lf 8634058123378647646346) (lf 130307900137643) (lf 3416479))) (node (node (node (lf 900812294115631238) (lf 128653464518686) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879702697) (lf 6241820755) (lf 8657903673)) (node (node (lf 1677910035) (lf 1597541) (lf 1677910035) (lf 1677910035)) (lf 1414163272303001626) (lf 1810525) (lf 3326245)) (node (node (lf 1302559) (lf 138554572243056) (lf 1302559) (lf 1302559)) (lf 56630151012359) (lf 1876069) (lf 3539297)) (node (lf 12416589993) (lf 15906480269) (lf 110016824868412175078228012) (lf 10939924496))) (node (node (node (lf 42333143965709) (lf 15033172003) (lf 42333143965709) (lf 42333143965709)) (lf 7717953587) (lf 48934106587159) (lf 139104664527069)) (node (node (lf 1253401) (lf 15369617486) (lf 1253401) (lf 1253401)) (lf 68723570860077) (lf 123709890977997) (lf 3359035)) (node (lf 1843357) (lf 4899528713) (lf 15638257891) (lf 3178861)) (node (lf 129204361732267) (lf 53331750412361) (lf 13577380161132188991536) (lf 85772107743256))) (node (node (node (lf 5301854215) (lf 13087653934) (lf 5301854215) (lf 5301854215)) (lf 7852171315) (lf 53332287348761) (lf 8657969249)) (node (node (lf 50029859659787) (lf 14630559834) (lf 50029859659787) (lf 50029859659787)) (lf 139100905971869) (lf 9298167940976408625308) (lf 3162439)) (node (lf 1384611) (lf 50033081294923) (lf 132506789404873) (lf 3506547)) (node (lf 4094042157) (lf 132505178595529) (lf 1666395641519685682) (lf 138548666662936))))) (node (node (node (node (node (lf 1204359) (lf 102265050841116) (lf 1204359) (lf 1204359)) (lf 11611234445) (lf 132506252353741) (lf 134706483716307)) (node (node (lf 5436219409) (lf 11677769774) (lf 5436219409) (lf 5436219409)) (lf 12148170901) (lf 6510288969) (lf 3260675)) (node (node (lf 120407194837147) (lf 133055537627226) (lf 120407194837147) (lf 120407194837147)) (lf 1515697) (lf 6376087639) (lf 3359055)) (node (lf 1482925) (lf 99739700883462732043010058) (lf 1080992018976014504) (lf 3375481))) (node (node (node (lf 4765048839) (lf 95668115193886) (lf 4765048839) (lf 4765048839)) (lf 11812593830) (lf 63228026183699) (lf 134706483601589)) (node (node (lf 12013756563) (lf 128655343566906) (lf 12013756563) (lf 12013756563)) (lf 466969) (lf 12765570287955624935450) (lf 3522841)) (node (node (lf 51129237069845) (lf 16242221170) (lf 51129237069845) (lf 51129237069845)) (lf 1679561) (lf 15101272273) (lf 3391835)) (node (lf 1035920284480454790) (lf 5167996941) (lf 1062978719843958954) (lf 3359103))) (node (node (node (lf 614411) (lf 11678277678) (lf 614411) (lf 614411)) (lf 132503030849681) (lf 14564368595) (lf 1693423836420833336)) (node (node (lf 2080563219) (lf 15705071722) (lf 2080563219) (lf 2080563219)) (lf 103916399583387) (lf 68725718605909) (lf 3408175)) (node (lf 10671595673) (lf 127007486189767) (lf 1876195) (lf 3408231)) (node (lf 1400875) (lf 5302214727) (lf 139104127639757) (lf 113259361976336))) (node (node (node (lf 3154255883) (lf 15436374118) (lf 3154255883) (lf 3154255883)) (lf 92487031319405306755432466) (lf 52232641470487) (lf 139104597409980)) (node (node (lf 17044376608787) (lf 138552290541646) (lf 17044376608787) (lf 17044376608787)) (lf 12685107381) (lf 139103053766861) (lf 3522875)) (node (lf 1008893188419813520) (lf 14027399367) (lf 15504007335) (lf 3375473)) (node (lf 129204361715851) (lf 62128917192781) (lf 132507057660081) (lf 10201096216)))) (node (node (node (node (lf 1335435) (lf 10469687324) (lf 1335435) (lf 1335435)) (lf 15906349229) (lf 132506252353681) (lf 16309313715)) (node (node (lf 5570207763) (lf 131953073193006) (lf 5570207763) (lf 5570207763)) (lf 16443220149) (lf 123709622493337) (lf 3416479)) (node (node (lf 120409073885339) (lf 126458870415456) (lf 120409073885339) (lf 120409073885339)) (lf 680003) (lf 6376054815) (lf 3490127)) (node (lf 1368103) (lf 129207314784459) (lf 59930564976683) (lf 3473785))) (node (node (node (lf 13355901063) (lf 113260301500446) (lf 13355901063) (lf 13355901063)) (lf 62125695688749) (lf 133605361361107) (lf 1103514964915290292)) (node (node (lf 15944596496403) (lf 13826023502) (lf 15944596496403) (lf 15944596496403)) (lf 101716906541208) (lf 121510733373595) (lf 3408159)) (node (node (lf 10478164998020038606868) (lf 131956831289446) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 1876173) (lf 106993846205060452603936802) (lf 3318163)) (node (lf 3825606697) (lf 14027432139) (lf 62129722712141) (lf 3473791))) (node (node (node (lf 10403029131) (lf 1597603) (lf 10403029131) (lf 10403029131)) (lf 11879653521) (lf 14832836821) (lf 68727329366077)) (node (node (lf 5838659591) (lf 16241942642) (lf 5838659591) (lf 5838659591)) (lf 103366643761306) (lf 53332555767837) (lf 3309875)) (node (lf 15100797081) (lf 927851487757353094) (lf 1892455) (lf 3539303)) (node (lf 32438747488267) (lf 114363102478534) (lf 8855504637150434525356) (lf 9664503824))) (node (node (node (lf 5301739527) (lf 16107462768) (lf 5301739527) (lf 5301739527)) (lf 837768498751226002) (lf 12617996333166656798742) (lf 1056863)) (node (node (lf 32437539397651) (lf 1876054) (lf 32437539397651) (lf 32437539397651)) (lf 139100906021045) (lf 123709890928797) (lf 3547567)) (node (lf 417827) (lf 14564335817) (lf 7584161895) (lf 3482023)) (node (lf 8633859947400709554314) (lf 53331750363153) (lf 132506990543024) (lf 119856968712216)))) (node (node (node (node (lf 873787397950750854) (lf 15369207836) (lf 873787397950750854) (lf 873787397950750854)) (lf 3288719403) (lf 1728595) (lf 8389566579)) (node (node (lf 3422773267) (lf 13087752250) (lf 3422773267) (lf 3422773267)) (lf 3825524759) (lf 123159866572952) (lf 3547567)) (node (node (lf 120407194820747) (lf 138553498501216) (lf 120407194820747) (lf 120407194820747)) (lf 1728707) (lf 106390194929471084095537232) (lf 3293523)) (node (lf 6912598055) (lf 129207314768011) (lf 1630361895557480490) (lf 3219847))) (node (node (node (lf 22541666230281) (lf 10604027934) (lf 22541666230281) (lf 22541666230281)) (lf 62125695672337) (lf 1089987672217763986) (lf 8658001977)) (node (node (lf 810733705035423890) (lf 15033172035) (lf 810733705035423890) (lf 810733705035423890)) (lf 33539064422427) (lf 120960977551514) (lf 3178789)) (node (node (lf 14832345243) (lf 133056611369066) (lf 14832345243) (lf 14832345243)) (lf 47834058006599) (lf 8634112179769926238370) (lf 3473761)) (node (lf 11879653543) (lf 14832771277) (lf 68727060930637) (lf 85771570872336))) (node (node (node (lf 13624500363) (lf 1335382) (lf 13624500363) (lf 13624500363)) (lf 8855234388183685070992) (lf 9003002018649834406036) (lf 14020102025498824900668)) (node (node (lf 83573018345606) (lf 119860592590926) (lf 83573018345606) (lf 83573018345606)) (lf 33539064504349) (lf 68725718556701) (lf 3473719)) (node (lf 1286297) (lf 5436416071) (lf 1612345848116297766) (lf 3441003)) (node (lf 90067113590792198824411146) (lf 1712209) (lf 62129722695761) (lf 131951059927056))) (node (node (node (lf 3154370571) (lf 16912769148) (lf 3154370571) (lf 3154370571)) (lf 1482805) (lf 5973401685) (lf 8658067553)) (node (node (lf 32437673615379) (lf 16241279062) (lf 32437673615379) (lf 32437673615379)) (lf 16980091061) (lf 139103053652125) (lf 3260741)) (node (lf 1466531) (lf 15638012041) (lf 7584161865) (lf 3391859)) (node (lf 3288703019) (lf 132505178595533) (lf 64329148424243) (lf 128653061865496)))) (node (node (node (node (lf 319495) (lf 133051376877596) (lf 319495) (lf 319495)) (lf 97318524510375) (lf 63227623530515) (lf 8389566517)) (node (node (lf 12013707411) (lf 123157785346106) (lf 12013707411) (lf 12013707411)) (lf 170427658059798) (lf 51133398212635) (lf 3522833)) (node (node (lf 6862900449933387776138) (lf 15705350250) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 11953940565911115726914) (lf 12987084341976450662480) (lf 3424599)) (node (lf 127005338443943) (lf 1679437) (lf 129207851638955) (lf 3441021))) (node (node (node (lf 900812294652559497) (lf 131951999451166) (lf 900812294652559497) (lf 900812294652559497)) (lf 97318524493969) (lf 7852433491) (lf 8657772601)) (node (node (lf 2080579607) (lf 1876163) (lf 2080579607) (lf 2080579607)) (lf 1414163272302936090) (lf 53332555817045) (lf 3211559)) (node (node (lf 2080595991) (lf 138554706460786) (lf 2080595991) (lf 2080595991)) (lf 56630687883271) (lf 827491) (lf 3162467)) (node (lf 15637815465) (lf 1695823) (lf 110016824881924623227781164) (lf 95667175669776))) (node (node (node (lf 918820095555379338) (lf 15033720928) (lf 918820095555379338) (lf 918820095555379338)) (lf 63225475784723) (lf 52232775721031) (lf 139104664527037)) (node (node (lf 10330573028832560988180) (lf 126457662455886) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 68723570860061) (lf 139103322218715) (lf 3391803)) (node (lf 1253521) (lf 5973352521) (lf 15638257863) (lf 3244397)) (node (lf 102815948431499) (lf 62127843434569) (lf 13577380161132188794928) (lf 86871619387416))) (node (node (node (lf 5301985311) (lf 113261375242286) (lf 5301985311) (lf 5301985311)) (lf 4094107701) (lf 5973401673) (lf 3162371)) (node (node (lf 50031738740763) (lf 15369715802) (lf 50031738740763) (lf 50031738740763)) (lf 139100905906333) (lf 6510338139) (lf 3211591)) (node (lf 1417379) (lf 58829979623499) (lf 132506789404841) (lf 3539315)) (node (lf 7315267629) (lf 114912858284177) (lf 1666395090623021106) (lf 86871887822876))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25063e682351109 0xf224a1c5430b79 0xcca4a2c3e10a06 0xf5c1e8494786de) (w 0xf541b383d09293 0x253603887d29297 0x1ab24a7c7a90e89 0x1e3436446ad8f52)) (q (w 0x254e2b7890e92a3 0x1fe24aac48b0fe9 0x243a4abc9130916 0x394166495592aa) (w 0x256e3c6878a92b3 0x1e2c4aec78d0ed5 0x258607f889e92bf 0x1ad432386970f25))) (q (q (w 0x25963c6873492c7 0x25a628f89678f16 0x15bc321496b8c8e 0x240407f88a492db) (w 0x1ab6356873092df 0x25c634c87a70ce1 0x191a4b9c7a90f0d 0x1cc24bac6910f16)) (q (w 0x1ea43d349778f52 0x25ee338873112f3 0x253c3c3497d8a3e 0x15bc4b68555129f) (w 0x26063d486dc92ff 0x260e49783f30fa5 0x261641f83f30f71 0x5ec37c872f0d75)))) (q (q (q (w 0x1a4c3a54987863e 0x20ea4c5c55b1313 0x25e43c3498d929a 0x25b44c7c67112f3) (w 0x264e3c386449323 0xf524cac9730da1 0xe4425949978b3e 0xc5418c85a09333)) (q (w 0x267619a83d49337 0x267e1e983af128d 0x1d9a4d0c3af07a5 0x26963d389a38f52) (w 0xfe61fc83ff0665 0x1ad21b9c3730065 0x1e143af49a78d2e 0x16f618f85bd0dea))) (q (q (w 0x8724d4c1e50451 0x71c16749ab832e 0x26be1eb83d2935b 0x26c648284c51039) (w 0x1eca4d9c7b10ce1 0x1ad44dac6710d2e 0x26e619a83d2936f 0x79441449bb88d6)) (q (w 0xfcc28f49bd904e 0x13fc28088e8937f 0x23ac28388fa9383 0x267c1ea49c39382) (w 0x227c23d897c933f 0x51c40749c59136 0x122c47487ed098a 0x51e28f851d08f6))))) (q (q (q (q (w 0x5a320c6410bc1 0xf4a4e3c17704da 0x158c2c249c98806 0xb6432b456386d6) (w 0x1d124e5c6730c3e 0x17724e6c5db1346 0x16b42b7864912be 0xfdc19949cf8ce6)) (q (w 0x8921a8c36706a2 0xa0c13749d18476 0x814104866693a7 0x275e2e085ea93ab) (w 0xc7c39687850de9 0x17042d044d989b2 0x276617588ac8e5b 0x27624edc2ab0319))) (q (q (w 0x215c00b49d985f6 0x1cec39c49dd9166 0x27863b7870c93bf 0x1b524f1c73b0e1d) (w 0x279e14e89e58d22 0x20ca4f4c6ad0a39 0x1ea439249eb8a0e 0x1b924f6c7310e4b)) (q (w 0x1e7436f49ef8d2a 0x27be4f7872a93e3 0x216e45a885b002d 0x27ce43b88d3002d) (w 0x27d642f88b9002d 0x212e44b884b002d 0x27de26e83fb0665 0x1b6a4fcc7ad0ce1)))) (q (q (q (w 0x13b419949b5936a 0xab44ed44f189e2 0x139c1c584b693b7 0x1b2e34986ca93f7) (w 0x27f6281850d11d5 0x23e24ffc3f50665 0x2352500c8430a1e 0x20c2501c82f0a1e)) (q (w 0x144650185110a1a 0x280e0898117002d 0x281618a83170965 0xa72503c7a90da1) (w 0x1b62504c647132a 0x1acc14e8a0b8d2a 0x152c2a68664941b 0x28463c6871e941f))) (q (q (w 0x1c6a509c46f0d62 0x285e3c38a158f52 0x1ac250cc64708de 0x28406d4a1b93ca) (w 0x287e3b787ae943b 0x1c2a366c6970d99 0xcca510c46f1422 0x28543984a2389ce)) (q (w 0x289e3ce879a944b 0x63234ac6950d65 0x215c44082e7047a 0x1ace105889b11de) (w 0xbb4495887713b5 0x8e40c64a2985d2 0x23bc42b818c9457 0x28be378831e945b)))))) (q (q (q (q (q (w 0x28c60ba81770595 0x28ce2a5854d0ccd 0x6324edca3113b6 0x276c43bc92b10ee) (w 0x1af2518c2ab055a 0x12d2346c17b0d1a 0x140441a46bd814a 0x8f45154a358a1e)) (q (w 0xc2410182ca9457 0xbb41664a3785d2 0x28ee08c81449473 0x28f644f85011135) (w 0x28fe44281e313e9 0x46408a811110b5 0x290e08a81449483 0xc22522c1e50b49))) (q (q (w 0x27c43694a47848a 0x292e14f82bd1493 0x293639887a90e0d 0x1c74527c79d0e4d) (w 0x210a529c4a514a3 0x23742784a558ce6 0x295e200840b115e 0x1b5252cc67b1069)) (q (w 0x143c440495192a2 0xc4c1a94a5b904e 0x20e428788ee94bb 0x27ae4f5883094bf) (w 0x27ac287850b11d1 0x29861c984b293d7 0x298e416850f1165 0x5a532c56f0ab1)))) (q (q (q (w 0x5a533c84710fa 0x20c2429c8af10a6 0x29a651a88eb0a0a 0x2104535c52d1079) (w 0x29be296891094db 0x29c640980ed11f5 0x892539c67b121d 0xd442f84a7583c6)) (q (w 0x17b41b8858486a3 0x1cec3d84a778bde 0x19e433d89128f63 0x29ee349876c94f3) (w 0x11ec4404a7d8bc2 0x245c26588fa94ff 0x15f41bc4a819026 0x83c2d24a8387fa))) (q (q (w 0xee42e94a85840a 0xcb420a4a878a96 0x185c3234a898652 0x18cc34889150f16) (w 0x273c2ef890f0ed6 0x176a545c5ad0cde 0x24543b3863312a6 0x282436886170d32)) (q (w 0x89c0c780c5053a 0x19bc2408a8b0456 0x2a2e28085ad0542 0x1e1c546c7a90ea5) (w 0x176c4af8648951f 0x2a4e0a687f09523 0x2a5651a85010902 0x89a54bc34d07a5))))) (q (q (q (q (w 0x69a54cc569060e 0x8ac11381b90062 0x217c150890f139e 0x2a2c1eb83d31532) (w 0x236454a814d0fe2 0x2a2e51a850d0a02 0x15b42e883f70be1 0x1e1c319864914ee)) (q (w 0x1b4430b8699122a 0x31414e81871412 0x89c0c781b9055e 0x19bc3f88481048a) (w 0x2a2c489890d0542 0x143446c89171222 0x2a2e51a814d0a02 0x204c16f81d1057d))) (q (q (w 0x39408c8107113e 0x227c18182cc952b 0x243c319891504c6 0xa7414d819704b2) (w 0x1b7454a81450176 0xaba54ac2a10da2 0x174454cc181030e 0xc1c2f885ed07ee)) (q (w 0x245431989531226 0x1924323856d0c2e 0x120454a86990f0e 0xa84337814d0fe2) (w 0x143446c89c3146a 0x22144888917121a 0x282251ac5011516 0x14dc0cb86130c2a)))) (q (q (q (w 0x22e43378633121e 0x1de2545c90d10be 0x2a6e3708a958f1a 0x221254eca3511d5) (w 0x268c3a94a9f848a 0x16b42f689129543 0x1ea43ba4aa38b56 0x2a9e2d585ec954b)) (q (w 0x17c42f683b90ba1 0x2402554c1850382 0x2a943b34aab832e 0x12ec08384fc955b) (w 0xc5c1918325140a 0x140c46a4aaf862a 0xf5c2f788f49563 0x195429085ab0b5a))) (q (q (w 0x2ace337880f09aa 0xf5c1f985ef1269 0x135432a85210b56 0x2acc337881b0faa) (w 0x1a3c348879b0e6a 0x19bc32387890f16 0xdac2af85849567 0x23d455485f10a92)) (q (w 0x2ad61eb83d307e6 0xfdc55bc54b0ba1 0x23da55cc5f10bda 0x2af64788abb8c66) (w 0x19bc2d6856f1521 0x29dc19385d09523 0x2aa455c85490b0a 0x23d454888f29573))))))) (q (q (q (q (q (q (w 0x2ad455e854f1572 0x2a6455986170f92 0x54418381490542 0x29a451a8a9d1562) (w 0xb3254eca9d0916 0x1fb2558c2830516 0x29a40a68a35153a 0x89251aca3511f2)) (q (w 0x89c4424a9d83b6 0x2672559c18f032e 0x8140f74ab586f6 0x19fa55cc2cd05a6) (w 0xc35b8abf8f2a 0x72c0e98ac182f6 0x74e24586468397 0xa6a561c79d0eed))) (q (q (w 0x1e1c369864708c2 0x1dd43bb86990d1e 0x265432344618cde 0x17f423384590536) (w 0x23e2230c66f08c2 0x2b1655e84678c2e 0x1dd634c87750bf5 0x2b1e0a682a70fe1)) (q (w 0x1dde3bb879d0e8d 0x210a564c2d50cad 0xdec2c84acb8c2e 0x1a0433f8002959b) (w 0x1a061b38a5c8cff 0x2b3e002800d01ad 0xa9c24589750f3d 0x23e43378ac50cb2)))) (q (q (q (w 0xb3c10181ee92eb 0xb5416f83091136 0x80c1844ad190ae 0x2b4e0f981ef05d2) (w 0x2b561eb848b0a41 0xbc34c83d30e62 0x28c14f80d70da2 0x1fb433782d304b2)) (q (w 0x27c43a34ad78176 0x23d456a85ee95b3 0x1e6432d85ab0b5a 0xa7256ac66f0e62) (w 0x8ac10e4adb854e 0x1a4456a86c915bb 0x2b6c36886d50d32 0x2b4c56b8a3d03a2))) (q (q (w 0x8545688975032e 0x23e426a88f3146a 0x23ac3f68149101e 0x23540a68acf0176) (w 0x29a442b814513fa 0xb40dd81a695a3 0x23d412285ed044e 0x2b5e42b85ab0b5a)) (q (w 0x89c114823903e1 0x1b4456d818f15bf 0x2b5c32d87990d32 0x28f416f89750a9e) (w 0x13543f688f30cde 0x23ac47c8149101e 0x5140a68acf0176 0x2b444408a6910ae))))) (q (q (q (q (w 0x1a643a9859295c3 0x177c47b87670a5a 0x23d413581c707e6 0x91451582cd059e) (w 0x23bc337822b060a 0x1d4c2ca4ae390ae 0x1e6425d869906f6 0x5c572c65b014a)) (q (w 0xc2401681c705aa 0x2b5c5718227044a 0x2b5e42b866f0a9e 0x2b8e34c86d10535) (w 0x191c166878704b2 0x25d4153848b05aa 0x22045708ad7158a 0x2b3c0a887c915a2))) (q (q (w 0x28d433781450176 0x2abc0a687ed11e6 0x29a40a4880f09aa 0x2b1647588f91386) (w 0x1a3c56a86c715b9 0xafc36e86df0d32 0x1da2568c1d1032e 0xfcc2ef865b144e)) (q (w 0x8ac12288f50b5a 0x8140f84ad58cde 0x2b5456bc2250612 0x5443e48ad11102) (w 0x1fb426a88f312ea 0x45c0728857029a 0x203c47c82df0232 0x2b1408c8a3d0292)))) (q (q (q (w 0x270c5348a3511d6 0x2b16567814492eb 0x2a8c5724ad180a6 0x63401681bb13ea) (w 0x7c408c82e7028a 0xc240e3820515a2 0x270c3378227044a 0x2444486885f14d2)) (q (w 0x8a42b489529547 0xf4c1bd8595038e 0x177c2ee83d707a2 0x1a6434787530ed2) (w 0x16b432d87990f36 0x2a8c11582451226 0x27f446c89110cde 0x13f421b84b48ea7))) (q (q (w 0xf541e9838b1512 0x9a413589f5005e 0xb3c166814515a2 0x5441228a2b0232) (w 0xb5416f8309113e 0x5244098917121a 0x2a8e557885f029a 0x2a2456ac02f07a5)) (q (w 0x9a4135843713ea 0xb9c1668145096a 0x53456881f10232 0x185432b4ad190be) (w 0x96434782930f36 0x177c05c8a4b0ed2 0xc141eb8a89113e 0xf4c06280e50232)))))) (q (q (q (q (q (w 0x1c0168031028a 0x270c53481490cde 0x8ac3f889fd11b2 0x90c486885f1456) (w 0x63c28082451226 0x44c35e81448173 0x2b7608b8ac48d7b 0x914515823915a1)) (q (w 0xb40a882270452 0x2b744fa890d028a 0x2b8635e885f029a 0x2b442d680b90451) (w 0x91451582391226 0x27d40a88911121a 0x2b743a984bd0d7a 0x270c4fe88d9029a))) (q (q (w 0x2b5c534850110be 0x1d4c25e8ae10232 0x2b7448b8a351546 0x2364557885f029a) (w 0x29a44fe89750a02 0xa9c23040b99386 0x18cc48a82630c2e 0x28ae30b85fc8ea7)) (q (w 0xb3a3a9c5010ea5 0x279a551c119060a 0x65c10e86c9054e 0x14040628753121e) (w 0x2a8c44f89e783a2 0x14040a687f10456 0x382551c9c314d2 0x1a643508ad1810a)))) (q (q (q (w 0xa9c240829d0da2 0x279c4878ab3018a 0x19223a9c5010ea6 0x15b44f3c29d132a) (w 0x71415384811566 0x18cc0168029121e 0x28c0c6827313ea 0xb4c17482e7028a)) (q (w 0x3143a9889f0232 0x2a8c18481510f9a 0x2b7405c888515a6 0x245c488814d0fe2) (w 0x25d4280885f121a 0x29a44e18a350cde 0xf5434083d08053 0x27d40e2c3930173))) (q (q (w 0x13f2340c0d101a6 0x65c44047538892 0x5d41144975957a 0xc2251acadf02e6) (w 0x6040c182510602 0x2a8e08c84b48603 0x26b256bc1491025 0xff41994adf85aa)) (q (w 0x2b9613182c095c3 0x196234bc6970dcd 0xb7c32c4ae78c2e 0x185c574c66f09aa) (w 0x14040a4880f11f2 0x1b7434c879914d2 0x2bb629585a095d7 0x203a0e9c2a703a5))))) (q (q (q (q (w 0x23e416f8aef8292 0x14041318aeb0576 0x14e2575c1c714d2 0xedc2d083cd0aca) (w 0xb3409c84fd0776 0x12dc22484370156 0x226c1c881190976 0x270c47788b311aa)) (q (w 0x29a428085030052 0x2bc605d81448273 0x17cc0ba8aeb0271 0x89c1228a868273) (w 0xccc1fe83d0950f 0x168410483bb0ba6 0x12ec25b842f0c1a 0x2bae0148391155e))) (q (q (w 0x18e42d58aed0aa9 0x1d1c2908ae90cb6 0x1a6434787310f32 0xcd41eb86dd0dbe) (w 0xb7c1ea83d1057e 0x41c51e880f09aa 0xe4457580e50232 0x23bc47c88d511ee)) (q (w 0x29a428180290cde 0x140409c8abd038e 0x14e42d441399386 0x239449388730722) (w 0x2ba60cb855a8dbb 0x1a6411487451102 0xf543cc83350062 0x203c4ee82df0cb6)))) (q (q (q (w 0x41c08b84bd147a 0x12ec25981190226 0x1694295860d0b56 0x23e446a83910b52) (w 0x153c4e18aaf0dba 0x140c014866f157a 0x1b7609c8a690a02 0x16a429c856507a9)) (q (w 0x23bc42b88d50722 0x4e428085030052 0x29a455786dd0be6 0x5e42a385388273) (w 0x2bb626a86548dbb 0x16a209cc1391385 0x2362579c05300aa 0x7aa57ac39113fa))) (q (q (w 0xf52543c209150e 0x2a1c2d04af78722 0x65c54f4a878b52 0x1d1c20a855b1566) (w 0xafc36f868f02a2 0xe441ea833507a2 0x27f446c80291386 0x262c3d04a9f8272)) (q (w 0x16ac442865b032e 0x2a7c0e385a50452 0x183425984bd076e 0x243c543852b0a72) (w 0xcd40188349069a 0x23641c883d507a2 0x22e4014866f13fa 0x270c48b890d10be)))))))) (q (q (q (q (q (q (q (w 0x27d416f8139113e 0x41c08b889f1026 0x4e448b81190226 0x14e653480e51386) (w 0x23623d0c61708c1 0x2944fe843715d6 0x4e448688b9028a 0x14e425d84b70892)) (q (w 0x183421b4a879386 0x112454380a50b52 0x22e401484bb096e 0x29a40a289c30272) (w 0x4e44e18af50a72 0x140446a40298052 0x270c1c8813991b2 0x259c324453993fa))) (q (q (w 0xfcc11a85e0950f 0x2ace2b78648953f 0x1c1a575c5c10b45 0x185433249a39346) (w 0x63c0e3822895eb 0x2bee018822695f3 0xb2a57ec1e50449 0xb543344aff85da)) (q (w 0xfcc2f04b018c2a 0x292414c4b038ade 0x2c1e2e08664960b 0x17fa584c2a70fd9) (w 0x2bec0f54b0b84c6 0x1af456e8119002e 0x138c0a5808b096e 0x17042e38333082a)))) (q (q (q (w 0x16840ba854b0b92 0xf441b383130b52 0x138c5114b0d87aa 0x1834587c4b31447) (w 0x2c342a385650c6a 0xf541e883670626 0x14e64e185390052 0x14e409cc9fd0271)) (q (w 0x14044fa453994d2 0x18ba4fec02f13ba 0x173c3334b0d88a2 0x2c4e14486689623) (w 0x2bd62fc85ab15e9 0x14164428505104d 0x20d458ac0710f99 0x12f430a8668962f))) (q (q (w 0x1e1c29081d31633 0x12d2290c48b0e62 0x1dbc3ac4b1b8236 0x165c58fc6e3163b) (w 0x245444f81d115ca 0x19ac14786649643 0x82410682249647 0x8141058224964b)) (q (w 0x2ca6592866b164f 0x69a595c1b70449 0x89411481b7005a 0x2cbe0298228965b) (w 0xa3c3174b31946a 0x185417b86689667 0x2cde13182bc966b 0x1b4c59cc79d0ea9))))) (q (q (q (q (w 0x2cf630a86669677 0x2cfe153814d0fd9 0x1b7c34786d30532 0x10bc2594b418582) (w 0x180c3324b4389c6 0xccc27383b90966 0x7445a04b459686 0x2cc44788881032e)) (q (w 0x28f4018834d04c6 0x39408b811913ba 0x23cc53486bd096e 0x23bc5a288f70a72) (w 0xf441ea831306ce 0x2d0601489c30272 0x74415f8b1f0b25 0x23bc5118b40963f))) (q (q (w 0xd9c18989c30052 0x2d0609c83d507a2 0x243c442852d163d 0xd3416a85ab1662) (w 0x28f433486650062 0x45c08c844b002e 0x1af425b843701ca 0x2d1451189150966)) (q (w 0x140442f890d1222 0xf4418983671682 0x29a429c802907aa 0x2c8258fc1391386) (w 0x2c7c1bd85f30a5a 0x2cc444280e5121e 0x51408c85391222 0x9ba590c9c314d2)))) (q (q (q (w 0x2d063348613050a 0x2c8448a8b458c46 0x14dc19981190962 0xc41a68349028a) (w 0xe2c29c802913fa 0x29a435e8017121a 0x270c09c839310be 0xcca590cb1f062a)) (q (w 0x5141b984b1168a 0xe4c35e80170716 0x16521b9c3d3062a 0x199434785ab0eaa) (w 0x282414e86150da6 0x1a043f88481054e 0x7440cb83730176 0xa43378a35110a))) (q (q (w 0x4e41c9837b14d2 0x14dc59089111386 0xc5442f8539121a 0x1404319890f163e) (w 0x11a42ac4373947a 0x1a643688745053a 0x244c4a986450f0e 0x1854311833307fa)) (q (w 0x5142588ac71682 0x19bc1b9818f005a 0x1af400b838b0052 0xf4c4e1839314d2) (w 0x243429b81391642 0x2c7c18a885f0a72 0xdce2808633121e 0x19941fe8b290b9d)))))) (q (q (q (q (q (w 0x184430183331572 0xdcc08c84b5085e 0xc5453485390052 0x270c58f83930716) (w 0x2c841e9890d10be 0x19a21b9c1390a02 0x10dc225846985da 0x184635e8119096a)) (q (w 0x1a4c37182630575 0x22140e885950eb2 0x7c42e785e7044a 0x199416a85ab041e) (w 0xe2c1bd80290cd2 0x217c4e18b1f0726 0xf4c29c8911121a 0x2d1651e81391642))) (q (q (w 0x2b925a3c44b086d 0x16543ac86930dc6 0x7c4112888503a2 0xa42d585cd0bce) (w 0x4e458f839306f6 0x14e4488885f1386 0x15fc31a4ae5947a 0x2d260c682510bda)) (q (w 0x2d225a5c26308c1 0x2434572866b05f2 0x18a45a384b501ca 0x2c841e98611168a) (w 0x2c7c18a885f0d7a 0x245453489c30272 0x2b96280802906e6 0x2b9420a815114d1)))) (q (q (q (w 0xe2c59083d30652 0x270c58f85010272 0x173c0c3862e95cb 0x4e44e18b1f0716) (w 0x19aa5a4c539121a 0xccc1fe8b491666 0x24543088b4515ca 0xa459083d306e6)) (q (w 0x2c7c1c5831514d2 0x140448689c30272 0x63c51a888486e7 0x1fc42408a091516) (w 0x19bc31a86810c0a 0x2ec25583930a72 0x4e40a28ac70c2a 0x270c58f8373095e))) (q (q (w 0x2452308c50114d2 0x2b1c30886331696 0x185451e850114d2 0xa141fe8b108c23) (w 0x27f413783d3030e 0xe4c1c585390146 0x514014890d1446 0x140442f8373095e)) (q (w 0x270c5348b1f062a 0x184a340c6110272 0x2212504c6330a6e 0xaec0f881d1044a) (w 0x244416a830505f2 0xa6c369868f0dbe 0x2b1c51e891504c6 0x1a0450483930176))))) (q (q (q (q (w 0x51429c84ab0c22 0x4e4534885f095e 0x2c7c18a8501121a 0x2a2e4e1802906e6) (w 0x173c2ef8b251281 0x1d9c54586670b56 0xff41ff86991226 0xa6c1e986d107ae)) (q (w 0x245431a8263068e 0x184456386811412 0xe2c29c866f147a 0xa44868a230956) (w 0xdcc25781450176 0x29a458f831510be 0xffe28081391386 0x173c308c3fd07a5))) (q (q (w 0xb3c051820913fa 0xe2c29c8663059a 0x243451181390726 0x51401483150a02) (w 0x270c58f8373095e 0x199a340c3ff14d2 0xffc0148a0985da 0xa2413946818d02)) (q (w 0x198416686050146 0x12bc0a283ff0d02 0xa4280885f06e6 0xdce58f89c314d2) (w 0x14821ffc5e70b9d 0x1fb41eb8b3f15c6 0x5c4fe80d307a6 0x19bc16682590146)))) (q (q (q (w 0x2ec47583930052 0xc5442b8119028a 0x4e44e18a69163e 0x34400b468186e6) (w 0xbb434040d381a6 0x28d44ba46818052 0x2b6c14d818f04c6 0xf4c1eb852090bf)) (q (w 0xa433789fd0a43 0x215c06987ed11d6 0xc544e181390726 0x1a641b98a69163e) (w 0x18540e949fd8da2 0x19bc2ca85ab0cce 0x1d5436886990f0e 0x1482545c6d30d1e))) (q (q (w 0x7444408b2d068e 0x1af45118a8b038e 0xdec014866f13fa 0x23bc29c88f311d6) (w 0x34c3f68681147a 0x270c09c839310ae 0xdcc5348b1f062a 0x872290c6d10d32)) (q (w 0x2af40cb848b15a2 0x22040e882bb04c6 0xc1417c81f1044a 0x1b7c364852105aa) (w 0x1a6434786910d42 0x217c36886d30daa 0x14e447988eb0052 0x1fb405d8681147a))))))) (q (q (q (q (q (q (w 0x4e41c9885701a6 0x1f2458f83151386 0xa9c1b98a6902a2 0xe4c42b80d30fda) (w 0x2c7c18a89c30272 0x19aa069c37314d2 0x165416a85218b56 0x1a463aa86df057e)) (q (w 0xf4c0c683ff1645 0x2ca41128031033a 0x71c0e888811662 0x1a6642b88ef11e6) (w 0x1a860a681d30fd9 0x16ac33286150cde 0x1b8c34987590b2a 0x1e2447582d5057e))) (q (q (w 0x5c34c86910d1e 0xc541c988570226 0x270c25781390716 0x29a4069814501ca) (w 0xdcc4798681147a 0xa458f837b0a72 0x19a430a86a08d27 0x1a4434787890d26)) (q (w 0x44c25780170d32 0x28f4069814501ca 0x23ac47988570d02 0xdec1c5839306e6) (w 0x270c09c8b1f062a 0x29a429c80290cde 0x1de43c687568053 0x4e634b82ba81a7)))) (q (q (q (w 0x17aa1b9c57d0bd5 0x114c33545398b56 0xc5418b84ba8d03 0x1a463ca87128d1f) (w 0x1e5438146938de2 0x1a8606287f08d33 0x14a235ec4db13ed 0x1b5626f86c98802)) (q (w 0x2ae236fc3910975 0x177a381c2d302ea 0x19bc55947138456 0x1d5e0c7829c8eab) (w 0x1d9a3acc5ad0cb5 0xd1c1e94779942a 0x217e016814490af 0x1d224e1c5ad0bbd))) (q (q (w 0x14c11249f78f1a 0x191c4b9870693fb 0x17bc0df858492e7 0x254410e4a698bd6) (w 0x2ace22483329517 0x164255cc25905a5 0x1541e84ad195ea 0x2b960f3822895c7)) (q (w 0xf4a57acb1d0b29 0xfec4ff4b1186d2 0x27fe18983d487f7 0x5a58fc4010799) (w 0x27fa3f0c7e90fc2 0x2afc37849ff862a 0x2b0255fc31f0006 0x18c2590c25b04c2))))) (q (q (q (q (w 0x5a318c661051e 0x102c199417d82fa 0x198617482ce8817 0x2202594c4510cc9) (w 0x203a286c87f0a1a 0xa7a596c8e901ea 0x141c4414a8b9516 0x151c29b4b339102)) (q (w 0x1dc639d87708a6f 0xfec5a2c3910799 0x14d4445833910fe 0x2d2619a888910fa) (w 0x224a5a5c4df0cd1 0x1ab428d4b4d8cd2 0xec425a4b4f8282 0xb1408f4b518976))) (q (q (w 0x3040a04b53814e 0xb7c15f4b558a1e 0x2d663ce86ae96af 0x25e633889790c8d) (w 0x25ec28d4b5b8c2e 0x2d7e52787aa96bb 0x130c5b0c6710946 0x3825b1c4ff0cee)) (q (w 0x2afa01bc0370552 0xe6a154c37d0706 0xdf625a84b300aa 0x2d96144860b0c5d) (w 0xb322e8c3bb0ba1 0x167c1694b678232 0x17b22cfc1190976 0x16b42c84b6984a2)))) (q (q (q (w 0x11bc512851e96d7 0x2dbe07f814096db 0x2dbc5accb590e4d 0x2afa5b8c0ff094e) (w 0xcca5b9c4230832 0x17c2248c491091e 0x101c2054b758ada 0x17ac10685d08817)) (q (w 0xa3c1654b778be2 0x1ab428f4b798512 0x2df6075814096f7 0x15bc24589690c91) (w 0x2dfe26184a692d3 0xf42595cb2b0451 0x27b428d4b8186f6 0x1bb438249ed894a))) (q (q (w 0x2e0e00183890d16 0x1ce25c2c5c70b41 0xfb42ed47718ee2 0x26d414d4b878ae2) (w 0x147c52683c8936b 0x282e5058720949b 0x2d44024b898536 0x2e2e4db8140816b)) (q (w 0x50450dca1b0535 0x223c2e08892971b 0x2e4633c8673171f 0x259638f89650a35) (w 0x176a5bdcb7b0281 0x284c0a04b9387c2 0xf7428f4a13819a 0x147c1f0888e972b)))))) (q (q (q (q (q (w 0x1ea444987310b82 0x19c45ae87a70986 0x2e6625e8b5c972f 0x2e6e3a085330aa9) (w 0x132c16a813b1009 0x1c825cec6550cae 0x11bc3d8c6710f62 0x2e864db8b6e973f)) (q (w 0x2d725d1c7ab0ce1 0xbcc4024ba589aa 0x2e9e26184c51126 0x2e8a5a6c4c3169a) (w 0x19545d4c79b0f3a 0x2eb62618b5c9757 0x1eaa5a6c4bd1699 0xc7a5d7c79b0f3a))) (q (q (w 0x1ccc28d46fb8df6 0x1954399c79b0f3a 0xf845c7479b8986 0x2e3e28d851f0986) (w 0x2e7a5d8c4bd0a35 0x2ece4138b9f819a 0x1d2a5dac52b0b51 0x15bc2aa8671143e)) (q (w 0x8245da474b911e 0x176c1eb8528943f 0x253c3244bb58ece 0x222c447856f0aaa) (w 0x1b464bb86d0929f 0x15524bbc40107a1 0x1cec3d149cd939a 0x174c10485a8976f)))) (q (q (q (w 0x2ee619686230c02 0xd4e43e835307a9 0x2eee2b783e11399 0x196a5dec73b0e41) (w 0x2e5a5d7c671175e 0x2efe53f8b978a12 0x176c1f281610f7d 0x15543a287a90ece)) (q (w 0x2d422b47458ade 0x209a05ac4bd0996 0x2f0e5cf8bc182a6 0xb0c137800d03d5) (w 0x174c2788669050a 0x2f1630985a90412 0x221419c85091785 0xd4c43f8881177e))) (q (q (w 0x209a5e3c88b1106 0x53c5e4c7bf00e6 0x2f3643f8bcb82c2 0x223c5e2852b0e89) (w 0x16ac43e8889108e 0x1a5c3d94745865a 0x2f4633882c1179f 0x1f8a5e9c14f104d)) (q (w 0x2f5e2408bd5979a 0x22045df8885178e 0xd4e441835310fe 0x3345d886ad0281) (w 0x2214282888114fe 0x12cc072882709b6 0x211c1a984bb1406 0x16ac3cd435390fa))))) (q (q (q (q (w 0x141631188930c2a 0x15bc4b6895f0bb5 0x2e72356c88b111e 0x2bcc028870f176e) (w 0x21fc1cc83390792 0x14a41eb86ad0802 0x16ac43e8505110a 0x16641bd888b065a)) (q (w 0x185459988831102 0x224c229845508a2 0x58c3f144558c46 0x29fc24088850d5b) (w 0x115644084550e1f 0x176c1f9815f0f7d 0x223c2b789710ece 0x125c5d688930b82))) (q (q (w 0x1e6e442888b0b56 0x22145998bad1105 0x27c5cc845692bf 0x2e6643e8847002e) (w 0x21fc19c83e11499 0x22041bd8b99072a 0x224c2e0888f0c26 0x222c442879b12be)) (q (w 0x166422a8b331106 0x1bbc36d479b86a6 0x11bc57888268db7 0xe5443f8339173e) (w 0xa9c4da495f95e6 0xb7c4024b99818a 0x115c25e84ef0cb6 0x21e45cc87e3091e)))) (q (q (q (w 0x257c00b89c7013e 0x1ea43c687990e3e 0x211c33887a70f5a 0x184c12c888110fa) (w 0x123c5da495f9116 0x2e643d387e30f52 0x1704447856f0ce2 0x1e6c4af889309e2)) (q (w 0x220444585ab1112 0x184c12c8b3310fa 0x1c3c1a9859908aa 0x280c5d9470f9102) (w 0x2eba3cdc87d108e 0x184c4e3887905be 0x12f42728453100a 0x2f54442495f90fa))) (q (q (w 0x1e6c501ca7f0902 0x1434440895f096a 0x12d405386128f37 0x1e6c44984e30c46) (w 0xe5c43f80170672 0x1664440870f0722 0x16ac43e884706a6 0x25ec28b43539116)) (q (w 0x2732387c3d107ae 0xf441eb83d5066a 0xce45dd479b8ade 0x2214447879b10fe) (w 0x273616f82bc92bf 0x14125cec3d110fd 0x1416599888314fe 0x120406282a71431))))))))) (q (q (q (q (q (q (q (q (w 0x21fc19c8bcd0fc6 0x2ee428288850d92 0x222c44484551666 0x114c22886151102) (w 0x1e64576880488ab 0x1e9c41387a9020e 0x16ac53f8671173e 0x222c44083391126)) (q (w 0x12040628a208a0b 0x2f341eb87e30792 0xce428288850a52 0xdec1c8887f0a1a) (w 0x114c22a84b3096a 0x222c30a84510c46 0x1dc428b44559102 0xf845ce45058bb6))) (q (q (w 0x7ac5a6850507ae 0x15bc29585a90412 0x16ac423888f12be 0x286644280051116) (w 0x130c3878b9710fd 0x29fc50c85c11126 0xd4c44084551666 0x209a50cc883110a)) (q (w 0xf4c19a8b9f02a2 0x223c1eb83f30f7e 0x2d345a088929443 0x2d3642384bd0986) (w 0x223c510856f0a09 0x2d72510c88b0b56 0x29fc50c8599169a 0xd4c22a8007110a)))) (q (q (q (w 0x21fa50ccb331106 0x2f0c19a833907aa 0x286459988811116 0x2e5e19c8bc2969b) (w 0x1e6c43f83390e89 0x211c4478bc50a56 0xcb42d5887d1112 0x1f8c50c84551116)) (q (w 0x1d164408b4d0902 0x1f8c3a289771799 0x28644408b4d0902 0x1e6e0ab87e28e8b) (w 0x1ab25a6c2a10611 0x9644408b9d9732 0x12043564bb19666 0x16645d886129767))) (q (q (w 0x1d1622a8a190e8a 0x22244af8a1f0ba5 0x7aa4afc88b0b56 0x286630785a90592) (w 0xb5416f82cb10f1 0x1cec3d1865a943f 0x287c5d747a38e72 0x171450c86130b36)) (q (w 0x224c402802912be 0x2d0c25e84e509b6 0x16ac42384bb0966 0x11544408005065a) (w 0x176a4afc74506a6 0x268e1f089451346 0x9bc5a081870ba5 0x2f5c50988270232))))) (q (q (q (q (w 0x221426d84b501ca 0x211c447856f1346 0x184c19685ab1112 0x220443f83390a1a) (w 0xf8c0a587be9347 0x1ebc3b7870d0792 0x2e6433888270fc6 0x28664408a7f173e)) (q (w 0xa6c15082510611 0x11bc390873b0db2 0xb140c68827019a 0x2224423826b0232) (w 0x123c3f14a1f84b2 0x9bc1438b9908ae 0x136c25a8bd7143e 0x268c2e28a19110a))) (q (q (w 0x21fc28682590672 0xdec2cc83910c26 0x220422a874512be 0x211c4458353000e) (w 0x1b6c14f43538c66 0xd4e5c8835288ab 0x130c53f83e10a09 0x2e7c5e947458cea)) (q (w 0x22142948bd7092a 0x21fc2b783390e8a 0x220459983d11106 0xecc2d5888b0966) (w 0x223c33a83b90776 0xccc2e388930b86 0x18cc444887d06a6 0x176c3bc846a86a7)))) (q (q (q (w 0x1d1633e83e10672 0x1c6c3d48731171d 0x1de643f833908d6 0x1d1443f867d1441) (w 0x222c27f888f0ade 0x3340a047458b56 0xeec1dc852892bf 0x26964d286709347)) (q (w 0xc7c39f87950de1 0x15541ef861d0a66 0x1e1c3a685db12da 0x1c843d4873b0ece) (w 0xce42b7846b0e36 0x1be439787808de3 0xf9c140831f0c42 0x2e1c2ed86430c92))) (q (q (w 0x15bc33e87670f0e 0x287e2b785548e43 0xf6c38f895d0bb5 0x15bc19c86f108d6) (w 0x1bc6508846c87b7 0x1bd418f495d8e6a 0x28861ca83d08deb 0x21fc2868a0307b5)) (q (w 0x171c1dc83d11126 0x221c422887b0766 0x220444585ab0b12 0x1d121edc88f1722) (w 0x1d162e488930986 0x174c32589710e41 0x221c43d8a7f0e8a 0x2e4444085ab1112)))))) (q (q (q (q (q (w 0x1ab2390c88b111e 0x2ecc32446ad854e 0x1db43b7878f0d5a 0x221429483d70bb6) (w 0x11244418b330e42 0xccc21c842f088e 0x2224447856f07b6 0x105c2d585f310fa)) (q (w 0x2204319888b06a6 0xf5c5c043db9722 0x1ca428b84a30e43 0x1c7c3d4878d0e62) (w 0x53441347298e36 0x31406687e30e8b 0x130c440872908da 0x22044458a7f0ef2))) (q (q (w 0x2f5c5e147299722 0x2214364887f0672 0x11244418b330e52 0x224c199842f088e) (w 0x2e441ed85c10b86 0x105c319888b1102 0xd4e43e888906a6 0xf6e0e3837b0b49)) (q (w 0xccc1fd838d07a1 0x15c43978b9a8e53 0x740018b730d12 0x11ac23783830846) (w 0x1d34383871b128a 0x1ce4398873b0f52 0xf8419c85010a2e 0xf3e19a83ce8707)))) (q (q (q (w 0x145a2b8c0ff094d 0xc7a3b6c46f144a 0x142c33846f98df2 0x16f60ff85bc8ef3) (w 0xaa23c7c7af0ce1 0x15cc01184230832 0x15542ad83c908d6 0x1ea43a687070e36)) (q (w 0x1db439c87310e76 0x1db619c867b0a2e 0x10b4349c693063d 0x2d0612a87be9407) (w 0x12ea395c73b0e55 0x2f3c3384b43823a 0x2e464c8888e971f 0x222a3a5c74b1115))) (q (q (w 0x1b245c8cbb31722 0x1cc44d785169737 0x19c419a87a70f52 0x29a25d8c4c30e96) (w 0x138c3324bb58802 0x168402b8398976f 0x1cd428d4bb98b46 0x2e3c15e4bbb8986)) (q (w 0x15cc1ec8a02977f 0x11ac2aa83c9012a 0x1c7c3a4870d08de 0x1eb43d7878d0ede) (w 0x136c442470d8672 0x220459985011332 0x1ebe27686648edf 0x224c4428a038c46))))) (q (q (q (q (w 0x224a5e1c6730cf6 0x2f1625e84c30cca 0x221c422887b0eda 0x17b4125818c8edb) (w 0x25ec28e4bc796d2 0x2ee4295874a979b 0xce4196887d0932 0x2e7a5e7c88b10fe)) (q (w 0x96415d4bd38672 0x168c30986e7038e 0x1d2c3d9852b0dde 0x201443c82df0ce2) (w 0x2f4c41381070232 0x220c26d84b517ae 0xd4c3d78893179e 0x222c440887f0672))) (q (q (w 0x21fc0398bc08dcf 0x1b9c534840f0f7e 0xa373c3531112 0x1cbc253868901fa) (w 0x16843a080b506f6 0x14cc21181990fc6 0x156423984810a56 0x21ec5cf874b08e2)) (q (w 0x15bc2c48887108a 0x1c9c066888b111e 0x1d2438f87ab0f3a 0x1c7e3bc87ad0f1a) (w 0x129407681591009 0x120422d87e3016a 0x192205ac88108e6 0x1c9c38f80b50d5a)))) (q (q (q (w 0x1eac3d4879d0f0e 0x15bc44087790f4e 0x224c5e0888b111e 0x2d62f983530f5e) (w 0x1c7e3388b5f0949 0x2d2393c4db1331 0x1b9c3938883176a 0x1db205ac3531112)) (q (w 0x2ee41f086e78a56 0x1d2624c887d10fe 0xbc3bcc41507a5 0x221453f8bac8f57) (w 0xb0c0f547ad816a 0x1684309805713aa 0x129a5dac6670b46 0x2d7e07a867116be))) (q (q (w 0xf541bd82ed10f2 0x2ed4295874b066a 0x199427a84bd100a 0x1d243d688930cce) (w 0x222c1a98847111e 0x221453f832d1102 0x1b9c5dc4749816a 0x1b9e24c887d10fe)) (q (w 0x4145e7c2eb0599 0x2f560e0830897a7 0x39443c899705a5 0x11bc5bd8b6f066a) (w 0xa9c3f14997819a 0x2da42b68649029a 0xbe417b8827031a 0x1e4435a871b132e))))))) (q (q (q (q (q (q (w 0x1cc439d86ef0f52 0x183c28b87390e7a 0x199c3328bb5097a 0xf5c37387ad1126) (w 0x2224423874914d2 0xcb4440888b06a6 0x1b9e05a888514fe 0x220438dc3390e95)) (q (w 0x96450c47499116 0x14ac2d0861306f6 0x222c44083390e92 0xe4425e870e8e93) (w 0xd4c3a4887f1332 0x220c05a888514fe 0x12f428b470f8dce 0x1ea41bd87310966))) (q (q (w 0x14ac33887a70e1a 0x10e42f9888710f6 0x10e64408a7f1106 0x10e42d0837b1499) (w 0x222c440833914fe 0x167c5ab88788873 0x1b9435a895f104e 0x1ce439e873b0dde)) (q (w 0x20140e3860f01ca 0x16942d084bb0a2e 0x26641c884bd09ca 0x2edc449843910fe) (w 0x220c3878a6907ae 0x2d44428a7f0dce 0x2d644083531112 0x199221ccb971115)))) (q (q (q (w 0x2f5c21c459f89e2 0x29a235ac87f0873 0x1ca435a46e78816 0x222443e80b51102) (w 0x19945d888928d6b 0xf442d083b70a56 0x2f141c1887f071a 0x1624443884510f6)) (q (w 0x222c447839f1102 0xf4438d887e8707 0x1684259852b076e 0x222c1c18883071e) (w 0x1db444143839102 0x21fc2d084b30a56 0xf5c1fb83af076e 0x221453f838314d2))) (q (q (w 0x222405a83330d6a 0x222c1a985f310fa 0x1dbc39440b59102 0x21f444480290a1a) (w 0x1ad619c83c88707 0x1e343858b9b10fe 0xf5c35686450f16 0x185422884530a52)) (q (w 0x1c36445888f0ade 0x21fc2948bcb0929 0x1ca41d883af0e1f 0x21f4444870d0666) (w 0x18042d0837b1102 0x1c361a98383016a 0x1ab45eb89730791 0xf5c200887f0672))))) (q (q (q (q (w 0x222c444870d14d2 0x16841bd86151102 0xd4c1c180b50c02 0x1c6e19c89448e1b) (w 0x220c3118bbb1125 0x21fc1c683910666 0x1e2c3c6870b0e36 0x185443e888912da)) (q (w 0x135428b470b86f6 0x1ea40838731100a 0xf245cf8707104e 0x21fc1cc8339096a) (w 0x2f1a383c37b10fa 0x1e343c586430ada 0x1c1c1c888831776 0x189c31184531126))) (q (q (w 0x29a41eb83af0666 0x221453f870b111e 0x168c2d080570e1a 0x211c05a86150c02) (w 0x222c1a9887d1112 0x221205ac3831102 0x19ec5e1888f0dce 0x21f444480b50cf2)) (q (w 0x21e205ac63306a6 0x1ec42354383857e 0x1b7618c86dc8dcf 0x69229bc1790a6d) (w 0x153431541a582e6 0x10d618b84348c57 0x14ea317c54d0c5d 0xc4c1a7453b82f2)))) (q (q (q (w 0x9ce0bb8272869f 0x7b20f5c17503d5 0x5d40f841ed82ea 0x7be0ba81ee83e3) (w 0x10da1ccc3150731 0x5cc0d34437862e 0x9d60bb8274834f 0x18b22b1c5490ac5)) (q (w 0x5dc138462d8a9a 0x9be0bb826e84e3 0xe720f9c17503e5 0x152c2e7439d862a) (w 0xe6e18a839a8b9f 0x161a2c1c5490b05 0x152c2e945878a92 0x16162a485848ba7))) (q (q (w 0x2d1a383c17713a5 0x1534586470b862e 0x1c6e2a68b648e1b 0x762318c4530c61) (w 0x19e44b641d982da 0x15ee2a0857a8e73 0xd12310c5450c41 0xc341c443458616)) (q (w 0xe1e18683868713 0x16fa133c16f04cd 0x150c2dd45bf8a86 0x10b6187842c8b77) (w 0x10aa214c30f0851 0x5b40eb442b861e 0x66e0b5819a83af 0xd021a1c30b0685)))))) (q (q (q (q (q (w 0x5c429843418616 0x14be0b8852e8a63 0x2a0a299c1710a65 0x19ec0e94749868e) (w 0xffe2a583fe83a7 0x2dfa3b6c50b16dd 0x19f44df476f89fe 0x1e9e33c897e8f17)) (q (w 0x2b4a3d4ca291461 0xc345c147ad82ea 0x51e4e08146908f 0x2db20e5c16d0395) (w 0xc34154496d8a02 0x25ce27f8bac8553 0x14124bfc30f16e5 0x13fc4f645058cfa))) (q (q (w 0xd461898350932f 0xa4b4c67b12d1 0x1a2c00146898d12 0x1a0e34180028d17) (w 0xa342c6850005 0x1adc0bd40038d0e 0x1ade35c817a8d0f 0xc7a0bdc6bb02f5)) (q (w 0x1bdc18f46b98de6 0x19c63d98670863f 0x1a8a355c79d0d55 0x1cec35246a38f1a) (w 0x1a7e377869e8d4b 0x1cfa353c6ef0d4d 0x1e5437e46bb8f2a 0x1a0e3cb86828ddf)))) (q (q (q (w 0x1a1235cc7970d71 0x1e1437a46858f0a 0xe3b280028de7 0xc7a35bc7650d6d) (w 0x1cbc38b431f8eca 0x1a2639786888deb 0x1b1237bc72f0df1 0x1bb437546c58dda)) (q (w 0x1a2e376868a8dd7 0x5a0b9c173002d 0x5a400b417982f2 0x5d60ba801682d3) (w 0x5a0bbc177002d 0x218c00b417f82fe 0x1be641280168ddb 0x5a37ec867002d))) (q (q (w 0x21bc00b471790e6 0x1cee40180168e5f 0x5a39fc86b002d 0x240c640178f7a) (w 0x3e007818c8013 0x632009c0130319 0xc44298418d909e 0x14be188852e8a63)) (q (w 0x14c2299c3110a65 0x14fc29745318a7e 0x14ce29f85328a5f 0x14ea3b2c3190a6d) (w 0x6ec2b1453b8a8e 0x1c6e225871a8ac7 0x5e2318c54d0c61 0x21340b441798632))))) (q (q (q (q (w 0x1bb645e86ec82d3 0xffa0c6c8bf0319 0x20b437c43ff8772 0x1bf646186fc8df3) (w 0x1cba38bc8cf0e2d 0x202c39d472f9196 0x1cfe463873e8e77 0x276a00bc7c5002d)) (q (w 0x143c4af478585da 0x1e562858b708f1b 0x25ca0a3c67b028d 0x143c5cf47978cee) (w 0x1ece51e89c48f3b 0x29ec251864d0bb5 0x2e8c3c78b91149e 0xdec364888f0ade))) (q (q (w 0x16845dc83d70ce6 0x167c449860d0a52 0x112c4418b331102 0xccc2178449088e) (w 0x105c1a9888910fa 0x1bda3dec88b016a 0x10e2401c47f08ee 0x224c286887f0ce6)) (q (w 0x180c2cf88810e52 0x222443e87bd065a 0x10e631980b506a6 0x21fc35ac3810d69) (w 0x16b42cf88928e53 0x21f42b785db0b56 0x167e21c888d1112 0x1ca23dec9f10579)))) (q (q (q (w 0x17c2412c3d70802 0x2adc10681810b0a 0x218e07a89cc909f 0x1e3c4f088251721) (w 0x222c44188811666 0x219e29488930ce6 0x21ae007800902ed 0x101c2cfc59f111d)) (q (w 0xfd4394486f87ae 0x293c5d1472987ae 0x22fe1c08b6090e7 0x261a461c35f130d) (w 0x7ba4afc5730aea 0x14c090497380a6 0x26942ef49bf859a 0x27160b28bc89383))) (q (q (w 0x11b2367c6890d9d 0xf424e6c647142e 0x1ec423649d38716 0x276e33c888e8f63) (w 0x20942cf49ed880e 0x220421c888d07ae 0x2e722cfcb331106 0x1124229861304b2)) (q (w 0x222419988810a6e 0x285e21c8b3310fa 0x1854228862310cd 0x2e62433c439111a) (w 0x123c30987e304b2 0x219c2cf8529088e 0x25c43c7876713c2 0x22044458537142e)))))))) (q (q (q (q (q (q (q (w 0x2ccc43e88890666 0x105c309459f8872 0xe0415e84a904b2 0x1c2443f8697149e) (w 0x220441284010e22 0x9643de86ae8e13 0x209c3f1861316aa 0x14a40a98163088e)) (q (w 0x21e440280f50e12 0x19a416a82ed05f6 0x224c44784f10c46 0x2ccc2cf86730cf2) (w 0x14dc445888d1106 0x222419988810872 0x256c324459f90fa 0x1f8c5aa84810d62))) (q (q (w 0x1ab40a98163104e 0x222c200888f0ade 0x2d545e047099102 0xa6c36c86950e23) (w 0x1f8c30980c504b2 0x14a4356848f08a2 0xdf444085370e12 0x10bc25a80e50872)) (q (w 0x21f4444833309b6 0x29c137448f8b3e 0x19a430982f705da 0x123c33988930c46) (w 0x167c21784db096a 0x21f429b88890666 0x10c4bf448f8872 0x129c251819907be)))) (q (q (q (w 0x1d9c39585590bb6 0x27e44b889b313ee 0x16b42b783810672 0xf44449888f10fe) (w 0xec427883b714d2 0x222443e84bd0776 0x22044458845110e 0x220c599848f073e)) (q (w 0x1e321cfc439111a 0x201441383df81da 0x14a424a8159029e 0x1e3c4d389e10e52) (w 0x2204445839f0ce2 0x220c599848f065a 0x29a20acc439111a 0x224c447839f8b96))) (q (q (w 0x22244f686730cf2 0x26944374439891e 0xfd4259850d0c06 0x1c3a286c4dd075e) (w 0x56426e850d13a6 0x222c247832d0872 0x17c41068ab682b3 0x83c2e744398bd6)) (q (w 0x14363d7848f8cd2 0x1c622cfc9a50bb5 0x2453347098d16 0x25e2387c00f0026) (w 0x3b45aa4719854e 0x58c0ae87e3100a 0x223c2d68bae8e53 0x120437847af911a))))) (q (q (q (q (w 0xbb433546f18d62 0x20962d689c08f7b 0x219e07284170969 0xaa20acc63302b1) (w 0x142425284a7084e 0x21e623f8abe90df 0x1f8c07680bf1715 0x20140a98163104e)) (q (w 0x26942858bc0934b 0xccc26d888309de 0x11b2277c87d1112 0x120406084a514a2) (w 0x3144e649c18842 0x17e42c58654939b 0xf4a2c5ca270946 0x27b600289e194ba))) (q (q (w 0x16ac3894a17873a 0x28662d585a08e27 0x2e32514c44b0cd1 0x15e44c34a3184c6) (w 0x293610485d2947b 0x2d32541c5a10b52 0x1ca44134ad38456 0x3043784b0d82a6)) (q (w 0x54c41384210e52 0x2692378c1630fc6 0x314236472982ba 0x1ec606087b0934b) (w 0x27124e6c2a71399 0x1bdc3b049c582a6 0x2a3c5b545bb8b76 0x1d8630b852d0e72)))) (q (q (q (w 0x1f8a547c119096d 0x19c44d381630e22 0x11aa388c4b501ca 0x1ec45e0499d933a) (w 0x1c4420b81630fc6 0x13be27788811766 0x220a388c4b107a1 0x1c62277c72909de)) (q (w 0x271443f47b18c2e 0x13bc0a98a5a9667 0x16e42db898689df 0x45c0898a66968f) (w 0x1a2c380834296af 0x123e247866496c3 0x2d9620b837b0965 0x1292541c3911505))) (q (q (w 0x19aa5b5c0ed0996 0xa3c3174b6d851e 0x39412c82cc96df 0x19945b7866a96e3) (w 0x2dce022897e96df 0x16fa5bdc2fb1009 0x2dfe2cb859103f6 0x10aa387c8890e1d)) (q (w 0x2e9c33546938d26 0x2443454b83897a 0xe042ca84a90092 0x13145bd866a971b) (w 0xf0428b4b7b897a 0x293c4ef846b0946 0x27e45d189b31422 0xd1601083448783)))))) (q (q (q (q (q (w 0x15ea5c8c2fb0cd5 0x25e42bdc643036a 0x256c29685f5172f 0x1d443af8b7f13f2) (w 0x22fc20e86b90de6 0x17d65d18b390702 0x22341c0852d0b21 0x17ba5bfc5ab0b82)) (q (w 0xcca5cdc5c104aa 0x17ba27bc4f509ee 0x2d061eb83e31682 0x145a5cec68d0ec5) (w 0x2e7e4d989df1682 0x1c3a594c44f1651 0x2dba126c253049a 0x1bfc1a242539652))) (q (q (w 0x121c28a86b90792 0xf741ec85f4868b 0x6bc32245f58a2e 0x19525d3c5790bc2) (w 0x1e6c4024bad8b5a 0x147428f84c50916 0x1e6e1f089b313be 0x3b45c5801d10dd)) (q (w 0x5540a58805104e 0x221c28e83e30f7e 0x120c24587e3108a 0x26cc4ef872b090e) (w 0x224c2e08b9e82ab 0x19542b6853890df 0x256c43786170c86 0xf5c5d18a2713f2)))) (q (q (q (w 0x14e64d989df0a2e 0x9fc0da85b502f5 0x1bdc32186550cb2 0x17d420e861716b6) (w 0xf6429c888d117e 0x289c0aa851707ba 0x27e45d189df12b6 0x211443d88871366)) (q (w 0xd120aac79b111e 0x17045bf888d0702 0x12fc260887b110e 0xd1623d84c31126) (w 0xd142618b7b1125 0x26cc5d189e31672 0xd163cd888f02aa 0x223229ccb410a3d))) (q (q (w 0x21ec2d585c1171a 0xcdc37d8539108a 0x1084236846b0676 0x1cac4ef8b391102) (w 0x221c4d98ba3177a 0x224c25f84c110f6 0x1e6c44781550986 0xd9c2f54155868a)) (q (w 0xdc42f6433786d6 0x9542f843458bde 0x19fc02184a68a73 0x11bc2ad80230552) (w 0x1bdc51787410a66 0x293c4ef851707b2 0x2e8c4d98a1113ee 0xf0420c842313f2))))) (q (q (q (q (w 0x18cc44582a98672 0x221c2c4835306aa 0x554448884510f6 0x11ba2faca7f1102) (w 0x25fc19dc33b003a 0x145c02483dd07b2 0x2ce44ef84a70b2a 0x2e8c4d98a11149e)) (q (w 0x17d4446838113f2 0xf0442288870b56 0x222a2faca7f1102 0xd545dc82a90a6a) (w 0x21f42c480b5064e 0xefc422887b110e 0xf0420b88910932 0xcec021867e8553))) (q (q (w 0x145c1ee83d9145e 0x284452789df094e 0xe044fc8ba31366 0x10642fa82a9111a) (w 0x221c44083c10846 0x29fc0aa884510f6 0x192414086208553 0x126c4a243c18c86)) (q (w 0x18cc445441988d6 0x106419c84239122 0x27e44d98a1113c6 0x17d60aa84228833) (w 0x16ac2e085951119 0x2e0c16a83828f37 0x25fc022879b0cd6 0x127419d83c907ba)))) (q (q (q (w 0x2ce44f1846b0936 0x2e8c4d986971422 0x17d419c867113f2 0x221c4408419111e) (w 0x224c26084bd108a 0x29fc0aa82a90986 0x17042e5837c82ab 0x1922154c3bf10fa)) (q (w 0xc7c2b98559052e 0x256c4fb887b110e 0x1f8c0608826852f 0x135440281570292) (w 0x12f444182a91126 0x2844235846f082e 0xf22154c33913f2 0x104218fc3a90746))) (q (q (w 0xcb42f585ed049a 0x190c2b68b6f0652 0x19ac3328615051e 0x11c037868a849b) (w 0xf5c20683c90f7e 0xa3e422887b0bd6 0x153c44483d714d1 0x11c00e868a8677)) (q (w 0xa3c19d43838792 0x11bc23580950706 0x2114440833914fe 0x15b42b986fb10f6) (w 0x93444986170c86 0xa5c38a842d0be6 0x10f404a82a9063e 0x256c4f1846b08de))))))) (q (q (q (w 0xce44fc89b31422 0x144c1df887b110e 0x29fc44084bd02aa 0x190c59a870e82ab) (w 0x9542f8856d0afe 0x222c2e687bf097a 0xa3e1eb89f912b6 0x108c30b857b16b5)) (q (w 0x224c26686b90ea2 0xf741ec83e3051e 0x175453f887b110e 0x147c4fc895b02aa) (w 0xa3e4d989df14fe 0x2e5a14bc3b30735 0x1ae43a889f912b6 0x224c2688617172a))) (q (w 0x221c21185f3049a 0x12f428983bf10f6 0x256c0aa85d514fe 0xa3c4d989df13f2) (w 0x553 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(20,1835103),(27,10330573020586223779857),(90,8966176081197418266670),(92,126457730384006),(105,3039595),(156,1950091627960090666),(163,1585386926272946256),(170,4888491556303150578355117356605486),(172,1094498417932353582),(180,80273610948643),(185,873790146729820294),(186,873792345753075846),(187,873796743799586950),(188,124804368777350),(189,14905419600110310195234),(190,873791246241448070),(191,873793445264703622),(198,107214464712872),(205,10847144907794660253702),(210,95668787273862),(211,126455112851590),(226,1035948324711129222),(229,2170465435547780508135207559380998),(233,206715971444761),(235,10994520702001000833034),(236,10994736874783114616842),(245,837765199746654346),(246,1053944579064430763),(247,1053937981860438154),(248,1053944578930204810),(249,1053944579064422538),(294,4192884503293116657917331684366086381308149806),(297,1139543762471190745),(307,11289920815357093109778),(311,102266662445202),(312,133053390684339),(313,133052988022930),(314,133053390676114),(327,4888647550651669799041675632959534),(331,1067481768373346442),(340,4888491556302929203914883600080942),(384,9298244482926741102748),(399,12322848430735546228806),(411,132506990485703),(416,12027664488512367419398),(417,12027736546106405347334),(418,132506990485680),(423,113263121064070),(424,596757225119620152176533700742),(425,8966185102140568354862),(441,1085497268072218825),(446,70730278001252019864174786),(449,67963555842068352477073370509482319890),(451,12175256455500821782538),(452,12175328513094859710474),(460,981897982156300426),(461,1053955576194228362),(462,1053962173263995018),(463,76473450457222095885148360),(480,931043344366755119139971072084),(487,114363102478407),(493,129758143275051),(495,1288079527045750813),(508,8412670175645416308881),(509,8412728724089973891266),(511,1067481768574460076),(517,8892357587952331268290),(532,12470404365078758055954),(533,12470512451469814947858),(534,12470512453668838203410),(538,119860996235410),(539,133055135768722),(540,9298244509318241714380),(554,238047623168022),(560,4280162591290404831282),(563,138546317779030),(564,139104597278907),(583,9335151511563212128460),(584,8412728726838417309849),(620,2028478672963555933725056765018140),(631,8301953677456122576942),(632,9335079445721964413122),(635,9335079443521531822237),(642,279807093712985205293582057552),(646,626471413208890032881827225804),(648,13825720415),(656,139102986403949),(663,194620672491619),(664,194621209362531),(665,194621209395299),(667,128658297348290),(668,132506722107537),(669,133056612294850),(689,15637995687),(696,104575551798932479471476767),(705,131957033582760),(706,128108541313192),(707,131957033337000),(709,4650209049288385189583074884517069763633700946),(719,4722875449008146071632),(733,2271899778577775247328590166507564),(734,2515288693821595292415957181939761),(735,13429788193594314162220),(743,1080994218401956012),(744,9298226494919463903404),(745,1135039063399170220),(776,132505044328646),(784,13724936101522781667380),(789,138554908754132),(790,138554908754100),(791,134706416484532),(792,16443482301),(800,111225898279984445247660080),(816,102815948423322),(824,28992077918),(831,14351864145614343323654),(832,1139545411738575036),(833,14499438098204019736582),(834,14647012050793696149510),(835,14315123789751604543522),(836,14942159955973048975366),(837,15089733908562725388294),(838,15089887040847405711394),(839,14698438810),(840,3187027),(841,2312442308819152052944432278290450),(842,3514655),(843,3547451),(844,3187019),(847,3547409),(848,1008889885857865751),(849,3449113),(850,3514649),(851,3547417),(853,3416349),(854,123706735534126),(857,851277642123919406),(858,826976288808761382545797021775),(859,14794739135668052885538),(860,14499591248083033849922),(861,3187043),(862,68917073748282960456048834),(866,3350827),(868,1085491220020134095),(869,3481903),(870,3547439),(871,11326598117525976858630),(872,2892087),(874,9335137992516986142927),(877,3547447),(878,16242229475),(879,1058466323049865370),(883,4722789869618968805446),(885,3350845),(886,80273610948709),(887,3187015),(888,68008497338226182302916654),(889,14647165200672710262850),(890,3318099),(891,14942313105852063088706),(892,711649014735487006),(893,15052993570294320398402),(894,1035908187906162790),(897,8633918497494601515146),(899,102266997989522),(900,12507189738243388162054),(901,134706416476306),(902,134706416525492),(903,810743601982406702),(904,986404330831208603),(905,13577871088677286715472),(907,1089951383434608754),(908,576524530286788633),(909,16443400371),(911,4722789871818260496410),(912,13892198475),(914,3383643),(915,8670983144970466771151),(916,8301818529879513849902),(917,3514715),(918,1139543212648317130),(919,1080944184179867760),(921,14056995498251604688984),(924,1693417239149863000),(925,702641815480746012),(927,1053922586415644778),(930,95667779649566),(932,8892371093803075444872),(933,594280738511653825414731186222),(937,9298167940976341516444),(938,13872460506818700574776),(939,170435509944342),(940,114852675792884724251983932),(944,37783175123059703584325706),(946,15705358563),(950,1288079525166702614),(951,12765709902292852490266),(952,3023201),(954,1860050425496748082),(955,3039591),(956,72543814250580058836615312),(962,1139513522478481561),(965,12987016787982040104977),(966,157236001497114),(967,28455207006),(970,3394610777814538117142),(971,68725987041368),(973,896345061893104036624434839594),(974,576509136654090271),(976,4612203984617176760370),(977,13023977845517972111420),(979,4280153588489935061062),(980,842274846687830140),(981,594278926340751841986398519431),(982,1053943479552794762),(983,4868357713407782542436868486037550),(984,4722929496051294076953),(985,1008908579702964282),(990,139104060407995),(1008,684627416971264024),(1025,14942313108601580388418),(1042,38690238422652149052342320),(1059,262466865186225991416331452422),(1061,837749804301860922),(1063,623994626325274099665864327368),(1065,927821796849270862),(1067,127007553347785),(1069,981864992377716826),(1071,91819892490375),(1073,11585118278274758623261),(1075,120960976576539),(1077,68915929865480813025755282),(1081,23287824478),(1083,1135006073687965820),(1084,16617155297193130492035750076149219334),(1121,16617155289764583561958767352223170594),(1184,8264925050529462878257),(1185,13429788191944845393964),(1187,8412692695292954902722),(1188,13893189713),(1189,13893189833),(1190,1035907085977903135),(1191,4868347809887468137794179342729262),(1192,2548015),(1193,1035951067181686880),(1194,1035951069798907993),(1195,1080987066072694873),(1196,103366643826715),(1197,3449209),(1198,13023824702788267032598),(1199,2129908054257763068531062230843426),(1200,8264979067335235330075),(1201,1292603469584859192),(1202,12655042948649678766168),(1203,3088737),(1204,34155954870293304623693849),(1205,38689906309194081014251576),(1206,38689205292383034577305622),(1207,8486484160886587252763),(1208,27717009502),(1209,1053937981860438171),(1210,95665162731559),(1211,132506252337354),(1212,576524530286788664),(1213,23690477662),(1214,576514084926324816),(1215,2028466291749516060052333485178886),(1216,3383611),(1217,8855473062466563088465),(1218,8855148803293056737310),(1219,2028448957264014187371642338213922),(1220,3481959),(1221,1914086473058533414),(1222,1035914785378320431),(1223,25301090398),(1224,4722888962555740143704),(1225,1855553423006302264),(1226,3088695),(1227,38689205310399632647012378),(1228,1058466873409683663),(1229,15839617219),(1230,103370795438876117873385554),(1231,8412692695292820635842),(1232,113813212455110),(1233,130307229155533),(1234,12617996333166656897049),(1235,3547423),(1236,129205167055014),(1237,1360143715536330794),(1238,103366643630123),(1239,13893156945),(1240,8855419025868775497821),(1241,28723642462),(1242,576512433108434966),(1243,19261292638),(1244,13960339527),(1245,103370832354882263429341266),(1246,8670739917045080899614),(1247,539798683541831705747122258066),(1248,284754622187009191971888775193),(1249,111225898334040836727767088),(1250,123706735714350),(1251,8965991420966902775942),(1252,123708951281809),(1253,1711436585125765173),(1254,38689906295679983530164249),(1255,37783101309059610951745584),(1256,132502896615594),(1257,120410483581133),(1258,139104596893867),(1259,1139543212648366288),(1260,103914385932346),(1261,131953073332270),(1262,80273610948694),(1263,3514721),(1264,1035942277397676166),(1265,3514703),(1266,3449143),(1267,4722834905613161775126),(1268,10589007612394208985168),(1269,14631026783),(1270,1035942277397676171),(1271,2842939),(1272,3416379),(1273,1134987379708313724),(1274,1008886590141939808),(1275,3449191),(1276,28186771550),(1277,1139531116141191322),(1278,96768768565387),(1279,1695939),(1280,138549069316191),(1281,1139544312227045589),(1282,14765744323),(1283,3383607),(1284,139104597409979),(1285,2810167),(1286,157783676993558),(1287,16980418780),(1288,3449175),(1289,3468384250458057990170),(1290,3383639),(1291,579425459663903088503338655944),(1292,129207784521837),(1293,157783677091862),(1294,86871821705350),(1295,1612350795918622790),(1296,129206576603275),(1297,9335079443522806939842),(1298,2892119),(1299,3416445),(1300,1139531666299707580),(1301,1666400589322010674),(1302,98967590600790),(1303,14315123807345938333762),(1304,34760085567549612589531158),(1305,16980418748),(1306,1053944579131490442),(1307,102816686686381),(1308,139100771729562),(1309,120409073901718),(1310,18777475341083718233678146044734832674),(1311,67706745750898610778406958),(1312,842260551895662682),(1313,102815008735371),(1314,1062978718233223343),(1315,132503769120943),(1316,2580791),(1317,2213875028713502097430),(1318,1135039063399170219),(1319,3416411),(1320,2842967),(1321,12654889823513367691290),(1322,138549069357086),(1323,9335137992517120303182),(1324,123155906568222),(1325,95668115595310),(1326,126457260597382),(1327,15369224287),(1328,990912328639307915),(1329,13087522911),(1330,1612350795918393382),(1331,783706608773414958),(1332,8892393619499203035336),(1333,8633787858466026315806),(1334,8929278060856559296542),(1335,8634085096041432768608),(1336,8265123215508995563547),(1337,126458870636646),(1338,102816149790859),(1339,8892393619499202773160),(1340,16107962497),(1341,3481969),(1342,15680308985534809243696),(1343,95664021905454),(1344,9298167939323382202461),(1345,76171182131347190535807180),(1346,129206173802669),(1347,1589841044186005560),(1348,1080987070167130256),(1349,1844890605994411081750),(1350,3383659),(1351,990912328102273183),(1352,309519165923816336767138267192),(1353,123155973406744),(1354,3449203),(1355,127007553347719),(1356,12416557208),(1357,3039547),(1358,102816149790893),(1359,111225898279992692725637137),(1360,3023211),(1361,990912328639144095),(1362,3383667),(1363,132506721845357),(1364,76171219020309195453202601),(1365,1035947767102824487),(1366,3039601),(1367,1135030266098114719),(1368,102816753819802),(1369,8412710709141372993730),(1370,13892149319),(1371,1135037413930401964),(1372,102815746965555),(1373,15503081558),(1374,7651246166),(1375,2028448957264014187361744988487686),(1376,2028404384168011861222355525255174),(1377,3416435),(1378,87421510418571),(1379,123155973406777),(1380,14020376746725965987948),(1381,1134993975368638494),(1382,1630414672786972770),(1383,10201784459),(1384,7505387898412235848170025041674314),(1385,12616933425),(1386,114363102060679),(1387,123155973406748),(1388,2941243),(1389,170426852646934),(1390,120407194796171),(1391,102814672461867),(1392,72846193301957053192437954),(1393,114363102093451),(1394,129204361674891),(1395,14020102025498757660732),(1396,1612345298024710191),(1397,1139543212648317098),(1398,114852675792886373586575389),(1399,10671013916),(1400,10671570967),(1401,129207784136843),(1402,1914089222441615402),(1403,129207314800838),(1404,11744403495),(1405,109413219557511),(1406,129205167063215),(1407,139100771729578),(1408,139102985822269),(1409,111225898279992142969831441),(1410,173176839880742),(1411,1139544862318485724),(1412,10201251897),(1413,1666395090623021115),(1414,10552551015741641121838),(1415,76472970792326687528386754),(1416,119310971953353),(1417,1139531664621740211),(1418,1008885487811026975),(1419,1008893187614048303),(1420,139100838338653),(1421,990912328639144083),(1422,3481963),(1423,1085491219147604166),(1424,2028404386283890317982686632820742),(1425,139104060407989),(1426,15906234541),(1427,12685009069),(1428,139104060383445),(1429,11745444009),(1430,981870486445580315),(1431,96218408771723),(1432,1053944579131490459),(1433,123708883976238),(1435,1414193508939948058),(1436,3416427),(1437,2974007),(1438,139104060145781),(1439,10671013945),(1441,986403780672577675),(1442,1058466322915647686),(1443,20771479616325677961960456857401491490),(1444,40380067300316465775547497824484122670),(1445,1139544861244612796),(1446,12617908281),(1447,316941969976585270535368425494),(1448,120410617782426),(1449,6973675491067398676618),(1450,1288077324264357913),(1451,8080457618041523453998),(1452,2842911),(1453,4722929496051294076984),(1454,576514084926357592),(1455,38689094629935189449990173),(1456,2068998919981883390543564107759622),(1457,563003285842837578),(1458,120960976576587),(1459,986391685037965471),(1460,132506990739625),(1461,104576695506072249255059485),(1462,1139545411738632373),(1463,1139543762471190740),(1464,103366642786331),(1465,2028466291749516060052334089355270),(1466,132505111232617),(1467,76171219020335037466517712),(1468,134702725243050),(1470,10551960980964509982742),(1472,13960339531),(1473,626468993401625645455355109422),(1474,1139539913509281994),(1475,111225898279994892151955529),(1476,188570002669590),(1477,576512431430516758),(1479,21140340830),(1480,139104060407965),(1481,111225898279994892219064399),(1482,106390194929471083827028041),(1484,576512435188809753),(1485,1139543212648169617),(1486,13466573562360965169186),(1488,4722789871266356781078),(1489,27918336094),(1490,4722929486155689426973),(1491,113652604423937924214161449),(1492,25569525854),(1493,4722929496601989464156),(1494,114852675792886373922201692),(1500,71335294344911141176180930),(1502,3514711),(1503,4722789854223926706202),(1510,576514084926357584),(1511,102816283861146),(1512,4722789853673566847002),(1513,102816283877533),(1514,128105722544297)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577394,get4 s2577394 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577394 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x133444986330499 0x27e44ad828f0552 0x29fc25e8513077e 0x25f20aac1551116) (w 0x554447824d87c2 0x26c214415594fe 0x14ba04dc5fb0bf2 0xe3c2d0428f8e82)) (q (w 0xeb42de42a98b86 0xcee2b785db0bc2 0x10461d683a30b21 0x19620aac15516b9) (w 0x29fc0aa44198e66 0x108e30b8bac82ab 0xb322bdc2890c5d 0xbb416745bd895e))) (q (q (w 0x19a430582cc8beb 0x1cce4ae851a8c17 0x14e23a8c4d50a35 0xa1413945398ada) (w 0xb4c45fc2cf10df 0x250c18e83c0928b 0xa0434687630f06 0x1ce432481ff035e)) (q (w 0x1cd453d895b0bc2 0x15bc28b85050e6e 0x14164f48140863b 0xdbe1b7837513ad) (w 0x1dac3c0895b0781 0x130425f833b0dee 0xb3a18ec56f063a 0x2a421b47378216)))) (q (q (q (w 0xdd421c4763896e 0x5544e288848f07 0x1f8c24087b082ab 0x176a3d8c89302c6) (w 0x15f421c49438b6e 0x105c2fe495d864e 0xe6c25b49c5896a 0x2ee42be86dc93d3)) (q (w 0x147259ac5c113ae 0x8ac5534b4189aa 0x13a4272833296f7 0x16a41dd8a4c89cb) (w 0x1e8c28e44e98b42 0x2b423d1c4d505be 0x12d425b841706f6 0x2b462e185a0949b))) (q (q (w 0x251e22783b7128d 0x12ca2e1c5c30bd5 0x2a1433547638ec6 0xe3c5c24a858b92) (w 0xb3c053827296ff 0x2a542fc4b858596 0xbfc3354b8d93f2 0xcb42774b978b92)) (q (w 0x102c4eb4b9f8652 0xbf417f870e975b 0x13145cb8804975f 0x102c2e14b97897a) (w 0x2ec61eb85ee8b87 0xcca5d9c0bf0281 0x17343334bb5876e 0x2ee61748308976f))))) (q (q (q (q (w 0x1d8a5ddc37b079d 0x2f0654184e9065a 0x1d8a5e1c39107a1 0x1d8a5e2c999088e) (w 0xc6c1a14bc78716 0x24434588470e02 0x128c25280250096 0x7aa18dc46d08d6)) (q (w 0xdec1ea47018412 0x1a641c4484796c6 0x17243334699945e 0x114c225899896c7) (w 0x269623e89a49793 0x2f025e5c32d178d 0xf5c5e64bc18722 0x1dc63b885de97af))) (q (q (w 0x11b423580250685 0xc6e210831a97b3 0x26764cc84171339 0x12da568c38d15a1) (w 0x2f6e1c889990e22 0x146a4cec3911339 0x1ae437f496792ce 0xbe417b870e8d73)) (q (w 0x2f7619484f88e1f 0x2f7e2ba81930aad 0xa6a4a4c3911291 0xbec3344be18bee) (w 0x221453f8b5c97c7 0x2f9e2af83d297cb 0x1b9a5f4c36b07a5 0x46c25d46e7866a)))) (q (q (q (w 0x9c1a04beb8866 0xecc2f54bed8aae 0x2b861fb8ae097df 0x1db24cfc369133d) (w 0xecc4274bf1819a 0x9be142826e909f 0x29a25f7cbef0871 0x15fc5b4484f909e)) (q (w 0xf4c1b5843897e7 0x16841d88ab297eb 0xd4c301860d0cca 0xd4e444887d016a) (w 0x1836153815f0fc5 0x1cc450a87250635 0x1bdc3c0431b8a36 0x2fde23d851e9567))) (q (q (w 0xf525fcc335135d 0x28544ce4bfb869a 0xf5c442851f0e62 0x21fc5f284bd17b6) (w 0x10c425a499d82aa 0x2ff64d7851e97b7 0x394083878d104d 0xf5c4dd8417096a)) (q (w 0x1cc434a8bbd0a3e 0x21fc44089711366 0x220c26a880502aa 0x12f444288930986) (w 0x26ee4428a7f17ca 0x2ff64b8873117f9 0x16842d1839503d5 0xe562e08b971706)))))) (q (q (q (q (q (w 0x11aa5c1c7870c85 0x1cc45de851f17f2 0x55443f89711366 0x22444408421110a) (w 0x172c5b74b979106 0x29fc5cb4b6f865a 0xf5c4be4b97910a 0x2d5c1a68bfc97ff)) (q (w 0x22144db878d104e 0x105c25a80e51102 0x55443f8be5097a 0xf4c43f49b7972e) (w 0x26dc44086e702aa 0x221453f888517fe 0x175c2f5888e8dcf 0x16ac19a85550ada))) (q (q (w 0x147c2c883d707a6 0x27e43988b3913ee 0x223429689711746 0x2214259899906f6) (w 0x55443f8be5097a 0x2244373888b172e 0x29341eb8710936f 0x1cc459c8ac30a3e)) (q (w 0x223429689711746 0x2e5c4ce8880949b 0x12f444289b7149a 0x21fc5cb89bb17ca) (w 0x2244373888b02aa 0xb1c3858668936f 0x16a457980a903d6 0x26641c88a85096e)))) (q (q (q (w 0x2e5c0aa887f097a 0x2f9437386dd1376 0x2a161dc8332949b 0x26c31c8bed0aa9) (w 0x121c51786ef0d22 0x104423d887b110e 0x27e459c8ac313ee 0x2934446852d1746)) (q (w 0x2e5c0aa8499110a 0x110444886e71116 0x275a208cbe5136e 0x2ebc05a858107fa) (w 0x1704583866b0c0e 0x131440284bd072a 0x18344dc894e816b 0xfcc35d87bf0a66))) (q (q (w 0xd5418e8a2f07ae 0x223c31983531116 0x21ec4438589016a 0x192c0aa887f108a) (w 0x13044dd84110be6 0x22145f28883097e 0x196032867e816b 0xe7218ec39f0665)) (q (w 0xf4418e89ed065a 0x1efc306864886a7 0x1e6a1cac78b0ade 0x11bc24d80cf16e6) (w 0xf4c19a833708d6 0xe54447835306aa 0x256c59c851f07ae 0x27e45d18bbd13be))))) (q (q (q (q (w 0x18cc44588811366 0x221c444887d016a 0x26ec0aa887f108a 0x2f9444184c10822) (w 0x2d64428a7f110a 0x12ca1a9c32d0b9d 0xe2e1c589fb0e22 0xe2a1cac6330821)) (q (w 0xb14137439f8772 0xb1625a8613014e 0x299c303c34907a5 0x1c4419984b70726) (w 0x21f4162842f0866 0x55443f839f1112 0x22145ff86650cd2 0x21f429b8be5097a))) (q (q (w 0x22044dd8411133a 0x1d12162c395016a 0x1c6434a87e30f1a 0x180c25a80e51366) (w 0x2d44408be5097a 0x29fc20882c50c2a 0x108423640b5910a 0xe56210846a858b)) (q (w 0x13ba1cfc98f0c91 0x271c16644119622 0x18360ae80b489df 0x21fc5cf83fb1621) (w 0x56443e888902aa 0x22043d880b48c73 0x13ec58885288dcf 0x55443f8b9f07f6)))) (q (q (q (w 0xc9c306887d1112 0x2d4373889102b2 0x1b9c31c889089f7 0x2d243a54639816a) (w 0xc9c3198a830a56 0x1b9c44884fb02b2 0x2d40aa887f173e 0x49406f47119102)) (q (w 0x1ab424080c116aa 0x58c0a987e3104e 0x1ebc33889a70d4e 0x183440288930e22) (w 0x2e7c1fd8529097a 0x18e4440887d1112 0x18360aa887f016a 0x22245cf83fb07a1))) (q (q (w 0x2fa45bb46a790fa 0x56430686a70722 0x14a4373889109f6 0x22245cf83fb0c72) (w 0x2d40aa887f10fa 0x2d4394888289f7 0x14a41c584108c1b 0xfec27d860d09be)) (q (w 0x2d443e8889173e 0x221205ac15510fe 0x55605a8b330cf6 0x199a208c6250cd1) (w 0x1a5c15f44fb8c4a 0x18e636d829c8c1b 0x1a9e19983bb0bd5 0x224a356c67b0169))))))) (q (q (q (q (q (q (w 0x2202373c0b50ce6 0x220c0ac88910de2 0x100458886ad110a 0x55405a8679111e) (w 0x11ba0acc6ad110a 0x293c50884a71776 0x2c3406086af0d62 0x209c07688810902)) (q (w 0x20140b181530fc6 0x220c29484bd09e6 0x22140aa86e702b2 0x10044ed41598d5a) (w 0x22140aa80b502b2 0x2ac21b41598d5a 0x1c2bf89e08d5b 0xc14176811f0be2))) (q (q (w 0x2d2c53084b50e1e 0x54c1998451088e 0x137c200838b02ba 0x1004588888910fa) (w 0x19e44428893111e 0x2d40aa867b0ce6 0x1b54447438b82b2 0x19cc33c88851126)) (q (w 0x5641c581550cf6 0x83433340b5816a 0xfcc3b8878a82ab 0xe2e26a841882b3) (w 0x106630f861d168d 0x1292030c3b500c1 0x18242d346d581ea 0xb405281728b4f)))) (q (q (q (w 0x1bc624587968dcf 0x196a29ac5350b51 0x71c112470f85be 0x15e45a34711857e) (w 0x7a416947198aee 0x3dc07d868a8e53 0x3e407e86888e8b 0x1d2e08c84ba81fb)) (q (w 0x1dc6167828505a5 0x17e23cdc4ed0cd5 0x43c16747af8c2e 0x1efe26289968f63) (w 0xb3a3f1c2470449 0x17a4113480583ca 0x34606881448bd3 0x10d22f4c5610bd1))) (q (q (w 0x69c1144827888e 0x108452948459656 0xc4114487d872a 0x220e122822690ff) (w 0x12ca443c3911789 0xf42444c4b70152 0x91c113488b873a 0x223e2cd8228911b)) (q (w 0x12d2449c5ab1761 0x18d24a7c44f088e 0xe724c7c5370c26 0x26761e983d5075e) (w 0xe624dbc26b0595 0x26ee2d485a30766 0x124e2498329092d 0xb321e0cab30781))))) (q (q (q (q (w 0x15a40d3449784da 0x27860dd81a693b7 0xb2a4f6c19f0445 0x18ba526c2cf014e) (w 0x12d2529c6030896 0x1e0c4274a679446 0x29fe13185fa8f07 0x17e2556caad0bb5)) (q (w 0xa2413947778eee 0x60411d8a769567 0x2cce0518176961b 0x12ec25b84491769) (w 0x2d5612282249693 0x2d5e0ba81730451 0x1682582cb050579 0x1f22380c5a90e02))) (q (q (w 0x13ac4074b7387e6 0xf441b38b4896ef 0xeec27c436787aa 0x17e25cbc6690cce) (w 0x98c2fe45f98a5a 0xa7c0e38ab8973f 0x1ae41a04ab9843a 0xedc20a43418616)) (q (w 0x2ebe56185fc8d73 0xa625d8c6cd0439 0x14fc5604bb584c6 0x92c5dc453f8622) (w 0x2f9603a87cc9777 0x19123a3cb390e8d 0x24ea5f4c95b0c2e 0x112425b4bed87e6)))) (q (q (q (w 0x1e825a1cb43086e 0x112421b47a184c6 0x2ffe0cb890e97fb 0x1842600c43313b9) (w 0x10bc53346118692 0xff45fa4c038666 0x138c5148a6697eb 0x2dd2514c68f0652)) (q (w 0xb6415d4a6787ae 0xda452e4b7584b6 0x16402d8ac0980b 0x3c4057812e80b3) (w 0x2be29685fa80b7 0x3c62d183b30b51 0x1ee2603c0731051 0x1f1a604c07500fe))) (q (q (w 0x3026604882f00e2 0x2032605c0cd08d9 0x303644c882f01d6 0x22a441f80eb1039) (w 0x2e4e33e8b92981f 0x1b0a09cc1390ce1 0x1f620ebc1d70d12 0x2438b46c38486)) (q (w 0x1ef238bc927001e 0x22608c5ab097a 0x21aa609c23d0472 0x88a60ac23d0472) (w 0x634007800902ea 0x305e007800902e6 0x228c00780091095 0x305e0c68c169833)))))) (q (q (q (q (q (w 0x8924cbc421132d 0x4c60c4c1b840a 0x307630286669833 0x1be260bc013182d) (w 0x4c41c8009001e 0x114c31748399072 0x2ada60fc66b0cce 0x30862f685f10772)) (q (w 0x6f4611c1b9044d 0x191e4b38646837b 0x12ea4b3cb27059d 0xa2c1654c258156) (w 0x30a61788b84984f 0x18ba615c4490869 0x275410486818d02 0x259e0ed8966985b))) (q (q (w 0x18b2613c283184d 0xfcc471462d8d02 0x1314410468187c6 0x122c3ee4c2f8986) (w 0x30ce24587ee9863 0x25a261ac40b0be1 0x1314403496987e6 0x17042f64c37913e)) (q (w 0x30ee2b183d29873 0xaba61ec3810791 0x2d441cd4c3f837a 0x464167439b8976) (w 0x310613982cc96a3 0x3102599cb330289 0x13544844c419562 0x1f62621cc2f1022)))) (q (q (q (w 0xb12622c7db0c2e 0xeec2e7496592ca 0x19a433381e5188f 0x312e0ce82269893) (w 0x26ea626c1a30451 0x7942d449bb83ca 0x3146319898e989f 0x14da540cc431501)) (q (w 0x293430981e50c66 0x14de00a84970152 0x19a2629c5ad1079 0xa34623c667188e) (w 0x315e61182ae98ab 0x184c256c4ad1855 0x316e245815898b3 0x89a62ec1a3044d))) (q (q (w 0x8ec41c4c5f805a 0x288c27c4c618482 0x114c27b83b709e2 0x9fc1d488c2876f) (w 0x19542ed81fd035e 0x6be33a85dd0cae 0x1772461c3e10a39 0xbb41844c638ade)) (q (w 0xc84205895c98cb 0x2db4583495d8652 0xedc3354b6d8b82 0x25cc55843b78cce) (w 0x31a61288c6498cf 0x1c8a635c5c10ccd 0xe042534c6d8d9a 0x31c6206833298df))))) (q (q (q (q (w 0x1552639c10f0969 0x16b42cf47778eee 0x7442c9459f8cea 0x31de261883298eb) (w 0x245a4e6c4811399 0x1e3a63cc6730cf6 0x23aa4c5c52d1316 0xdc42c34c7b82a6)) (q (w 0x11ec24087f098fb 0x23ac24587ec98ff 0x320e24587de9903 0x3216194832d0825) (w 0x321e089811702e5 0x235263fcc7f1901 0x2452640c7eb08fa 0xc22644c7fb08fa))) (q (q (w 0x882645c23905f2 0x7741124c8d838e 0x1ffc1f98b4083bb 0x2d060af81570f72) (w 0x323e151825b1369 0x3246128824b1071 0x324e200840f1811 0x89a64ac6331081)) (q (w 0x32660df8c978376 0x252a5fac32717e9 0x20f264dc327073a 0x67c60b4c9d82a6) (w 0x214a64fc5470eca 0x1c120b9c17313fe 0x18541494ca18d8a 0xaf432c80ad04b2)))) (q (q (q (w 0x1aac4f88a27025e 0x1dc34540ad85be 0x18a419942938df6 0x14ee18c853a9947) (w 0x1b9a1ffc20d07fd 0x14403046e7862e 0x17462a585d080c3 0x15c24edc03113b5)) (q (w 0x19d44e145718a16 0x21ae009886a9387 0x1d62573c67315cd 0x143c60547598cea) (w 0xb1628382c49817 0x2daa35ac5090d69 0x5c429f450b8a16 0x230e33e88c28a7f))) (q (q (w 0x27025b5ca0506f9 0xc3c34949c18a0e 0x1a6618686988d27 0x75a5a4c68f1691) (w 0xcc451441d782da 0x264633c89908663 0x2e9a514c67316b5 0x150c5a34b5b8cf2)) (q (w 0x2cd61908b34968f 0x1c620acc67d02b1 0x19dc1c547198a82 0x10662a184188717) (w 0x316a4afc54112bd 0x19f45a04ba78cf6 0x1ece53c87b29683 0x36218dc4ff0635)))))))) (q (q (q (q (q (q (q (w 0x21aa06ac0d5000e 0x19f45c340d9831a 0x269628089a490d7 0x230a1cac5070729) (w 0x9b429b48c38a06 0x108e33c842284db 0x1e8a29bc1891619 0xc9c59a47a38cee)) (q (w 0x141e283887c961b 0xcea43ec14d1681 0x8242e7433b8cf2 0x5440af80d4966b) (w 0x1a1434e80809683 0x159c30786dc8103 0x2e1e54c8bb88d3b 0xe722bdc6050af5))) (q (q (w 0x306262dc055095e 0x1c08f4c199146 0x12f425a4ca5800a 0x32a62968556994f) (w 0xc22655c39106cd 0xf8c3ed4cad9532 0xf8c4064caf91ce 0x8240f84cb18f6e)) (q (w 0xf44112859d00ae 0x32d61938ab69967 0x156265bc1f10449 0x63c1134cb98672) (w 0x32f63a185329977 0x8940c4820914ed 0x15242a585ec997f 0x32d665a85849983)))) (q (q (q (w 0x330e4ce8c9b14b9 0x1ee2662c0570171 0xf94663c83502ca 0x104c2944cc987c2) (w 0x104e194832d0892 0x7aa034c0690d11 0x7ae2d185a100ae 0x332e3e683e511b1)) (q (w 0x174a666c3911295 0x2d5a078c5a301e2 0x304c2e9c00f0026 0x333e11c823d031a) (w 0x334647d82c511d5 0x119c47b4cd3922a 0x33561c0859688cf 0x312a4e8c1db13a1))) (q (q (w 0x10040b34cd7848a 0xef40314cd9880a 0x17c461d8226877b 0xba41738c169877) (w 0x27064e088fa99b7 0x1ef2050c0a10599 0x17043de4cdd89be 0x338664985ee99bf)) (q (w 0x20d2671c5cd0cd5 0x56c3ff4ce582c6 0x17343168bb699cf 0x249c30b892a99d3) (w 0x27cc30b87169257 0x24ac004800f0026 0x17e02f82129257 0x5e2675c2391539))))) (q (q (q (q (w 0x151c004800f0026 0x2ee611c8bb899db 0x33be49e86171275 0x8a257dcafb07a9) (w 0x1540904cf18d3a 0xf42679ca4d059e 0x15bc3224cf58a4e 0x46c61282cc99ef)) (q (w 0x3a4073868a984b 0x33e608784b681cf 0xb1262ac18718a9 0xd4c3174cfb8902) (w 0x25aa1a9cc47183e 0x12bc6794cfd87e6 0x3c410685a299e7 0x340611a87b899ff))) (q (q (w 0x12ea65accb51841 0x105c6534d0386f6 0x341602b83d0994f 0x2ea63398ba915cd) (w 0x27b2683c4010be1 0xce44174d09847a 0x20c423d8b5c9a17 0x20d426a86770052)) (q (w 0xbac3ff82ed1086 0x34260f28d089a1b 0xa9c24080c513cd 0x343e131829a93cf) (w 0x1f82688c2ef0599 0x243f9800f0026 0x240ba4d138fe6 0x65c46f4d158026)))) (q (q (q (w 0x346603a88529a2f 0x17ea68dc0eb1021 0x98c2968c7501a6 0x346e07f8d1a81a7) (w 0x65c63a8b3b0531 0x305a59dc2630a5a 0x63c6464d1d9982 0xb145128518991b)) (q (w 0x17a68fc0c508fa 0x1d4472405f83e6 0x2fc3f64d218fb2 0x19ec5e64d23819a) (w 0x19ec2458b5c9a4b 0x349e01489150ff6 0x1cec4fa84c510b5 0x4c00489f49a53))) (q (q (w 0x19ec4be4d2b801e 0x32de0028cb69a5b 0x34be07a80ff0ffd 0x69a698c0ed100d) (w 0x24346954d33996e 0x4c00486fc9a57 0x2ed248dc91b001e 0x7440cb821d12a2)) (q (w 0x245444f8911121e 0x1c5e009871692a3 0x165269ac0711079 0x1f5269bc5ab06f6) (w 0x1c44194d359a6a 0x2ec65d886709a73 0x210269ccd390f95 0x34f63ec8d3b80e2)))))) (q (q (q (q (q (w 0x226a69fc4050be1 0x258c5d94d41819a 0x350e33a878e92c7 0x2eca6a2c0cd0539) (w 0xf5446c4d4781d6 0x352e0f28b2a9a93 0x8725f2cbe511b1 0x98414f4d4d838e)) (q (w 0x33fc11240918122 0x353e5de8cd299ff 0x2ed25cfc421173d 0x1e1c36d86450aa2) (w 0x275a2a8c9710ce2 0x19a26a8c62b15c2 0x16b463a4d5389d6 0x114622884949aab))) (q (q (w 0xf9633a83e51049 0x28c2351c6a30e69 0x68c2b54a319a46 0x1f2403888309aaf) (w 0x23526adc8811ab3 0x133437b4d5d8722 0x35861f386fa9abf 0x16524a1c3e71285)) (q (w 0x15626b1c225038e 0x13444af4d659372 0x134426686fa92bf 0x2e562438b949acf) (w 0x14c26afc4d11abd 0x8c0cd4d698e82 0xa94151868c8047 0x35b603f88309ad7)))) (q (q (q (w 0x29341e8805513b9 0x35c623386449adf 0x35ce2ee863b0cad 0x29fe47b846714fd) (w 0xf426bacbc311a9 0x194c28e45998b32 0x68c4ee46538bbe 0x35e658e85929aef)) (q (w 0x22226bdc4c30a39 0x5443e44d7d8722 0x36066b586fa9aff 0xbac3ac84d5101d) (w 0x3ec33f4d8385aa 0x361e1c889769b0b 0x23526c4c36711d1 0x16741e84d8b80e6))) (q (q (w 0x16b46bc8d429b1b 0x364620785ee9b1f 0x28b2306c60d0ce1 0x1dba6c9c2410476) (w 0xdec1c888e901fe 0x365e19b83d29b2b 0x17c2553c56d154d 0xe444f54d99881e)) (q (w 0x267c1994d9b8a22 0x27ac07f8bbe933f 0x26726cec83111d2 0x21140028d9f8062) (w 0x163c2534da18452 0x2c0c3e4458f8cb6 0x8ac122824311ea 0x368e1568a2c9607))))) (q (q (q (q (w 0x1fb46918cbb15b5 0x1c44075880f02ae 0x19c434b86db1606 0x203a581c78f14f6) (w 0x348a6d2c0eb02ba 0x36a65c58da782c6 0x23c458188eb1b4a 0x89a581c6730c66)) (q (w 0x2e3c3884dab833e 0x226c5818830971f 0x36be1fa89d29b5b 0x177424681930831) (w 0x1da43aa8645053a 0x15bc33787890da6 0x1b5c1eb8a7c8833 0x63c4ed8adb07a6))) (q (q (w 0x27c415f81c70452 0x8f447a856f0832 0x2154458822b048a 0x292456d44198cde) (w 0x89c0e3818f057e 0x63c111448d844a 0x348c20c848c8f13 0x369447881630fda)) (q (w 0x36b401485110c66 0x2d7220cc89b1062 0x1fb463f81d30ca2 0x27e44ad88eb02ae) (w 0xb7c407815d0ce6 0x5740144a499136 0xb7c4078a4914fb 0x2c0a20cc89b0832)))) (q (q (q (w 0xa2524c89b1492 0xa9c3f68a4902c6 0x1c4220cc8310832 0x1b140ec4a498d2e) (w 0x13441b185b90df6 0x17842ef82bb0882 0x1a5c4be8bcd1386 0x19c41f980fb14f6)) (q (w 0xa44758bbf1a86 0x1b1633a88ed1162 0x2c0e19684dd178d 0x1fb469182a71a1d) (w 0xaf437089e502c6 0x23d43e486c51b4a 0x85411582450486 0x226c47b883104c6))) (q (q (w 0x348c3c4829e8d8b 0x203c15d8157038e 0x19c407586db0d2e 0xa44758677177e) (w 0x12323c4c8f704c6 0x36940b187ed1a46 0x226c41886c50f12 0x29ec4ef86528d8b)) (q (w 0x23ac6a189b307e6 0x1f240ae86750052 0x8ac122824311ea 0x26d2329c2df101e) (w 0xa8401488eb0cee 0x348c329830902ba 0xb5416f880f02ae 0x23dc13188310d8a))))))) (q (q (q (q (q (q (w 0x2f3220cc4191136 0xa447583f309aa 0xa463f8d2c8ca7 0x33f23c4c8eb0d8b) (w 0x35ea5e3c8eb18fe 0x194a67ec67507e6 0x35ee57786538cea 0x90c3e4841902a6)) (q (w 0x17ba6d2c24511ea 0x23d446a8cb39966 0x2f3432983d707c6 0x1f24407867709aa) (w 0x5440a4802911d6 0x106620c8da502a6 0x19fa6d2c3b91785 0xa0c5234dad8196))) (q (q (w 0xbfc5164db1850a 0x15fc61c42fd85fa 0x19ac1a284f69b67 0x2b842f844f78b9a) (w 0x36de31988f09b6b 0x26d26dcc3451445 0x10445164dbb856a 0x131436a42fd85fa)) (q (w 0xe9c05986929b7b 0x4c4097805b0daa 0x23a202dc6ab149e 0x39407f8417096a) (w 0x260455282bd0bfa 0x2b0c07289c4825f 0xaf66ce8ba3177e 0x28b22fec18f0531)))) (q (q (q (w 0x137c4f549818b9a 0x27bc2b849c58052 0x19fc02280470582 0x3fc0a080c70196) (w 0x15c61318bbe808b 0xa9c3c586d11a1d 0x1fb46918c7f11ee 0x8e411e815705fa)) (q (w 0x90c3e4824511ea 0x28ba17ec8eb0052 0x1142538089074e 0x269c34f8725006a) (w 0x2ec39e873101c6 0x3ac26285050a3a 0x1cc6ae85ce806b 0x22647487630766))) (q (q (w 0x121c2418263006a 0x25ac5e388f708e6 0x18943148291051a 0x22c4334866b0c2a) (w 0xa433c885511da 0xd647a88eb07e6 0x114148c2db0d0d 0x1cf439889a7025e)) (q (w 0x23b445884c50a3a 0x23dc044826310aa 0x18543128629054a 0x203c334866b006a) (w 0x9dc33c822b05fa 0x8e411e8a2d05ee 0x1f2447583f30052 0xd612288f50486))))) (q (q (q (q (w 0x1164a586b907a1 0xd4044c4bd1a49 0x1f2401488eb07e6 0xd612288f50486) (w 0x189447b81631461 0x1fb2097c2f70cd2 0x173a17ec2a702c6 0x18a458187631b36)) (q (w 0x27ac5a5866b0c4a 0x203c075812f0a22 0xd417e824502ba 0x8f451682f71062) (w 0x2cb46d4412f8472 0x4bc4e284f309be 0x23d433c8831006a 0x2cfc5e34035848a))) (q (q (w 0x19e43348615029a 0x4be3e4802905ee 0x1f241f980290111 0x28b409788eb11ea) (w 0x23d41218239047a 0x226c01a8153048a 0x19a201ac41911f2 0x308c5164089851a)) (q (w 0x55c1848a990112 0x4be20c88f905f6 0xbdc1d3c0890611 0x3ac33d8b8e8a0b) (w 0x23ac16a869f8052 0x226c01a812f101e 0x1b460de89808d73 0x32c2698065145d)))) (q (q (q (w 0x34942438483018e 0x1f241f98d2d1716 0x23b445882af02be 0x23ac33d802910aa) (w 0x31fc4b1406581d6 0x23d403282ad0fda 0x19a433586150da2 0x203c07585050cf6)) (q (w 0x23e401488eb025e 0xc24150889b0832 0x1e22097c0350d72 0x89c0dd85f107ae) (w 0x141417c8a2d029a 0x30020ddc41911f2 0x27b41118635033a 0xecc2e783970b3a))) (q (q (w 0x12dc25a8a530cca 0x67651680e5165a 0x2af439e8697166d 0x1fb463f89690f16) (w 0x5440a68b3f0f92 0xb540ce88eb0052 0x6ec47a82f905f6 0x4bc41885051136)) (q (w 0x67620c88f9006a 0x674184814d187d 0x23e409788310a0a 0x1232097c0350832) (w 0x348c44d80eb05aa 0x1fb441882fb101e 0xd420c88f902c6 0x19e467b419d825e)))))) (q (q (q (q (q (w 0x23e42828c3e8377 0x6740b183090832 0x4bc0a9812f006a 0x203c34f88ea825f) (w 0x23e444d82d505f6 0x23a20cec0350832 0x269c3b68d4716ee 0x348c63f851b0e7a)) (q (w 0x19ec01484bd0fda 0x2f5c2f7439791d6 0x23d2246c4bd0b9a 0x203c516848d00ca) (w 0xe5c0ab82ab055a 0x23e444d819d0612 0xa409780350832 0x2d7201ac8eb0cf6))) (q (q (w 0xd4418814d18fe 0x12f401488eb0cf6 0x28c402d4035825e 0x2ecc69186af0f2a) (w 0x12f44768831138a 0x2cc215405b8fda 0x1640bd812d0dea 0x23c413081990326)) (q (w 0x18cc36a829b053a 0x23dc3558a4f13ca 0xb5c16d86af0d62 0x1f245d98d231462) (w 0x20c44e2805b0fda 0xbf40a9816302ca 0x203c1aa88e9165a 0xd427984f109be)))) (q (q (q (w 0x23b4458812f097a 0x226c459885511de 0x2f3201ac41911f2 0xbe45164059898a) (w 0x19603f88d480b7 0x1b6c1308091177d 0x15b469f40918ce2 0x4b603887c88167)) (q (w 0x1f22059c2550165 0x95469f412f84aa 0x39407f8d88833b 0xd5645988ef057e) (w 0x272c2ab861d12bd 0x14ac0cb86570cb6 0x16942d488f10b56 0xd540e381c90a6a))) (q (q (w 0x19dc42a88b11b2a 0x26cc395888100ca 0x25c43cc86710d2e 0x19dc01489f913ee) (w 0x1f22032c8f911d6 0x22041aac07102b6 0x23e416f880f006a 0x64414c43979136)) (q (w 0xe5c0324419854a 0x203a032c89b006a 0xafc075835586aa 0x2f421cbc8f303a2) (w 0xd52215c0f704c2 0x2204032839705be 0x19dc3388697006a 0x226c01488f911d6))))) (q (q (q (q (w 0xd5609f829e80cb 0xd540ca81910a7d 0x2f4415d80fb05ba 0x1a5c36d8b750856) (w 0x12f415e43978ce2 0x32c29f42bd9752 0x154414f82a5018e 0x98c33886db032e)) (q (w 0x1a340c88bb48857 0x10ac29787431ad6 0x23b42c482bd05b2 0x73c33886db10aa) (w 0x20c413183970392 0xaf40e888f2857b 0x119c53f8263072e 0x27e454a806511ee))) (q (q (w 0x20c444d80351102 0x23e447586770052 0x1a1c07b8d8480cb 0xd5416e81950322) (w 0x1b6c5e882bb16ea 0x1f2215ec6710d2e 0x220416cc07102ca 0x1964188065006a)) (q (w 0x20c21cbc0c71b59 0x14cc2ab42d985b2 0x203c63f8ba48857 0x19dc0148149029a) (w 0x123647c806511d6 0x156a09cc1d10271 0x14163a180210a66 0x2c843458cbd17bd)))) (q (q (q (w 0x1d446a453584c2 0x1940a9848c8a7f 0x5ec00e868880cb 0x16542758520891b) (w 0x406080804b11d2 0x20c429a822d1afd 0x23b4458813f003a 0x20c2290c04310aa)) (q (w 0x203c0758551829a 0xa9c3f6830905f6 0x148434fc29d0542 0x65c15f821d0456) (w 0xa746b585048a43 0x73c0e48535003a 0x215447688b10a42 0x5144184505832e))) (q (q (w 0x148607280bb027e 0xafc10e822b0d3e 0xa8c246453583a2 0xa6414f81cf0392) (w 0x23b445882bb0832 0x1412246c19710aa 0x27dc29a848d04c6 0x2444f886cd0db6)) (q (w 0x65c5d1867113f2 0x16e17b805a8123 0x36da246c521053d 0x1232282c67b0122) (w 0x186c2fd448d84c6 0x14d63a0817b0a5e 0x3dc0778aef1061 0x12340ca85350d12))))))))) (q (q (q (q (q (q (q (q (w 0xaec20c81cf0392 0x23dc1318b370272 0x27c456186db0a0a 0x22c40488ba30ce2) (w 0x220444d885511da 0x19ec0148065006a 0x35fc418409191d6 0x30e2246c07700ce)) (q (w 0x15b42b788f504a2 0x28b42e084fa8a0b 0x15bc28288f500b6 0x23d41258c3880b7) (w 0x16e2b6856f00b6 0xa74246801d1641 0x141642a88ed1162 0x186e03d80770d11))) (q (q (w 0x1a7e0fe81c90439 0x19243c084830c41 0x12340d986890c8a 0x2d3414e801d0a0a) (w 0x984159821d0456 0x192c42a88b104b6 0x23ac33d85f305aa 0x8760cb869f12b6)) (q (w 0x17cc2c4805b0855 0xace2908bd080b7 0x1d0c02d88f303a2 0x87414c829f1ad6) (w 0x1b3436d89f70d3e 0x23b433d867113f2 0x65c475802910aa 0x220404880651136)))) (q (q (q (w 0x2cfc418405b806a 0x1a1c15981cf072e 0x2ed414f84190546 0x19c436686db0d3e) (w 0x215447688b10cf6 0x16c47b821d84c6 0xd4440889b032e 0x16e04888eb0052)) (q (w 0x24402d821d1579 0xd4440802911d6 0x188c334421d9136 0x3cc080880e8857) (w 0xb6c0ab880e8203 0x1ba407782e485b7 0xb6c34386b70cfe 0x123615382a30fda))) (q (q (w 0xace33d82630565 0x3d407786190851 0x14bc17285fb0bfe 0x1adc37a87430dd2) (w 0x1fb416d85351ad6 0xacc6dd8c8f054e 0x192c42a88ed0b12 0x98c5e88ba31586)) (q (w 0x148468742b38cf6 0x123433d86710db6 0x2f4415988f30202 0x192c42a88ed1162) (w 0x19ec5d18b3905aa 0x36dc10d88f704c6 0x226c10e81950322 0xa403280351102))))) (q (q (q (q (w 0x16e02d809111d6 0x20c2032c5c10bdd 0x54c16c40919a46 0x87630d817a8203) (w 0x2a630980a918b1 0x2202159c0750f91 0x16c01a82d98202 0x16a40298366806b)) (q (w 0x80c10685a480b7 0xb962048c7085b7 0x199a204c1d10575 0x16fa246c28d0516) (w 0x10342f84505973a 0x2ce42cb440d8afa 0xcca290c52d1746 0x2e042ca46198b02))) (q (q (w 0x1ade2108a2a8d3f 0x3082133c6cf04cd 0x78c39b46b983b6 0x1b4623d851a8d9f) (w 0x40e34286a90205 0x2d2342c07311b1 0x8ac0c78219044e 0x5bc04b82668d53)) (q (w 0x33450d878c84cf 0x1bd626186588dd3 0x1f5a39bc33915d1 0x1c43ed478980e2) (w 0x258e03887b692bf 0x2fda4c0ccb117ed 0x1b444c084d5195e 0x1edc039880c8da3)))) (q (q (q (w 0x1f1c1f087d69303 0x3b45a746818d02 0x3f603d80fc8f8f 0x235a4f6c6751225) (w 0x147c26189ef87c6 0x3143ef4a318a36 0x1fc4204a7f9a46 0x6340078d14965b)) (q (w 0x2d3e03887d8969b 0x10ec1d0807b0525 0xd7c25284a7084e 0x2e8c5e68b5d149e) (w 0x1f1a149c0ed098a 0x127423647c7898a 0x26cc5ae8b8b177a 0x340f78a4c893b))) (q (q (w 0x249c38b4b7784e6 0x2e061788ce28e2f 0xa5e02b859d052d 0x2e3e3ed84c30f95) (w 0x1bea5cecc771085 0x1f2a5e3c4d3099e 0x1fc4144bd780e2 0x30345c54bf79132)) (q (w 0x1c43e04c0180fe 0x15142a08642987f 0x31c603987cc98b3 0x129a63bc0cd11d1) (w 0x2e8c5e68a4f0742 0x1c0904c8f8982 0x135440f4cbd800a 0x345614480d899c7)))))) (q (q (q (q (q (w 0x27d269fc3150e01 0x32e26aec10b0212 0x26b42ca4cb9832e 0x361619c855a935b) (w 0x238a6c4c26b0599 0x1cea6cac8e10b5a 0x367600780090026 0x3c00480130e5d)) (q (w 0x248446489869b53 0x83c610486d90da 0x4469f49218bda 0x106c55f49878632) (w 0x34fe0cb8ca88837 0x33b2674c2f919d1 0x311a6d6c2f905ee 0x20fa6dbc18705ee))) (q (q (w 0x19dc49e4d019a02 0x61c12b4dbb8cfa 0x3ac3db4dbf8306 0x1e2441f4dc18f82) (w 0x371612583089b87 0x127623e80c10939 0x216a6e3c0710f69 0x3e009800f0012)) (q (w 0x36a26e4c5c117e5 0x23fc0074da99246 0xf8c24587b4801f 0x372e28d851d1902) (w 0x1ff26e6cb4d15fd 0x122c3f24dcf8916 0x146c2618cae9ba3 0x130c6e74dd38a3e)))) (q (q (q (w 0x1f426e9cdd31b96 0xf844ab4dd580e2 0x146c28e8dd79902 0xb3a4bdc97b0a26) (w 0x11141e04dd9820a 0x26441f683a912b6 0x34b45ae89f90ade 0x11160c38ce88783)) (q (w 0x1b74674c5c103d5 0xcc43564ddb888a 0x43c2758c73059a 0x24246198a308d5b) (w 0x28c66e58dd3171e 0x377645680ff1211 0x1c43e580ff0f81 0xf4c6044ddf8282))) (q (q (w 0x23941f187d89bc3 0xfb424286fa9bc7 0xbe46e24de587ce 0x2c4e17b8b129b8b) (w 0x2d8a0aac155188d 0x15bc1cf4b6385f2 0x30de61b889c9bcf 0x9446f4c57f1841)) (q (w 0x83412b4deb8302 0x37be076889c9bdb 0x1c0254fc56f153d 0x33bc0574df18722) (w 0x2042057c93b126a 0x35626f9cb7d0eda 0x16b45d54df582be 0x37e60ba85a89bef))))) (q (q (q (q (w 0x36726fdc9491501 0x13a43b14d9d902e 0x32c26fec32d071e 0x30c2657ccaf09aa) (w 0x20726ffcdcf09aa 0x2412700c7b707e6 0xec462d4e038eb2 0x84610883bc98b7)) (q (w 0x31521dec32b12b9 0x142461e495d8516 0x315627f8dbc987b 0x2822e1c32f0b85) (w 0x19d44a140a18146 0x140e2818b949287 0x318a576c67715d9 0x13fc67e4b958cf2))) (q (q (w 0x2a7e33c8a9e98c7 0x143253bccc114ed 0x111c209450d89da 0x16ee2a185ba8827) (w 0x1412509c50f1425 0x33041a845058a86 0x25ae33d896a86a3 0x347a67ec54d1aa1)) (q (w 0x5bc5904d1f8a02 0x1f1e27f87c69643 0x1ab24b2c4ff12c9 0x33cc16746ad85e6) (w 0x13de0c484f699e7 0xa4a280c5010da1 0xc8c2e1429389fe 0x140e33d850289ff)))) (q (q (q (w 0x31ba2e1c6770de9 0x188c28645098a12 0x1b4633a88248a1b 0x37f217fc2ff09ed) (w 0x2bc49742a98552 0x112419689e8815f 0x1eda21bc39b086e 0x373227bc7cb098a)) (q (w 0x3d43df46f581b2 0x19a45b78ca28f7f 0x7ba412c18b1446 0x16b448849e98406) (w 0x293c561858a98df 0x328e685883a8b17 0x30fa685c4810f69 0x2f246424d5181d6))) (q (q (w 0x2d2c386862f0a52 0x3045be462f89be 0x206407a89008183 0x226c23d889e990b) (w 0x32d665a8a769b7b 0x1fd440c80c11075 0x1bda060c8f1114a 0x11ec47c43f187e2)) (q (w 0x325c65a4dcd922e 0x244a702cc211bfb 0x9c1a04e079282 0x59460440278aae) (w 0x382603988e28683 0x1952705c3f3171d 0xfc226bc61d09ae 0x204a1f8c17b07d6))))))) (q (q (q (q (q (q (w 0x8e40ee461d9862 0xd060a9834083bb 0x19aa0d7cb47035d 0x11ec6954b4789e2) (w 0x11ec4894e0d945a 0x1a143e64e0f91ea 0x34bc68d88328d0b 0x22640a98c069c23)) (q (w 0x20ec5be8818980f 0x385602b82249c27 0x33fa70bc17501e1 0x13144b24e1983ca) (w 0x38764ff8b569c37 0x387e44c8ba111ad 0x12dc20b84bd0e65 0x13ac25a47338976))) (q (q (w 0x5bc0b885fe9c43 0x2bac1028ce882df 0x36e63318db89c47 0xf4a712c5ab14ed) (w 0xdb40714e2795c2 0x2b841e6436d86d2 0x37e65028df89c53 0x106a4f7c9ef0f95)) (q (w 0x10bc1fd441b884a 0x20f428788f2884b 0xe445a48b449c57 0x116422f87769693) (w 0x117e03a88dc88b3 0x1be23b0c76111ed 0x20ea3bbc9dd0a1e 0x20fa716c8f10a1e)))) (q (q (q (w 0x17e2717c8f50a1e 0x1e9c3c38465154a 0x29b456584590e72 0x1166287856f1082) (w 0x2714530870b091d 0x27ac01485111606 0x4745a14465801a 0x11647154739801a)) (q (w 0xc4c18a83cc88b3 0x164455085da8f4f 0x2ab42fc49c58cde 0x2d2a2fcc66f0b5a) (w 0x94c0c3820f0e1a 0x221c2e7470d89be 0x2c0c26f82530e1a 0x44c5ed42538052))) (q (q (w 0x33d46cd87828e1b 0xa420089d314be 0x15245f7478393d6 0xdd45f7484f909e) (w 0x213e1e88391109e 0x15262a4854b0bd5 0x221e1c98ae3096d 0x8d4680850f0f91)) (q (w 0x143c4144a6d9c5e 0x1854234489b9136 0xa9c0b187de9543 0x143c01487a1154b) (w 0x2ab628788408f43 0x1e0e3bb8a970f05 0x2a5c71684590ec1 0x11cc3bb87831c5e))))) (q (q (q (q (w 0x14445308e2b1402 0x21023b0c4b306f6 0xd444d850f0f42 0x1e0c58d87608f07) (w 0x2c4424a47619402 0x12443b087a1888e 0xa42888b03140a 0x366c5e2476194be)) (q (w 0x2a5c31a4ae38a22 0xb5459b4b118a22 0x1854369866913e2 0x98c15384610536) (w 0x143c53f88410fbe 0x1ddc58d80351136 0x124425a80e51622 0x28145718761110e))) (q (q (w 0x144452f80291606 0x297c50284910f42 0x14a401485111606 0x14b44e247618052) (w 0x32b42e747a18b5a 0x58c17687bd07fe 0x15b46ab8a5a938b 0x19bc4e185db14da)) (q (w 0x2ab2571ce2f0b5a 0x2ab650084670c2e 0x149e01485270ec1 0x9cc5bc828708ad) (w 0x195c0e382d50596 0x1da45468a270b2a 0xf2c3bb8ae30ece 0x29842598b1b06f6)))) (q (q (q (w 0xfec20183d70cde 0x16b429d8a0514be 0x1d842008e2f1c56 0x1dda530c5110052) (w 0xf2e1a683cb0e72 0x26b2588c3930e71 0xb541ea837b0962 0x1da45468a270cae)) (q (w 0xf2c3bb8ae30ece 0xf5c3378a610862 0x281452f83fb0806 0x38bc71585ad0a76) (w 0x2c4401487610802 0x2d942fc44038a22 0x11642b788f70f42 0x1d842008e2f07ae))) (q (q (w 0x2ab450085110052 0x100c3c144319c56 0x28042188e2d0a4e 0xf2c57b4403955a) (w 0x366c44487610f06 0x100c5e086dd0a22 0x144401487610802 0x2a9423043cb9402)) (q (w 0x47c04e84570c2a 0x143c420826314fa 0x94c1fd80351136 0x28141e587610802) (w 0x12d4288802914be 0xf2c23283f5138a 0x144401487610802 0xfec1fa848f0896)))))) (q (q (q (q (q (w 0x28141e587610802 0x94e288802914be 0x98c59b8a9b0bfd 0x143c57988410a56) (w 0x39401a889b023e 0x19a416a813505da 0x2f2444484b7082e 0xfec1298d9b1332)) (q (w 0x14443b08a0514be 0x47e4f580290796 0x94e3ef850f0fd9 0xf2e01482a702c6) (w 0x100e014816514d9 0x358a218c3d10a21 0x100c3c38a5b151a 0x16b44e787550456))) (q (q (w 0x213c1e5837b1c5e 0x47c31984311c5a 0x11cc5008e2b0a22 0x2a4415382528807) (w 0x38bc24886331c5a 0x100c1eb840107ea 0x47c502802908e6 0x28047158a5f0a22)) (q (w 0x27414380b684a7 0x5740b18457131e 0x1dac4ad86450c2a 0x18cc716856f0bb6) (w 0xfec1e5842f096a 0x2814337852907ae 0x38bc2d68a5f023e 0xa428882530d92)))) (q (q (q (w 0x24205bce2b1402 0x4d45a9409194fe 0x188c4a78669131e 0x36bc4cf8633085e) (w 0x283c5028529110e 0x144401480b7023e 0xfd428683fa826b 0x283c28881350802)) (q (w 0x47c5028029016e 0x26642128430816f 0x2dc2888a5f1b36 0x27ac08f8029140a) (w 0x47e0b187f2816f 0x143c3ff4135854e 0x2dc01484e1101e 0x15ac12c85fc84a7))) (q (q (w 0x19143c1856d05a6 0x256c2ca81c70796 0x1e643cf86db151a 0x38bc2d686550f4a) (w 0x38ac1de837b095e 0xd1c5a283cd0a76 0x12f43378635155a 0x144435e84df1402)) (q (w 0x136c26e8a5f0666 0xef65318029016e 0x9641e6c0910535 0xd240e2877687eb) (w 0x137452f83330a22 0x298c01480b709b6 0x1c3c5f5889a838b 0x280425e866f038a))))) (q (q (q (q (w 0x94c05b802909be 0xfd43094403877a 0x256c322861502c6 0x19bc3d2879f0db6) (w 0xf2e1e583bd0052 0x2fd21fac24b1699 0x297c199851109be 0xa405b84db09ba)) (q (w 0x125c44d442594c6 0x100c38782d5095e 0x71421983cb0eb2 0x1d9412984bd0cde) (w 0xef43198e2d0ade 0x38ac2128e2f0b5a 0x2dc01484df1402 0x2dc52f86bd07a6))) (q (q (w 0x2f0c014851114c6 0x144453180b70d7a 0x343a05bc02914be 0x2dc4f541c5932a) (w 0x94e68c8016816f 0xa60148153016d 0x2de196842f16d5 0x385a1dec4810fd5)) (q (w 0x28c0a243cb82fe 0xf2e0bc83ca8807 0xf52212c1e31089 0xa44b84431873a) (w 0x19e4339893c88b3 0x1196439850888c3 0x1f2a239ce031205 0x387c0148ba100e6)))) (q (q (q (w 0x3fc25244918052 0x136e3b68b590052 0xa446c84651221 0xa940c9829c88cb) (w 0xf1e1e38a1e89bb 0x20fa051c0a30e0d 0xa45e644e198a6 0x143663789128a13)) (q (w 0x143e46b83e11209 0xa447d8c3316b9 0xa450681408a23 0x176e123840c8a4f) (w 0x2f722fcc5c10689 0xf8441f45fd864e 0x19e4471466f905e 0x1d5633c89048d7b))) (q (q (w 0x34aa3b0c67b11b1 0x94412587698cf6 0x1dde33c883e8ed7 0x7443c1c67b1221) (w 0x23ea3cfc029016a 0x19e449747a18cf6 0x2034285882e8f4b 0x213e1508bba8a17)) (q (w 0x362439c1970fa5 0x37a2443c26b03b6 0x1b3c277489b8302 0xa45e6883489df) (w 0xb3c44382cc929f 0x174e00485d2910f 0x164a4b8cc990b0d 0x265647388e11b2a)))))))) (q (q (q (q (q (q (q (w 0x271c08481750595 0x245a277c6cf09de 0x55c157499f8a1a 0x27160f18174935b) (w 0xeee1dd83b11489 0x245a4e7c22b1a99 0x27e24f5cdbb13da 0x31745ab49ed8052)) (q (w 0x21b6241886c93f3 0x2e1a4bdc02912f5 0x28061768c4702aa 0x2bfa506c4590e61) (w 0x1c7a4dfc2ed137e 0x2a743c2471f8052 0x29161768a47048a 0x3621fac25107e9))) (q (q (w 0x2bfc112826b047a 0x296e1768a3303ca 0x502323c0290c8d 0xa423541418052) (w 0x147e014851e88d7 0x1e2a28dc0290a35 0xa4253478b8052 0x129601484a4894f)) (q (w 0x1472251c0290945 0xa428c451d8052 0x145e01485168a33 0x11c2237c02908dd) (w 0xa423644718052 0x12a601484a888db 0x2d721e4c0290791 0xa45144a5f8052)))) (q (q (q (w 0x29860148b7c9453 0x2e624dac0291369 0xa44bc4a638052 0x19c6014867092f3) (w 0x26ca536c0291745 0xa43c749b38052 0x273601489cc8f1f 0x2f421c1c0290705)) (q (w 0xa45c54a7d8052 0xc7e014831e94ff 0x2d23d1c0290f45 0xa40ac40b58052) (w 0x2a360148bd882b3 0x25f21c5c0290715 0xa45af497d8052 0x1b5601486d49523))) (q (q (w 0x262a2cfc0290b3d 0xa45c6498b8052 0x25ae014896a9537 0x2e9a4b4c02912d1) (w 0xa44c84aad8052 0x2b8e0148bb29323 0x2eaa43ec02910f9 0xa45d44b438052)) (q (w 0x2d4e0148bbe968b 0xf925aec0291a8d 0xa469643e58052 0x2d960148d2496bf) (w 0x363a5bec0291a85 0xa42c74b878052 0x4e601481388b1f 0xaf2368c0290da1))))) (q (q (q (q (w 0xa402c42bd8052 0x1486014852080b3 0x1aa25c5c0291761 0xa464746a98052) (w 0x1836014860c971b 0x374a5ccc0291b95 0xa424e4ba38052 0x15c60148570893b)) (q (w 0x379a1e0c0290781 0xa46fb4ba78052 0x2eae0148df29753 0x3025d8c0291bbd) (w 0xa43a840c18052 0x28c60148a308ea3 0x30021cfc029073d 0xa45d24bb38052))) (q (q (w 0x162e014858a974b 0x2e82126c0290499 0xa43994ba18052 0xa60148e128e67) (w 0x5025dfc0711121 0x54c4204bc1934e 0x2f3611280b4978b 0x2ef42374bd180ea)) (q (w 0x2e265c4846c97b3 0x89a5edc2450169 0x18e43914bdd9a66 0x2fae03f882c8c73) (w 0x10043e8845f0169 0x33042a48255048a 0x1f465f588ae88bf 0x2fae3578a4f0949)))) (q (q (q (w 0x239c46b84210a15 0x1db4698450b91aa 0x38243eb4c018282 0x31be0ed821298a7) (w 0x122624284890df5 0x1d9c28e83ad0bbd 0x2afa1d6c3e70e62 0x145a1f3c43d0132)) (q (w 0x19ec23d89b313be 0xab41558716887b 0x1ca608a8728957f 0x1832647c4590f31) (w 0x74453e4cf5838e 0x3496245851a9a33 0x1a32696c85709e1 0x2941cd4d3183fa))) (q (q (w 0x7944224d338236 0x268e24a89a29a87 0x2d1a6a3c4210e3d 0xc725a3c5c10bf2) (w 0xcb420384ff0afe 0x18645d64407864e 0x186621084a889ff 0x12a2145c28b0cd1)) (q (w 0xec41cc4b5996b2 0x2eb663684708733 0x69c01589db06f1 0x23402882108057) (w 0x3414445405187a2 0x7c40028cc486f3 0x276e3d38d2c9117 0xf7a636cc271709)))))) (q (q (q (q (q (w 0x2d21efc0ed16b2 0x18e42364b598452 0x15c39c4639818a 0x7ec15f473983de) (w 0x98c5c442018402 0x34b6131829e998b 0x35362e585c116d5 0x13c26abc99b118d)) (q (w 0x14a6294865d06e6 0x137c27885251619 0x4400a80169b1f 0x7b639c81ec802f) (w 0x1c3239cc4210949 0x29fa386c3331446 0x300444e4d9581ca 0x266c1db4bab9756))) (q (q (w 0x142184c018b82 0x366e22c87668863 0x6fc2c14dbb8bc2 0x372e5de89b28b07) (w 0x7626e9c0cd14fd 0x11c20ecc3891942 0x1b6c3384389977a 0x377e64786569943)) (q (w 0x29b2252c4bd0949 0x3b45714baf975e 0x23d422288f89bcf 0x17ba6f4c6790ce6) (w 0x323c3ac4df3880a 0x2bd657a878e991f 0x146a6fbc2eb059d 0x15fc2f84e038986)))) (q (q (q (w 0xb9c1748a2c9c13 0x385e58e878e9c27 0x377e2d686751bbd 0x2ae270fc0ed14fd) (w 0x23e255cc6cd0db6 0x12f426a85ab0f7a 0x1cf43b9851d0bbe 0x1f2411a83f31572)) (q (w 0x51440780bb02a2 0x1dce33e81190292 0x19f428e84c515dd 0x19f45068ab987e6) (w 0xd43b988e91afe 0x387a3b9c881032e 0x56c0af880f0122 0x57c5844aef9062))) (q (q (w 0x31944e785f49613 0x1d446f2851c939f 0x277c4e788f909aa 0x39c36b86d90d96) (w 0x2c24293829d01ca 0x57c40787ed0122 0x20c46ac807b02b6 0x23b401a867d0ee6)) (q (w 0x22040cb88b110aa 0x1dcc16c88ea8ee7 0x307c2d58aac8ee7 0x1fb41158dbf139f) (w 0x53463282ed0f92 0x23c431985d502a2 0xd40a988eb0ee6 0x2c2626188c28ee7))))) (q (q (q (q (w 0x23e40a88d7b0f91 0x356c3b9c1530ee6 0x36dc03f8d749ab7 0x365417682cd0512) (w 0x93c124808b145a 0x23ac33e85d518ca 0x39c6b04d7582ca 0x14241af848500f6)) (q (w 0x23e426a8ba514fe 0x203c57788e91aea 0x56c3f680910cfa 0x356c0b2815f11d6) (w 0x22c442a88ed006a 0x39e3b988311102 0x1472242c0ab04e5 0xd344ee477387e6))) (q (q (w 0x203c33e8e1e95df 0x2440b2815b11d6 0x22026adc13d02be 0x30b4636412d825a) (w 0x22046ad8d589ac3 0x29e428d4d5b827a 0x59425e8c7f11d6 0xfe45e18b350f7a)) (q (w 0x277c2fa833113f6 0x149c46a86d901ca 0x244096807f053a 0x18cc47881971bea) (w 0x22042ea88ef1166 0xd417680e70542 0x27ee6ad88e9027a 0x2bdc31a8c2515dd)))) (q (q (q (w 0x235458881ed0722 0x2a64440803500fe 0x27ec6368d5b11d2 0x2bbe01a82ed01ce) (w 0x2bbc1558d610f51 0xbb432580e713f6 0x15462a889fb806a 0x54447589690f91)) (q (w 0xa8431988f102a6 0x8d46bf4aef8fda 0x2ab42d5848c9623 0x1f240a988eb139e) (w 0x39c57782ed02a2 0x20c458885510fda 0x1546440803513f6 0x2424e7cca10531))) (q (q (w 0x2c4414e87c902be 0x19c45c586db046a 0x19d407382a11102 0x368a11ac55111f2) (w 0x5346fa49fb8556 0x40463f4aad9102 0x2ab407382a11452 0x2204478863311ee)) (q (w 0x22040cb855111f2 0x273a11ac2350203 0x39c15082cb04b2 0xd42a888f90cea) (w 0xc0c11a81c70202 0x131425340e781ce 0x55c5e980908203 0xbb45b34235806a))))))) (q (q (q (q (q (q (w 0x131447c88e90aa3 0x1dcc6bf49cf89aa 0x1f224e7cc7b139e 0x177a329c65302be) (w 0x2ab61f987731822 0x319411582430f92 0x23e457f81db0f0a 0x2440b188eb0ca6)) (q (w 0x96411a880f139e 0x39c01a8299053a 0x1e3c53d89ed13ca 0x1e2a4e7c9b313be) (w 0x90c3e483f30c82 0x19061508c650456 0x8ac1218b731385 0x190447c8d830612))) (q (q (w 0x23aa320c2a111e6 0x1e644e7864105fa 0x26cc22c8a7b13be 0x19e401a80e70f1e) (w 0xb2c359822485fb 0xac452d80f10c1e 0x33ac0f282150baa 0x190601a80e705fa)) (q (w 0x384c0788d090db9 0x1ace67581e505da 0x3c42b3c5671351 0x1b7467581e50baa) (w 0x19040f28ceb01e2 0xd42ea80e705fa 0x4546bb82289387 0x33cc2b385a8939f)))) (q (q (q (w 0x201409b8a4d139e 0xc43bc456783ca 0xe640a982290bfa 0x16a44ee84af19e6) (w 0xeec2b386dd15e6 0x90c4e18b13026e 0xb2c5268225170a 0x79432086b3100a)) (q (w 0xd407385d505fa 0xd44d480e685fb 0x1e4a1ddc2fd031e 0x27ec32280911782) (w 0x2d3411e83090542 0x185431286790ade 0x20c42ea88ef188e 0x76c1dd863311e2))) (q (q (w 0x159e07380350596 0x24440781630ca5 0x23e433a8a7f046a 0x88211ac8310ace) (w 0xb24053826b182a 0x39c47788b3046a 0x39417e818f006a 0x8a45e58b348443)) (q (w 0x12f426287bd11d2 0x1f24039877311aa 0x23ac32988f902be 0x2440ab880f02c6) (w 0x19e422c8a7f0e62 0x39c2ea88310442 0xeec17e818f006a 0x2ae43e4422181ca))))) (q (q (q (q (w 0x277c0a9815111d6 0x46447486791366 0x25f2110c221006a 0x1f241f9814d18fe) (w 0x54c475867d02a2 0x19e404889b4846b 0x8f418482a113f6 0xb3412c88ef110e)) (q (w 0x39c11082cf03b6 0xd4a11ac235006a 0x76c17ecc470512 0x126c25c88e88acf) (w 0x108c51584bd082e 0x23e42d6859506f6 0x1e6458e8a950ace 0x19e422c878f13da))) (q (q (w 0x9640e3823511ee 0x175411082cd059e 0xeec479803501ce 0x167c11b83f081cf) (w 0x23c43e4856f172a 0x119c30f863302ca 0x360c32b84d711d6 0x1e3c22c8a7b0f32)) (q (w 0x203c0d486750b5a 0xbb41758e1311f2 0xeec47980e705aa 0xd4458885511da) (w 0x28b46c98daa81cf 0xbbc5bc86668443 0x8de0f28aea846b 0xe7a1ddc48d183d)))) (q (q (q (w 0x23ac63f897d14ce 0xdf41468a5287e3 0x23a41f884df1696 0x1e3c58e85950702) (w 0x291411b88f311aa 0x22cc11281c70542 0xc241dd85cb0b56 0x341a11bc2ed048a)) (q (w 0xfc41bec4f10afa 0x8dc110828d08d2 0x22cc522844511de 0xbb412283090542) (w 0xd407388f50c6a 0xdf41468468846f 0xc2447788b30442 0x1f246c582ed048a))) (q (q (w 0x18d40a9883102ca 0x23d433d8de911d6 0x88611b803501ce 0x316c113856907a9) (w 0x13b42be8c34846f 0x1794112437d89e2 0x2bf21f8c0e711ea 0x126e0f285a30bce)) (q (w 0x135e073824511e9 0x135c1f8849b0be1 0x23d401a81e50b46 0x135c11243f181ce) (w 0x26742b182268937 0x179e22c89928acf 0x15b47098a470542 0x76c26b889b1842)))))) (q (q (q (q (q (w 0x19cc23383f10936 0x23e407388f5006a 0x2bf465a43f18442 0x3812320c183030e) (w 0x2d5412281e503b6 0x88407388f5006a 0x278c4d9422187e2 0x14ec0f2849a87e3)) (q (w 0x25e2110c0350442 0x2e1401a449b854e 0x1ace1eb897c8ca7 0x3194222878518fd) (w 0x13540ad880e8ef3 0x25f412a877911f2 0xd420788eb0a12 0xacc1eb80e711ea))) (q (q (w 0xace110888111aa 0x1de2207ca8f1ab1 0xbcc60083b707fe 0x130c26288f9101e) (w 0x23ac1fe88ef1166 0x4646ac47798802 0xd417683308f27 0x61c103865290ab)) (q (w 0x203c175813b00c2 0x12d447c844d09aa 0x23a4207879310aa 0x14244be84bd0ef2) (w 0xf5c1108881006a 0x101445988ef15c2 0x23d4159840111d6 0x1d4097406181ce)))) (q (q (q (w 0x39c47a8065025f 0x35c209dc2211102 0xace70983090542 0x70418484671591) (w 0x17c447c856d0566 0x4bc159c5ef0b56 0xd422c87990f0e 0x220409d80e711ea)) (q (w 0x4ee03088d50442 0x2204073812f11e9 0x39c47a82b30442 0x11643cc878700c2) (w 0xaba159c03511aa 0x1e1463681c118ce 0xbb422285f118ca 0xd4159812f081f))) (q (q (w 0x4ec03080e711ea 0x4be110888111aa 0x23d45f7806107a2 0x4ee2c4806101ce) (w 0x20941bc8d6f0be9 0x18d41e98347069a 0x22cc12882ed145a 0x172c01a85f1041a)) (q (w 0x4ec07388f50bd6 0x4ee030812f0b12 0xd344ee8d8d1499 0xb54510863507a6) (w 0x23e43cc84670cae 0x4ec47989d708b2 0x17ac2d5812f006a 0x4ee03080e711ea))))) (q (q (q (w 0xa842b684670bcd 0x4ec2bf8e130612 0xace01a80e711ea 0x17bc15985c1081d) (w 0x88407388f5006a 0x18a450442b380c2 0x191459f8d5886f3 0x119a207c4590f0e)) (q (w 0x95420786151412 0x220401a82b30bca 0x23d409d856d0442 0x26246b242b381ce) (w 0x4ec2b6812f0f1e 0x18415988f1032e 0x25ca030c2211102 0x12346138ab10b82))) (q (q (w 0x23ac11082d8825f 0xc22030c0610cf6 0x4ee17682511846 0x19ec52f8b1912f1) (w 0x4ec16c88eb18fe 0x94418482a1055a 0x23d401a82ed145a 0x18cc53b413b81ce)) (q (w 0x1840c085cd0496 0x12b2110c0e711ea 0x17040f78c5104da 0x3444504846900a6) (w 0x4ec135862515fe 0x23d445982ed0442 0x4ee01a806101ce 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,981883686357368922),(9,1026919682631073939),(11,107212048482320),(17,10847144907794660253719),(19,487301631484064890391735115939970007236679),(20,86446682316374402262327318),(21,70126184012814280738275495),(26,1523798),(27,10330573020586223779857),(34,8855446083207043825808),(40,71636529590043332133920904),(44,576514084724932637),(45,581900735574761486513669161099),(47,321265438430319699119964784956359499186314),(48,1982550),(50,1139543212648169648),(52,122406654118801118360379398),(64,193138595101796551330933850118),(68,1139531664621772981),(72,10604445719),(77,916177787583101432530488442964),(80,103366643605651),(81,102266997989527),(84,9003105606939358675099),(86,69289822828910869462437631637948964890),(87,916151800327122249307646722098),(89,132505043869801),(90,1425454),(91,8966171583096624423118),(92,126457730384006),(96,86446682442476294964969574),(104,87421510426771),(105,35063092006408789804146735),(106,10604445847),(108,1026919683100868776),(115,925782),(120,9298240006267967209642),(126,122407096840666035289055259),(128,12765583798203610013722),(129,1825580289944514897476308764278790),(143,15369773080),(150,95667175997471),(151,76473450263543670596026540),(154,15369773113),(156,4722848401019082522671),(157,2072662),(160,157232243359766),(163,1585386926272946256),(170,9335151511563211866289),(172,4169450602750334599185),(180,80273610948643),(183,203417369329699),(185,752181411381821518),(186,873792345753075846),(187,873796743799586950),(188,124804368777350),(189,14905419600110310195234),(190,873791246241448070),(191,873793445264703622),(198,107214464712872),(205,10847144907794660253702),(206,132506722099345),(210,95668787273862),(211,126455112851590),(215,2329668603827925542803029412029136331589442111276283396130),(221,1693417239149862968),(222,12416573609),(226,1697920285397155862),(229,2170465435547780508135207559380998),(233,206715971444761),(235,163425616307353245215308726278),(236,262466865186225998015146319882),(238,15772016813),(245,8707921672960638042284),(246,8929278094396429271211),(247,1053937981860438154),(248,1053944578930204810),(249,1053944579064422538),(256,1414190210337841178),(264,130302598029450),(270,2028404384168122559704495900844050),(282,1139540460647653546),(283,70730683838627189448106139),(294,576522881220673615),(297,7600716163088030679087),(307,282270278373146871828672757766),(310,9003105586046356021395),(311,103916332540050),(312,133053390684339),(313,133052988022930),(314,133053390676114),(325,1139544860908789941),(327,222108463186019),(328,960671695881713977011655163933),(329,21269980657280401574366061467044929565),(331,130305953980587),(340,9298249013467222335693),(350,21270183481367067735304609252541480991),(354,12618090910408166268950),(365,129206173704365),(370,8892357580805304238225),(382,76473487395749536770449580),(383,9335137975471669878941),(384,9298244482926741102748),(397,1427404240209083502869363181046295735891935266),(398,626470506145563411690359947458),(399,1504253408134668358),(408,1139531116543705242),(411,132506990485703),(413,500916249433730844048614312445708524388418),(416,15101181999),(417,12027736546106405347334),(418,132506990485680),(423,113263121064070),(424,72846340956976084891861126),(425,76473487395749536770457772),(426,1396143374825938971),(435,8412701699742960730266),(438,7416487435122425118868),(439,1139543212648243401),(441,1085497268072218825),(444,1139540462392533173),(446,626470506182456906985476997296),(449,8296332496021207130562548075782162),(451,12175256455500821782538),(452,1932092074401251350),(453,4612208489316382900253),(458,12618090910408166268998),(459,14351864145615215845386),(460,995415378242396298),(461,8634062630277010899082),(462,1053962173263995018),(463,70375724220472),(467,1139531664621740208),(470,15200693639617891115056),(475,76473265980763713637466300),(477,1139543762470928569),(478,927825092095434830),(480,2596455472855711875676756696039490),(483,13208377720165357969483),(484,1504246261309063238),(485,76171182131329593450250374),(486,1396202756104454194),(487,114363102478407),(493,129758143275051),(495,3357699279667662675997),(498,4612194984014454849553),(499,16617236416925606785221221818539524102),(504,2744448),(506,1085492866602901675),(508,8412670175645416308881),(509,8412728724089973891266),(511,130307833077937),(513,98416962257043),(515,626470506330030859574079668393),(516,11585037196439035723823),(517,8892357587952331268290),(518,1085494517279621265),(520,1139544311153000629),(521,8855450582408893153424),(524,170427658133545),(525,19109680895795185690677187267669344262),(529,14020088509202183315548),(530,1035930730377601158),(532,12470404365078758055954),(533,1139544311153205436),(534,12470512453668838203410),(536,8634058125027982229639),(538,119860996235410),(539,73148646149313139567640714),(540,9298244509318241714380),(542,53332488675408),(546,139104463233197),(552,134704738664600),(554,238047623168022),(556,3383424),(559,16175112417),(560,16913399937),(562,579423645832091459789945266202),(564,139104597278907),(565,1540279456911474758),(566,1540279456911474710),(567,1540279456911376406),(568,1540278906820018198),(569,940906974040123966614305194044),(578,133055068405939),(580,123314123386405014953541657),(582,139104060121269),(583,9335151511563212128460),(584,539804123670973337397513936918),(585,15034163352),(587,1094478076094660755),(589,70376529526809),(590,4722803382067117940761),(593,1558296054712647754),(594,1558366973212639258),(595,1558296054712582170),(596,1558295504352788506),(619,11879702614),(620,2028478672963555933725056765018140),(621,3394610782212584628246),(622,170431214854166),(624,8855491084563197567006),(626,8412710713539151020189),(628,9298240006267967611082),(631,73449401725068867697614982),(632,9335079445721964413122),(635,8043483056850581823504),(637,1139544312226742453),(639,5132046387855612801634709605466281),(640,871585957584304634250622935127),(641,193520556695625),(642,307042983687456028022492430370),(643,34760011924706101771681818),(644,70375254491216),(645,856730677555827116400691798094),(646,8855491120847081283680),(647,8855419053355559501905),(648,8265123213312120291418),(651,12987084341976316444752),(652,1585320401323098192),(653,1585337444088905816),(654,1585337444088905808),(655,1585337444088873040),(656,4722884455657577725994),(659,252222471934263318),(660,5132056293189426508081241330942146),(663,194620672491619),(664,194621209362531),(665,194621209395299),(666,67133518563449852033142546417290903586),(667,1085497268004839597),(668,132505110978665),(669,16242262243),(671,113255469408273),(676,16175112400),(680,1139531114798792863),(689,15637995687),(691,70730757612092685404201098),(696,576523978249035802),(701,16443408563),(705,131957033582769),(706,128108541313192),(707,131957033337000),(709,8458081755156015649691427482067026),(711,63145347830456800377835441619514777626),(716,1067482319538487503),(719,563012083009781840),(723,74055672631994578025996458),(733,277331515939597768003812868140),(734,8154447280511064170674),(735,13429788193594314162220),(737,14020088509750865256508),(743,1080994218401956012),(744,1135037413930541228),(745,8412589094907057373352),(749,1085494517279613073),(755,70376529657912),(756,1085495618804785327),(762,139100771664026),(764,1139543212648112304),(766,1008927827197239452),(771,114363102470279),(773,76473524199153047258488986),(774,576493741612023834),(776,132505044328583),(780,12765664862997775466522),(781,14942159963120948469778),(782,1008892088639234076),(784,13724936101522781667380),(789,138554908754132),(790,1103514965451964596),(791,5132048865247106901334425022660752),(792,16443482301),(796,3247018815224197464089),(800,76171219002295896790925487),(803,4722888953758908874808),(816,102815948423322),(823,8855364983771751915550),(824,3539072),(831,14351864145614343323654),(832,1080977169931051089),(833,14499438098204019736582),(834,1008919575893114911),(835,14315123789751604543522),(836,14942159955973048975366),(837,15089733908562725388294),(838,15089887040847405711394),(839,14698438810),(840,3187027),(841,282280555275775397087943393298),(842,3514655),(843,3547451),(844,262473514573395310948597170186),(846,15235178663),(847,13356379571894910541866),(848,1008889885857865751),(849,2892057),(850,3514649),(851,596757225045801650684908077250),(852,401447),(853,3416349),(854,1139543761330069661),(857,114907555831896),(858,100949254004974105169363023),(859,13651153627726515724338),(860,623994626214584604382704558251),(861,3187043),(862,131955220815950),(865,1089968428347703312),(866,123155503652944),(868,1085491220020134095),(869,3481903),(870,3547439),(871,846779546028187787),(872,563012083009585200),(874,12765561280206010277917),(877,3547447),(878,16242229475),(879,1058466323049865370),(883,116009685147786),(884,391843957262508058),(885,3350845),(886,80273610948709),(887,3187015),(888,68725987041305),(889,14647165200672710262850),(890,9335079424828491792552),(891,14942313105852063088706),(892,711649014735487006),(893,15052993570294320398402),(894,1035908187906162790),(896,8670987639222433071242),(897,8633918497494601515146),(899,102266997989522),(900,12507189738243388162054),(901,134706416476306),(902,626466576730713201534865498259),(903,114852675792881974466011165),(904,11585348008035310067738),(905,13577871088677286715472),(907,1089970077414260850),(908,309519165997612314212440637474),(909,16443400371),(911,576511335945879578),(912,13892198475),(914,3383643),(915,8670983144970466771151),(916,1058448728715944075),(917,3514715),(918,1139543212648317130),(919,1080944184179867760),(921,542278793643060787966204633110),(923,13208332681419566997551),(924,12765664863547799822362),(925,702641815480746012),(927,1053922586415644778),(930,123615100291544634567647238),(931,2974055),(932,8892371093803075444872),(933,986403780672577695),(936,12987084357369814777885),(937,9298167940976341516444),(938,131956026122330),(939,170435509944342),(940,14020088508102268911676),(944,123159127793742),(945,1089992070801293514),(946,15705358563),(948,1008905284121591937),(949,1085490667579646081),(950,1288079525166702614),(951,12765709902292852490266),(952,102816485294234),(953,12987084350772745043985),(954,1860050425496748082),(955,131951999590430),(961,128657893892202),(962,1139513522478481561),(964,1080943082922696735),(965,1585329197751664657),(966,157236001497114),(967,3473536),(969,8080516162636917424175),(970,3394610777814538117142),(971,68725987041368),(973,1139540463198052540),(974,576509136654090271),(975,8634085128478770290731),(976,123159933100122),(977,4612172460518827057181),(978,131956831428710),(979,13960339651),(980,842274846687830140),(981,594278926340751841986398519431),(982,1053943479552794762),(983,1666400589322141778),(984,986391685037899933),(985,1080987068354134074),(990,139104060407995),(991,38689205305894383349358621),(995,38689205305894379926560790),(1000,113262785183791),(1008,684627416971264024),(1009,132502896590993),(1025,14942313108601580388418),(1026,1058449279075868826),(1042,626470808782806145974608036021),(1043,119861331779730),(1052,810742502202261534),(1058,126455582638214),(1059,7637843827967960768594),(1061,837749804301860922),(1063,132503701921849),(1065,927821796849270862),(1067,127007553347785),(1069,981864992377716826),(1071,91819892490375),(1073,11585118278274758623261),(1075,120960976576539),(1077,13577312604388663763017),(1078,4868055632764935815341953088061480),(1079,133053592002706),(1081,1035907082286850064),(1083,1135006073687965820),(1084,16617155297193130492035750076149219334),(1086,12987196947361572855838),(1087,109413152407687),(1089,16174669990),(1091,73450656103665879947215002),(1092,120960977551507),(1093,8634112168222302503083),(1094,132502896558225),(1095,1067482319538217126),(1097,132502963200081),(1119,8929066403223441719442),(1121,1585329197751697487),(1165,1035926881885814886),(1168,9298244509318241558704),(1173,9298248983227028275317),(1184,8264925050529462878257),(1185,13577366650333038387277),(1186,1089973925570625682),(1187,1026942225639678146),(1188,129207314800721),(1189,13893189833),(1190,1035907085977903135),(1191,8264852984137922510878),(1192,4908922549543589407472398033616943),(1193,1035951067181686880),(1194,1035951069798907993),(1195,1080987066072694873),(1196,103366643826715),(1197,3449209),(1198,1139542662825058485),(1199,1134986279256449055),(1200,8264979067335235330075),(1201,702640709861367836),(1202,316947410253454002462005059606),(1203,102816082665626),(1204,4169428084750050074641),(1205,522470888995160120),(1206,38689205292383034577305622),(1207,8486484160886587252763),(1208,131957033337007),(1209,1053937981860438171),(1210,95665162731559),(1211,132506252337354),(1212,70376529526840),(1213,8855364980475297538140),(1214,70375254458448),(1215,2028466291749516060052333485178886),(1216,927827294809219100),(1217,8855473062466563088465),(1218,8855148803293056737310),(1219,129205704016046),(1220,3481959),(1221,4722884455657577693222),(1222,1035914785378320431),(1223,9003065076740997529778),(1224,63779258556504),(1226,896344759624742151614636867626),(1227,316947410253454002462005059610),(1228,1058466873409683663),(1229,15839617219),(1230,1053962173465280650),(1231,9298240005718076661856),(1232,113813212455110),(1233,8744770117416477327512),(1234,1540284404713799705),(1235,3547423),(1236,129205167055014),(1237,1360143715536330794),(1238,101716906541213),(1239,13893156945),(1240,8855419025868775497821),(1241,3506304),(1242,70372502683670),(1243,1094478076094881962),(1244,13960339527),(1245,71032730812578761746538634),(1246,8670739917045080899614),(1247,76472601713312430122303634),(1248,4543799527835262103925777867423769),(1250,7158178969948368552070),(1251,8965991420966902775942),(1252,123708951281809),(1253,1711436585125765173),(1254,576524529816977433),(1256,132503701938349),(1257,120410483581133),(1258,139104596893867),(1259,1139543212648366288),(1260,103914385932346),(1261,76473081513331774044373199),(1262,80273610948694),(1263,3514721),(1264,128108541042822),(1265,3514703),(1266,3449143),(1267,576517932746850329),(1268,1053939631262097546),(1269,138554573062273),(1270,3440768),(1271,8043708236831950323793),(1272,3416379),(1273,1134987379708313724),(1274,1008886590141939808),(1275,3449191),(1276,8523269557150291214474),(1277,101716369547350),(1278,96768768565387),(1279,1695939),(1280,9335151511563211858072),(1281,1139544312227045589),(1282,14765744323),(1283,3383607),(1284,139104597409979),(1285,2810167),(1286,2891904),(1287,16980418780),(1288,3449175),(1289,396364600662286362),(1290,3383639),(1291,579425459663903088503338655944),(1292,129207784521837),(1293,157783677091862),(1294,86871821705350),(1295,1612350795918622790),(1297,9335079443522806939842),(1298,2892119),(1299,3416445),(1300,68727194976312),(1301,1666400589322010674),(1302,98967590600790),(1303,14315123807345938333762),(1304,871585958027251676400141205601),(1305,16980418748),(1306,1053944579131490442),(1307,102816686686381),(1308,139100771729562),(1309,120409073901718),(1310,18777475341083718233678146044734832674),(1311,67706745750898610778406958),(1312,842260551895662682),(1313,102815008735371),(1315,132503769120943),(1316,15975673097578183352346),(1317,2213875028713502097430),(1318,103366643761299),(1319,3416411),(1320,2842967),(1321,16443400372),(1322,138549069357086),(1323,9335137992517120303182),(1324,123155906568222),(1326,126457260597382),(1327,70375254491224),(1328,1288061931101593622),(1329,70374583058457),(1330,1612350795918393382),(1331,132502963167313),(1332,8892393619499203035336),(1333,8633787858466026315806),(1334,3408000),(1335,8634085096041432768608),(1336,8265123215508995563547),(1337,126458870636646),(1338,102816149790859),(1339,1085497268004847784),(1340,16107962497),(1341,3481969),(1342,576493191252230170),(1343,70370824765462),(1344,1135030266030686301),(1345,76171182131347190535807180),(1346,8744783628215627874498),(1347,1589841044186005560),(1348,1080987070167130256),(1349,1844890605994411081750),(1350,846849518089030855946956030024),(1352,4722780864068108902429),(1353,123155973406744),(1354,3449203),(1355,127007553347719),(1356,12416557208),(1357,576524531696156754),(1358,102816149790893),(1359,13577312601639481630737),(1360,139102986395765),(1361,990912328639144095),(1362,123705661792286),(1363,132502963200105),(1364,76171219020309195453202601),(1365,1035947767102824487),(1366,7464798320402929373157861349523473),(1367,1135030266098114719),(1368,102816753819802),(1369,134706416214162),(1370,13892149319),(1371,1135037413930401964),(1373,15503081558),(1374,7651246166),(1375,1089972826193207410),(1376,2028404384168011861222355525255174),(1377,3416435),(1378,87421510418571),(1379,123155973406777),(1381,1134993975368638494),(1382,1630414672786972770),(1383,10201784459),(1384,1085496717980852429),(1385,12616933425),(1386,114363102060679),(1387,123155973406748),(1388,2941243),(1389,170426852646934),(1390,120407194796171),(1391,102814672461867),(1392,8892357580805304344770),(1393,157232243359769),(1394,129204361674891),(1395,1711436585595797564),(1396,1612345298024710191),(1397,1139543212648317098),(1398,14020088509751603503133),(1400,10671570967),(1401,129207784136843),(1402,576520133112578090),(1403,129207314800838),(1404,11744403495),(1405,932356185352691847),(1406,129205167063215),(1407,139100771729578),(1408,139102985822269),(1409,1089994819580321997),(1410,2213875032012842385434),(1411,1139544862318485724),(1412,12987070839973862924367),(1413,1666395090623021115),(1414,626470808782878213465190285513),(1415,76472970792326687528386754),(1417,139102986346675),(1418,1008885487811026975),(1419,1008893187614048303),(1420,139100838338653),(1421,990912328639144083),(1422,3481963),(1423,1085491219147604166),(1424,247607957310045204831870730246),(1425,139104060407989),(1426,15906234541),(1427,12685009069),(1428,139104060383445),(1429,11745444009),(1430,1089957978893312047),(1431,96218408771723),(1432,1053944579131490459),(1433,7158142932354115649670),(1434,1080994218401956011),(1435,1414193508939948058),(1436,3416427),(1437,34760602292582298973306927),(1438,139104060145781),(1440,1237137),(1441,576529479565672540),(1442,68727195009084),(1443,626470506330030859573341421744),(1444,71032804604059206840533146),(1445,1139544861244612796),(1446,1026919682631098536),(1447,1089950282311655455),(1448,986391685037899935),(1449,576493741612089370),(1450,16174669994),(1451,873794544776331398),(1452,11409866798),(1453,13873608931871713525801),(1454,1288061931101593625),(1455,6510280784),(1456,2068998919981883390543564107759622),(1457,139104597401773),(1458,6510313552),(1459,986391685037965471),(1460,132506990739625),(1461,8634067138824709456076),(1462,1139543212648267957),(1463,1139543762806735053),(1464,103366642786331),(1466,1414199006430928938),(1467,599233708111389552671066538156),(1468,134702725243050),(1469,132506721296433),(1470,28455182449),(1471,1139539913509396685),(1472,1139543211641364653),(1473,1855553423006302296),(1474,1089974476467503274),(1475,563012083009732650),(1476,3247018815224197562390),(1477,576487143736950822),(1478,576514084724908058),(1479,9298140877039728304144),(1480,139104060407965),(1481,13577312604388730871887),(1482,1657386792527913008),(1483,76473561110659443088392348),(1484,106393072869272052497653852),(1485,1139543212648169617),(1486,9298140884736309698590),(1487,13651113095329869389883),(1488,576510784042164246),(1489,871585957584286619852113453147),(1490,576529478290440221),(1491,576522881623326776),(1492,4722929496602325114972),(1493,10552519497145680912406),(1494,1364638521352568854),(1495,576524531696025650),(1496,86446239720610822038478870),(1497,510087517066062512721049673750),(1498,1396179110363332646),(1499,1139544862318100653),(1500,102816686661805),(1501,132503702012077),(1502,3514711),(1503,1089966774985941009),(1505,129207314809039),(1506,133056007389214),(1507,123314123386407213708361757),(1508,1103511116020621519),(1509,1089992070801252557),(1510,11812552750),(1511,102816283861146),(1512,96768432398353),(1514,128105722544297),(1515,981863889644150815),(1516,1932092624492609558),(1517,16174686254),(1518,70730646787496012573671592),(1519,196819494387753),(1520,11437508310083813441558),(1521,139104597278877),(1522,1008919575893114927),(1523,128108608487631),(1524,15532735039542940991544),(1525,1292583676697788442),(1526,8929305058264664907793),(1528,1288079527045980191),(1529,132506990731433),(1530,1135039612953682121),(1531,927843788423381039),(1532,13892198471),(1533,127007486197895),(1534,133055739748498),(1535,1035951066040360999),(1536,76473450479740094089068732),(1537,626471110534645705914879328410),(1538,126458401448070),(1539,1013423178338746385),(1540,113260302041135),(1541,1540279456911474719),(1542,7600896314770914394139),(1543,8855274911783164182555),(1545,1026919682966675591),(1547,8412526042313250930856),(1548,837768498281513018),(1549,103915661418669),(1550,1139544312226742451),(1551,1139543762470928564),(1552,9298244509318241452204),(1554,986399381686542483),(1555,102816753819818),(1556,9335142475223274987690),(1557,121510666330258),(1558,9335142475773030801579),(1559,1134992874514653275),(1560,702645111263797276),(1561,981868288160776281),(1562,72846340947976033335263408),(1563,8265123232005697019962),(1564,1139543212648366256),(1565,1085481873298555055),(1566,12322906976431257542726),(1567,837748699420811295),(1568,8929070911222122234002),(1569,1135026963334570077),(1570,1135040156668960784),(1571,9335151511563211866284),(1572,626471413208682846405227020459),(1573,96768768680071),(1574,127005338452103),(1575,1058470170803527855),(1576,9003105611336667119794),(1577,1080977169931173919),(1578,12765583798204147130397),(1579,833264898922635416),(1580,206716776783960),(1581,128657693171867),(1582,127005405601927),(1583,96768768532615),(1584,8892141388779454971934),(1585,12987070839973862924305),(1586,139100771778736),(1588,1139543209426747561),(1589,1139544862318485692),(1590,1089974476467544234),(1591,71333560175304735186067596),(1592,1008885487811289119),(1593,990912328639144093),(1594,13355929156955920621615),(1595,119852807479319),(1596,16913268865),(1598,131957033410728),(1599,15033630809),(1600,927825092632322126),(1601,711652310518538270),(1602,8486484144393913065499),(1603,8080547694432385982598),(1604,8929233021562488823895),(1605,139100570378413),(1606,96768767647783),(1607,4722929494952654897212),(1608,1085466478122352670),(1609,1085491219281461295),(1610,127004197142558),(1611,128104917229737),(1612,15637799081),(1613,1053962173465305226),(1614,128657960812574),(1615,70730536080009972552138919),(1617,8486430102296889712670),(1618,837756402579759239),(1619,120406858768467),(1620,13208386729564038815782),(1621,8670996655768946098330),(1622,103365905588376),(1623,76169927396920719559073873),(1624,7600761199081552486428),(1625,8892267506062434107567),(1626,76171219020333934464827560),(1627,8633913992795529773191),(1628,13208337187767973437487),(1629,11812593703),(1630,981871590655615111),(1631,8892366568211067805864),(1632,16175112368),(1633,8634112174271025463430),(1634,34759864332735813171740694),(1635,86867861291024),(1636,711630868967972894),(1637,8265069165717538734161),(1638,129207314800841),(1639,125356406612143),(1640,103371422700243763445039126),(1641,103372086810108639601950742),(1642,13355924648408021327914),(1643,132502896582791),(1644,8892272009660182266008),(1645,8412566580757278351528),(1646,1139540463198101691),(1647,1139543212648267963),(1648,8892393616746933895215),(1649,8928926761944420720733),(1650,86871687036958),(1651,86871149625372),(1652,76473450479738993033724076),(1653,12550791341),(1654,124806650757288),(1655,1135040163111411824),(1656,124806583673002),(1657,66800641758581733673123996),(1658,770185909051547674),(1659,13872528067961144795192),(1660,990912328102273181),(1661,12618090910408098652182),(1662,606663768154312136763654136002),(1663,9298240006267967234218),(1664,8855148803289835233310),(1665,120410617364555),(1666,114363102224523),(1667,1085495068646301872),(1669,684626314170916880),(1670,1008910232930467870),(1671,1396179110363332630),(1672,1139513522210095258),(1673,810742502202212376),(1674,1103507265045233832),(1675,1035941169227751463),(1676,4722848400468722704410),(1677,981870484633411611),(1678,8892141388229699272872),(1679,34760196396652087762092057),(1680,1089984369185931311),(1681,10200801303),(1682,1585337444088905753),(1683,1089994265327452252),(1684,67707889381477186628796509),(1685,1008905284121591904),(1686,1396179110363185174),(1687,711654509138894875),(1688,123616354679158742884614178),(1689,70730241049204429214081162),(1690,1053929183887835183),(1691,1630433370859986986),(1692,981871589849776175),(1693,1089957978893049873),(1694,1089957980906864687),(1695,13208386729564038815791),(1696,102258473951255),(1697,1058472368820052102),(1698,1396163716999069727),(1699,4722884447410435317786),(1700,1008917380493738062),(1701,129205167055017),(1702,76473450488742895968469198),(1703,129666223386726824151810070),(1704,6862837339606898417691),(1705,1139544860841705629),(1706,109412398870107956040917039),(1707,15839289450),(1708,86871082975279),(1710,8264983604474263158880),(1711,122408351372412926619615298),(1712,76473487161536517422612653),(1713,13356235439114648641610),(1714,13208805619304965660710),(1715,123315045737123898500644930),(1716,222109000056931),(1717,1842027227001487394),(1718,86867190603823),(1721,7708226811946787223634977770381360),(1724,1914089222441812010),(1726,1058466873409659027),(1728,247613398103517356857225478178),(1730,13208332681419566997542),(1731,1085496717913841871),(1732,1094478076094881946),(1735,5132048865549338369752181948137666),(1736,1085497267669303441),(1738,85220741341206),(1739,1085497266528706761),(1740,1085495068646047889),(1741,3022976),(1742,810742502202245148),(1743,8634058125025498710151),(1744,8634112174271025766570),(1746,1067482319001608397),(1747,15099748375),(1748,1080962878159519856),(1749,127005405601961),(1750,139103456174248),(1751,123709756661965),(1752,132503299317935),(1753,9335137998015349260457),(1754,72846340947968886174138544),(1755,1139544862251368629),(1756,626470506071744914045481230512),(1757,576522881690370096),(1758,123157785288762),(1759,1080963428250927248),(1760,6862891436128740794384),(1761,1080950781652107311),(1762,139104395657389),(1763,684626311351885848),(1764,1139543212648358057),(1765,2809984),(1766,138553498501209),(1767,1134990677303369817),(1768,837753100084912186),(1769,70374582902810),(1770,125903745441823),(1771,72543814246047864993816657),(1772,846779545692659869),(1773,76473487400253688972263598),(1774,9298140900131283918875),(1775,563013732679901244),(1776,936857584748593199),(1777,8929151952371149709393),(1779,1288079523287638041),(1781,1135039612953878697),(1782,8855504605810728960144),(1783,8043618117555973234715),(1784,71032730817082911062605962),(1785,1085497266461343889),(1787,102815746990234),(1788,581900130890490747562029564038),(1789,76170997614356407949959249),(1790,623994626214589131621831925932),(1791,9297861658260877844569),(1792,8855139796093801996316),(1793,12987084357369814802520),(1795,8855446057364291846193),(1796,1085494517749383337),(1797,76170370064718250629636177),(1798,1008905284121591897),(1799,131956428636249),(1800,981871590654828571),(1801,103916399558742),(1802,111612242813067),(1803,2973824),(1804,9298240006267967332527),(1805,316947410253449497213042663446),(1806,932341339932147846),(1807,576510782163099670),(1808,1139531116342124698),(1809,76473450479738993235148974),(1810,1085493965846020205),(1811,8892357580805170053314),(1812,72846193301955953345216706)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577394 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb2a110c38115e9 0x1d42159c2cd12e6 0x54c16cc8eb18fe 0x57c16c440f829a) (w 0x1cc42078d5902ca 0x19cc175880f08b2 0xb6601a813b11f2 0xb6405a8c991c25)) (q (w 0x2a1c3a842d9806a 0x5244758c7f101e 0x4b2207c153029a 0x23d44fd815f13a2) (w 0x25d2096c03501ce 0x18cc320444d8be6 0x2ac40728527089a 0x20c40968091055e))) (q (q (w 0x18418482a1081e 0x23d409d88f90ce6 0xb642b6803501ce 0x2e2a096c2d917aa) (w 0x71c55e840f832e 0x1136516826b0596 0x19cc03085f30496 0x39c47a813b11f2)) (q (w 0x6fc11582d9006a 0x23d40968bdb025a 0x384c226412d81ce 0x1842f982510496) (w 0x23d409d88f90ce6 0x2204115803501ce 0x130c28442d989ae 0x58c0a98090889b)))) (q (q (q (w 0x19cc33886db053e 0x9640cb813b11f2 0xa84175830888cf 0x1b6c26a8299101e) (w 0x65c1eb86710a12 0x119c47585f10ce6 0x23d409d88f904b2 0xb64096803501ce)) (q (w 0x23540a88d6c88cf 0x4b407388f5033a 0x203c3c98bce895b 0x142426184d511d2) (w 0x19cc25685f107ae 0x39c47a813b11f2 0x12b616c812d006a 0x23aa26bcd070a7d))) (q (q (w 0xb6423384ad1b32 0x14fe07388f5025a 0x23ac29f84d70f91 0x39c47a8467095a) (w 0x17cc55e82d9025a 0x1ae4112406180c2 0x4ec0968afd08cf 0x220416c80e711ea)) (q (w 0x291a01ac03500c2 0xe0425440618556 0x20cc41e88410842 0xec450b40e7905e) (w 0xe841c3412d87a2 0x1d942cc8a688277 0x11e437d42d98a8e 0xfc435a438788ea))))) (q (q (q (q (w 0x12b60a68ace88eb 0x27c453644d7828a 0x18cc29d856a8a7f 0x17ae20a83d08b33) (w 0x190633b84d50a11 0x402329c4c516c9 0x2f644d9410181ea 0x2d0a35cc3390d6b)) (q (w 0xfbc51747798c2e 0x1c6c166479387d2 0x137c1768469096a 0x21560cb85268e37) (w 0x169e2e485a716c5 0x165a440c95d06a5 0x31dc41945979c2e 0x22a244dc39508de))) (q (q (w 0x22fa459c90501fe 0x1fc20f4c72903d2 0x2f3c12c8a6302ae 0x3946e9472991d6) (w 0x19cc0a48729106a 0x293c536472991d6 0x31e43948a81094e 0xe741d987bd122e)) (q (w 0xdec072805518b6 0x2b7c2ca405591f6 0x1e3c3cc8b1d0cb6 0x14343948a8108b2) (w 0x1ef4534891718f2 0xc9c1d883af0766 0x18cc1bd890d073a 0x20d21d7c0551222)))) (q (q (q (w 0x129c538865b829a 0x26cc531872b0fe2 0x2a0463c825911f6 0x15c6fb85f505a6) (w 0x23ac1bd8055075e 0xb3431884b480ab 0x17421d7c6050c06 0x2bd22e8c20f0cc6)) (q (w 0x275453b8c79133e 0x6040e382030412 0x19c2301c9110c66 0x31e4442819708aa) (w 0x20d43348ceb019a 0x180c1678b51095e 0x23ac1bd82590c0a 0x115602a8633121e))) (q (q (w 0x221406682a110a9 0x4640ed8835146e 0x115416682cb01ca 0x23ac319890f00aa) (w 0x11dc23f8d8080ab 0x199c30a89910c8a 0x2c742ca899f0b5e 0x254c22c878f0f0e)) (q (w 0x82453b891314f2 0x6040e382050406 0x242c42e88b703ea 0x2444319890f11d6) (w 0x29e40758dd288ab 0x5341258813106a 0xa9c3f8830902ae 0x2cf44cf45af8542)))))) (q (q (q (q (q (w 0x244c4a98b950c8a 0x103a301c633121e 0x180c29b888503a2 0x23ac2d7822b041a) (w 0x243c22c87870ece 0x17a207c9110c66 0x13c1da81330296 0x31410981450fe2)) (q (w 0xa742d588350176 0x7440cb85951a8a 0x2c742078225110a 0x1154338878f0db6) (w 0x243c44f85af06f6 0x13e47589110c66 0x29e42e6824b14ed 0x4ce319818118f2))) (q (q (w 0xcfc11980431641 0x4e45328b8b0c1a 0x221448981d1032e 0x82c107822514ee) (w 0x27b402789f705aa 0x7d40c0889f08aa 0x23ac1bd890b116e 0x4cc4888633121e)) (q (w 0x13c1748054809f 0xa7c066865a809f 0x2d43f88223031e 0x19c409c8a630db6) (w 0xbe463c405584c6 0xba444f88eb00aa 0x244416a820b040a 0x152109c04f122a)))) (q (q (q (w 0x2444316866718f2 0x2e1444f88eb122a 0x31e42228a78876b 0x4e459280b4881f) (w 0x98c2078911076a 0x61c1098b85113e 0xc221dac04f122a 0x61c16f8813135a)) (q (w 0x16ac60f45378302 0x88c44281d10b2a 0x1b6c58e8bb5031e 0x245c2d786710f1e) (w 0x2e1444f83b50a6e 0x244448a837b030e 0x13c20788eb0426 0x191415087ac876b))) (q (q (w 0x165428685ed0ada 0x11643c78787163a 0xaea286c1c71222 0x227c13185370a7e) (w 0x245c30b850d18de 0x824103862d13aa 0x103c1da81c700ae 0x13c48a837b030e)) (q (w 0x117451540578426 0x98c103ca29136a 0x29b456188eb0b5e 0x199c48b8b85113e) (w 0x103c48a820d0c5a 0x13c10980570406 0x185c2fd404f830e 0x307c53689171586))))) (q (q (q (q (w 0x61c1658259081e 0x92c4cf40578be6 0x29b43338b3918ea 0x227c0c3840f0c5a) (w 0x82c106820300ae 0x352202bc9110be6 0x156c39b8213866a 0x23ac3c781971312)) (q (w 0x24543198133121e 0x245a02bc04f00ae 0x23ac33385af040e 0x2e1444f82630c5a) (w 0x29b456181870be6 0x2e541258912840f 0x18cc48789ab0b1a 0x29ec3658207122a))) (q (q (w 0x834105822b0f1e 0x244444280570406 0x15c099840e80af 0x33447540578472) (w 0xabc0a68d0f106a 0x19c436d83090542 0x15c2078181030e 0x15447542078be6)) (q (w 0x17cc02b840f1222 0x156103820505aa 0x17cc0c382e91709 0x302a103c055113e) (w 0x357441a801910f2 0x96413282cd020a 0x162c5158a81098e 0x23ec210837f070a)))) (q (q (q (w 0x185c485885d116e 0x20d2174cac3122e 0xb3407281191ba6 0x14341748c2504e6) (w 0x185c536891111d6 0x2ef42f98c1f122e 0x77c10481db1366 0x227c2078207040a)) (q (w 0x13c0c385f300aa 0x57c3f8405580ae 0x65c5c589e71282 0x118c53241df910a) (w 0x5ec0c984dd040f 0x27c436d880316ea 0x167c1d08989174e 0x2df42d78a6d0ce2))) (q (q (w 0x77c0ed889f08aa 0x22dc0fa81c7040a 0x23ac099890b10ba 0x18cc4a98911121e) (w 0x23620efc055122a 0xf5c65c8a65079e 0x65c3c7859f1312 0x13c0ef8225110a)) (q (w 0x243c475813300ae 0x245431989531222 0x84c53241df80aa 0x65c3c789891972) (w 0x16bc2f342e9910a 0x27540ed8615113e 0x245c1748225040a 0x15c027895303be))))))) (q (q (q (q (q (q (w 0x18cc48788eb0266 0x15620efc055122a 0x8160cb8cb90426 0xb2c12c884f0531) (w 0x33c023867e8427 0xa642ca86870126 0x16bc0e889cb053a 0x8142ba8213113e)) (q (w 0x1e6459c89890db6 0x1164536878f0ce2 0x245c1128885032e 0x17342d5820f0412) (w 0x23ac0ef891314ee 0x24543198133121e 0x22dc0fa818100aa 0x13c488890b10ba))) (q (q (w 0x173453b404f80ae 0x98c53e40558302 0x24e1a5856a80af 0xe2067c2a70f69) (w 0x282c68740398362 0x166c57f41b188de 0x180430787651412 0x164446241df8c66)) (q (w 0x2e2a0fac30d0622 0x816455893703a2 0x2b845118bc9160d 0xe4402d420f87fa) (w 0x24540b187fa80b7 0xba60a88d208427 0x275a186c0bf1741 0x34f21a5c065037e)))) (q (q (q (w 0x37621bfc16502a6 0x1d4c25d42f385e6 0x8ec06c43a1896e 0xed62e08d568477) (w 0x1ed21e7ca6f121d 0x329c236440f88fa 0x11564f68a1114be 0x20d222ec2c50f95)) (q (w 0x332c489450d973a 0x185c2f345378d02 0x15d633d86468a7f 0x163635789f10e21) (w 0x1e7c2d7c67b113d 0x6e45588b4c8bcf 0x183e062846e8c07 0x159416c462d88fa))) (q (q (w 0x2b441c683f71c52 0x33ca16cc327065a 0x2bfc2fa8b13026e 0xffc1db438d85da) (w 0x2cd2318c94b07a2 0x18c462d87bd0766 0x89c6678289059a 0xbb467581e5188e)) (q (w 0x191e4d083d48c63 0x257a32dc6791b51 0x1c460a98a550ce6 0x19cc43b472982ca) (w 0x1c46858d588e6f 0x1e7e339893e8ea7 0x1f323d6c67b1629 0x33641e948038cf6))))) (q (q (q (q (w 0x1e2633c8788909f 0x36aa42ac4e71795 0x61c61448798482 0x22fe23d851a910b) (w 0x512462c47b0a3d 0x12f428d40a18142 0x1d4633b875091ab 0x1dca474c4e716dd)) (q (w 0x19dc70147738cfa 0xeb633e83ac91d7 0x29a2476c00d1a65 0x28cc1db48f58a92) (w 0xaa65bf82a8876f 0x101a27fc18509fd 0x6342e94407865e 0x4be0c3812e831b))) (q (q (w 0x1d4a16cc32f05b1 0x19d45d4432f827a 0x1d4e33b8ba48ba7 0x106a1f3c30f07cd) (w 0x340f4441b861e 0x14a62a6852883d3 0x2e9a47cc2f11ac1 0xc8c20349418cf2)) (q (w 0x1de63398778880f 0x93202dc01100b5 0x61c47c424d8cfa 0xa4e33d829291f3) (w 0xaae15682ab0011 0x184a46ac73111a9 0xc6430943af875e 0x15bc4f3495398a2)))) (q (q (q (w 0x2a24afc19712bb 0xbb4166846903be 0x25d623d85748153 0x264e33585cd0565) (w 0x15d24d0ca99146d 0x2a141e84575854e 0x19e460749c39296 0x19e43eb49cb827a)) (q (w 0x27ee33987da939f 0x1bd2208c2f70821 0x207237ac2ed1466 0x346c6f74a0b8cf2) (w 0x288633c88a8942f 0x25f46e786411861 0x296e5938a46948b 0x29a64be8caf14bd))) (q (q (w 0x29be41a8a591a49 0x30e253bcb1301b1 0x2a1c4754a859932 0x20d43788842950f) (w 0x1fba378c7df1066 0x2fc4da4a8f817e 0x2ae641a87f1054e 0xf2506ca0d1745)) (q (w 0x226201ec0e302be 0x38e41788d701fe 0x29fa564c0bf0a4d 0x2b463f88acf817e) (w 0x2364488899f0441 0x99a4f5c9eb11f6 0x1c4c1844adf84f2 0xa9c4b447138cd6)))))) (q (q (q (q (q (w 0x20ec3ef883f0f72 0x130c4734aef906a 0x90411d4af591ae 0x2c4619c846a8477) (w 0x12ee25b8bfd0975 0x2f62592c4011a09 0x2cf636c8b35866a 0x26a4088803102e5)) (q (w 0x113c4a386a68063 0x11b406287f482e7 0xf8445446a79622 0x11ac6058ca2928f) (w 0x147c1ee8d669353 0x182c63943dd8a36 0x24424086b88c17 0x2732588c7df1062))) (q (q (w 0x1e243bb4b3f8842 0x3b4697880696c7 0x205c40584f096df 0x2dbc44e480b89e6) (w 0x2fac0a04b6f9a36 0x1cac53f80e696e7 0x9447044b7d9366 0x2cdc5808b9e96ff)) (q (w 0x11c2580cac313e2 0x280c27f44719946 0x59412b44ff8b82 0x2e763bb849a9407) (w 0xa2a013c0270aa9 0x294436a428b851a 0x27ba528c421058a 0x297c4be8cb1098a)))) (q (q (q (w 0x2e7e15387dc93df 0x2dc653f8b711369 0x28545038be108d9 0x6d40d58556940f) (w 0x10ae27a842a8357 0x13d6453852d1149 0x20d25d1c47b12f9 0x7444d54ba58dd2)) (q (w 0x2ea61738d88974f 0x275a4dbc2e7136d 0xf8c4be49d79802 0x329427289989783) (w 0x13961948cab085e 0x1ade3e586b70fb5 0x26664d9897d1a9d 0x231647888c5121d))) (q (q (w 0x1ee43da849d0f99 0x11b2478c7c90f96 0x142124bc9977a 0x2f2e0258266884b) (w 0xdde1bb81c30b0d 0x1cc428b85d70ef1 0x57c700451788b2 0x9fc69845d78baa)) (q (w 0x14d25e9c6570bbe 0x16b42dc871904f2 0x359c6af85d717a6 0x264432181b50aee) (w 0x185c4048801102a 0x1e1c3b38b9f099a 0x27b454a84590f32 0x16e46b541b58cf2))))) (q (q (q (q (w 0x14546b38b5b17a6 0x1e1c3cc81b5090e 0x200440a84590ece 0x6d630b86791012) (w 0x205440382dd1ad5 0x25421442dd9002 0x1a3413d8a2b0536 0x14bc6ef86d103fa)) (q (w 0x27b436d8a950136 0x191467b85790ce2 0x1d0434884590f0e 0x14546b38d5f145e) (w 0x6d4514847b090e 0x205461784cd09a2 0x192c33c88091002 0x14d204dc8130c2e))) (q (q (w 0x33dc2bc871904f6 0x16e430b86790c8a 0xb7415882e2836b 0x1bdc37581b504fe) (w 0x2a542dc85b70df6 0x20544f68b450ef2 0x174c33c88091002 0x121c22c87870c2e)) (q (w 0x26c40986790906 0x116428b8b82836b 0x19e4409809b036a 0x203a04dc1630c2e) (w 0x2e7c51487dd0902 0x81c1cf409b8136 0x15bc15284dd0326 0x64e33c86710db6)))) (q (q (q (w 0x7444d5861b1ad1 0x8bc119821c836b 0x33120dacd55036a 0x167c41f41fd8842) (w 0x2fc3b642079086 0x9ee51a80b4843b 0x1b7216ec30519b5 0x9146678cff136e)) (q (w 0x21a2171c1e515fa 0x10a60b6817119aa 0x330416e8061182d 0x27442338c9909bb) (w 0x2440a045178c96 0x2fc14e452f81ca 0x89c0c781a30fc2 0x42429786b113ca))) (q (q (w 0x2a6465a86f10542 0x2f3c36784990382 0x70428b82af1b62 0x192c23382eb148e) (w 0x14d62458a868a5f 0x59a2dcc64b1419 0xe7a297c5170a5e 0x159c2dc8ac718fe)) (q (w 0x15b463c852f14ea 0x145c325849908ce 0x1ac45f489148a2f 0x29c451f8ae304da) (w 0x31e410a88350fe2 0x14fc3fd452f8c96 0x63c29345358a6a 0x14bc05f82230a7f)))))))) (q (q (q (q (q (q (q (w 0x14d441a87f114e2 0x32d41468c5d0c66 0x15b46608c1718f2 0x145c0af815102b6) (w 0x119c0e083030542 0x88e54e864b0932 0x88c5238c9905b9 0x88e660864b08ce)) (q (w 0x113228bc9e70fe1 0x5c42c9444d8cee 0xfb46b3452f82da 0x313229aca5f16be) (w 0x444201456783ca 0x131469345b984e6 0x241c0a9814d122a 0xb9c0a48b51103e))) (q (q (w 0x100c62045b98b72 0x100e2dc82c30592 0x2e2c0cb8a631579 0x100c184822b0ba7) (w 0x245433d814d0ff6 0x16e40e382c302a6 0x26d2201c2591122 0x1f640b289150cf6)) (q (w 0x210415380bf00e2 0x16e644882590806 0x34f22ebc47b0ea1 0x22442dc87fb02be) (w 0x57c3fd44038806 0x2b8c1538a1a8b73 0x57c3ec461b817e 0x210233bc89100e2)))) (q (q (q (w 0x1f6233bc677029a 0x277c3b9869182a2 0x154449f46cf9366 0x154626284d5120e) (w 0x1b3c2a88149103d 0x54c48a46cf8cf6 0x24ec20186cf0dd7 0x1c664ac8a7e8d9f)) (q (w 0xb543a0cc8f126d 0x365426a82cd1956 0x24ec4678927127e 0x365451c48098cf6) (w 0x241a404c67b1012 0x207c33d88091c3e 0x23940b2815b122a 0x1c405f807f0fb2))) (q (q (w 0x100c44886cf1082 0x207a367c6770ff6 0x241c6f3880982b6 0x5444208671134e) (w 0x19dc5a7880f8ff6 0x154469349599122 0x25644208153122a 0x154640f84030cee)) (q (w 0x1f642a881491a75 0x15464488677101e 0x203e48a848b0ff5 0x28e42228cdf12e5) (w 0x12f426a893f15fe 0x1b3c48a880f14be 0x207c0b284030cee 0x203e4488d2102b6))))) (q (q (q (q (w 0x349a4acc10f179d 0x207c33b891509aa 0x100c51c893f12b2 0x2f0c38149738aa2) (w 0x25cc4078b250802 0x1544367840305a6 0x25ce4d38670901f 0x4644f3cacf1081)) (q (w 0x3942a886770ff6 0xf4c6c74551901e 0x170429284f1066e 0xbb422282b319be) (w 0x154433d89150f3e 0x233c49384030d9e 0x19ec1bf89148807 0xdfc44845519122))) (q (q (w 0x154418685b886ff 0x241c20188ab1082 0xc364488841169e 0x11ec5af8bf90d69) (w 0x3140a687fa8cef 0xdfc48a85510cee 0x1a6233bc8e5061a 0x297c21d86930002)) (q (w 0x16462a83e907de 0x207c3ec84c51522 0x1cac492814902a2 0x98434940019366) (w 0xfbc68c8a5f0876 0x131402c8c5507d2 0x54440f87d901ea 0x26cc39589250292)))) (q (q (q (w 0xc3433b89070002 0x154420188ab1122 0x162000c37f122a 0x207c2628a910786) (w 0x1fc00040598292 0x164420430d9122 0xdfc48a8001061a 0x100c45589070aa2)) (q (w 0x22441df82e88003 0x37c202cc891165a 0x159457b42e980b6 0x100c49382e90dba) (w 0x166000805911ca 0x1c544bc843f0859 0x2af40018c89134a 0x98414a819500ce))) (q (q (w 0x21c42e98205174e 0x22ac0e880dd119a 0x1e3c36589ed1422 0xe49b89150cf6) (w 0x207c16081290575 0x1b403381491642 0x27c40018231045a 0x2454693867b14da)) (q (w 0x37424c8925119a 0x54c455893703a2 0x22445df884100b2 0x1a7a000c0010806) (w 0x2452001c78f163a 0x202202cc67b02ca 0x4348406796ba 0x21044b9806680db)))))) (q (q (q (q (q (w 0x43ec805900da 0x16e4000c4031156 0x22440a68d3a80b3 0x1643ec80010ff6) (w 0x29fc04a84a88003 0x1664d9872b01f2 0x23da033c37b0edd 0xe345c2406d88f6)) (q (w 0xa6a06ec1e5189e 0x1b6c05f8a7f056a 0x131452f42058ce2 0x88e1228222861b) (w 0x8921bfc1db0c05 0x3ac16f800119ea 0x24fc3cf881f1082 0x135410944039156))) (q (q (w 0xc1c18280ad16ba 0x19c453689a7199e 0x100c0758001124e 0x207c420879f127e) (w 0x190448a40ad9156 0x2109c3d70802 0x24ec10982451966 0x84e49f881f0002)) (q (w 0x54c48a84d50ee5 0x422c87310d86 0x3d465589068807 0x10fe467892701ca) (w 0x7e4020805d03b1 0x293c09882bf094e 0x100a020c6ab13e2 0x17649f881f0f3e)))) (q (q (q (w 0x1354306843f0e81 0x8940e38153122a 0x1e7c000821300ba 0x24fc455881f05be) (w 0x122c3a8405d815a 0x207c48a84590e62 0xf8432041318ff6 0x52c6f1864083b3)) (q (w 0x4c640f89150262 0x2b20fcc4810c1d 0x2b402e813102a6 0x2de202ec79f127e) (w 0x322c02e40ad83ca 0x4493871705ba 0x279c3fd41318606 0xac402e81570292))) (q (q (w 0x3002109c64b0f3e 0xedc2f744038bf2 0x349a254c345087f 0x19a442084bd02a6) (w 0x1c5c3fd828d040a 0xa840de8445157e 0x430682d5148e 0x89a2a8c213127e)) (q (w 0x210405f853f8a7e 0xa8455f81530ff6 0x24540008245148e 0x2f122dcc4450cf6) (w 0x58c34a87fb16ba 0x16e416a82bf0dca 0x19ec48a815d103e 0x84e2a88213127e))))) (q (q (q (q (w 0xa9c42082050c19 0x84c49d81530cf2 0x28f2102c1630ff6 0x17842ef83630402) (w 0x1d9c1d686970882 0x1164338897d0a12 0x81448a867b07e6 0x24ec49288cd10e2)) (q (w 0x9dc361822b0426 0x411e82390e2e 0x8160ed88848403 0x2fb2109c4bd14bd) (w 0x142600086c3048a 0x1b633d806d12f9 0xcd42b48a651261 0x239411383d3031e))) (q (q (w 0x15461eb800107c2 0xa843fd848b073d 0x1c5c17b830900c2 0x17bc33d80010b9a) (w 0xf5c28485f10ada 0x338c69345b980da 0x24fc289815f02b6 0xf8449d8de30b72)) (q (w 0x17c464c806d11ca 0x447283e11276 0x16e6036850907ae 0x158c2f885511275) (w 0x27dc000822707a6 0x14241eb867b13da 0x192036c5b900da 0x1b437544038806)))) (q (q (q (w 0x4c417b805c8a13 0x249c18482dd02ba 0x17603689150002 0x249c075837f1155) (w 0x207a098c0e50002 0x149c112813102ba 0x63c0cf805d0542 0x33403689150002)) (q (w 0x89c55d85091082 0xa9c3fd405d8002 0x4c6036891502c6 0x3ac1008af90a4d) (w 0x334098805d0002 0x24540ae881f1576 0x19e45b8420180da 0x24ec18282011156))) (q (q (w 0x4c4000805d048a 0x24545e28abb019a 0x372000c63500da 0x30ea02ec15305da) (w 0x193c2fd406d848a 0x80659a89b28263 0x1bcc12f841f0bfd 0x14143ae875f0cfe)) (q (w 0x7fc0d985d90b7e 0x2e2c1ad80470042 0x2b0c3c789891952 0x14b42cb83a514da) (w 0x14a4229862a808f 0x2d120d9c4010d92 0x185c6ef41ff85be 0x24846568c2084bf))))))) (q (q (q (q (q (q (w 0xfc461e437f848a 0xdbc5948494874b 0x323415d436f8b82 0x98c36d8697176a) (w 0x107e319800087e3 0x12fe25f84c1145d 0x6d215ec1d10579 0x2c74131825b04c2)) (q (w 0x19c43c782bd0d9a 0x15c4338bae836b 0x1cc4556425b84c6 0x1fe2130c4590ece) (w 0x130612282bd8cf2 0x11a41468879055d 0x19e43fc863506fa 0x19ec3f884c10612))) (q (q (w 0x130617687e90fe6 0x23e4157887906a5 0x3943c687ec86a7 0x14b43fa83531562) (w 0x1e3c4d38b1d0b26 0x1fdc2d581c70ce2 0xc2457e83bb18da 0x1416260800105da)) (q (w 0x46439287390fdd 0x144c3b981670e62 0x142607287b50002 0x14243f88cf100b9) (w 0xb2c23484bd026e 0xbb440281e5015a 0x8f437a87f90486 0x14263f682450472)))) (q (q (q (w 0x13040a98dd30fbd 0xa2416680e50fda 0x1bd4122850902aa 0x5561768239047a) (w 0x31fc284c3f316bd 0x1fe43da81550fe2 0x1faa0aac2450486 0x1fbc3f08afb0442)) (q (w 0x1fdc0b38b670222 0x1f7a294c51315fa 0x14160aa81510a0a 0x14a43f8837d0c69) (w 0x11a409b8c5b0a0a 0x1fcc5588283051a 0x71c1dd85ab0982 0x23e44408c6d03c6))) (q (q (w 0x55418487e915fa 0x5541848c5705da 0xc9c4d1415585da 0x189405444c18b9e) (w 0x180c0dc82c90dea 0x89411382ed1466 0x1416176830919d6 0x1bd44db86251891)) (q (w 0x1414122823d0472 0xc54627452985da 0xc41e945518632 0xe645cb83bf1512) (w 0x17462780dd095e 0xbb4402813715e6 0x1a74572405d88d2 0x37617681e50596))))) (q (q (q (q (w 0x1b7406e856702ed 0xb2c526855100ba 0x14a41768c4703ca 0x20d202ec2450486) (w 0x5de6e980dd96be 0x158e01a8dd3129d 0xcd44b6850711f5 0xfc5ab8033018a)) (q (w 0x31fc27c85fd0646 0x4640a1811102aa 0x12f409b8563029a 0x39401a85290002) (w 0x31fc06289988067 0x14a40a6811902aa 0x1c4a01fca79006a 0xfc0bb8e0f1b36))) (q (q (w 0xd429b8a790066 0x78c31483070486 0xb340728b79043e 0x17412282ed0512) (w 0x1af2019c23d0dea 0xfe3bb89cf00e6 0x13040488cdd16fa 0x14a4019815302c6)) (q (w 0x2b41228243006a 0xa2416680e50c52 0xbb411e86f500ba 0x28cc4ff86308067) (w 0x2de410f803305da 0x91411e86f500ba 0xa3411b84688067 0x1ea431a83531562)))) (q (q (q (w 0xc2463681e50c96 0x17617685290066 0xdf45a58015137d 0x11a41768a3302a6) (w 0x50e33d8a5e815b 0x19ec4e041779172 0x10344128b7d14b2 0x401a809102ce)) (q (w 0x8dc08889f8846f 0x4dc0568c7f02ee 0xa340728469097a 0x78c1a98db11562) (w 0x220432587a902aa 0xcc1848c6d03ca 0x18d402e82ed0a52 0xce29482050a52))) (q (q (w 0x30b202ec67b0fe1 0x2b61768885030e 0x55617682031959 0x29fa0bbcb9d0fbd) (w 0x12040bb42058f12 0xd430a82050fbe 0x2d40b28a010122 0x554330803301ca)) (q (w 0x1ef46f68cac82ef 0x169a102c18105da 0x81409b817719e6 0x55433082cb02ca) (w 0x5de056803305da 0x58c0bb8a991775 0x25d45d2417782a6 0x2e043748984846f)))))) (q (q (q (q (q (w 0x8dc23d84bd12d6 0x25d40274237974a 0x78410487bd097a 0xd411b82590596) (w 0x57c0a6817705da 0x25d458b41e18542 0x17d410487bd097a 0x5dc01a81e101ca)) (q (w 0x57c0a68033016a 0x56441f41e18542 0x11ec3748d010f72 0x96433080e5174a) (w 0x2edc05489d50b56 0xd40f086151412 0x2d40bb80ad05da 0xa840af814d0066))) (q (q (w 0x31941068c1c82b3 0x2b41768159146e 0x56653187f0815b 0x12f463f8a7914be) (w 0x31946e28249040a 0x9640bb8033006a 0xbb405681550596 0x61c0c080ad055e)) (q (w 0x31b46df8c64815b 0x1f4a0aac2ed170a 0x1ed44e7887312ba 0x20ea0bbcdc300e2) (w 0x1f7c41f877712be 0x54c05a817703c3 0xa720bbc033006a 0x1c406783d3167a)))) (q (q (q (w 0x65c1978c931812 0x2d40bb8035129a 0x8160a980910066 0x11bc19a884f1945) (w 0x65c14e86d9177a 0x1f7c41d8aa50902 0x54c05a8091040a 0x5dc019803502ba)) (q (w 0x297c55c417782ca 0x9ac0544205897a 0x15bc28b42098c4a 0x29e45ff890f1226) (w 0x18141028468841b 0x29e412c8c7f0c6a 0x181431a420582ee 0x7841028718846f))) (q (q (w 0x2d453c82ed0122 0x78601a81770066 0x10542ce85fd0f79 0xb2c1e983d50c8e) (w 0x54417681490566 0x84c11b8468840b 0x29e463f80ad040a 0x5dc01980b5041a)) (q (w 0xa72102c1e1006a 0x5441f98197019e 0xd4c4d8851a86a7 0x1c8c50a86db0e62) (w 0xcd44b6846f1306 0x83453c8c7f040a 0xd40bb8033016a 0x8160f081510292))))) (q (q (q (q (w 0x1ccc1c8839303dd 0xbb4102811916a2 0x83453c8c7f015a 0xd40bb8033016a) (w 0x3143fc420583c2 0x1ed454f87f486a7 0x8141a98d9b018a 0xcc05a820d14f2)) (q (w 0x7840a8803502ee 0x81429b897c840b 0x2d410681e102a2 0x5dc53c8c7f006a) (w 0xc343f741e18066 0x31fc3ee867b1476 0x2440a480bb02ee 0xd43508035018a))) (q (q (w 0x2144d5420582ee 0x94420189110396 0xdc31a82090dea 0x54440987cd0162) (w 0x2b41768a330292 0x37c45b890b121e 0x26aa01bc2a701c2 0x1a0c0e3869b0072)) (q (w 0x39402180710bea 0x6c01b88350a4e 0x11bc236808f06ba 0x1a945de80df01c2) (w 0xa7436b86d90d96 0x217445b87f1054e 0x78405a8bff121e 0xcc01a817718fe)))) (q (q (q (w 0x12f428c401b840a 0x17c430283d708d2 0xc2420181c10566 0x18d410486f504a2) (w 0x2b401982ed1466 0xe625e8aa0806f 0x74c12c86150151 0x18d436d895b0536)) (q (w 0xa9c01b873d0e6a 0x8140bb8c7f03c2 0xa8463440858036 0x1b6c104829d0dea) (w 0x2b401b873d0c6a 0x1fd40cb801b040a 0x31fc0f080b5010a 0xaca00dc03302ee))) (q (q (w 0x309425d403785fa 0x19ec28f40858232 0x11bc19a8598811f 0x96414d86d9177a) (w 0x2202058cdb30566 0x5de1598c470c0a 0xeec2cd82010ad5 0x29e40bb863318da)) (q (w 0xa840dc81c10162 0x5de176824f0612 0x28543ef873114dd 0x29ba0e5c46f1426) (w 0x149c36c87df13be 0xddc04641e1853a 0x7840c7856b18fa 0x18c25e81cb066a))))))))) (q (q (q (q (q (q (q (q (w 0x14c234859b0b8e 0xa34613848d01ca 0x56c15083071562 0x18e0b286f502a2) (w 0x29da0e5c59d0719 0x29c451c81e18426 0xbb45198a7f01ca 0x28e413484ba8403)) (q (w 0x365405686f50412 0x2b453c8c7f0402 0xa242de84f88403 0x1ef433383790762) (w 0x8040e5c2ed0396 0x1bd41768209006e 0x6c63f809102ee 0x54405680350066))) (q (q (w 0x1cc2100c16502b6 0x25ac28f8205940e 0x386c4198bc30cde 0x1f7c41a87ff054e) (w 0x18c632808b0402 0x56c1768a79006e 0x5dc37a82090002 0x5940a88c7f0122)) (q (w 0x2b401a80330036 0x954097830880c7 0x2440bb86f500c6 0xd40b2815118fe) (w 0x6c056803305da 0x2cfc01c896480c7 0x1f7c52c88351066 0x19ec24e8bd68073)))) (q (q (q (w 0x1ab401c8b171b8e 0xcc01a8167016a 0xe60008c7f00c6 0x185450388d508d1) (w 0x22e33d82a70936 0x19ec3ee8e1b0fdd 0x337a045c1490116 0xb3415980e5094a)) (q (w 0x1b6c527829b04b2 0x23ec391871d0842 0xd40458ac719a6 0x31fc056803305da) (w 0x22e10480390002 0xa240f6859d1411 0x22c5b38b51010a 0xcc17682090072))) (q (q (w 0x6e40584039815a 0x9442bf83090542 0xbb401a80390dea 0x31fc00d80ad0066) (w 0x19ec3598b7e8073 0x28cc0f082b28117 0x3944cb87ee8163 0x12f414482cd16ce)) (q (w 0x40588cdf18d6 0x19ec04586f50412 0xe404880c50fe2 0xcc176803518fe) (w 0x363a01cc01b015a 0x337c635899b0366 0xbb4519836f0b82 0x22e00d80390c66))))) (q (q (q (q (w 0x29dc29289db1811 0x2d40318a330306 0xacc01c801b02a6 0xbb401980ad0116) (w 0x18cc04582b316ee 0x6c056803305da 0x1f7c3bb8a628073 0x2c6076861a8117)) (q (w 0x22c0388dc70f6e 0x554164871b1a72 0x6c01a82590c66 0x2d40ae803900c6) (w 0x1172045c1530066 0x2dca097c32f00e2 0x18c0974177897a 0x40a98091016a))) (q (q (w 0x284400d80330c66 0xb34072878d0d62 0x4be01a82ed0116 0x18bc314859d0ec5) (w 0xbb426f8b4b19ba 0x20cc6e58cfa8367 0x6cc09787df0eee 0xacc16586330002)) (q (w 0xd40a980910116 0x6c056803305da 0x2d7a045c03900c6 0x146a097c835130a) (w 0x334a0d9c78b09ee 0x26c20dcc7f1018a 0x277c0dc851b0366 0x4bc0a489b3177a)))) (q (q (q (w 0x29e463f8063006a 0x199a097c0390116 0x214198859d0af6 0x1ab40b3811916ce) (w 0xbb401b8155025e 0xe403180ad0066 0x6e00d86330116 0x4f453c807111e1)) (q (w 0x6c0198039016a 0x182a01cc0630116 0xe4356810f09d6 0x22c00d813d02ce) (w 0x192200dc2ed00c6 0x63c2b5895b0ada 0x1e3429383350d62 0x72c2d040399426))) (q (q (w 0x184460440638b82 0x8240058cbd104a 0x6dc37a8257034a 0x57c63280b502ae) (w 0xbb40568785029a 0x2092042c01b0066 0x15ac1898cbd0126 0xdb40b9803c8117)) (q (w 0x15ac189808b143a 0x2c4c14382350bca 0x18d403182b30592 0x28cc12886f50412) (w 0x5340b18c6502ae 0xbb40568785010a 0xd3a031c01b0066 0x15ac2e3859d0bd6)))))) (q (q (q (q (q (w 0x22e31a8037170a 0x2d42e384151bc1 0xacc11b8c46825f 0x22c3198a5d025e) (w 0xdb41ea8c088117 0x5f4526809d0b3a 0xc8419385cf15e6 0x36fc50e80b50116)) (q (w 0x11a2045c257037e 0x24c5118b0f0e16 0x1c1768a330c6a 0x197425940938016) (w 0x167404980a914a6 0x95c0df8dbf0592 0x534042808b197a 0x55c632816302be))) (q (q (w 0xbb4056878500c6 0x11a2042c01b0066 0x2e142d4860519e6 0x5340ab80850596) (w 0x319401980631b7e 0xbb4056878502be 0x181401b40858036 0x2b404282b3188e)) (q (w 0x18e031803305da 0x21605386051565 0x12bc1d885fd0665 0x21415985a11336) (w 0x18c3de866708a6 0x2b40b181571466 0x18e00d803305da 0x36fc0e58e291811)))) (q (q (q (w 0x1ef43338c1f08a6 0x319405a81571466 0x1e140a6815f02c6 0x6c01982ed015a) (w 0x17042cd81548117 0x14ec36e85650116 0x57c031831903be 0x2a2a031c01b0066)) (q (w 0x19f4130408b90e6 0x1ee441f88350127 0x1b7c1498d38813b 0x18cc0008485006e) (w 0x22c3e787bb0f86 0x1c43db80cd1812 0x17d40e380b505da 0x27458a8a3904b2))) (q (q (w 0xde11580b51b7e 0x17f406d844f0079 0x27a40f6800509f2 0xa1c5048c6b0b96) (w 0x29dc104828904d2 0x28e401b825107ea 0x57c0a680630bea 0x55c3c28c6502c6)) (q (w 0x28cc01980ad0036 0x29fa00dc03505da 0xf64b180379aa2 0xdc031c7ad0169) (w 0xde05a80cd12c6 0x244403881650fa9 0x3140fe408b8cf6 0x24440458c9c813b))))) (q (q (q (q (w 0x8542f3408b8cf6 0x2b633988d28153 0x1d4097c67311cd 0x1f6c33a87d682ab) (w 0x210c33a883e82e7 0x2d8a0b9c17300e2 0x6fe0b281b782a6 0x59461f41cb94f2)) (q (w 0x77e04581d10152 0x95406781631005 0x279414d82a118ca 0x96407281410d62) (w 0x31e40f0caff0bea 0x71c0e581df00e2 0x7b40b289fa83db 0x71c0ef807103c2))) (q (q (w 0x33401a41cb8396 0x1f920e5c1cb03bf 0x6c52a41e182c6 0x22c0e881531052) (w 0x6c63c408b8396 0xa7a045c08b0152 0x53402e40a995e2 0xd406680c514b2)) (q (w 0x102409282c08397 0x1b4c35289f101be 0x17463f829b0db2 0x5240a68ac71026) (w 0x19ec44f806314b2 0x95412c82150036 0x72c045878318f2 0x54c0b183cc80c7)))) (q (q (q (w 0x18cc00d8274824b 0x1b5c36589ab1076 0x9643ef82a7024a 0x1f2a0e5c15302c6) (w 0x1c43da87b70162 0x2d2c0ae816304aa 0x34bc4f882c08163 0x9a409288290da6)) (q (w 0x20cc0ae822b0396 0x58c3ef82a71696 0x32440a982590162 0x2c60a982590162) (w 0x2c2092c54d1a29 0x92c09280630116 0x954031871104a2 0x54c0b2817280c7))) (q (q (w 0x5ce0b28dbe8163 0x1ddc0e5c1650f11 0x18c53c815300c6 0xc9c2e5843e80c7) (w 0x9c447c8b7683db 0x10ac57042018506 0x70415685f119b2 0x57c02f42099466)) (q (w 0x36415785cd05fe 0x296403f87610412 0x3405381ed028a 0x6c0518707002a) (w 0xa0c10a82011466 0x17e53c80630612 0xabc0e08d071811 0x58c0a98165037e))))))) (q (q (q (q (q (q (w 0x18c184828300be 0x18e3948c7880bf 0x1d1c2ca405f80be 0x65c52540a38ab2) (w 0x272c01a87a5019a 0x18cc0a987771442 0x96417682fb04e2 0x2c6058828505aa)) (q (w 0x3665b782a10dd1 0x2952058c0b100bd 0x375400941ed82a6 0x4e12882551922) (w 0x2c12100c4df0969 0x59443987c1019e 0x9646498e0902c6 0x2dbc058801305aa))) (q (q (w 0x54c17d80ab0402 0xbe453b826f014e 0x17c14282ed141e 0x174467042098e52) (w 0xbe400980710412 0x9bc0a982850162 0x82602f872905da 0x324c4d58e091075)) (q (w 0x20e415d86e30d96 0xb5412c82091052 0x2c417c81530026 0xbb413782850116) (w 0x3782104c72900be 0x15643ef833502c2 0xa6441d82a70c7a 0x279464982191c12)))) (q (q (q (w 0xaec37186e11312 0xb5412c88291072 0x2c417c81530026 0xbb413782850116) (w 0x2c6104872900be 0xd40b280cf0dd1 0x2c45b7807102c6 0x29c05581530402)) (q (w 0x1ca417682fb04de 0x3782058c05f04b2 0xc740468457180a 0x70c2e8865f0422) (w 0x38242f885ef0b02 0x2ac04f8013030a 0x1da40038015001a 0xbb417d82f904de))) (q (q (w 0x4e058805f050a 0x1c43b084051005 0x31e40098a5900fe 0x65c05440138162) (w 0x1b844f2863314e6 0x9c42d780a70576 0xb5412c82ed04de 0x29e40098c79050a)) (q (w 0x4e045805f0162 0x1b6c34b83550581 0xc5458f88ae80bf 0x105c5d6408d8626) (w 0x8ac4c6898f1356 0x24401a865d06a2 0xcd419b834906d6 0xf4c0b2815313b6))))) (q (q (q (q (w 0x13c427680130116 0x2341a0806302c6 0x295c2a4806314ae 0xda46f0408d80c6) (w 0x54c182866908a2 0x10040b286c91a0e 0x2341a0806302c6 0x254c5f38634813f)) (q (w 0xdd424a8451088e 0xd040b184010d92 0x236009808d013e 0xccc17b86290cd1) (w 0x283c2e685cb0ed2 0x2c8c1058768813f 0x27a053c66b0bde 0x1e9c5bf80a710ae))) (q (q (w 0x6044d68dc4814f 0x1eb452c40a9830e 0x9541d340ab811a 0x2c6055806305ee) (w 0x1da40e1815b00a1 0x37cc20285cd0162 0x18c0558255033a 0x28a028c08d0ec2)) (q (w 0xf441e9837b066a 0x15b42d58a73032e 0x22c2f885ef16fe 0x94404687610f06) (w 0x32a456c82ba8147 0x19ec45c40ab84c6 0x431186648163 0x2ffc2d782d50156)))) (q (q (q (w 0x178c632830914e6 0x9442b681c10afe 0x31fc20b86388387 0x2cec0008953006a) (w 0x4c176865f0b5e 0x23402e80630f06 0x2cec00042098b56 0xacc33485af0c46)) (q (w 0x8545398bff0412 0x17415381810026 0x70c2f685ab029a 0x283c05883330cf6) (w 0x14405183fd07ee 0x1d8404580630f06 0x5f2104c251011a 0x1c3456e85990342))) (q (q (w 0x7f40d888fb066a 0x6c63f80c50b5e 0x8243198001006a 0x22c33d82a70386) (w 0x1440a6805d0f06 0x18c50780b10666 0x1d8405183fd07ee 0x29c5394051811a)) (q (w 0x430a83fd01a6 0x104433485ab013e 0x13c3b482f71646 0x1d8403180b10f06) (w 0x27e33d8051011a 0x1614194836b1c4d 0x31415381fc8147 0x29e01a805d18fe)))))) (q (q (q (q (q (w 0x34e17c82f70ed1 0x34c4c9809f0b5d 0x234009821500a2 0x28c5bd405180c6) (w 0xa9c48689511676 0x1d8405887830cf6 0x17cc158814d00ba 0x18d204fc08d14e6)) (q (w 0x6942b540a38be6 0xccc54b857d068e 0x138c42a8a3315c2 0x14ec04f80a70f42) (w 0x2c43b082150be6 0x2340a680d300a2 0x2b4c14e409f80c6 0x1c8c36686db1356))) (q (q (w 0x18944c7841708da 0x4cc0cb80c50ed2 0x18cc539803518fe 0x34c05880130116) (w 0x234031814d00ba 0x16bc4d082b2814f 0x5340538001013e 0x2340698013042a)) (q (w 0x2cc69f409f80c6 0x17c038874f1006 0x36202fc263032e 0x1034184815b104a) (w 0x1eb452c80b104aa 0x98c02f8a73006a 0x22c10a82b30b5e 0x34c3b087830026)))) (q (q (q (w 0x11143b4809f14b2 0x17e031808d0be6 0x138c5118ae110ad 0x55c0af8036814f) (w 0x351201bc01b006a 0x1b3436d89ab15a6 0x263c20b846d0e46 0x24463f8625032e)) (q (w 0xdc3b48a73006a 0x22c10a81330c66 0x296406980b10026 0x40468063013e) (w 0x11246da403780be 0x1974184898f0382 0x17e12881850ba2 0x2b842298449131d))) (q (q (w 0x2c4319805f0bde 0x16ba02fc251030a 0x31940cb82d50156 0x15b40e08a73076e) (w 0x2da45f985ef068a 0x1e8204fc2510162 0x29c01a8c7f013a 0x16bc59d805d14e6)) (q (w 0xc2415982a1055a 0x1e0c04f85ab0ba2 0x9440c281810162 0x14401b805f0002) (w 0x4c031808d0ec2 0x200a009c2150116 0x1fc52c815100ea 0x128a028c013006f))))) (q (q (q (q (w 0x58c157405f8842 0xefc1a040638612 0x2812009c0510026 0x280c184405189be) (w 0x22e53c865b051a 0x62c0c281890cb5 0x2763128db6811b 0x1ddc00981cb14f1)) (q (w 0xbe417b865a813f 0x29e40a9809e814f 0x3fc29340138026 0x31ac5a58755017e) (w 0x4c18482a1051a 0x225c5a3409f85ee 0x39456440ab9442 0x2ac6328ab10542))) (q (q (w 0xbdc009818b013e 0x1ddc4168b46813f 0x2d1c15e40ab82a6 0x4c055809f0fd2) (w 0xdca04fc2f70316 0x1e6c27886dd0816 0x33a42e08b6d09f6 0x1fa433c801b0ff2)) (q (w 0x4c0c58187042a 0x365c58640ab85ee 0x1e6c26f84f10816 0x17045b6899b09f6) (w 0x1ca417b80130316 0x27c10a817301b3 0xed4465409f8e52 0x2b62c480ad0cf2)))) (q (q (q (w 0x2942099c2551b21 0x13cc0628a0b0902 0x401a8755097a 0x22c3198b4b0cd2) (w 0x2ac0538187042a 0x65c3d2801b1442 0x22e06c8461013e 0x196c1848249036d)) (q (w 0x27e04582af014e 0x85467686f519d1 0xbe420140ab8026 0x27c05581890496) (w 0x55204fc08b0026 0x4cc2f789fb0802 0x118439b824b0b8a 0x22e009808b013e))) (q (q (w 0x22c3948dc9036d 0x376a04fc1650026 0x101c20184ff05da 0x27c0df818504a2) (w 0x854056808b0e52 0x2c02045c1630026 0x3fc066842102ee 0x1cb204fcbf10d5e)) (q (w 0x275c19983b10aba 0x19ac63584530162 0x372406985c11466 0x22c63c801314f2) (w 0x33f401b87608157 0x1da427d80ab0afa 0x100c635824b08a6 0x37240698a330cd6)))))))) (q (q (q (q (q (w 0x4c63c85c10162 0x1e8201bc08b14f2 0x293c07284af094e 0x4940f586c71472) (w 0x8ac12582511356 0x19ac2018c6b097a 0x29cc2e082151466 0xdec57581c7006e)) (q (w 0x22c63c8a790e5a 0xbb471140ab8026 0x29e400982150156 0x204a055c08b18f2) (w 0x49604580d98cf6 0x3d415f83db094d 0x2c425e8db90f42 0xb5400d85af0a8e))) (q (q (w 0x1cac3a7869704a2 0x2da42b685570e9a 0x29e400985c11b5a 0x29cc055852b032e) (w 0x31e417d8125006e 0x1d43b041258116 0x188c1728ae11006 0x36b41a58125160e)) (q (w 0x29e40098c790162 0x2ac36e85470116 0x13ec3b54075806e 0x151c36e80750806) (w 0x31e42e080370156 0x4e009808b14f2 0x29e412280b10951 0x201bc013016a)))) (q (q (q (w 0x254c06285af03fa 0x17401a801b18fe 0xccc51184490f42 0xa8466084030162) (w 0xa346d885cb048a 0x17343b48061148e 0xdc53c8013016a 0x2fc3ca85ae80eb)) (q (w 0x52409b8a591a22 0x1e0c3d085fd0702 0x36c41228cc10806 0x4c05a806100ba) (w 0xe6a045c4bd14f2 0x321c5c48417158a 0x89c0628263196e 0xd463f80010b5e))) (q (q (w 0x13ac0b3863316ce 0x17c41fe87610116 0x2c403a85db0afa 0xa841228cc10806) (w 0x18402e8db1148e 0x2d401b85cd0ed2 0xa343348a790026 0xdc2e68769148e)) (q (w 0x1d653c8013016a 0x22e0098bdd0169 0x330420180750066 0x173400980b5048a) (w 0x291c0de8a79006e 0xde00980b514f2 0x2d418481bd00c5 0xc2404480370026))))) (q (q (q (q (w 0x4c01980b480c7 0x89c2b0808a80eb 0x100c2f881c100ea 0xc240b18a991982) (w 0x18c00980b50a4a 0x3b429f4089806e 0x282c03184df0eaa 0x2fc18482a102ba)) (q (w 0x4c05a8163057a 0x22401b81530eee 0x1ddc4e5861a80c7 0x4044c26302a6) (w 0x58c15e815d013a 0x288411c823d0cb6 0x2d4031824500ea 0x222045c0370026))) (q (q (w 0xaf4312800102ba 0x8e411e865b02c6 0x91403a8a21006e 0x22600980b500c6) (w 0x184a04fc09f0069 0xac30d8259111e 0x27c00086330b06 0x1ddc05f84db082e)) (q (w 0x199c0a985230a4a 0x2b404684f1097a 0x8f40b182bd0116 0x19a42798a0b01ea) (w 0x2d2c3aa80751442 0x18c12280370112 0x29e2015c013016a 0xde0158db909be)))) (q (w 0x1da2031c42107bd 0xbe426f8037030a 0x29e201bc02b05ee 0xbdc17c8769150a) (w 0x1d600980b50056 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1982578),(1,7674777850162031976490),(4,1026919682631073927),(7,981883686357368922),(9,1056815),(11,107212048482320),(13,2072763),(17,10847144907794660253719),(19,59485062437019639940397353020015870024),(20,86446682316374402262327318),(21,16980082817),(24,581891969423525057927769571406),(25,16980074671),(26,86),(27,9335047917224225800321),(28,4685796206030166106285131910299670),(30,56220806644819972243841046),(31,1080977170870960257),(32,567608602161276519391595796364699631829009),(34,8855446083207043825808),(35,11693395901397533929811390012770551132068507861026),(39,128657894252640),(40,139103322202307),(42,1139543212312363181),(43,576523978181787674),(44,576510785048797203),(45,8670996659618042208395),(46,123155503915032),(47,12765664863547799822410),(48,1085470876437438617),(49,4243161012353009704989),(50,1139543212648169648),(51,12766061198457352970266),(52,122406654118801118360379398),(54,132505111486639),(58,1139539913374826625),(64,193138595101796551330933850118),(66,16443138203),(71,193520556769360),(72,10604445719),(73,9334894736556268322833),(77,702630269064978460),(78,1139544312495554741),(80,846779544954421395),(81,1884275),(83,1139542659805020289),(84,139104395567261),(87,916151800327122249307646722098),(88,15033983105),(89,132505043869801),(90,1425454),(91,8966171583096624423118),(92,126457730384006),(96,86446682442476294964969574),(103,83572547854352),(104,87421510426771),(105,1139533863711998081),(106,10604445847),(108,123155772350492),(110,1008893183855820830),(113,8043708259925788049435),(115,7018312956572696246439134701535258),(120,9298240006267967209642),(126,122407096840666035289055259),(128,12765583798203610259485),(129,1825580289944514897476308764278790),(143,15369773080),(150,70730646945145091490701512),(151,138552290582606),(152,111830250518345513156714546),(154,15369773113),(156,4722848401019082522671),(157,12175256457150223441930),(160,157232243359766),(161,6510313560),(163,1585386926272946256),(172,8264825962540426780722),(180,80273610948643),(183,203417369329699),(186,873792345753075846),(188,124804368777350),(189,14905419600110310195234),(191,873793445264703622),(198,1026919682832433320),(201,1612350795918532649),(205,10847144907794660253702),(206,132506722099345),(211,126455112851590),(213,1612345298024603689),(215,2329668603827925542803029412029136331589442111276283396130),(217,871575679870109450539054669912),(218,21270183513565901759080624584585920543),(220,846824135148410006406043467863),(221,1693417239149862968),(222,12416573609),(226,1697920285397155862),(233,206715971444761),(235,163425616307353245215308726278),(236,563012082338488349),(238,15772016813),(239,253975),(240,123707540848664),(244,8929282580402863816843),(246,138553565650974),(247,1053937981860438154),(248,1053944578930204810),(249,1053944579064422538),(250,199027308986435),(252,188022327394329),(255,563013181514407965),(256,1139534415481421978),(258,106692020637066614201057302),(259,76171181784504590567866398),(263,626470506330030856275813327042),(270,1288079525166702617),(272,4722852930459380867114),(273,72846414716917036459466843),(282,1139540460647653546),(285,8892357563211104788655),(294,62128917250127),(297,7600716163088030679087),(301,66499000329233421088284714),(303,563013182924087356),(307,282270278373146871828672757766),(310,9003105586046356021395),(313,133052988022930),(317,1053944578527281198),(325,139102986379445),(327,222108463186019),(328,960671695881713977011655163933),(331,130305953980587),(340,1090000317608321229),(341,1026922431410020487),(350,131951596937240),(354,12618090910408166268950),(364,1085496716705767618),(365,129206173704365),(366,1026924631440089256),(369,9298217485521185628335),(372,71032804635591001771557038),(377,1139513521471742109),(384,9298244482926741102748),(397,1427404240209083502869363181046295735891935266),(399,1504253408134668358),(407,684626314170589215),(413,500916249433730844048614312445708524388418),(417,12027736546106405347334),(418,132506990485680),(426,1396143374825938971),(435,8412701699742960730266),(447,9298244509318241443992),(449,8296332496021207130562548075782162),(451,123314123386405015691821122),(452,1932092074401251350),(453,4612208489316382900253),(458,12618090910408166268998),(459,14351864145615215845386),(460,995415378242396298),(461,8634062630277010899082),(462,1053962173263995018),(463,70375724220472),(464,76170591763467142023053466),(466,4722848418062922276934),(470,1855545175393804336),(471,73450582456313818746601626),(475,9335115465721481019580),(478,927825092095434830),(480,2596455472855711875676756696039490),(483,13208377720165357969483),(484,1504246261309063238),(485,76171182131329593450250374),(487,8634112177563386011744),(494,8276094666767776804783863443873858),(498,4612194984014454849553),(499,2028471242300489109506482273075206),(504,130872714015390714659561528),(508,8412670175645416308881),(509,8412728724089973891266),(511,130307833077937),(513,9335137998015148032176),(519,5608458770086332391440),(520,139104530170037),(521,8855450582408893153424),(524,170427658133545),(525,2332724718724998253256490438705158),(527,1892466),(529,14020088509202183315548),(530,126456387985547),(532,1630431714076123171),(534,12470512453668838203410),(536,8634058125027982229639),(538,119860996235410),(539,73148646149313139567640714),(540,9298244509318241714380),(542,53332488675408),(543,76473450484228299546919088),(546,139104463233197),(550,68725987041360),(554,66194370797589734380724246),(556,3383424),(559,16175112417),(560,16913399937),(562,579423645832091459789945266202),(563,76171219020335034714685615),(564,139104597278907),(565,1540279456911474758),(566,1540279456911474710),(567,1540279456911376406),(568,846820507706598124152265359382),(569,940906974040123966614305194044),(570,38689574294820702671994959),(580,123314123386405014953541657),(583,9335151511563212128460),(584,539804123670973337397513936918),(585,15034163352),(587,1094478076094660755),(589,70376529526809),(595,1558296054712582170),(596,9335137998562622144688),(598,10671546507),(605,1089991519904153746),(607,117269494288334069109948482),(619,10671571083),(620,2028478672963555933725056765018140),(622,72844680506794728377090201),(624,8855491084563197567006),(626,40380067302790532244005400549629608071),(628,9298240006267967611082),(631,73449401725068867697614982),(634,8634112156672665083962),(635,8043483056850581823504),(637,1139544312226742453),(640,871585957584304634250622935127),(641,193520556695625),(642,1139544308938309807),(644,62128917250065),(645,856730677555827116400691798094),(646,9298167939323516395550),(647,8855419053355559501905),(648,8265123213312120291418),(651,67705454285135574838468646),(653,1585337444088905816),(654,1585337444088905808),(656,4722884455657577725994),(659,252222471934263318),(663,199018853261347),(664,194621209362531),(665,194621209395299),(666,1010197762295292952618648404034),(667,1080987069696835665),(668,132505110978665),(669,16242262243),(676,16175112400),(680,129205704024239),(696,576523978249035802),(698,522470889263661081),(706,128108541313192),(707,131957033337000),(709,8458081755156015649691427482067026),(710,10589223828054994280474),(711,63145347830456800377835441619514777626),(715,576519582752784426),(716,1053969871657287846),(719,563012083009781840),(727,123157785616442),(733,277331515939597768003812868140),(737,14020088509750865256508),(744,130307833176253),(747,1585335794821423133),(756,1085495618804785327),(766,1008927827197239452),(771,114363102470279),(774,576493741612023834),(776,132505044328583),(780,12765664862997775466522),(781,27489871282201),(782,1008892088639234076),(784,13724936101522781667380),(790,1540284404713701401),(792,5132043909859139143672128660136102),(800,68725986951197),(803,13893214406),(809,53332421509149),(823,8855364983771751915550),(824,3539072),(831,14351864145614343323654),(832,1080977169931051089),(833,14499438098204019736582),(834,1008919575893114911),(835,14315123789751604543522),(836,14942159955973048975366),(837,15089733908562725388294),(838,15089887040847405711394),(839,14698438810),(842,3514655),(843,3547451),(844,262473514573395310948597170186),(849,2892057),(850,3514649),(851,103371643763920228542201935),(852,401447),(858,576509136654090262),(859,916151799441246122774821748752),(860,4722830402015615115286),(861,3187043),(866,123155503652944),(868,1085491220020134095),(870,3547439),(872,563012083009585200),(874,12765561280206010277917),(877,3547447),(878,16242229475),(883,116009685147786),(886,80273610948709),(887,3187015),(888,9298167939323516878878),(891,14942313105852063088706),(892,711649014735487006),(893,15052993570294320398402),(894,1035908187906162790),(896,8670987639222433071242),(897,8633918497494601515146),(900,12507189738243388162054),(901,134706416476306),(903,114852675792881974466011165),(905,911200341589544677946864574544),(911,576511335945879578),(912,13892198475),(915,8670983144970466771151),(917,3514715),(919,1080944184179867760),(925,702641815480746012),(927,1053922586415644778),(930,123615100291544634567647238),(932,8892371093803075444872),(933,986403780672577695),(936,1585335794821431325),(937,68725987016733),(938,131956026122330),(939,170435509944342),(940,14020088508102268911676),(945,1089992070801293514),(946,15705358563),(950,1288079525166702614),(952,102816485294234),(953,1585329197751697425),(954,1860050425496748082),(955,131951999590430),(956,68727195140188),(961,128657893892202),(965,1585329197751664657),(966,157236001497114),(967,3473536),(969,117269494288329120636485649),(971,68725987041368),(974,576509136654090271),(976,123159933100122),(977,4612172460518827057181),(979,13960339651),(981,594278926340751841986398519431),(983,1666400589322141778),(984,986391685037899933),(985,1080987068354134074),(991,38689205305894383349358621),(995,38689205305894379926560790),(1000,113262785183791),(1009,132502896590993),(1029,1139534415615557660),(1042,626470808782806145974608036021),(1043,119861331779730),(1052,810742502202261534),(1058,126455582638214),(1059,7637843827967960768594),(1061,837749804301860922),(1065,927821796849270862),(1066,1139543761330233549),(1067,127007553347785),(1069,981864992377716826),(1071,91819892490375),(1073,11585118278274758623261),(1077,13577312604388663763017),(1078,4868055632764935815341953088061480),(1079,133053592002706),(1083,1135006073687965820),(1084,132506654728361),(1086,12987196947361572855838),(1087,109413152407687),(1088,76473487395749536770498732),(1089,16174669990),(1090,1139543759182471338),(1091,73450656103665879947215002),(1092,120960977551507),(1093,8634112168222302503083),(1094,132502896558225),(1097,132502963200081),(1101,103371201069098900751310918),(1113,8855419042361449373723),(1119,1585337444088905815),(1121,1585329197751697487),(1122,12987543778959712632912),(1140,1139543762806726861),(1141,1585335794821455960),(1142,8634062628076712550547),(1146,1085497268005109960),(1165,1035926881885814886),(1168,9298244509318241558704),(1173,9298248983227028275317),(1184,62129319903288),(1185,13577366650333038387277),(1186,1089973925570625682),(1187,8855274878243026100282),(1188,129207314800721),(1189,13893189833),(1194,1035951069798907993),(1195,1080987066072694873),(1196,120409074057373),(1197,3449209),(1200,8264979067335235330075),(1203,102816082665626),(1204,4169428084750050074641),(1207,8486484160886587252763),(1208,131957033337007),(1210,522470889263652920),(1211,132506252337354),(1213,8855364980475297538140),(1215,2028466291749516060052333485178886),(1216,927827294809219100),(1217,8855473062466563088465),(1218,8855148803293056737310),(1219,129205704016046),(1220,3481959),(1221,4722884455657577693222),(1224,63779258556504),(1226,896344759624742151614636867626),(1228,73148277209885180366028822),(1229,15839617219),(1230,1053962173465280650),(1231,9298240005718076661856),(1234,1540284404713799705),(1235,3547423),(1236,103371644007153091394330706),(1237,1360143715536330794),(1239,13893156945),(1240,8855419025868775497821),(1241,3506304),(1242,70372502683670),(1243,133603213615274),(1244,13960339527),(1245,71032730812578761746538634),(1246,8670739917045080899614),(1249,8744783628215493673154),(1250,7158178969948368552070),(1251,8965991420966902775942),(1252,123708951281809),(1254,576524529816977433),(1255,131951060066320),(1256,132503701938349),(1257,120410483581133),(1259,76473450479742294387392700),(1260,103914385932346),(1262,80273610948694),(1263,3514721),(1264,128108541042822),(1265,3514703),(1266,3449143),(1269,623994323983093688972834766890),(1270,3440768),(1271,65894057930196373654478936),(1272,3416379),(1273,1134987379708313724),(1274,1008886590141939808),(1275,3449191),(1277,138548129832976),(1278,96768768565387),(1279,1695939),(1282,14765744323),(1285,131951865372700),(1287,16980418780),(1288,3449175),(1291,8043618171432042995739),(1292,129207784521837),(1295,1612350795918622790),(1296,131953878638650),(1297,9335079443522806939842),(1298,2892119),(1299,3416445),(1300,68727194976312),(1302,98967590600790),(1303,14315123807345938333762),(1304,871585958027251676400141205601),(1306,1053944579131490442),(1312,842260551895662682),(1313,102815008735371),(1314,9297861658262958252112),(1315,132503769120943),(1316,15975673097578183352346),(1317,2213875028713502097430),(1318,103366643761299),(1319,3416411),(1324,123155906568222),(1325,132503500611757),(1326,126457260597382),(1327,70375254491224),(1328,1288061931101593622),(1329,70374583058457),(1330,1612350795918393382),(1331,132502963167313),(1332,76169927396920721639481432),(1333,8633787858466026315806),(1334,3408000),(1337,126458870636646),(1338,102816149790859),(1340,16107962497),(1341,3481969),(1342,576493191252230170),(1343,70370824765462),(1344,1135030266030686301),(1345,76171182131347190535807180),(1346,9335137998011658264745),(1350,846849518089030855946956030024),(1351,981868287690530839),(1353,123155973406744),(1354,3449203),(1355,127007553347719),(1357,576524531696156754),(1358,102816149790893),(1361,990912328639144095),(1363,132502963200105),(1364,76171219020309195453202601),(1365,1035947767102824487),(1367,1135030266098114719),(1369,134706416214162),(1370,13892149319),(1371,1135037413930401964),(1372,8264852997334478094386),(1376,2028404384168011861222355525255174),(1379,123155973406777),(1381,1134993975368638494),(1382,1630414672786972770),(1384,8264825962540426321946),(1386,114363102060679),(1387,123155973406748),(1389,170426852646934),(1391,282270278373169389826809610246),(1392,8892357580805304344770),(1395,1711436585595797564),(1396,1612345298024710191),(1397,1139543212648317098),(1398,14020088509751603503133),(1399,72544035688044845027426334),(1400,10671570967),(1401,129207784136843),(1402,9298140911124588765262),(1403,129207314800838),(1406,129205167063215),(1407,139100771729578),(1409,1089994819580321997),(1410,2213875032012842385434),(1411,1139544862318485724),(1412,12987070839973862924367),(1413,1666395090623021115),(1415,76472970792326687528386754),(1416,5829855744811235663902),(1417,139102986346675),(1420,139100838338653),(1421,990912328639144083),(1422,3481963),(1423,1085491219147604166),(1424,247607957310045204831870730246),(1427,12685009069),(1429,11745444009),(1431,96218408771723),(1432,1053944579131490459),(1433,7158142932354115649670),(1435,1414193508939948058),(1436,3416427),(1440,1237137),(1441,576529479565672540),(1444,71032804604059206840533146),(1446,1026919682631098536),(1449,576493741612089370),(1450,16174669994),(1451,873794544776331398),(1452,11409866798),(1454,1288061931101593625),(1455,6510280784),(1456,2068998919981883390543564107759622),(1458,6510313552),(1461,8634067138824709456076),(1462,1139543212648267957),(1463,8043618172539943247899),(1466,1414199006430928938),(1471,132506654998697),(1475,563012083009732650),(1477,576487143736950822),(1478,576514084724908058),(1479,9298140877039728304144),(1480,139104060407965),(1481,13577312604388730871887),(1482,1657386792527913008),(1484,106393072869272052497653852),(1485,1139543212648169617),(1487,85772107980828),(1488,576510784042164246),(1489,70375254450256),(1491,11142315362309506465839),(1492,133603213615258),(1493,10552519497145680912406),(1495,576524531696025650),(1496,86446239720610822038478870),(1497,510087517066062512721049673750),(1498,1396179110363332646),(1500,102816686661805),(1502,3514711),(1504,576514084523597841),(1505,129207314809039),(1507,123314123386407213708361757),(1508,1932092624492707862),(1509,282272998751415932072799461382),(1510,11812552750),(1512,96768432398353),(1517,16174686254),(1519,196819494387753),(1521,139104597278877),(1522,1008919575893114927),(1523,128108608487631),(1530,1135039612953682121),(1531,927843788423381039),(1533,127007486197895),(1535,1035951066040360999),(1537,626471110534645705914879328410),(1539,1013423178338746385),(1540,113260302041135),(1541,1540279456911474719),(1542,7600896314770914394139),(1543,8855274911783164182555),(1545,1026919682966675591),(1547,8412526042313250930856),(1548,837768498281513018),(1549,103915661418669),(1552,9298244509318241452204),(1557,121510666330258),(1560,702645111263797276),(1561,981868288160776281),(1562,72846340947976033335263408),(1563,8265123232005697019962),(1564,1139543212648366256),(1565,1085481873298555055),(1569,1135026963334570077),(1570,1135040156668960784),(1571,9335151511563211866284),(1573,96768768680071),(1574,127005338452103),(1577,1080977169931173919),(1578,12765583798204147130397),(1580,206716776783960),(1582,127005405601927),(1583,96768768532615),(1584,8892141388779454971934),(1585,12987070839973862924305),(1586,139100771778736),(1589,1139544862318485692),(1592,1008885487811289119),(1594,13355929156955920621615),(1596,16913268865),(1598,131957033410728),(1599,15033630809),(1600,927825092632322126),(1601,711652310518538270),(1602,8486484144393913065499),(1608,1085466478122352670),(1609,1085491219281461295),(1610,127004197142558),(1611,128104917229737),(1612,15637799081),(1613,1053962173465305226),(1615,70730536080009972552138919),(1620,13208386729564038815782),(1621,8670996655768946098330),(1626,76171219020333934464827560),(1629,11812593703),(1630,981871590655615111),(1631,8892366568211067805864),(1632,16175112368),(1633,8634112174271025463430),(1635,86867861291024),(1636,711630868967972894),(1638,129207314800841),(1639,125356406612143),(1640,103371422700243763445039126),(1643,132502896582791),(1644,8892272009660182266008),(1645,8412566580757278351528),(1650,86871687036958),(1651,86871149625372),(1652,76473450479738993033724076),(1653,12550791341),(1654,124806650757288),(1655,1135040163111411824),(1660,990912328102273181),(1665,120410617364555),(1667,1085495068646301872),(1670,1008910232930467870),(1671,1396179110363332630),(1673,810742502202212376),(1675,1035941169227751463),(1676,4722848400468722704410),(1678,8892141388229699272872),(1679,34760196396652087762092057),(1681,10200801303),(1684,67707889381477186628796509),(1685,1008905284121591904),(1686,1396179110363185174),(1687,711654509138894875),(1690,1053929183887835183),(1691,1630433370859986986),(1695,13208386729564038815791),(1696,102258473951255),(1697,1058472368820052102),(1698,1396163716999069727),(1699,4722884447410435317786),(1701,129205167055017),(1702,76473450488742895968469198),(1705,1139544860841705629),(1707,15839289450),(1713,13356235439114648641610),(1714,13208805619304965660710),(1715,123315045737123898500644930),(1717,1842027227001487394),(1721,7708226811946787223634977770381360),(1724,1914089222441812010),(1726,1058466873409659027),(1730,13208332681419566997542),(1731,1085496717913841871),(1742,810742502202245148),(1743,8634058125025498710151),(1744,8634112174271025766570),(1746,1067482319001608397),(1747,15099748375),(1749,127005405601961),(1750,139103456174248),(1751,123709756661965),(1752,132503299317935),(1757,576522881690370096),(1758,123157785288762),(1760,6862891436128740794384),(1761,1080950781652107311),(1762,139104395657389),(1764,1139543212648358057),(1766,138553498501209),(1767,1134990677303369817),(1768,837753100084912186),(1769,70374582902810),(1771,72543814246047864993816657),(1774,9298140900131283918875),(1775,563013732679901244),(1776,936857584748593199),(1781,1135039612953878697),(1785,1085497266461343889),(1788,581900130890490747562029564038),(1789,76170997614356407949959249),(1790,623994626214589131621831925932),(1791,9297861658260877844569),(1795,8855446057364291846193),(1797,76170370064718250629636177),(1798,1008905284121591897),(1799,131956428636249),(1800,981871590654828571),(1802,111612242813067),(1804,9298240006267967332527),(1806,932341339932147846),(1808,1139531116342124698),(1809,76473450479738993235148974),(1810,1085493965846020205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577394 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x87403980410d5d 0x1d5415e877701ea 0x1945058a21139e 0x1d40b181530a4a) (w 0xbb417d82d5006e 0x198c4cd84bd0b12 0x1d201bc0130056 0x201bc03702ca)) (q (w 0x2a1460b40418c02 0xbdc17c8037141e 0xde00980b50056 0x1ddc5ae80eb0b19) (w 0xbec50582d502a6 0xdc15e82ed1442 0x2d4015807502c6 0xde01583050026))) (q (q (w 0x2caa03ac3050055 0xbe400980b51116 0x22601b802b05da 0x4c05a80750449) (w 0x2ef40a084708117 0x384415f86e50d2a 0x17c461a8525016e 0xfc0458c97038e)) (q (w 0xb5401a80910112 0x18cc01b802b05f6 0x58c0b28417062e 0x1d400980b502a6) (w 0x3474053403f830a 0xbdc17c8013016a 0x1d401f80898056 0x3ac2c68140807f)))) (q (q (q (w 0xb5450587771a46 0x58c0a9802b05f6 0x22e03a8013016a 0x63c70882591495) (w 0x197c1138d4d0c26 0x17c42f680910a4a 0x54c0458c971a0e 0xb543198765007e)) (q (w 0x58c01b802b05f6 0x1d400980b50112 0x89c0cf8634807f 0x1d40448013016a) (w 0xa04560403f807e 0x940ea81cd012a 0x7d42ff85fb0a82 0x32a42ad85930a5e))) (q (q (w 0x1b844c48b1d152a 0x2cdc5828a4b0dc6 0x63c2d581a905aa 0x29cc3c1852d04c6) (w 0x325c2f68227033e 0x2d403a803714f2 0xfc01580d30026 0x262431e8ca8804b)) (q (w 0x1dec31b85fa8113 0x1e82044c52d0112 0xdec25084170972 0x1d6c3bf85910bfe) (w 0x94072808907e2 0x1e0c16a82630a5a 0x29cc0c785d10b56 0x325c2f68227033e))))) (q (q (q (q (w 0x2d403a803714f2 0xfc01580d30026 0xff414b8224804b 0x3d43d08c03096e) (w 0x174466080b101ca 0x9400085f10772 0x29e40698c970bda 0xdc00980b500ea)) (q (w 0xac17d803f01b2 0x11b452487228113 0x292c12c8613082e 0x53402e8c7f018a) (w 0x327c0c7865f05aa 0x34c64b85ed044e 0xac17c807505ee 0x940008035006e))) (q (q (w 0x4c05a803f14f2 0x18fc605405d8112 0x9645088613082e 0x1e3452585270d62) (w 0x22402e8a59019a 0x327c0128001006a 0x17b432f8227031e 0x2d453c80d3192e)) (q (w 0xbdc17c82d50026 0xdc01f80750056 0x1f046838c06804b 0x28842d78165192e) (w 0xbb40128c19047a 0x2d401582f905ee 0x100461d40258026 0x91463c8073025e)))) (q (q (q (w 0x4c05a802508c2 0x2adc1d98b1e8027 0x59400989fa8057 0x31e40f6802518f2) (w 0x963388013804a 0xfe14f80378db6 0x2a6a02ec0131b75 0x1d600984210c2e)) (q (w 0x4c26485b71685 0x126c58c8a5e8113 0x2045c0130916 0x189c000408d84d6) (w 0x27e3128000812b 0x2053c6130001 0x17cc29d40ab938e 0x2c63048000815b))) (q (q (w 0x146a05bc5f304e5 0x4c32440d38026 0x496009864281b3 0x2097c0130c89) (w 0x10cc0004133885e 0x55600985de826f 0x17720b9c0130ca9 0x4c32b41778026)) (q (w 0x686009851c82fb 0x1c2a0d2c0130cb1 0x17cc36e41a98be6 0x6de00989b48363) (w 0x1e720dfc01314c5 0x4c22c41c18026 0x72e00989ec8387 0x26ca0e6c01314d9)))))) (q (q (q (q (q (w 0x4c3c741d58026 0x7b600989cc83d7 0x29fa0fac01314f9 0x17cc3b141fd8026) (w 0x836009831a8413 0x262a108c5f31289 0x125c00042138026 0x87613680008433)) (q (w 0x33ba11bc5f31889 0x17cc49542498be6 0x9460098b52849f 0x4e212bc0130b1d) (w 0x17cc58141398026 0x9ae009852084c3 0x3162136c0131715 0x4c3e3426f8026))) (q (q (w 0x9ce0098b8c84e3 0x140213ac0130c19 0x4c5cc42818026 0xa1e0098570850b) (w 0x2092144c0130781 0x4c3df42938be6 0xace2f98444852f 0x2ba15ec0131461)) (q (w 0x4c1cf40af8be6 0xb96009870e8583 0xaa217ec0131765 0x4c2c542a98be6) (w 0xc360098ba085ff 0x218cc5f311d1 0x4c288431b89de 0xcc64438000863b)))) (q (q (q (w 0x1c7a19bc5f310dd 0x4c24843418026 0xd260098d46868f 0x2aca1a5c5f3086d) (w 0x4c02b434f8be6 0xd4600986b880af 0x8821a9c0130b2d 0x17cc07342218026)) (q (w 0x7a62f981e881cf 0x22fa1aec01308e9 0x4c22a43698026 0xdb600986b486d7) (w 0x21521b7c0131489 0x4c53443738be6 0xdde0098bae86eb 0x22121bcc3af0001))) (q (q (w 0x17cc25d437d8be6 0xe7e00989ee871b 0x25ea1d3c0131ba5 0x104400043af8026) (w 0xed60098b108763 0x126a1dcc0131a31 0x4c55c43bb8026 0xf3600983dc8783)) (q (w 0x1c4a1edc01315a1 0x2ea400043dd8026 0xfc64db800087bf 0x11921fac0130a2d) (w 0x4c46243f78026 0x101e0098bc087fb 0x14d2204c4e50001 0x17cc4cc440b8026))))) (q (q (q (q (w 0x4c001440d8026 0x16600980588007 0x11a208c0131745 0x4c1d240478026) (w 0x10ae0098d72874b 0x96a0dac0130369 0x17cc440425b8026 0x10ce2828000885f)) (q (w 0x6e20d9c0130365 0x4c0ac41b98be6 0xe6009803882b3 0x2009c0130079) (w 0x274000403d89f6 0xc745b283f68003 0x2aa204ec5371502 0x373c48b43f78302))) (q (q (w 0x8644e282ce886f 0x11160e187988433 0xafa223ca4f0399 0x3d426582df04ae) (w 0x140f3884484af 0x112601b829c83cf 0x35e2227c263036d 0x23ea228c1eb0a5a)) (q (w 0xaf4668445588f6 0x115e63f8bbd13be 0x116645382131149 0x20ec41e8a6b18e9) (w 0x11862b78ca888bb 0x11964538d3f1149 0x11c644f8c370285 0xd221dcc2630771)))) (q (q (q (w 0x13540ff447581ea 0x12160e1873083ff 0xcb41c784e70411 0x123650881ca871f) (w 0x26240f542c5858a 0x173412583448923 0x10f21a2c1891446 0xc8420f88f507ae)) (q (w 0x137c1a288b9006a 0x1521a2c5cd097a 0xd14335820b083e 0x17ea02ac2b30b9a) (w 0x149427c420b852a 0x10fa14ac3230bde 0x371415781630bfa 0x19ac3338453052a))) (q (q (w 0x92c2e68181030e 0x156054805505f2 0x2d9453d84bd07b9 0x91420140a983d6) (w 0xa6c01182988497 0xa5623d89408047 0x63214cc4211519 0x108414b429b9932)) (q (w 0xabe30b81ec852f 0xace5b28dd70285 0x343a17cc2a71451 0x2a540e54345818a) (w 0x10fe512808e887b 0x1f32229cc8111b1 0xacc4f5440f881e 0x34c0dc42b39502))))))) (q (q (q (q (q (q (w 0x2d7a0dccbbd13be 0x44405043c5878a 0x1cfc1c08852892b 0x3940888a410c32) (w 0xe240ea4497888e 0x126e2568a428713 0x79424ecc7d0b31 0xd340d1823d048a)) (q (w 0x128662e8a97189a 0x21dc6ce838b1a55 0xc14113819f049e 0x28463f82d505ce) (w 0x4440a48153029a 0xe2e24d84a11c3a 0x154424a8c4d0795 0x46404e43cb83ca))) (q (q (w 0xd2c159409d81ca 0x1c24d83cb013a 0x512159cc4d038e 0x28406b4497892e) (w 0xf2c159809d028a 0xc140a98149029a 0x6c1c58243048a 0x125406b409d8936)) (q (w 0xd411381a3092e 0xace0a68afd0936 0x310c0078d1f1a25 0xbac17381510d02) (w 0x35c47682b313d6 0x125c0cf814d02a6 0x126c01a82270346 0x8940e38afd0716)))) (q (q (q (w 0xa843c880d88567 0x15b44768a4708ae 0x330461080d705ba 0x13740a9815118fe) (w 0x68c24b80bb0566 0x2741138afd033e 0xd424d801b0716 0x11143ac409d816a)) (q (w 0x11d400d88a281af 0xe2e26f8a0e8567 0x47a1e5c481023d 0x1fca08fc3cb0776) (w 0x93c08f444582ae 0x23bc0c481850316 0x11fc15181ae823f 0x14f44c881bb08ee))) (q (q (w 0x256c2b788bb10c2 0x7ac53d81cd144e 0x64e0e589f70326 0xd41e581351281) (w 0x61408f841f1236 0x248a08fc18b0312 0x28b208fc11f08be 0x6240c2818b0566)) (q (w 0x283c25e832b1016 0x4d608f838b11fe 0x105c1288259014d 0x6c45186d501ea) (w 0x23fc09a81cd149e 0x202c1c582d5097a 0x151c08f8667141e 0x3d62a5854d0656))))) (q (q (q (q (w 0x6140c58e0d0285 0x12f407a890d0312 0x16b4228411f941e 0x16540fb842a826b) (w 0x289c53d86511ad6 0xa540a1840b1672 0x16b40e681eb0326 0xdec47f8bc3123e)) (q (w 0x28b470683d10f2e 0x22ec430853d1236 0x6240c2811f10ee 0x248c1f088dd0316) (w 0x3d448683d70a92 0xeec22288168327 0x107c1278e0d0ea6 0x21dc07a890d0326))) (q (q (w 0x62c0c48185023e 0x205c24584448327 0x3d4486864116be 0x6240c9811f10ee) (w 0x11b207ac18b030a 0x58c06a411f891a 0x7bc0c380b6830b 0x11b20c4c2110e06)) (q (w 0x62e488847b087e 0x383a0c9c07104f5 0x317c11582450da2 0x6be6e68071016a) (w 0x1f340d7801b0325 0xb4002847b106a 0x105c05d818b023e 0xf5c0c28af7006a)))) (q (q (q (w 0x29406d802f15aa 0x98c10887b28327 0x9ac29681c70bfe 0x1cc454a818b07fa) (w 0xfe409981c30396 0xc5c05d8193080a 0x61457b8035082e 0x12c41bd8ad507ae)) (q (w 0x29406d802f07aa 0x193c15d419381ea 0x98c2ca825b035f 0x11b46e68dbd03a2) (w 0x7345de86971672 0x62433281d5004a 0x10542f485e3016a 0xf5c01a818b02be))) (q (q (w 0x107c0d4841f06e2 0x12c425581930b32 0x2b541ea864706f6 0x1406a84170176) (w 0x36c0178af7005a 0x20d2016c185014a 0x1ee441f820707e6 0x6143d540d5907a)) (q (w 0x10d4196832901b6 0x317a0c2c0a5005a 0x2e3c0d04189848a 0x1c4398818b8f9a) (w 0x2d456a83d70386 0x2c1c41386c90312 0x30ac21a844b030a 0x62605280db005a)))))) (q (q (q (q (q (w 0x210a0c9c02f0861 0x62441a8833108e 0x6143648193160e 0x209c06d802f082e) (w 0x10d4225832d1856 0xb65a080a5005a 0x1eec3ea81b50fb5 0x2963e087c30f9e)) (q (w 0x47a06dc1530059 0x36c20b80bb18fe 0xb6016814d006a 0x36e0ea86951761) (w 0x20ec41481971a59 0x36e0e589e501b6 0xfea08fc0f50665 0x3d4004418581ea))) (q (q (w 0x62607a83668013 0x304a0c9c0f5161d 0x3d457041a981ea 0x93e07a8cce83ef) (w 0x2d32128c0f519b5 0x3d45a4426b81ea 0xa8e07a833084f7 0x83a0c6c0f50319)) (q (w 0x3d402d420f81ea 0xace07a863080b7 0xaaa194c0f51385 0x3d411d42ab81ea) (w 0xcae07a8caa8477 0xb72196c0f513ad 0x3d417142dd81ea 0xba607a82e885c7)))) (q (q (q (w 0x100a198c0f50811 0x3d4125433381ea 0x3d607a829a8497 0x98c01a814d02b1) (w 0x7441368bff083e 0x24441158245016a 0xb5c1484159913e 0x3cc07781390cfe)) (q (w 0x6440ca83b904c6 0x21745ff841f01df 0x64605a890b116e 0x2a4c0cac0c515b5) (w 0x27944888191006a 0x1d5a0c8cad70396 0x7c44fe822715e2 0x13c0e589e5044a))) (q (q (w 0x227c0c882a10523 0x8940c8429b82b2 0x112216bc89f02b2 0x89c578818f158e) (w 0x64416b81f113fa 0xc2460d8159113e 0x227c0ac81910536 0x1b44390859482b3)) (q (w 0x89c114822b038e 0xd4062829d031e 0x72c0e689e51672 0x5343f88917133e) (w 0x20c8c9111226 0x564148824f089e 0xd400d80c5113e 0x278214dc14d0fe2))))) (q (q (q (q (w 0x464610885f0bd2 0x30ec11288fb03b6 0x56412288830446 0x64614d89170322) (w 0xa6e1cd86e70289 0x88c53a88fb0232 0x6440ac82451106 0x71c14d89ea8447)) (q (w 0x1b4214dc22514ea 0x27aa16bc9170456 0x89414d81c70232 0x14dc489891105ae) (w 0x6440a889170446 0xa8c050834a8537 0x71c0f189eb0232 0x89c114823d060a))) (q (q (w 0x245c11181910536 0xa4411583e48143 0x244411189130142 0x64446c81510f9a) (w 0x1a40bd40a1922e 0x2ed405e85b1035a 0x40378d0f02aa 0x34ac4f2876704ee)) (q (w 0x8e40e581c300ba 0x244c29b822b047a 0x6c44f81590522 0x1f340c888d90142) (w 0x21740a681510fe2 0x2b1c488890b116e 0x9146fe892080bb 0x1be3c6803480d3)))) (q (q (q (w 0x204c0ea80eb0d2a 0x28663282fb113e 0x20d40508c1b00d1 0x1a6523824500ba) (w 0x3ac11281c704e9 0x34ac44f82f51026 0x17441a8deb05ba 0x1a452382d5048a)) (q (w 0x36ac69540a194b6 0x1a452d80a105ee 0x23ea034c245148e 0x3ac07f88131aa6) (w 0x2fc113818f0a4e 0x34ac030828d0fe2 0x17441a889f037a 0x1a418182a1048a))) (q (q (w 0xd2050c03300aa 0x15b4030818f07ea 0xc0c6108d2b044e 0x1a412280a107ee) (w 0x10bc219404f809e 0xf045e583da80d3 0x27142ca80190556 0x185c10e8225038e)) (q (w 0x2ce40dd86150c3e 0x267c0e581cd12b6 0x22dc45c8069122e 0x13c489805d106a) (w 0xa8448782b11222 0xc1c54e8303060e 0x4d409b80a68033 0x312c0e382c3138a)))))))) (q (q (q (q (q (q (q (w 0x35c30a8a81044a 0xb7417589171bbe 0x22e41848c6505aa 0x1d94488804f1226) (w 0x2e52034c019121e 0x70c3b3890f133e 0x82c0dd40a19226 0x430a83cf08c2)) (q (w 0x27dc54a80a1188e 0xc1469581cb12b6 0x2ee4034822b047a 0x244402789130032) (w 0x2440fe4001921e 0x204c26c8157093e 0x8c12e817b05c2 0x21741d186f70d82))) (q (q (w 0x20d410a890b116e 0x358c0e589e50a9e 0x4bc1b184410af2 0x185c3bc825f1452) (w 0x73459c81cb12b6 0x6618482a11226 0x244400c82d504bd 0x245c000891300ba)) (q (w 0x420f804f133e 0x106c4dc83888033 0x3343c6804300d6 0xd841f5841f006a) (w 0x1b443e6853707ae 0x64115824302ee 0x7540e186950ece 0x17441a890b10ba)))) (q (q (q (w 0x245c00089111226 0x6019804f133e 0x28d400cc18f0329 0x31c446c81890726) (w 0x204c0ab815b0fe2 0x279407280eb11f6 0x3340e581fd061a 0x227c41a88b9006a)) (q (w 0x10b2000c05d0002 0xe2421d80990e12 0x10c03e833906a2 0xda441a402383fa) (w 0x2db463080648067 0x210c1eb8985097a 0x11ec2eb808f01a6 0x20d44c28410809f))) (q (q (w 0x10f42fd405d9062 0xb2c2958acb04b2 0x20f44de8e1907e2 0x20fc10a88430da2) (w 0x1ee4049882905ce 0x8e441f89851072 0x8ac122823d0486 0x1eba034c8351052)) (q (w 0xe22049c30f0622 0xc445854099819a 0xc2c04c40a1861e 0x2f0a05fc8b1061e) (w 0x10f405040d7841e 0x6c44a40a1883e 0x53c45b40a18142 0x1f9c5de846b08f6))))) (q (q (q (q (w 0x234404982af0efa 0xc3c18588b10142 0x24e05f882b083e 0x21ec0cb84910ab5) (w 0x27dc65d855a8143 0x914188830b0396 0xc2c05080931182 0x28604988c10622)) (q (w 0x168205fc491143d 0x4be1c88a831b4a 0x2324188830b017d 0x24e04988c10142) (w 0x2da050c01b122d 0x1dc40c640bf9626 0x4d60f28d4b12ce 0x11b20aac48b0285))) (q (q (w 0x10c56f415987ce 0x1b6c3c6829f1a8a 0xd20c8c093134e 0x5020d6c3350382) (w 0x2d8207ec09301fa 0x11e402180f90042 0x108416281fd0712 0xd6409241bd8126)) (q (w 0x362092c5730aaa 0x361443240d98ade 0x103a105c16b02e2 0x83e1b7837507c6) (w 0xe9210ec47b011d 0x24c28a84bf06b2 0x8a624283688447 0xfa11cc3c506d9)))) (q (q (q (w 0x24d201fca35031e 0xb5415d42778a5a 0xa464d880d2851b 0x1a2214dc1970329) (w 0x24c34542ab8126 0xb86049833a85af 0x28ba17ac0930ded 0x24c37d43038126)) (q (w 0xc2e049867e860f 0xe0a187c0930d05 0x24c10643118126 0xcee0498744841b) (w 0x16ea0ebc09303ad 0x24c6b343638126 0xdbe049839686cf 0x2f1a1c1c0931641))) (q (q (w 0x24c081438b8126 0x99e04982668207 0x1222144c0930511 0x24c1c343978126) (w 0xe6e0498792870f 0xf32040c0930101 0x24c20543a38126 0x6d604981b4878b)) (q (w 0x12fa023c093008d 0x24c07743cb8126 0x8e049802281df 0x285a049c4bd0285) (w 0x4f45b741238246 0xc60188134879b 0xd1a17ec13d05f9 0xe4c0c443478562)))))) (q (q (q (q (q (w 0x6040d343cf8022 0x15a459781888303 0x1405c83d50022 0x2943dc41a78726) (w 0xfdc18040a58fae 0x1ffc32088428603 0x1405c43db906a 0x77c0fe40058726)) (q (w 0x210c3d188348173 0x17fc20b81930e4e 0x14ac2d58329087a 0x98c41e805b0b4a) (w 0x69c05a80110772 0xf5c4a5805301ca 0x4343ff839307a2 0xf3c08e81171052))) (q (q (w 0x9d2002c005083e 0x3941d3405385be 0x161e78035000a 0x5e40028d7d1bf1) (w 0x24f202dc889000a 0x7ec0eb410d849a 0x64e18f8386822f 0x6dc0ea85f71791)) (q (w 0x69e15380c50776 0x75e1ab83a907cd 0x15aa0fdc2a70fd5 0x514416427592e2) (w 0x15a05dc0bb019a 0xdc14f80bb01ca 0x5d413181c7031e 0x89c2f285a08177)))) (q (q (q (w 0xc8413a856b146a 0x5e405d83150626 0x2ee425841f02ea 0xd20f9c70103e5) (w 0xc540bc81f30176 0x7ce00d80bb82ea 0x39413ac3a713b9 0x2ec3a586f90d1e)) (q (w 0x2ee0ba8315062e 0x9c43f481570e75 0x1084066847b055e 0x5d44fa841f13ba) (w 0x7cc4f980bb10b6 0xabc0b187e8863f 0x27cc4ee885b0842 0xc7c05d817503e6))) (q (q (w 0x2864463431f883e 0xc5451382ff02e6 0x53e0a787e882e7 0x277442d8421055e) (w 0x5cc0e642ff93e6 0x185c17f89f50986 0x216c0bc89dd0842 0x107c18f882d13e6)) (q (w 0x2ee0f981750176 0x1f440b9c15104a5 0x7ce0ba80b513fe 0x94e0ba89ff115d) (w 0xeac1af897f0711 0x8841ae833906a2 0x225c2a8873f13ba 0x5a40e3813f01fe))))) (q (q (q (q (w 0x1bf40f981750dda 0x94c03c807d0176 0x28d20b4c85b04ea 0x1f120c0c1f10302) (w 0x1fa420883e30296 0x2ef419c81750c5a 0x2ec37e825303aa 0x5d40b4882d13ba)) (q (w 0xce40fc814e8297 0x5d40ea8bbd13ba 0x22e405d86fd04a6 0x5d40b4882d0296) (w 0x1a3c072878c8297 0x1a540ba814b0df2 0x29a0a7c9dd03aa 0x60402b899b0cba))) (q (q (w 0x41c27e81f504b2 0x71c3478a0501ca 0x212c191832502f2 0xc5418b814f0e96) (w 0x5d405d81f30296 0x14c4f940bb8a26 0x41c45c873b00a2 0x212c34780bb01ca)) (q (w 0x71c0a5814f0e96 0x1460ba8315062e 0xf2a029c2630c35 0x277c03c850306de) (w 0x2ee26188751252 0x41e6e885750fc9 0x109c183838505ad 0xd0413984a7003a)))) (q (q (q (w 0x75439580ed03fa 0xd6418583ca803b 0x3e424f83c90042 0x130c3bc414b80f2) (w 0x33c24582c0829f 0x15b40ce883e82d3 0x22b20bcc2c11282 0xa9c4a0418185f2)) (q (w 0x7d618786fe83e7 0x26e410809b1039 0x9b2129c4d50ef1 0x1f8c05a427597fe) (w 0x91e12380b485ff 0xc7e26a889305c9 0x240c13881571035 0x53441e88f3019a))) (q (q (w 0x23ca138c8f308f6 0xc860a6883d074e 0xc84191c0e506d5 0x9c40a6883d019a) (w 0xc8623d88f284e3 0x9c6190827111e5 0xe32192c07d0675 0x91420f89fd1c2a)) (q (w 0x9341a88935125a 0x14470800d0642 0x9c43fb88f3018a 0x24d428487d4801b) (w 0xb02194c2450486 0x24d41a0cb5f14ce 0x229c029883c86bb 0x12d458d80e50226))))))) (q (q (q (q (q (q (w 0x1b6c68788a680a7 0x1854391893908d2 0xa9c0f689a5055e 0x7b613887f7018a) (w 0x2cc408c80391079 0x14c072873f0346 0x340f68417096a 0x2b447980c5054e)) (q (w 0x9c43fb8321083e 0x34c1028974801b 0xc8420f800d097a 0x1fdc47980c5054e) (w 0x32fc445400d84e2 0xd7201cc225192e 0x344968329052a 0x1fdc153832111e6))) (q (q (w 0xa9c1a0400d84e2 0x24d413887f700a7 0x1f541f98935048a 0x2d7c262881b02b6) (w 0xc8400689030286 0x2d40ad8d34801b 0x206c0a4881b001a 0x3cc0e782be83db)) (q (w 0x11a404588a705aa 0xe2c49c89f105ae 0x7341b08615097a 0xeec16081430ea6) (w 0x2d448e886916be 0x7b424582a7001a 0x9c43fb80bd0186 0x188413e81b6801b)))) (q (q (q (w 0x38205ec2f50f02 0xd841b2808f0d46 0x122c15382c1017a 0x247413887f7001a) (w 0x7b426a84d3099e 0x9c43fb848b0776 0x9c43fb848b0286 0x9c40aa87f68187)) (q (w 0x49c0958b3681c3 0x1b4c35289f101be 0x22a06fcd0f0db2 0x24e406f88a705da) (w 0x3406180e109aa 0x1fdc153848b03da 0x89c05a400d84e2 0x37e07c81fc8187))) (q (q (w 0x7e00f80210425 0x126024804b06a5 0x12e06484630621 0x2d2064cd4b0169) (w 0x76c05a40e199d6 0x3e64b380b481e7 0x2402093c0730a15 0x204a095c8590046)) (q (w 0xbdc07a415589d6 0xb8c05a40f59872 0x4d609a80b483b7 0x8402183a902b1) (w 0x7f40a18bbd06ae 0x103447d81d506da 0x566162885911fa 0x2d7c46d885103ad))))) (q (q (q (q (w 0x10c01082390286 0x7545de846d03fa 0xd445de88d908de 0x8e448741d783aa) (w 0xf2a0ebc1d711be 0xe541ab82990dde 0x7540a18b5f177a 0x8164b088fa83db)) (q (w 0x66c35f8079061d 0x98c687829f054a 0x75a0cdc0250db6 0x8ac1a041d788f6) (w 0x12c0c988c28427 0x64e1eb84108097 0x1d0a11cc47b0511 0x129a138c53305ae))) (q (q (w 0x7f405d8b650786 0x104401a40bb83aa 0xa5623d803484fb 0x6861ec84d10341) (w 0x227c45483e116c9 0x150c5c942999132 0xda401a42a58a82 0xc1c24183a2855f)) (q (w 0x7f20d0c1a10a06 0xc940fe42bf8646 0x32c06382d6858b 0x33415f40c7858a) (w 0xb82162c03508f6 0x9343b38483090e 0xf8445081c30532 0x2ea14cc8a91132)))) (q (q (q (w 0x2ee0ea872b01fe 0xb861f0814b1185 0xb8e1008e211025 0x8720aac4df02a9) (w 0x150c0be42f59292 0x8e401a417d8a8a 0xc3e4a38898860f 0xcf402c80790615)) (q (w 0xe945b283810446 0x226418788a716be 0x1664508849114a 0xcca188c4e9096d) (w 0x388c5758ce90406 0x8c025824c8407 0x2294454830f0672 0x278c0e187311142))) (q (q (w 0x72c4fb820b03aa 0x21a45c388748097 0xd1a105c16d02e2 0x57417e430f82ca) (w 0x23c475850e85fb 0x2eac0ad87ca8643 0x405a43238eda 0x68403c80c6864b)) (q (w 0x2ec42c88fd1212 0x66a05dc1c30e62 0x1f407b829f02d6 0x72c0fe807f13ca) (w 0x1f92063c54f04c6 0xa740b5c2a702be 0x90c113818f0337 0x279403980b50f82)))))) (q (q (q (q (q (w 0x77c06381cb00fe 0x30340ab81fa818f 0x98c0ef81fd036e 0x107c09e80c71132) (w 0x6de23d82be818f 0x562194c15d0799 0xd40fe820508f6 0xcce0ef81fd0652)) (q (w 0x78219cc9af16bd 0x28d4131818f032a 0x27fc1958001007e 0x72c0fe89e501ca) (w 0xce20f0c035000a 0x98c6de8339835a 0x3944ff832b007e 0x784289800503fa))) (q (q (w 0x7860ef8333018e 0x3ac1e081571025 0xcf609e889f04c6 0xcbe0b28163065d) (w 0x105c20082010149 0x6b460583d31392 0x27fc195833d065e 0x7f45de807101ca)) (q (w 0xd4063813d03aa 0x78405a81df0666 0x31c14a8338814b 0x74a052c41f014a) (w 0x242430b82a7038a 0xdda063ca8f0fde 0x3448841ad8c2a 0x7162758b90801b)))) (q (q (q (w 0x6d648c81b51265 0xad41c1817d1251 0x65c119822f053e 0x3ec10581b5174e) (w 0x5f40db891282fb 0x27940e18799001a 0x33401286cd0396 0x75434a807b0f1a)) (q (w 0x34dc25b417d816a 0xe0a0dac4eb038a 0x303c0e2c233045e 0x20545d38197053e) (w 0x1ec0be81b51032 0x1e3453080e501f6 0x340e8813d019a 0x75434a80b5006a))) (q (q (w 0x9436681cb13ca 0x5f605281cd1672 0x23f41aa807b0389 0x3ec4598ba7032e) (w 0x72c4f2896f01fe 0x1a5403780250d9a 0x2d400680a503aa 0x21fc422417d82fa)) (q (w 0xb1400041b587aa 0x4ec2ca41d382fa 0x11cc5b288c3056e 0x1e64398870506ce) (w 0x23f40e68b390386 0x1ac191413b8b5a 0x21ac09d833b0196 0x22cc6ee88590b5a))))) (q (q (q (q (w 0x3fc07d81d312de 0x1d9c0be8001001a 0x2940ea86950386 0x32e0ea869500de) (w 0xf7430a82a10375 0xfcc3b984bd0cd2 0xf3417d815b0f96 0x3fc162896f1166)) (q (w 0x70c3c387670e62 0x1a54065806f014a 0x32e0be800103aa 0x4ee33484170359) (w 0x243c05282c512dd 0x194421b417d814a 0x14dc25e8b5f04b6 0xaec0ab815b075e))) (q (q (w 0x9434b8263038e 0x77407880eb0136 0x6c407283110722 0x31a078c0cb014a) (w 0x3fc07883cd02ae 0x121c2418026818f 0xcec3a183c50a66 0x21640e589f70176)) (q (w 0x15bc4a180ff11fa 0x2992013c1c30ece 0x72c4fb81990042 0x9c1c383c48043) (w 0x15bc4a180210676 0x22cc6ee885911fa 0x5f407f8589058a 0x32c06381c30ece)))) (q (q (q (w 0x3c1568a8e804f 0x12f4150828b1a1e 0x1f2c1f987730152 0x22cc1e682fb02b6) (w 0x1cc407f81dd058a 0x9c0e589e50386 0x23f411c400f8196 0x3c01a82c51166)) (q (w 0x5f407f80270c96 0xe440ad8684801f 0x3ac40980e50622 0xb8c17d813a804f) (w 0x6c4131802702aa 0x9e075881301ca 0x8c05dc32b11b1 0x8140138035019a))) (q (q (w 0x29400788b910ba 0x5f407f80e50196 0x333420a8bc2801f 0x3e00780b8804f) (w 0x31e03f8d17053d 0x26aa078c4190d0d 0x238c09dc2b9038a 0xcac06388df11b6)) (q (w 0x1a3c0ef807f00f6 0x72c4f280e501f6 0x1a5403780250d9a 0x1ec09d415583aa) (w 0x2aac47e813f053e 0x3fc07d896f1166 0x9436681cb13ca 0x5c4138413b814a))))))))) (q (q (q (q (q (q (q (q (w 0x55409d806e82e3 0x75434a80b50196 0x2972007c0a5001e 0x333457b811f0662) (w 0x32ec14f40cb93fe 0x77c0eb80348277 0x2c9c4454155814a 0x63c14e82a1148e)) (q (w 0x27940aa8225044e 0x77c05282450396 0x101461d4155801e 0x6b6553845082fb) (w 0xa740ad815f173d 0x72c4f2888d031e 0x7160db80348377 0x75434a813f1762))) (q (q (w 0x1e343e441d3816a 0x75434a81d300e2 0x71407141d3816a 0x77609f807f027a) (w 0x10146f985ab0005 0x1bc12a81d103ba 0x2d40ea869503a6 0x556007800d02aa)) (q (w 0x4ee0e589e50275 0xcac1eb845516bd 0xd40eb89ff1876 0x3c122815503be) (w 0x2e407f80e5014a 0xa7c1748aaa83a7 0x279409f80b5018e 0x98c0d880ff0396)))) (q (q (q (w 0x9543e780f0818f 0x2ed4150827f0612 0xb54038836f0436 0x27940b681cf0392) (w 0x98c0e58057050e 0x74c063800f016a 0x31c0fe80a502aa 0x31e05281d302aa)) (q (w 0x2aac3e580b30aad 0x75a059c96f01c6 0x2cc01a80a50656 0x27dc03d807102e2) (w 0x1624052813d0396 0x3ec07b80e500fe 0x77c4c380b501fe 0x3c0aa81d3018e))) (q (q (w 0xf42007c1df03fa 0x56c3e6406780ce 0x204c00080b500e2 0x2ea059c00f01d6) (w 0x55c63f803506a2 0x77c052890f1172 0x3ac10288130166 0x3e05c800f01ca)) (q (w 0xd4c2c88265022d 0x12dc20b837b0bfe 0x230c44e84bd096a 0x1cc444f889900b2) (w 0x2ce40e58a950386 0x7c27a88a9039a 0x29400788a5114e 0x1dcc1ad838a80b3))))) (q (q (q (q (w 0xb5c08184591952 0x28d4132818f0102 0x228424c8005007e 0x27dc0e187311092) (w 0x13d402482150396 0xefc45288a7003e 0x1dcc24383ca8167 0x2ee040830b0f16)) (q (w 0xefc059889d01be 0x12409f801f00b2 0x229442488a109ea 0x70c39888a7113e) (w 0x85400788a9014a 0x3c6a0401f81ca 0xb8402580348093 0x21244508899049a))) (q (q (w 0x7544f181c30e62 0x71444f404b9152 0x840404059801e 0xc1c0e1873118c6) (w 0xefc02c889d01be 0x7c02480430096 0x227c45288491142 0x85400788a9014a)) (q (w 0x7c6a081fc803f 0x1184453401f801e 0x22940cb81cb13ee 0x9e413340b3814a) (w 0xa7403d8077018f 0x38e02481fd053e 0x7c05a81970166 0x2940e589e5114a)))) (q (q (q (w 0x38a00fc00f1152 0x72c4f288a5032e 0xa72059c0a5001e 0x63c03580c7818e) (w 0x10c0dd82270f82 0x7f402c813b0246 0x2cc05a82450092 0x7c00781cb13ca)) (q (w 0x15b40ce87c080b3 0x4f42328bf700e2 0x6b465440b3814a 0x89c112818f038e) (w 0x16405980b5048a 0x72c4fb88a7114a 0x7e00f80a5001e 0x65c03d80c7053d))) (q (q (w 0x8405d40598086 0xcac44e80df00b2 0x3940258043077e 0x1cc44f2804903fa) (w 0x225c45481c30396 0x29445288491142 0x8600f800f113e 0x36f40c8833f0381)) (q (w 0x914113818f006a 0x7f44f28059016a 0x29445281cb004a 0x860248021001e) (w 0x1f92025c1a10531 0xeb43c5839702ae 0x664354808105ae 0x29445288491142)))))) (q (q (q (q (q (w 0x854398800f113e 0x1a540ab8baa8103 0x39444b832b03aa 0x77c00781fd003e) (w 0x2cc15387e48167 0x70c4548081053a 0xefc02181cb13ca 0x37c0ea86951756)) (q (w 0x225c00f832b113a 0x77c00781fd01ca 0x65c0cd80da8103 0x4f41958081016a) (w 0x8400f88a5112e 0x7f407281cb13ca 0x206052800f03be 0x4ec13282d70095))) (q (q (w 0x1f405a87c10486 0x20444c8bf700e6 0x4f40ef81fd0086 0x227c45288491142) (w 0x1cc4010801f0b12 0x86052800f0386 0x2eac1eb844d13b1 0x225c1958c3b113a)) (q (w 0x3940ea8695113e 0xa741508a4703fa 0x7c1228227031e 0x12400781cb13ca) (w 0x5ac3e0401f8042 0xa7400f889900e6 0x841228227031e 0x3c02481cb13ca)))) (q (q (q (w 0x10142b68d64803f 0x2fdc03887c1033a 0x27dc00f80b5032e 0x294452813d0396) (w 0x502007c021001e 0x7e4d386db00b2 0x2eaa010cda7001d 0x7f4072832b02ba)) (q (w 0x1a5444b800f0042 0x5943e0404383aa 0x10c024c89900e6 0x36bc0654043801e) (w 0x16605280a28097 0x840fe8329001d 0x29409e804a80fb 0x3a025c00f00b2))) (q (q (w 0x12040f9405982c6 0xc34459896f0fde 0x8402c803503fa 0x12e02180a50096) (w 0x4ec121815d1301 0x2060fe80eb04c6 0x2ce00782fd016a 0x30440688010045)) (q (w 0x3ac01a805902ba 0x2940ea81fd0d2a 0x2cc09e800f0932 0x164187800e80b3) (w 0x10e021804b0042 0x237c0fd83bd01b1 0x361c024404b91c6 0x162059c043001e))))) (q (q (q (q (w 0x10c6c380b31b4e 0x8c01a4043801e 0x3c200806c8047 0x10e021807c80b3) (w 0x2b32059c15d001d 0xcd40bd83d50b62 0x99c27a84590356 0x5943e0806b0556)) (q (w 0x28d40c7829d04f2 0xfc0fe809701d2 0x9436d80050042 0x73459c81cb13ee) (w 0x229442488a1001e 0x12402188a7014a 0x3c45480b3100e 0x28d400c8034807f))) (q (q (w 0x1a540108a610fba 0x10c01286db03aa 0xfc0078163000a 0x200401140198166) (w 0x29840408029181a 0x126409e802103fa 0x3c05281d50d2a 0x6600c80b3007e)) (q (w 0x2cc0b280210025 0x64009c0b5001e 0x6402c80128033 0x30340398dc08027) (w 0x5946d3813d03fa 0x1f4059800f0026 0x277c17a8034801f 0x14b4098401383aa)))) (q (q (q (w 0x9f200cc83b08ba 0x1ee441d8ba7010e 0x10e2010c00f1052 0x26144e982450072) (w 0x107c01a841107ae 0xd9a011c00f016a 0x1a345b28b5f08f2 0x8b41188087006a)) (q (w 0x20dc366883b174e 0x20a40e88b751046 0xa60128697001e 0xfe0ea89df055d) (w 0xf5c12280390be1 0x65c0238ae88073 0x27dc41d845d0a5a 0x20dc0e68b390396))) (q (q (w 0x1042021c1d11046 0x107c01a805d0072 0xe605a800f106a 0x24f2023c087174d) (w 0x1263ed8dcd0f16 0x1ee441f8c631085 0x11402d40599066 0x16e337827c808b)) (q (w 0x2bd423d83210219 0x91462e405d86d2 0x4e400c804280d7 0x2ce40e58a9504c6) (w 0x192c1834019839a 0x2dac19388f480fb 0x374423840819a9a 0xf464884a8810f))))))) (q (q (q (q (q (q (w 0x4c41a403d85f6 0x22c3ef4097801e 0x320a052c15705f6 0x13144c2814302be) (w 0x3c05287ff0ca6 0x13420e86988167 0x315402b827307da 0x1ffc69786530202)) (q (w 0x1360ea872b106e 0x1340ad80b300b1 0x16241df81d513be 0x20cc41f88351052) (w 0x602026c097001e 0x12202bc7e51ba2 0x7544ef8c7f0ea6 0x9e1c780268093))) (q (q (w 0x6c41c88bfb0089 0x1340a88027025e 0x1160d98290804f 0x5340ea89df18fe) (w 0xd1202cc14902a2 0xc7204bc7ef054e 0x832059cdcf10c6 0x16205dc8111002)) (q (w 0xd2013c04d004e 0x227c02cc263037e 0x9c060c14d0fe2 0x87401a4027809a) (w 0x7544ef815f130a 0x6fc418404d801e 0x20a4131804d0fbe 0x1c84080404d801e)))) (q (q (q (w 0x13441a40c78ca6 0x1354172404d801e 0x1f046e8878a8197 0x2a5c5ab40d99152) (w 0x12d44c180b50226 0x96c20b852d03a2 0x123c30a83770bf6 0x50c1eb84bd140a)) (q (w 0x98c1b98c7f16be 0x5440a6800d01b2 0x2a540ea89df009a 0x36600280270396) (w 0x21c61980c71861 0x114043c1d50e56 0x5340ea89df01b2 0x31e026814902a2))) (q (q (w 0x26a06cc5ad0195 0x5440a680c70092 0x9b2024c04d0292 0x2d470381d101de) (w 0x227c42e88130002 0x5440a480491216 0x9e013800d009a 0x1b12024c00f00b5)) (q (w 0x16e0a8814d0a6e 0x1340608027009a 0x1ffc3298832804f 0x5340ab89850026) (w 0x5e2009c00f02be 0x20ec577804d854e 0x30664a8c830fbe 0x31fc5af89490089))))) (q (q (q (q (w 0x4c06081510292 0x9c00781d513be 0x20645cf89688027 0x122022c7b70fba) (w 0x4e009805b0026 0x1265af86411b9d 0xfcc3da856f02d1 0x11602280491306)) (q (w 0x207449e89570ea5 0x31fc4a04045808a 0x3c41a8ac7029a 0x4c20f8913121e) (w 0x9c03e4013804e 0x3c41d883f106e 0x35406c8ce68093 0x15bc3cc80491086))) (q (q (w 0x20a441f883b0386 0x126009800f001a 0x2d7c13782891305 0x5340e1878718fe) (w 0x9c325804902a2 0x26c44e9848e80b7 0x238c30a83d7097a 0x101c1dd8b5f0286)) (q (w 0x16c3fc87d712ae 0x5240a8814d0026 0x5440a480450092 0x9c20f8049029a) (w 0x9d4013841e808b 0x381c44f800d03a2 0x2d4007883502a2 0x602280130002)))) (q (q (q (w 0x57c1eb8c8316bd 0xa3412540139736 0x6c42d18203038e 0x2c1a013c5c104c6) (w 0x13c25e82030082 0xf43ff80350066 0x4c4ef8697004e 0x20a441681d5004a)) (q (w 0x4e000800f0b82 0x20e423d809316d9 0x1540098dc9006a 0xf6a009c00f0002) (w 0x9540ad87ff063e 0x9e0e187991086 0xce3ef8c8305f1 0x101c1eb8bc3105d))) (q (q (w 0x1ee464186f101ba 0x44148013004e 0x7244d5403d801e 0x8ac1228363016a) (w 0x16ac0d285ef0886 0x1d4c1eb835f07d2 0xf6c06584d505be 0x20ec01e81570ffe)) (q (w 0x1b3442185890baa 0x1ee40e18799004a 0x44148013004e 0x7fc3ff4027801e) (w 0x9c64a803d02ae 0x3c41480131086 0x92c12280f48027 0x64c03240278406)))))) (q (q (q (q (q (w 0x1046358035060a 0x402a80270362 0xf5c5e180b2807b 0x373c618864109aa) (w 0x106012869704c6 0x277c0698dfb16bd 0x106020804583aa 0x1041ba8dff0509)) (q (w 0x10602b81d513be 0x53463f804506e9 0xf4009814902a2 0x135430b8106807b) (w 0x114a022c8ad100e 0xcb2024c375041e 0x157406b866b0bfa 0x37240138d571b5a))) (q (q (w 0x13e2c480550b82 0xd342b28b5705d1 0xb641d0811315ee 0x15e1c88005155e) (w 0x6e436c8297012d 0x11401a8c7f0176 0x107c2a7814d0b12 0x13c02b8c43077e)) (q (w 0x40098149007a 0x1cc41318774808b 0x12f430a8285020e 0x36b42958b6d18d6) (w 0x1546e4802719da 0xf420f8151029a 0x9e02280130002 0x5240a8814d0081)))) (q (q (q (w 0x4c01e841f004e 0x32a431d8bb48027 0x17ec1228227031e 0x10c5358263016a) (w 0x9436d883b1052 0x192c0e58a9513ee 0x8401c4027801e 0x3401380250d9a)) (q (w 0x132010c0010026 0x840af87df1906 0x1142010c00f1076 0x91411281c7035e) (w 0x29ac13180b50bf6 0x9434b883b0032 0x6642181cb152a 0x95c02380231065))) (q (q (w 0x55c3dc87ff07b6 0x1cac414800d02be 0x9434b86cd03aa 0x210c00981c30f32) (w 0xa40114027801e 0x1bc400787b91086 0x344148019004e 0x4c41d80210002)) (q (w 0x16ac0654019801e 0x9540ad8df30ffe 0x1e6401088430032 0x400788290386) (w 0xd04182808a8033 0x43f28dd1054e 0x105c68183528043 0x9e0e58a950bfe))))) (q (q (q (q (w 0x9c296808b0fe9 0xee409c80e505aa 0x7c45aa80b503a2 0xa61318055000a) (w 0x2d41dc80471909 0x23c27b83d700da 0x84014808701a6 0x75401289df0d9a)) (q (w 0x5240a8814d001a 0xa600980010032 0x11c4d580cf0425 0x943668b5f03a2) (w 0x31415380bc8073 0x1fd426783ef0776 0x9bc01c88190fa6 0x50c5af87870752))) (q (q (w 0x2d5405a80210386 0xa401a888b18fe 0x4c006864b00aa 0x5240a8814d0002) (w 0x2fd42c240298032 0xf6122837f0602 0x22b44038dd10ea5 0x135471282e48083)) (q (w 0x8ac6e78c310602 0x943668ba70072 0xe602081c30f32 0x20644aa87531265) (w 0x3401e80b50072 0x5240a8814d0002 0x6600980290032 0xa63dc83e304f9)))) (q (q (q (w 0x3c00c882f02be 0xf5c29c87b88073 0xa9c06e84070582 0x401c87df1906) (w 0xe600c800f105e 0x55c3dc83e307b5 0x101c406403d82be 0x1faa021c7b70c3a)) (q (w 0x202022c9a50d4e 0xf5c01a8045082e 0x12f463f8b5f073e 0x7545de89df050a) (w 0x5440a680130032 0x11600080390292 0x10c6e784d50509 0x2d5405a404386ea))) (q (q (w 0x7544ef8042808f 0x5440a480450087 0x6600c8039029a 0xa4a01cc00f0149) (w 0x20e417b83b110ae 0xa5406e83d716fe 0xfc25e84c51066 0x20ba022c00f105a)) (q (w 0x320c02940298052 0x13612a815f0fbe 0x15400c80450052 0x3c01c87ff0002) (w 0x367414988108053 0xb5409481ed0e92 0xee409c80350926 0x2dfc036803b016a)))))))) (q (q (q (q (q (q (w 0x2d7c1eb87a7152e 0xefc63f826f0286 0x54402a854f001a 0x98c0e187870026) (w 0x107c0a681490042 0x8600080190052 0x26943f583e30f69 0xc645b58417006a)) (q (w 0x12f463f839f16be 0x2ef44ef8021050a 0x5440a6801303aa 0x64014841f0292) (w 0x193463a40218002 0xcc29883bb0046 0xe6c0ab86bb0fbe 0x135426680dd0ffe))) (q (q (w 0xfc14a87b90a1a 0x20dc2a7800d009a 0x73459c80211086 0x3c41480130032) (w 0x101c3dc40238002 0x20bc01e804d1906 0x4010800f0046 0x4a40d387dc8047)) (q (w 0x2d41dc8139006a 0xf5c20f806d04c6 0x31fc020814316be 0x4c00c8021001a) (w 0x8c0a4814d0002 0x5440a680210086 0xb02000c0230292 0x31fc0fc81950aa6)))) (q (q (q (w 0x945de86db006a 0x2b1c48787f103aa 0x4e0078835029a 0x4c44f8059083d) (w 0x441a814d0fe2 0x12041604001801e 0x3c41d856f006a 0x20fc0b187df054e)) (q (w 0x12040d34013801e 0x40a980128033 0x860b183b48027 0x20bc2b78cc9040d) (w 0x8e41f883b107a 0x89a014c2430169 0x63c0cb80b517b6 0x1f7c04882a7053a))) (q (q (w 0x9436d883b02c6 0x54c0008013001e 0x8441740138002 0x20a402c8c948043) (w 0x400781630fbe 0x79405a400f8026 0xce0d180b48027 0x7ba01cc2410169)) (q (w 0x78c05a403b842a 0xfe11e80b4807b 0x2d2020c19f0169 0x87c05a4043847e) (w 0x13659380b4808b 0x2d2027cb2b0169 0x6a405a40538bd2 0x15e4dd80b480ab))))) (q (q (q (q (w 0x2d202cc24f0169 0x94405a405b9932 0x1b662580b480cb 0x2d203ecdb10169) (w 0xa8c05a40818636 0x22e10a8702810f 0x2d2047c18d0169 0x21e405a406180c2)) (q (w 0x25e23380b48127 0x2d2052ccd70169 0xacc05a40b3989a 0x2f611d80b48177) (w 0x2d2018c0310169 0x368405a40c185ba 0x31e21280b4818b 0x2d2065ce190169))) (q (q (w 0x271405a40cf8aa2 0x3564e880b481a7 0x2d206bc2190169 0x1a405a40d983ce) (w 0x36e6a180b480d3 0x2d206ec17d0169 0x1ac05a40e3836a 0x40a9800e80d7)) (q (w 0x3e2798be28003 0x37205ac18f16b1 0x86c14f40dd848e 0x3ae1c8838c81d3) (w 0x2077c277125d 0x36c00040f18562 0x12bc05f8afe81b7 0x32c06d80070422)))) (q (q (q (w 0x40d880130b52 0x6e00d8000817f 0x3841f8804f19d9 0x6c00080cb0026) (w 0xe4407140bf817e 0x206dc0010026 0x2a462940e1826a 0x11405d80690a6e)) (q (w 0x3cc2178c650052 0x407882ed064a 0x29341a78c46808b 0xbb4022837d15fe) (w 0x2d423040458002 0x2a605f804480d3 0x165425e837b19f1 0x14b449985ad0ef2))) (q (q (w 0x256412c80af004e 0x2a540f58b1d021e 0x287a013c0010396 0x26242968353156a) (w 0x94a05ac1c703d6 0x2d605a89330b5a 0x16cc2da812510d9 0x9243a88bdf04ba)) (q (w 0x24f407780af08a2 0x9c04d80b5125e 0x1e1c398800d064a 0x2a540f589890386) (w 0xd4a05ac1c70396 0x26242968995078e 0x237a05dc1eb163a 0x2ee05d893303b2)))))) (q (q (q (q (q (w 0x3bc32083c306a5 0x26c05d88e3127a 0x71c0068325004e 0x267c2284027816a) (w 0x1ec404d40b5921e 0x185c12f8aed05aa 0x403489330b5a 0x13c06082ca8177)) (q (w 0x1e6405d80af04b2 0x2a540f589890386 0x3419280010396 0x9e05f80a9004e) (w 0x244202cc0591799 0x9a400040a9816a 0x2360468000816b 0x205dc2e70001))) (q (q (w 0x4c00040e385de 0x2ae05580008027 0x2077c11d0001 0x43c00040f58236) (w 0x3ee08c800081ef 0x207fc1150001 0x42c00041018592 0x41608280008207)) (q (w 0x2083c1110001 0x424000410b85d6 0x43616580008213 0x2087c2cf0001) (w 0xb34000411185a2 0x45616980008227 0x2079c0f30001 0xbb4000403d807a)))) (q (q (q (w 0x4661618000822f 0x208dc2f10001 0x2934000411d858e 0x49610880008247) (w 0x202bc0570001 0x19400040f981f2 0x4a6686800080cb 0x2040c0810001)) (q (w 0x22c0004087810e 0x4be55180008117 0x2098c2350001 0x25c000413585e6) (w 0x3260648000812f 0x209cc1e90001 0xde4000413b8e96 0xc60188000827b))) (q (q (w 0x20aac3df0001 0x304000416987e2 0x31e06380008183 0x2065c0cb0001) (w 0x1dc4000416b83b6 0x33e067800082db 0x2069c0d30001 0x35c00040d581aa)) (q (w 0x27604e800081af 0x7a000c0a10001 0x13c047401f81e2 0x2860b680f9009f) (w 0x21c02ac05500d9 0x3dc085808102aa 0x2ac09b813c8103 0xfc03680f181a6))))) (q (q (q (w 0xf4079815504d6 0x210c2eb87fe81f3 0x3e407280350f1a 0x1cc44d383250102) (w 0x2fc3b281c3004a 0x1b2040c01b004e 0x5a402c40438086 0x9e040802700b3)) (q (w 0x194040c05b1841 0x44c06a8bdb022e 0x26a2032c013004e 0x32d205fc03508f6) (w 0x274c08f411797b6 0x29a09bc1f70c22 0x4dc0048133012a 0x19746a64009814a))) (q (q (w 0x27c13580390952 0x91c0218cb48073 0x105c05380390502 0x3dc08e8035017e) (w 0x7545de81c30e62 0x19407a80510012 0x3543b280a3007a 0x20d2004c013004e)) (q (w 0x944d380090f1a 0x2601a806501ca 0x23404380bd00d9 0x40408c80a30156) (w 0x26013803d0012 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15033401440),(1,936862529195171882),(2,14698537099),(4,69521499755581181923672110),(6,15705309290),(7,139104597319837),(9,15771983918),(11,107212048482320),(12,7718232089),(13,253),(14,156547669236556464984392350905939741892637),(15,15975393834817995137046),(16,1013423176460066846),(17,76171182126845789058875422),(18,432),(19,72544035688078382950760494),(20,11879456814),(21,623994626325274096917018099884),(22,14161666199),(24,8670866018389772058670),(25,127004801294382),(26,86),(27,311),(29,1053936882281431087),(30,11476754478),(31,11879653422),(32,127004935774254),(34,626470204061664436325272412206),(35,16174628910),(36,623989487246491281265695400023),(37,113647882516871697201291342),(38,12684992558),(39,98967590617134),(40,94018043199622),(41,1085495618804785198),(42,98967389003822),(43,8670987648019867975726),(44,11409440814),(45,15637749806),(46,106394770366084288149725271),(47,12765664863547799822410),(48,1085470876437258286),(49,4243161012353009704989),(51,104579758174513935638290458),(52,108205133266470459119820846),(53,132506654400558),(55,19193389082),(58,563013181917323351),(62,132503299317806),(64,76171219020304247382417454),(66,16443138203),(68,563013732679770189),(69,1053940179675463727),(70,12148170866),(71,98967590600750),(72,10604445719),(73,132506654679086),(74,134704470073458),(75,9298244509318241452078),(76,47834259308575),(77,1135039057962623004),(78,1040426082593824814),(80,11409768494),(81,1884275),(83,1099002567986659442),(84,623994323983120713863026966570),(85,873796743262683250),(86,15705333875),(87,916151800253308249208303517746),(88,134705409581170),(89,127005002620974),(90,12148170899),(91,98968060182643),(92,253978),(93,1548469),(96,12684951598),(97,11812519982),(98,8634112174271025725486),(99,15436177454),(100,15771967534),(101,1135039063265132590),(103,15772180526),(104,87421510426771),(105,873792345753042990),(106,16174653486),(107,7158183462000640540718),(108,129208052441134),(109,1058472370967797806),(110,132505043869742),(111,50029859618835),(112,15771844654),(113,16980091061),(115,7018293144695921463842028973703194),(116,1396143375430017046),(117,8670956116771672834163),(119,14698111115),(120,4584366846801696243785426157846574),(121,11611234350),(122,14698111123),(123,14698127515),(124,68312389355923179444256814),(125,14698143899),(126,122414291183444772698447894),(127,10671579275),(128,12013887643),(129,10537361547),(130,10671595675),(131,10671579283),(132,10537361555),(133,1548445),(134,12617924778),(135,12617859226),(136,103366039781530),(137,12617924762),(138,11946770586),(139,76171219020333934196359214),(141,16980091053),(142,12684976283),(143,116561924391106),(145,12617859219),(146,93468824322163),(147,7018337710537335737554467209601041),(148,123157987180574),(149,569518308734706944349917405206),(150,70730646945145091490701512),(151,120960977617055),(152,139104060088490),(153,120410819158130),(154,139099630723229),(156,1058433333942378611),(157,120410617757855),(160,157232243359766),(161,6510313560),(163,1585386926272946256),(165,454633859523945114543345161980447652306971),(167,563013182588461147),(170,12147966066),(172,67707889196797712646004758),(181,138554237567022),(183,203417369329699),(185,7600774710982698123311),(186,873792345753075846),(187,1657386792527921200),(191,873793445264703622),(194,1013426478418354370),(196,986402131405193370),(197,106394770294026689950908432),(206,132506722099345),(216,15436898419),(219,986341650546810902),(220,1062220261596219721606050283607),(222,2332729673507765141262236760924182),(225,413),(229,420),(230,416),(234,428),(236,563012082338488349),(245,424),(250,1472695771055865862),(254,2080587798),(260,990912328773484659),(272,486447589735653418),(273,960673812940915499691307376719),(276,6510313559),(283,1134986278787244048),(292,1135039055345377392),(294,62128917250127),(304,1013430326574817395),(309,98967590625448),(317,8670956116774760267930),(327,222108463186019),(333,1396172515172540441),(338,1657386792058101839),(340,1058470171944525939),(350,106394770266998495654314081),(351,8080110801832988893206),(354,14697635871),(365,129206173704365),(383,132502560841774),(385,1747451636638908488),(389,1751918947952836614),(402,128657893621806),(405,1058466322848432282),(411,103915862507635),(412,113805963755551),(417,12027736546106405347334),(420,517964540790104090),(421,70730241049186286936604787),(439,1751918948825358346),(460,995415378242396298),(462,1053962173263995018),(464,76170591763467142023053466),(475,9335115465721481019580),(511,130307833077937),(520,6510272592),(521,8855450582408893153424),(527,1892466),(529,14020088509202183315548),(532,1630431714076123171),(540,9298244509318241714380),(547,347),(554,1008926169338945623),(578,353),(590,72544183293550672729145510),(619,10671571083),(624,8855491084563197567006),(663,199018853261347),(707,131957033337000),(719,563012083009781840),(737,14020088509750865256508),(747,1585335794821423133),(771,114363102470279),(842,3514655),(859,916151799441246122774821748752),(877,3547447),(888,9298167939323516878878),(892,711649014735487006),(917,3514715),(919,1080944184179867760),(936,1585335794821431325),(937,68725987016733),(946,15705358563),(953,1585329197751697425),(966,157236001497114),(971,68725987041368),(1000,113262785183791),(1065,927821796849270862),(1069,981864992377716826),(1086,12987196947361572855838),(1101,103371201069098900751310918),(1121,1585329197751697487),(1211,132506252337354),(1220,3481959),(1230,1053962173465280650),(1235,3547423),(1263,3514721),(1265,3514703),(1273,1134987379708313724),(1274,1008886590141939808),(1282,14765744323),(1344,1135030266030686301),(1354,3449203),(1355,127007553347719),(1386,114363102060679),(1395,1711436585595797564),(1401,129207784136843),(1412,12987070839973862924367),(1422,3481963),(1433,7158142932354115649670),(1436,3416427),(1455,6510280784),(1458,6510313552),(1502,3514711),(1510,11812552750),(1512,96768432398353),(1517,16174686254),(1522,1008919575893114927),(1523,128108608487631),(1540,113260302041135),(1569,1135026963334570077),(1599,15033630809),(1609,1085491219281461295),(1613,1053962173465305226),(1630,981871590655615111),(1633,8634112174271025463430),(1635,86867861291024),(1644,8892272009660182266008),(1650,86871687036958),(1654,124806650757288),(1681,10200801303),(1684,67707889381477186628796509),(1743,8634058125025498710151),(1750,139103456174248),(1751,123709756661965),(1761,1080950781652107311),(1766,138553498501209),(1776,936857584748593199),(1781,1135039612953878697),(1797,76170370064718250629636177),(1799,131956428636249)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577394 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x260048047004d 0x112013cd9f0185 0x120c00e403981c2 0x21d44848929090e) (w 0x310c04d8ae70286 0x1e6416a81290216 0x56c705401d8386 0x55c63f8b5f0286)) (q (w 0x31fc0af87da8087 0x310c0a184230ee6 0x70c3cc87310086 0x2bc0e3800d0152) (w 0x72c54a811304b2 0x3400e81b10196 0x32c0e380a90012 0x53a00ec0390362))) (q (q (w 0x1a448089330b5a 0x96416a81108087 0x924057893d0b86 0x341928043120a) (w 0x70c3cc81b10196 0x72c54a81eb1312 0x760048039003a 0xfc01cc0271985)) (q (w 0x31c004815504d6 0x28400e801301e6 0x10e15288da803b 0x70c398805d0069) (w 0x7600e80090036 0x7600e80e10649 0x2e4378887d1085 0x70c39880e50012)))) (q (q (q (w 0x20fa004c01b003a 0x944d3800900de 0x13a004c01d01ca 0x15a022c0e30236) (w 0x39405c404795e6 0x2441a801d00af 0x230c214814a8013 0x70c39883e1049a)) (q (w 0x7ac58e81d513c6 0x760e187670086 0x13a021c12b11ad 0x5ac00985c10262) (w 0x45a027c00901aa 0x354032cbdb0102 0x26027801b0012 0x13e0a681510579))) (q (q (w 0x3843b280f90141 0x1a600480a301f6 0xf5c0348485028d 0xefc06c803107a6) (w 0x192c00040318012 0x19b2000c03102d6 0x33b42e482db0732 0x36b4086808d0162)) (q (w 0x402380c902d6 0x4c06c80e1179a 0x19aa000c0690146 0xf44096839d0766) (w 0xffc1db40319936 0x330c0138c9b0062 0x11540338dcc804f 0x7540a183d70e56))))) (q (q (q (q (w 0x39401a8a810822 0x51408e8027020a 0x3144ce8cc3005e 0x240348001018e) (w 0x13a013c001064a 0x9c00d81c30e62 0x4192800900d2 0x2602a808e8003)) (q (w 0x9e0c28607023d 0x1d94050803d01e1 0x22018c0a301c2 0xc4079804782aa) (w 0xc22018c0a10146 0x13e19b80b70506 0xe601e80130071 0x12c03981650f6d))) (q (q (w 0x24402181fd01da 0x1e1c06b810b006a 0x58c01c80230386 0x3cc0aa826b007e) (w 0xc4051801b0026 0x3cc05180470002 0x20cc27082208047 0xc641e8843105e)) (q (w 0x3cc011801b00c9 0x3a011c0a10026 0x48c0868121010a 0x31c0118001008a) (w 0x3e0b5801301b6 0x31c0ae8cbd1985 0x29c04a80088073 0x36bc06980270266)))) (q (q (q (w 0x404079876501ea 0x401180a3001e 0x2401c80008013 0x162004c00f0046) (w 0x20ea004c0090146 0x2407280b90042 0x2004c0010046 0x1f22000c00902a6)) (q (w 0xfc06140098d6e 0x2ec007c26b0082 0x86089800101e6 0x226c22a84210131) (w 0x8e0ea8bbd006a 0x15ac1b8805b0b0d 0x9e019834d07a6 0x1272010c0210229))) (q (q (w 0xcc1a68a970306 0x4c00080d3016e 0x3e05a800e8073 0x407980210072) (w 0x277c02e83248073 0x574093403f83aa 0xc40148009007e 0x96401a834b009e)) (q (w 0x6c010803d038e 0x72c54a81d50e56 0x3cc00780130072 0x2aa007c0010042) (w 0xf4079800f008e 0x44a007c0a10042 0x37ac13580c100fa 0x3cc00780010036)))))) (q (q (q (q (q (w 0x14c1e9400f8026 0x86019834d0ad6 0xd22007c00f0141 0x2e441988430996) (w 0x3d4018c01b0136 0xd401380d30212 0x39400980ad0002 0x5942094027801e)) (q (w 0x12f41bd84b30412 0x7642118595064a 0x1ffc00d88430b5a 0x2e441f883d105e) (w 0x1e640e380e501ee 0x9c0f58b1d0386 0x39a019c013001e 0x1cac01980350f1a))) (q (q (w 0x39401381d50d2a 0x34a013c013001e 0x9c00780f500d6 0x157c01540338002) (w 0x336404b85ef02ce 0x6c0008bdb00c2 0x8413580d30212 0x3cc00080dd0126)) (q (w 0x4c056800f023a 0x15c0074021804e 0x9c22380e6804f 0x4c00780e5006a) (w 0x420f80210066 0x2cc05c86f88027 0x407a80ef0043 0x9e009800f01ca)))) (q (q (q (w 0x39408481030041 0x39400080350062 0x3e0138013001e 0x3c5ed80131799) (w 0x107a007c001083e 0x40798013813a 0x1340874021801e 0x40078021013a)) (q (w 0x512010c001083e 0x2cc0bf4027805a 0x41c07f800101e6 0x40108013001e) (w 0x10140c54001801e 0x3e1e983d71926 0x363ea81650019 0x1faa009c083198d))) (q (q (w 0x175c00c88d902c6 0x56c4ef880d006a 0x6c4738c0903aa 0x4a010c00100fe) (w 0x56c3ff88310bae 0x8442181d513be 0x4e00d80011812 0x860db8163122d)) (q (w 0x24240de8161122d 0x1f6c00c87fd0042 0x21d401a80cd00e2 0x861df854f0002) (w 0x37c1a1816f03e9 0x8c22a835908b6 0xd40e58a9502b2 0x1d407e828e8057))))) (q (q (q (q (w 0xac0b287bb0f96 0x39409f832b006a 0x153c0ea80b90d2a 0x1ec03b8021077e) (w 0x400d801300e2 0xa016c0a30b12 0x167c0bb83d7042e 0xe0e187670b5a)) (q (w 0xdec12c80e90b29 0x400281890116 0x73459c80250db6 0xc2c2638302800b) (w 0x99421185770112 0x59400482370f96 0x150429780050056 0xefc2a780030b5a))) (q (q (w 0x70c3cc807b00ee 0x73459c81cb152a 0x4fc038800d01ca 0x4c010802d0172) (w 0xe00080a30036 0x5944898e0f0671 0x4c00080031b86 0x10145f3819c8007)) (q (w 0x140db87cc800b 0x157c6f0400580e2 0x1004130843902ca 0xd4066801b000a) (w 0x40518013005a 0xcd400740058006 0x70c011873100e2 0xdec03187ca8013)))) (q (q (q (w 0x1c44bb81650f6e 0xd4002800902ba 0x4c00d80010006 0x175c0ab87fe8007) (w 0x1cc400c87df19ca 0xc42181c31062 0x5d409240038036 0x2dc0c3803a800b)) (q (w 0x22a004c08b024a 0x2c244fa400d9666 0x216c4f988530e5e 0xc09c8004801f) (w 0x260038008800b 0x6c0a4804917c9 0x40a8814d006a 0x15940d840138006))) (q (q (w 0xe8419382a904f6 0x75200cc01b0722 0xd463f8a810372 0x6c0a480130032) (w 0x16002800301a2 0x2d94395805f11f5 0xf541eb837b03aa 0x3ac0178ad51502)) (q (w 0x5240028007028a 0xd400d80130006 0xc26b800c800b 0x135c00480050002) (w 0x160018001000a 0x20443f7847d0ea1 0xd2439888fb1212 0x414540814d0386))))))) (q (q (q (q (q (w 0xd400280e501f6 0xa002c0030036 0x107c001c00502a6 0x1e00f8024800b) (w 0x2402004c0370535 0x24cc63f890f0f2e 0x7c15f890e801b 0xc01a809118fe)) (q (w 0x4e0028001004a 0x4c0068d23003d 0x6c0018001004a 0x1c000400d800a) (w 0x5943e940078006 0x34691800700e2 0x20c2006c0050002 0x343ef883b0012))) (q (q (w 0x243a006c0050002 0x122004c7f10012 0xd400d814902a2 0x4bc07d8027001a) (w 0x240a184bd1502 0x6c01a8c7f000a 0x54c00681490002 0x3340034001801a)) (q (w 0x55c0004005921e 0x160028834800f 0x210c3ff847b0ea5 0x1c01a801b058a) (w 0xc01a841f000a 0x107c11480048013 0x1c5408003006a 0x40a680090036)))) (q (q (q (w 0x2c000c00102c6 0x1618b80008007 0x2003c3130001 0x5400040098022) (w 0x3618a80008017 0x2008c84d0001 0x2c0284013917a 0x200ac0090006)) (q (w 0xa400b40198fa2 0x20b400c8073179a 0x540018001115e 0x3c09a8d288037) (w 0x1cbc45c83e116ca 0x4ec0ea89df115e 0xc00480150036 0x400680050016))) (q (q (w 0x281425e8b64800b 0x88a007c0011172 0x2d9400e814106de 0x1e400788b5049a) (w 0x22e41f081d50d2a 0x231c416872f115e 0x4c0088019019e 0x2c00180090002)) (q (w 0x1cc0b28016801f 0x441680030002 0x54c00088af001e 0x5cc00d4005800a) (w 0x2600580030012 0xbfc00b8bdb17a1 0x445780050012 0x1c1ea8003002a))))) (w 0x1a 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h7 h27 h31 h55 h59 h60 h61 h80 h91 h95 h96 h107 h123 h124 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577394 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3941,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u18 Z1094 18),Z2045,(R u123 Z2940 123)⟩,⟨⟨(R u7 Z323 7),(R Z4023 u107 107),(R u7 Z323 7),(R u7 Z323 7)⟩,(R u18 Z1303 18),(R u60 Z2233 60),Z3318⟩,⟨⟨Z638,Z4127,Z638,Z638⟩,Z1551,(R u63 Z2388 63),Z3651⟩,⟨(R u82 Z906 82),Z1866,Z2692,Z3848⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3960,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1176 u71 71) u95 95),Z2076,Z2990⟩,⟨⟨(R u65 Z443 65),Z4057,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1394,Z2294,Z3432⟩,⟨⟨Z666,Z4145,Z666,Z666⟩,(R u98 Z1730 98),(R Z2461 u16 16),Z3722⟩,⟨Z953,(R u34 Z1906 34),(R (R Z2747 u119 119) u125 125),Z3877⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3978,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1215,(R u34 Z2128 34),(R u60 Z3091 60)⟩,⟨⟨Z519,Z4091,Z519,Z519⟩,(R (R Z1473 u31 31) u61 61),Z2331,Z3505⟩,⟨(R (R Z747 u16 16) u31 31),Z1768,(R u34 (R u18 Z2557 18) 34),Z3773⟩,⟨(R u82 Z1011 82),Z1959,Z2781,Z3902⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4002,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u27 Z1247 27),Z2177,Z3222⟩,⟨⟨(R Z590 u16 16),Z4109,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1520,Z2359,Z3593⟩,⟨(R u80 Z821 80),(R u34 Z1811 34),(R u123 Z2629 123),Z3816⟩,⟨Z1058,Z2019,(R Z2884 u55 55),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3947,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1109 82),Z2053,Z2947⟩,⟨⟨(R Z379 u16 16),Z4027,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u82 Z1323 82),Z2241,Z3325⟩,⟨⟨Z650,Z4132,Z650,Z650⟩,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R u63 Z2396 63),Z3682⟩,⟨(R u82 Z912 82),Z1875,Z2700,Z3859⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3965,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2086,Z3010⟩,⟨⟨(R u65 Z450 65),Z4061,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u60 Z1414 60),(R Z2302 u61 61),Z3445⟩,⟨⟨Z681,Z4151,Z681,Z681⟩,(R u98 Z1736 98),(R (R Z2482 u111 111) u128 128),Z3737⟩,⟨Z970,(R u34 Z1916 34),(R (R Z2752 u119 119) u125 125),Z3881⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3985,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u96 Z1222 96),(R u98 Z2148 98),(R u60 (R Z3096 u59 59) 60)⟩,⟨⟨Z525,Z4095,Z525,Z525⟩,Z1490,Z2337,Z3539⟩,⟨(R u96 (R u80 Z806 80) 96),Z1779,(R u98 (R u82 Z2583 82) 98),Z3787⟩,⟨Z1025,(R Z1979 u55 55),Z2788,(R Z3907 u107 107)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4007,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1267,Z2188,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z620,(R Z4114 u107 107),Z620,Z620⟩,(R u96 Z1528 96),Z2364,Z3602⟩,⟨Z830,(R u98 Z1827 98),(R u123 Z2640 123),Z3827⟩,⟨Z1069,Z2026,Z2904,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3951,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1121 82),Z2059,(R u123 Z2954 123)⟩,⟨⟨(R u1 Z417 1),Z4031,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1334 82),Z2267,Z3333⟩,⟨⟨Z656,Z4136,Z656,Z656⟩,(R u34 (R u1 Z1669 1) 34),(R u63 Z2402 63),Z3688⟩,⟨(R u27 Z922 27),Z1892,(R (R Z2721 u55 55) u61 61),Z3863⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3970 u107 107),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1188,Z2097,(R Z3017 u124 124)⟩,⟨⟨Z471,(R Z4081 u107 107),Z471,Z471⟩,Z1447,Z2320,Z3463⟩,⟨⟨(R Z695 u16 16),Z4155,(R Z695 u16 16),(R Z695 u16 16)⟩,(R u98 Z1742 98),Z2512,Z3758⟩,⟨(R u18 Z982 18),(R u98 Z1936 98),Z2757,Z3885⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3993,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u96 Z1226 96),(R u98 Z2157 98),Z3196⟩,⟨⟨Z539,Z4101,Z539,Z539⟩,(R Z1498 u125 125),Z2343,Z3572⟩,⟨(R u96 (R u80 Z811 80) 96),Z1795,Z2598,Z3794⟩,⟨Z1038,(R (R (R Z2008 u71 71) u111 111) u119 119),Z2804,Z3911⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4011,(R u7 Z308 7),(R u7 Z308 7)⟩,(R Z1283 u91 91),(R Z2196 u59 59),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z625,(R Z4118 u107 107),Z625,Z625⟩,Z1535,Z2369,Z3632⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1837 98),Z2653,Z3831⟩,⟨Z1074,Z2030,(R (R Z2910 u119 119) u128 128),Z3931⟩⟩⟩,⟨⟨⟨⟨Z88,Z3955,Z88,Z88⟩,(R u7 Z1135 7),Z2065,(R u60 Z2968 60)⟩,⟨⟨(R u1 Z424 1),Z4053,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R (R u27 Z1363 27) u31 31) u59 59),Z2276,Z3341⟩,⟨⟨Z660,Z4141,Z660,Z660⟩,(R u98 (R u65 Z1695 65) 98),(R Z2457 u16 16),Z3706⟩,⟨(R u27 Z937 27),Z1900,Z2732,Z3873⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3974,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u96 Z1210 96),Z2117,(R u60 Z3085 60)⟩,⟨⟨(R Z507 u66 66),Z4086,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1464,(R Z2327 u125 125),Z3493⟩,⟨⟨(R u80 Z713 80),Z4161,(R u80 Z713 80),(R u80 Z713 80)⟩,Z1763,Z2538,Z3762⟩,⟨(R u82 Z998 82),(R u98 Z1943 98),Z2768,Z3897⟩⟩,⟨⟨⟨Z249,Z3997,Z249,Z249⟩,Z1235,Z2171,(R Z3200 u61 61)⟩,⟨⟨(R (R Z563 u91 91) u107 107),Z4105,(R (R Z563 u91 91) u107 107),(R (R Z563 u91 91) u107 107)⟩,Z1507,Z2351,Z3578⟩,⟨(R u80 Z816 80),(R u34 Z1801 34),(R (R Z2619 u55 55) u59 59),Z3806⟩,⟨Z1046,Z2013,Z2872,Z3915⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4018,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u18 Z1290 18),Z2228,(R u63 (R u60 Z3269 60) 63)⟩,⟨⟨Z631,(R Z4123 u107 107),Z631,Z631⟩,(R u96 Z1541 96),Z2377,Z3639⟩,⟨(R u82 (R u65 Z866 65) 82),Z1850,(R u60 Z2665 60),Z3837⟩,⟨(R u18 Z1082 18),Z2041,(R (R Z2933 u59 59) u61 61),Z3936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3942,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1103 82),Z2046,(R u123 Z2941 123)⟩,⟨⟨Z353,Z4024,Z353,Z353⟩,(R u82 Z1316 82),(R u60 Z2235 60),Z3319⟩,⟨⟨Z643,Z4128,Z643,Z643⟩,(R u96 (R u80 Z1644 80) 96),(R u63 Z2390 63),Z3661⟩,⟨(R u82 Z907 82),Z1867,(R Z2695 u124 124),Z3849⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3961,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1177 u95 95) u119 119),Z2077,Z2997⟩,⟨⟨(R u65 Z446 65),Z4058,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u60 (R u27 Z1398 27) 60),(R Z2297 u61 61),Z3434⟩,⟨⟨Z671,Z4146,Z671,Z671⟩,(R u98 Z1731 98),(R u80 Z2474 80),Z3724⟩,⟨Z962,(R u34 Z1910 34),(R (R Z2748 u119 119) u125 125),Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3980,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u96 Z1216 96),(R u34 Z2131 34),(R u60 (R Z3092 u59 59) 60)⟩,⟨⟨(R u27 Z520 27),Z4092,(R u27 Z520 27),(R u27 Z520 27)⟩,Z1478,Z2332,Z3524⟩,⟨(R u80 Z751 80),Z1769,(R u34 (R u18 Z2560 18) 34),Z3774⟩,⟨(R u82 Z1012 82),(R u7 Z1962 7),Z2782,Z3904⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4003,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u27 Z1248 27),Z2179,Z3223⟩,⟨⟨Z615,Z4110,Z615,Z615⟩,(R Z1521 u32 32),Z2361,Z3594⟩,⟨(R u96 (R u80 Z822 80) 96),(R u34 Z1813 34),Z2630,Z3817⟩,⟨Z1063,Z2020,Z2897,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3948,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1113 82),Z2054,Z2948⟩,⟨⟨(R u80 Z399 80),Z4028,(R u80 Z399 80),(R u80 Z399 80)⟩,(R u82 Z1325 82),(R u60 Z2242 60),Z3327⟩,⟨⟨Z652,Z4133,Z652,Z652⟩,(R u34 (R u1 Z1663 1) 34),(R u63 Z2398 63),Z3683⟩,⟨(R u82 Z914 82),Z1880,Z2706,Z3860⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3967,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1182,Z2088,(R Z3012 u124 124)⟩,⟨⟨(R u65 Z452 65),Z4062,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u96 Z1432 96),Z2307,Z3452⟩,⟨⟨Z690,Z4152,Z690,Z690⟩,(R u98 Z1737 98),Z2488,Z3739⟩,⟨(R u18 Z972 18),(R u34 Z1917 34),Z2753,Z3882⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3986,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u96 Z1223 96),(R u98 Z2151 98),Z3177⟩,⟨⟨(R u27 Z529 27),Z4096,(R u27 Z529 27),(R u27 Z529 27)⟩,(R (R Z1495 u95 95) u125 125),Z2339,Z3540⟩,⟨(R u80 Z808 80),Z1782,(R u98 (R u82 Z2586 82) 98),Z3789⟩,⟨Z1027,Z1985,Z2793,Z3908⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4008,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1268,(R Z2191 u59 59),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z621,(R Z4115 u107 107),Z621,Z621⟩,(R u96 Z1529 96),Z2365,Z3604⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1828 98),(R Z2643 u119 119),Z3828⟩,⟨Z1070,Z2027,(R (R Z2906 u119 119) u128 128),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3952,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1126,Z2060,(R Z2963 u125 125)⟩,⟨⟨(R u1 Z420 1),Z4033,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1337,(R (R Z2272 u107 107) u124 124),Z3335⟩,⟨⟨Z657,Z4137,Z657,Z657⟩,(R u98 (R u65 Z1689 65) 98),Z2435,Z3697⟩,⟨(R u27 Z926 27),Z1893,(R (R Z2722 u55 55) u61 61),Z3864⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3971,(R Z139 u71 71),(R Z139 u71 71)⟩,Z1189,Z2109,(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z472,(R Z4082 u107 107),Z472,Z472⟩,Z1452,(R (R Z2323 u111 111) u125 125),Z3465⟩,⟨⟨(R u80 Z699 80),Z4157,(R u80 Z699 80),(R u80 Z699 80)⟩,(R u98 (R Z1745 u66 66) 98),Z2513,Z3759⟩,⟨(R u18 Z983 18),(R u98 Z1937 98),Z2761,Z3886⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3994,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1227,(R u98 Z2160 98),Z3197⟩,⟨⟨Z543,Z4102,Z543,Z543⟩,(R (R Z1499 u95 95) u125 125),Z2344,Z3574⟩,⟨(R u96 (R u80 Z813 80) 96),(R Z1796 u107 107),Z2604,Z3801⟩,⟨Z1039,(R (R (R Z2009 u71 71) u111 111) u119 119),Z2805,Z3912⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4012,(R u7 Z309 7),(R u7 Z309 7)⟩,(R Z1285 u91 91),Z2223,(R u63 (R u60 Z3265 60) 63)⟩,⟨⟨Z626,(R Z4119 u107 107),Z626,Z626⟩,Z1536,Z2371,Z3633⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1838 98),(R u60 Z2655 60),Z3832⟩,⟨Z1075,Z2031,Z2912,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3956,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u7 Z1141 7),Z2067,(R u60 Z2969 60)⟩,⟨⟨(R u1 Z426 1),(R Z4054 u107 107),(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R (R u27 Z1364 27) u31 31) u59 59),Z2281,Z3352⟩,⟨⟨Z663,Z4142,Z663,Z663⟩,(R u34 Z1719 34),(R Z2458 u16 16),Z3716⟩,⟨Z940,Z1901,Z2733,Z3874⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3975,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1212,(R u34 Z2119 34),(R u60 Z3086 60)⟩,⟨⟨Z512,Z4088,Z512,Z512⟩,(R (R Z1469 u31 31) u61 61),(R (R Z2328 u111 111) u125 125),Z3495⟩,⟨⟨Z722,Z4162,Z722,Z722⟩,Z1764,Z2539,Z3763⟩,⟨(R u82 Z1000 82),(R u98 Z1948 98),Z2776,Z3898⟩⟩,⟨⟨⟨Z261,Z3998,Z261,Z261⟩,(R u27 Z1236 27),Z2172,(R Z3201 u61 61)⟩,⟨⟨(R (R Z564 u91 91) u107 107),Z4106,(R (R Z564 u91 91) u107 107),(R (R Z564 u91 91) u107 107)⟩,Z1508,Z2356,Z3579⟩,⟨(R u96 (R u80 Z817 80) 96),(R u34 Z1802 34),(R (R Z2620 u55 55) u59 59),Z3809⟩,⟨Z1051,Z2014,(R Z2880 u55 55),Z3917⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4020,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u18 Z1293 18),(R u60 Z2229 60),(R u63 (R u60 Z3270 60) 63)⟩,⟨⟨Z632,Z4124,Z632,Z632⟩,(R u96 Z1542 96),Z2380,Z3641⟩,⟨(R u18 (R Z900 u2 2) 18),Z1852,Z2670,Z3839⟩,⟨(R u18 Z1083 18),Z2042,(R (R Z2934 u59 59) u61 61),Z3937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3943,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1107 82),Z2047,(R u123 Z2942 123)⟩,⟨⟨(R u7 Z359 7),Z4025,(R u7 Z359 7),(R u7 Z359 7)⟩,(R u82 Z1319 82),Z2236,Z3321⟩,⟨⟨Z647,Z4129,Z647,Z647⟩,(R u96 (R u80 Z1646 80) 96),(R u63 Z2392 63),Z3670⟩,⟨(R u82 Z909 82),Z1872,(R Z2697 u124 124),Z3854⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3962,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2080,Z2998⟩,⟨⟨(R u65 Z447 65),Z4059,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u60 (R u27 Z1403 27) 60),(R Z2299 u61 61),Z3437⟩,⟨⟨Z677,Z4147,Z677,Z677⟩,(R u98 Z1732 98),(R u80 Z2476 80),Z3733⟩,⟨(R Z964 u91 91),(R u34 Z1911 34),(R (R Z2750 u119 119) u125 125),Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3981,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u96 Z1217 96),(R u34 Z2134 34),(R u60 (R Z3093 u59 59) 60)⟩,⟨⟨(R u27 Z522 27),Z4093,(R u27 Z522 27),(R u27 Z522 27)⟩,Z1479,Z2333,Z3525⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),Z1770,(R u34 (R u18 Z2561 18) 34),Z3784⟩,⟨Z1021,(R u7 Z1965 7),Z2783,Z3905⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4005,(R u7 Z302 7),(R u7 Z302 7)⟩,(R u27 Z1251 27),Z2181,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z618,Z4111,Z618,Z618⟩,(R Z1526 u32 32),Z2362,Z3595⟩,⟨(R u96 (R u80 Z823 80) 96),(R u34 Z1815 34),(R u123 Z2634 123),Z3823⟩,⟨Z1064,Z2021,Z2898,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3949,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1115 82),Z2056,(R u123 Z2952 123)⟩,⟨⟨(R Z402 u71 71),Z4029,(R Z402 u71 71),(R Z402 u71 71)⟩,(R u82 Z1329 82),(R u60 Z2243 60),Z3328⟩,⟨⟨Z653,Z4134,Z653,Z653⟩,(R u34 (R u1 Z1666 1) 34),(R u63 Z2399 63),Z3684⟩,⟨(R u82 (R Z916 u66 66) 82),Z1881,Z2707,Z3861⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3968,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1185,Z2089,(R Z3013 u124 124)⟩,⟨⟨Z459,Z4064,Z459,Z459⟩,(R u96 Z1437 96),Z2309,Z3460⟩,⟨⟨(R Z693 u16 16),Z4153,(R Z693 u16 16),(R Z693 u16 16)⟩,(R u98 Z1739 98),Z2499,Z3745⟩,⟨(R u18 Z974 18),(R u34 Z1922 34),Z2755,Z3883⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3990,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1224,(R u98 Z2152 98),Z3194⟩,⟨⟨(R u27 Z531 27),Z4097,(R u27 Z531 27),(R u27 Z531 27)⟩,(R (R Z1496 u95 95) u125 125),Z2341,Z3543⟩,⟨(R u96 (R u80 Z809 80) 96),Z1791,(R u98 (R u82 Z2587 82) 98),Z3791⟩,⟨Z1032,(R (R Z2005 u111 111) u119 119),Z2794,Z3909⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4009,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1280,(R Z2193 u59 59),(R Z3228 u125 125)⟩,⟨⟨Z622,(R Z4116 u107 107),Z622,Z622⟩,(R u96 Z1530 96),Z2367,Z3613⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1829 98),Z2647,Z3829⟩,⟨Z1071,Z2028,(R (R Z2907 u119 119) u128 128),(R Z3929 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3953,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1129,Z2063,Z2965⟩,⟨⟨(R u1 Z421 1),Z4051,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u27 Z1343 27),(R (R Z2273 u107 107) u124 124),Z3337⟩,⟨⟨Z658,Z4138,Z658,Z658⟩,(R u98 (R u65 Z1692 65) 98),Z2446,Z3703⟩,⟨(R u27 Z934 27),Z1894,(R (R Z2724 u55 55) u61 61),Z3866⟩⟩,⟨⟨⟨Z141,Z3972,Z141,Z141⟩,Z1192,(R Z2112 u107 107),(R (R u123 (R (R Z3068 u91 91) u107 107) 123) u124 124)⟩,⟨⟨Z498,Z4084,Z498,Z498⟩,Z1453,(R (R Z2325 u111 111) u125 125),Z3467⟩,⟨⟨(R u80 Z700 80),Z4158,(R u80 Z700 80),(R u80 Z700 80)⟩,Z1746,Z2525,Z3760⟩,⟨(R u18 Z985 18),(R u98 Z1938 98),Z2762,Z3895⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3995 u107 107),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u96 Z1228 96),(R u98 Z2163 98),(R Z3198 u61 61)⟩,⟨⟨(R (R Z561 u91 91) u107 107),(R Z4103 u107 107),(R (R Z561 u91 91) u107 107),(R (R Z561 u91 91) u107 107)⟩,Z1500,Z2345,Z3575⟩,⟨(R u80 Z814 80),Z1799,(R (R Z2615 u55 55) u59 59),Z3803⟩,⟨Z1043,(R (R (R Z2010 u71 71) u111 111) u119 119),Z2859,Z3913⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4015,(R u7 Z310 7),(R u7 Z310 7)⟩,(R Z1287 u91 91),Z2224,(R u63 Z3266 63)⟩,⟨⟨Z628,(R Z4120 u107 107),Z628,Z628⟩,(R u96 Z1538 96),Z2374,Z3635⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1839 98),(R u60 Z2656 60),Z3833⟩,⟨Z1076,Z2039,Z2920,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3957,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1151 u31 31) u55 55),Z2070,(R u60 Z2977 60)⟩,⟨⟨(R u65 Z437 65),Z4055,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R (R u27 Z1366 27) u31 31) u59 59),Z2283,Z3385⟩,⟨⟨Z664,Z4143,Z664,Z664⟩,(R u34 Z1723 34),(R Z2459 u16 16),Z3718⟩,⟨Z949,Z1903,Z2736,Z3875⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3976,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u96 Z1213 96),(R u34 Z2122 34),(R u60 Z3089 60)⟩,⟨⟨(R u27 Z515 27),Z4089,(R u27 Z515 27),(R u27 Z515 27)⟩,(R (R Z1470 u31 31) u61 61),Z2329,Z3496⟩,⟨⟨Z724,Z4164,Z724,Z724⟩,Z1765,Z2541,Z3764⟩,⟨(R u82 Z1007 82),(R u98 Z1950 98),Z2778,Z3899⟩⟩,⟨⟨⟨Z262,Z3999,Z262,Z262⟩,(R u27 Z1239 27),Z2174,Z3220⟩,⟨⟨Z565,Z4107,Z565,Z565⟩,Z1509,Z2357,Z3589⟩,⟨(R u96 (R u80 Z819 80) 96),(R u34 Z1803 34),(R u123 Z2622 123),Z3810⟩,⟨Z1053,Z2016,(R Z2881 u55 55),Z3918⟩⟩,⟨⟨⟨(R u7 Z318 7),Z4021,(R u7 Z318 7),(R u7 Z318 7)⟩,(R u18 Z1297 18),Z2230,(R u63 Z3272 63)⟩,⟨⟨Z633,Z4125,Z633,Z633⟩,Z1545,Z2381,Z3642⟩,⟨(R u82 Z901 82),Z1854,Z2679,Z3840⟩,⟨(R u18 Z1087 18),Z2043,(R (R Z2935 u59 59) u61 61),Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3945,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1108 82),Z2051,Z2946⟩,⟨⟨(R u7 Z363 7),Z4026,(R u7 Z363 7),(R u7 Z363 7)⟩,(R u82 Z1322 82),(R u60 Z2240 60),Z3323⟩,⟨⟨Z648,Z4130,Z648,Z648⟩,(R u96 (R u80 Z1649 80) 96),(R u63 Z2394 63),Z3680⟩,⟨(R u82 Z910 82),Z1874,(R Z2699 u124 124),Z3858⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3963,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2083,Z3001⟩,⟨⟨(R u65 Z449 65),Z4060,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u60 (R u27 Z1404 27) 60),(R Z2300 u61 61),Z3439⟩,⟨⟨Z678,Z4148,Z678,Z678⟩,(R u98 Z1735 98),(R u80 Z2479 80),Z3735⟩,⟨(R Z967 u91 91),(R u34 Z1912 34),(R Z2751 u125 125),Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3982,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1218,(R u98 Z2145 98),(R u60 (R Z3094 u59 59) 60)⟩,⟨⟨(R u27 Z524 27),Z4094,(R u27 Z524 27),(R u27 Z524 27)⟩,Z1481,Z2335,Z3538⟩,⟨(R u80 Z804 80),Z1778,(R u98 (R u82 Z2577 82) 98),Z3786⟩,⟨Z1023,(R u7 Z1971 7),Z2787,Z3906⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4006,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1260,Z2183,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z619,Z4113,Z619,Z619⟩,(R u96 Z1527 96),Z2363,Z3596⟩,⟨(R u80 Z825 80),(R u98 Z1826 98),(R u123 Z2635 123),Z3826⟩,⟨Z1065,Z2025,Z2901,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3950 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1120 82),Z2057,(R u123 Z2953 123)⟩,⟨⟨(R u1 Z415 1),Z4030,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u82 Z1332 82),Z2262,Z3331⟩,⟨⟨Z654,Z4135,Z654,Z654⟩,(R u34 (R u1 Z1668 1) 34),(R u63 Z2401 63),Z3686⟩,⟨Z917,Z1886,Z2710,Z3862⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3969,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1186,Z2096,(R Z3015 u124 124)⟩,⟨⟨Z460,Z4080,Z460,Z460⟩,(R (R Z1444 u91 91) u124 124),Z2311,Z3462⟩,⟨⟨(R Z694 u16 16),Z4154,(R Z694 u16 16),(R Z694 u16 16)⟩,(R u98 Z1740 98),Z2511,Z3756⟩,⟨(R u18 Z981 18),(R u98 Z1932 98),Z2756,Z3884⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3992,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u96 Z1225 96),(R u98 Z2154 98),Z3195⟩,⟨⟨(R u27 Z532 27),Z4098,(R u27 Z532 27),(R u27 Z532 27)⟩,(R (R Z1497 u95 95) u125 125),Z2342,Z3560⟩,⟨(R u80 Z810 80),(R Z1794 u107 107),Z2594,Z3792⟩,⟨Z1037,(R (R Z2007 u71 71) u119 119),Z2802,Z3910⟩⟩,⟨⟨⟨(R u7 Z307 7),Z4010,(R u7 Z307 7),(R u7 Z307 7)⟩,(R Z1282 u91 91),(R Z2195 u59 59),(R u63 Z3235 63)⟩,⟨⟨Z624,(R Z4117 u107 107),Z624,Z624⟩,Z1533,Z2368,Z3620⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1836 98),(R u60 Z2652 60),Z3830⟩,⟨Z1072,Z2029,(R (R Z2909 u119 119) u128 128),Z3930⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3954,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u7 Z1132 7),Z2064,(R u60 Z2966 60)⟩,⟨⟨(R u1 Z423 1),Z4052,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u27 Z1349 27),(R (R Z2274 u107 107) u124 124),Z3339⟩,⟨⟨Z659,Z4140,Z659,Z659⟩,(R u98 (R u65 Z1694 65) 98),Z2456,Z3704⟩,⟨(R u27 Z935 27),Z1898,(R (R Z2726 u55 55) u61 61),Z3868⟩⟩,⟨⟨⟨Z158,Z3973,Z158,Z158⟩,Z1198,(R Z2114 u107 107),(R u60 Z3084 60)⟩,⟨⟨(R Z506 u66 66),Z4085,(R Z506 u66 66),(R Z506 u66 66)⟩,Z1455,(R (R Z2326 u111 111) u125 125),Z3488⟩,⟨⟨(R u80 Z701 80),Z4159,(R u80 Z701 80),(R u80 Z701 80)⟩,Z1751,Z2537,Z3761⟩,⟨(R u82 Z997 82),(R u98 Z1942 98),Z2767,Z3896⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z3996 u107 107),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1231,Z2166,(R Z3199 u61 61)⟩,⟨⟨(R (R Z562 u91 91) u107 107),Z4104,(R (R Z562 u91 91) u107 107),(R (R Z562 u91 91) u107 107)⟩,Z1506,Z2348,Z3577⟩,⟨(R u96 (R u80 Z815 80) 96),(R u34 Z1800 34),(R (R Z2616 u55 55) u59 59),Z3805⟩,⟨Z1044,Z2011,Z2871,Z3914⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4016,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1288,(R u60 Z2226 60),(R u63 Z3267 63)⟩,⟨⟨Z630,(R Z4121 u107 107),Z630,Z630⟩,(R u96 Z1539 96),Z2375,Z3637⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1841 98),(R u60 Z2664 60),Z3835⟩,⟨(R u18 Z1077 18),Z2040,Z2922,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3958,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1156,Z2074,(R u60 Z2978 60)⟩,⟨⟨(R u65 Z440 65),Z4056,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R (R u27 Z1367 27) u31 31) u59 59),Z2285,Z3399⟩,⟨⟨Z665,Z4144,Z665,Z665⟩,(R u34 (R Z1729 u2 2) 34),(R Z2460 u16 16),Z3719⟩,⟨Z950,Z1905,Z2745,Z3876⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3977,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1214,(R u34 Z2125 34),(R u60 Z3090 60)⟩,⟨⟨(R u27 Z518 27),Z4090,(R u27 Z518 27),(R u27 Z518 27)⟩,(R (R Z1471 u31 31) u61 61),Z2330,Z3500⟩,⟨⟨(R u7 Z735 7),Z4166,(R u7 Z735 7),(R u7 Z735 7)⟩,Z1766,(R u34 (R u18 Z2551 18) 34),Z3765⟩,⟨(R u82 Z1009 82),Z1958,Z2779,Z3900⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4000,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1245,Z2175,Z3221⟩,⟨⟨(R Z588 u16 16),Z4108,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1510,Z2358,Z3591⟩,⟨(R u96 (R u80 Z820 80) 96),(R u34 Z1810 34),(R u123 Z2628 123),Z3813⟩,⟨Z1057,Z2017,(R Z2883 u55 55),Z3919⟩⟩,⟨⟨⟨(R u7 Z320 7),Z4022,(R u7 Z320 7),(R u7 Z320 7)⟩,(R u18 Z1299 18),(R u60 Z2231 60),Z3317⟩,⟨⟨Z634,Z4126,Z634,Z634⟩,Z1546,(R u63 Z2385 63),Z3644⟩,⟨(R u82 Z902 82),Z1860,Z2680,Z3841⟩,⟨(R u18 Z1089 18),Z2044,(R (R Z2938 u59 59) u61 61),Z3940⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
