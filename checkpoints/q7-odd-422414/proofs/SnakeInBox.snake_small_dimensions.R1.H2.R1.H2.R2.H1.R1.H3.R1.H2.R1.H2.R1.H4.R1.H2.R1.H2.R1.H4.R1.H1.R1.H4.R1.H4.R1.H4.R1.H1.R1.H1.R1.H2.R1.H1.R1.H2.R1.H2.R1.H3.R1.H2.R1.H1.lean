import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s2576964 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 7315365933) (lf 7583965261) (lf 16712016089)) (node (lf 1187857) (lf 1482805) (lf 5973401673) (lf 3309923)) (node (lf 120409073868939) (lf 103916399648939) (lf 1876069) (lf 136349911810076)) (node (lf 56628540137479) (lf 963880284776317062) (lf 7584194637) (lf 14362894422))) (node (node (lf 4764852231) (lf 25841342136334) (lf 102158438020455122562727954) (lf 3285391)) (node (lf 5570256915) (lf 16443220149) (lf 1117012018828214424) (lf 9663963152)) (node (lf 10805797007) (lf 4094124061) (lf 128108608643239) (lf 1876131)) (node (lf 8486322021408760414342) (lf 15638077641) (lf 62129655382064) (lf 14362124374))) (node (node (lf 2885902347) (lf 7583703057) (lf 5973385299) (lf 3260711)) (node (lf 47832447000599) (lf 12349530278) (lf 6241869901) (lf 85772107743256)) (node (lf 270353) (lf 3758489632) (lf 108807751456828358694338600) (lf 119858445107246)) (node (lf 1400875) (lf 1053954476615417994) (lf 134156727894226) (lf 15704342629))) (node (node (lf 918828891648401546) (lf 63225878437907) (lf 1761367) (lf 3227973)) (node (lf 10404368996933625331722) (lf 136901614297269) (lf 6241853473) (lf 136349643374616)) (node (lf 1384611) (lf 1745097) (lf 59380809351210) (lf 128655075131446)) (node (lf 102816082649227) (lf 15906480269) (lf 1103514964915290292) (lf 136355548954736)))) (node (node (node (lf 1597575) (lf 15906218155) (lf 7583965201) (lf 7852630077)) (node (lf 79724190736521) (lf 4094107701) (lf 8120901717) (lf 3342697)) (node (lf 3394471143134332141580) (lf 103366643826858) (lf 958565) (lf 12215148598)) (node (lf 100617059377319) (lf 5973286983) (lf 132507057873101) (lf 1597541))) (node (node (lf 11208302727) (lf 96768768688270) (lf 133605361361107) (lf 3293449)) (node (lf 14161191059) (lf 31339772796967) (lf 50583642456090) (lf 102264245534736)) (node (lf 10738679950) (lf 499757) (lf 127558852821158) (lf 15704809578)) (node (lf 3825606697) (lf 1663051) (lf 16175145137) (lf 131955757547606))) (node (node (lf 13624254603) (lf 97318524493969) (lf 7852466261) (lf 3309867)) (node (lf 119307817394325) (lf 3825655849) (lf 761941) (lf 100065759117336)) (node (lf 88521223381137) (lf 680003) (lf 132506789404841) (lf 128654538260526)) (node (lf 32438747488267) (lf 7315497035) (lf 133605831098546) (lf 16241279077))) (node (node (lf 1140973575) (lf 102816619602099) (lf 48384350765126) (lf 3162439)) (node (lf 14698127515) (lf 136901614280857) (lf 6174736416) (lf 100066027552796)) (node (lf 1482921) (lf 1876181) (lf 130307900334251) (lf 12482797626)) (node (lf 6862972516324592599178) (lf 5369315398) (lf 66528306077753) (lf 6862972516324592599178)))) (node (node (node (lf 1335443) (lf 15906218125) (lf 50033618231379) (lf 7785513020)) (node (lf 7674638256168252850316) (lf 12416622771) (lf 8120901657) (lf 3277173)) (node (lf 103914654638229) (lf 102816283967642) (lf 2007269) (lf 1335363)) (node (lf 127005875314855) (lf 7047159881) (lf 1080994217999302828) (lf 15705071722))) (node (node (lf 13356032135) (lf 3288719405) (lf 120410953375891) (lf 3326235)) (node (lf 945853788618653843) (lf 30790016974870) (lf 120410684874907) (lf 119856431841296)) (node (lf 2214830105) (lf 103915929829532) (lf 66528037642343) (lf 16241680498)) (node (lf 12416524455) (lf 6107521035) (lf 64329148424243) (lf 15369715802))) (node (node (lf 11476885643) (lf 132503030800529) (lf 14832804051) (lf 3162419)) (node (lf 828750302635262088) (lf 66524279136281) (lf 761885) (lf 117657945423896)) (node (lf 352291) (lf 1728707) (lf 9150634525732254580904) (lf 102266795671606)) (node (lf 90067113590792198824411146) (lf 7315628109) (lf 7852679253) (lf 128658296356966))) (node (node (lf 9731956875) (lf 133603213615283) (lf 119311441748167) (lf 3342667)) (node (lf 120407060603019) (lf 1531963) (lf 63229100089443) (lf 117658213859356)) (node (lf 1876149) (lf 56629748359175) (lf 1062978719843958954) (lf 12483076154)) (node (lf 1417261) (lf 1712209) (lf 66528238960696) (lf 1417261)))) (node (node (node (lf 1006706695) (lf 25841409253391) (lf 63227757748243) (lf 2031856)) (node (lf 1812127763) (lf 12685090997) (lf 136903762043081) (lf 3187075)) (node (lf 8117288054694580748428) (lf 4094124061) (lf 57181517660230) (lf 14630469667)) (node (lf 127005338427527) (lf 14564270279) (lf 62129722499121) (lf 16241942642))) (node (node (lf 900812294115631238) (lf 3288702993) (lf 8929188018558074372242) (lf 3260709)) (node (lf 954862087519248530) (lf 101167352135846) (lf 990912328639266970) (lf 128652524994576)) (node (lf 270365) (lf 3825606689) (lf 66527500754985) (lf 102266258800686)) (node (lf 11879653513) (lf 120410282221707) (lf 63779392602162) (lf 133055537627226))) (node (node (lf 86321394720907) (lf 63225878454323) (lf 16443449557) (lf 3326265)) (node (lf 1269787) (lf 8120639529) (lf 121510666338460) (lf 126454038577176)) (node (lf 1400995) (lf 1646787) (lf 59930565173291) (lf 119858981978166)) (node (lf 96218878664843) (lf 14832771277) (lf 112434528969722038816768052) (lf 131957099724906))) (node (node (lf 11745239183) (lf 133603213598867) (lf 14497276102) (lf 3342675)) (node (lf 12550627467) (lf 32989308665898) (lf 133606435250403) (lf 126454307012636)) (node (lf 56628003282983) (lf 98531217821732469624815622) (lf 1941613) (lf 131953878499386)) (node (lf 7315234859) (lf 7583965257) (lf 16712114393) (lf 7315234859))))) (node (node (node (node (lf 1138823) (lf 11879686315) (lf 5436448785) (lf 16712016057)) (node (lf 44532435656719) (lf 3825639475) (lf 8120901719) (lf 3342691)) (node (lf 8043618171440365453450) (lf 103916399583387) (lf 827491) (lf 11677319203)) (node (lf 88858040197222780681601030) (lf 1035937878814244998) (lf 7584194605) (lf 14630469699))) (node (node (lf 2617434119) (lf 97318524477583) (lf 120410953392339) (lf 3293443)) (node (lf 5570453523) (lf 16443154581) (lf 1794139) (lf 10939924496)) (node (lf 10738679950) (lf 4094074909) (lf 128108608413863) (lf 15435874339)) (node (lf 1384489) (lf 14027399305) (lf 62129386946608) (lf 15369683030))) (node (node (lf 5033385995) (lf 91882494582086001678942224) (lf 6241820755) (lf 3309863)) (node (lf 47832446984211) (lf 12282380454) (lf 761947) (lf 10200834072)) (node (lf 10805813401) (lf 1597507) (lf 108807751488355205353373736) (lf 11677769774)) (node (lf 32438747504683) (lf 1679437) (lf 134156727894194) (lf 15705350250))) (node (node (lf 918828892453707914) (lf 92484965266054652776169490) (lf 48934106587207) (lf 3260741)) (node (lf 10537361555) (lf 101717107875993) (lf 6241787937) (lf 10469269532)) (node (lf 1417379) (lf 1876169) (lf 59380809154602) (lf 131953610063926)) (node (lf 129205167055019) (lf 5436432455) (lf 1117027413064843444) (lf 136355683172466)))) (node (node (node (lf 1204363) (lf 12685025453) (lf 132505178579089) (lf 7852499005)) (node (lf 6493974569610265067656) (lf 3825639445) (lf 5973385241) (lf 3244397)) (node (lf 121506840682651) (lf 103366643826842) (lf 1876195) (lf 12482723875)) (node (lf 96218610196615) (lf 7047028807) (lf 132507057873069) (lf 1876163))) (node (node (lf 13355786375) (lf 96768768655502) (lf 120410819158163) (lf 3162395)) (node (lf 12013756563) (lf 31339772796951) (lf 50583642390554) (lf 9664225296)) (node (lf 1310862) (lf 499741) (lf 127558852591782) (lf 16107044899)) (node (lf 7046832169) (lf 6107537483) (lf 1085497268139327664) (lf 133055269191766))) (node (node (lf 10403045515) (lf 132503030849705) (lf 5973385237) (lf 3326251)) (node (lf 119309428007061) (lf 3825655833) (lf 6241820701) (lf 102264782405656)) (node (lf 88521156264080) (lf 811075) (lf 136904835915977) (lf 131953073193006)) (node (lf 58827831894059) (lf 6241787981) (lf 2007157) (lf 16242221170))) (node (node (lf 3154255887) (lf 100617462112403) (lf 48384350765078) (lf 3211591)) (node (lf 102814874558611) (lf 136901614182553) (lf 6174670880) (lf 102265050841116)) (node (lf 1876137) (lf 1026937276964864194) (lf 129207851638955) (lf 13087752250)) (node (lf 8633859947400709554314) (lf 5369315342) (lf 66528305946681) (lf 8633859947400709554314)))) (node (node (node (lf 1597587) (lf 1433647) (lf 63228026200147) (lf 7785381948)) (node (lf 7674638256168252850312) (lf 12685058227) (lf 103972048106303450790821912) (lf 3309941)) (node (lf 121508719763613) (lf 1548349) (lf 1892455) (lf 1597603)) (node (lf 127004935774343) (lf 5973286921) (lf 1974385) (lf 16107044931))) (node (node (lf 9740205152083657170950) (lf 3288719401) (lf 133605092909203) (lf 3178789)) (node (lf 86321931657363) (lf 30790016876566) (lf 120960977617098) (lf 9664503824)) (node (lf 2214830105) (lf 4094107697) (lf 62129454243913) (lf 16643981347)) (node (lf 11342766217) (lf 7181262859) (lf 63228563054643) (lf 126458467762266))) (node (node (lf 13624369291) (lf 1080961228892078224) (lf 16443416787) (lf 3277107)) (node (lf 972865490711117960) (lf 3825639449) (lf 121510733455517) (lf 119856968712216)) (node (lf 417827) (lf 1859779) (lf 9150666052578913616040) (lf 12214362166)) (node (lf 90068884478223274941366282) (lf 14832738507) (lf 7852679221) (lf 131956831289446))) (node (node (lf 96216999387275) (lf 102816619585683) (lf 118761685926086) (lf 3162451)) (node (lf 120409073885339) (lf 33539064487979) (lf 106993846205060452603936802) (lf 119857237147676)) (node (lf 1026919682631073954) (lf 6912925767) (lf 129758144315562) (lf 15369453626)) (node (lf 3288703019) (lf 663629) (lf 66528238829624) (lf 3288703019)))) (node (node (node (lf 2617319431) (lf 26391433527334) (lf 63228026183699) (lf 3162371)) (node (lf 3422740499) (lf 12416622741) (lf 119311441666201) (lf 3219847)) (node (lf 8117414157133615939724) (lf 499771) (lf 57181517660198) (lf 14631067738)) (node (lf 127005875298439) (lf 15638012103) (lf 62129454063665) (lf 16643981379))) (node (node (lf 900812294652502150) (lf 7583703085) (lf 8929206032956583854226) (lf 3309861)) (node (lf 954862087519273109) (lf 101167352135846) (lf 120410617757850) (lf 131951059927056)) (node (lf 2214797329) (lf 4026990640) (lf 66528037642313) (lf 11677491246)) (node (lf 15637815465) (lf 129207314768011) (lf 63228495937586) (lf 136354072559706))) (node (node (lf 112710479126669) (lf 32439284424723) (lf 14564368533) (lf 3350935)) (node (lf 50029725442067) (lf 8120639513) (lf 121510666272924) (lf 128653061865496)) (node (lf 1466531) (lf 1679555) (lf 59930564976683) (lf 12214640694)) (node (lf 129204361732267) (lf 14027432077) (lf 136905641320661) (lf 133056611369066))) (node (node (lf 11745222795) (lf 6863008549520194945170) (lf 14430126278) (lf 3211609)) (node (lf 14698111115) (lf 32989308665882) (lf 8634112179769926238370) (lf 128653330300956)) (node (lf 56628540153895) (lf 127008023060679) (lf 7584194667) (lf 133053390143546)) (node (lf 4094042157) (lf 925777) (lf 16712114361) (lf 4094042157))))) (node (node (node (node (lf 1204359) (lf 12684992683) (lf 7583965257) (lf 1121530463204868280)) (node (lf 2951695242168969052172) (lf 4094074931) (lf 5973401625) (lf 3211625)) (node (lf 1286173) (lf 102816351084699) (lf 860261) (lf 11678277678)) (node (lf 88859811084653856798556166) (lf 1646665) (lf 7315497005) (lf 14631329882))) (node (node (lf 4764917767) (lf 96218744414351) (lf 133605092925651) (lf 3326211)) (node (lf 10403094675) (lf 9002857885867424759956) (lf 51133398278219) (lf 95667175669776)) (node (lf 10738679950) (lf 499765) (lf 127008828350631) (lf 15436374118)) (node (lf 3288670247) (lf 15638143177) (lf 16175177961) (lf 126458199326806))) (node (node (lf 5033517067) (lf 97318524526737) (lf 7852433491) (lf 3162411)) (node (lf 47832446984199) (lf 1515577) (lf 6241869853) (lf 10939990040)) (node (lf 10805813393) (lf 581699) (lf 136905372803303) (lf 15369355310)) (node (lf 58827026571307) (lf 5436448843) (lf 134156727763122) (lf 16107044965))) (node (node (lf 1171471) (lf 92487031301390908245950482) (lf 48934106488855) (lf 3293509)) (node (lf 10537361547) (lf 136901614297257) (lf 5973352481) (lf 10940022812)) (node (lf 1482915) (lf 1745101) (lf 58830449360938) (lf 133053121708086)) (node (lf 129204361715851) (lf 5436432399) (lf 2039929) (lf 129204361715851)))) (node (node (node (lf 1335435) (lf 15906250925) (lf 114912656949392) (lf 7315628093)) (node (lf 7674566190327676371080) (lf 7852204085) (lf 8120901705) (lf 3309933)) (node (lf 121506572230805) (lf 103366643761306) (lf 1908965) (lf 12483584058)) (node (lf 127005338443943) (lf 5973352521) (lf 130307900154029) (lf 15436636262))) (node (node (lf 11208351879) (lf 96218677297294) (lf 133604958691475) (lf 3277083)) (node (lf 14161240211) (lf 31339772698647) (lf 50033282596890) (lf 13087408144)) (node (lf 1261710) (lf 103916399665309) (lf 127008761233574) (lf 16107462768)) (node (lf 7046897705) (lf 7181279307) (lf 1990771) (lf 136353804124246))) (node (node (lf 11476787339) (lf 132503030849681) (lf 7852499029) (lf 3211569)) (node (lf 119309428072601) (lf 8120639543) (lf 761933) (lf 10201096216)) (node (lf 1335331) (lf 1630403) (lf 136904835915945) (lf 133052584837166)) (node (lf 58827026554891) (lf 7315529805) (lf 8121131123) (lf 16643981413))) (node (node (lf 3154239499) (lf 133602945179827) (lf 48384350666774) (lf 3162443)) (node (lf 120407060603027) (lf 1116994424628740264) (lf 5906235424) (lf 10469531676)) (node (lf 1482925) (lf 1630279) (lf 129758144512202) (lf 117660227125306)) (node (lf 8633913990596238000266) (lf 5369282574) (lf 66527500640313) (lf 8633913990596238000266)))) (node (node (node (lf 873787397950750854) (lf 26941189349415) (lf 63228026216531) (lf 7248511036)) (node (lf 7674638256168252833928) (lf 12148170901) (lf 136903762043093) (lf 3342709)) (node (lf 121508719730837) (lf 4094124085) (lf 57731273482311) (lf 14362001443)) (node (lf 100617059360903) (lf 3837319128084159971336) (lf 62129722695761) (lf 16107724912))) (node (node (lf 84122371432583) (lf 3288719377) (lf 133605361344659) (lf 3195173)) (node (lf 99516339658901) (lf 30239925518358) (lf 120960977617050) (lf 15369109520)) (node (lf 2214830097) (lf 4094107681) (lf 62129454243881) (lf 16644333688)) (node (lf 15637749927) (lf 99740291233316286277107722) (lf 63779392733266) (lf 128657491050586))) (node (node (lf 13624500363) (lf 1466419) (lf 14295916693) (lf 3326259)) (node (lf 972878684850651272) (lf 8120639541) (lf 121510733389981) (lf 10201374744)) (node (lf 811043) (lf 630857) (lf 1925227) (lf 13087719478)) (node (lf 90068884532266470469812234) (lf 15906480331) (lf 8121131093) (lf 133056342933606))) (node (node (lf 9731956871) (lf 133603213631667) (lf 118761685926086) (lf 3277139)) (node (lf 12550627475) (lf 33539064422427) (lf 106994141352965631956762658) (lf 10469810204)) (node (lf 1368103) (lf 5839052807) (lf 1062978719843958954) (lf 126456320278586)) (node (lf 4094009387) (lf 7583965261) (lf 66527433523256) (lf 4094009387)))) (node (node (node (lf 1543626759) (lf 26391433527310) (lf 102157552558725185994768402) (lf 3187075)) (node (lf 5570224147) (lf 16443187381) (lf 136903762043033) (lf 83572547584016)) (node (lf 8117414155484147122316) (lf 4094124085) (lf 57181517430822) (lf 1876003)) (node (lf 6715398561535624495238) (lf 13490512009) (lf 62129655578704) (lf 16644595832))) (node (node (lf 2885804043) (lf 3288670225) (lf 8929206034056095482002) (lf 3326245)) (node (lf 30238247673875) (lf 12349530290) (lf 1810525) (lf 133050571571216)) (node (lf 2214797329) (lf 4026990624) (lf 66528037642281) (lf 13087653934)) (node (lf 15637881001) (lf 1053962173263995074) (lf 134706483716307) (lf 15435874405))) (node (node (lf 112711552868493) (lf 63225878470707) (lf 16443482325) (lf 3178821)) (node (lf 50031738724379) (lf 94300641405253634983526424) (lf 121510263619740) (lf 131951596797976)) (node (lf 1859747) (lf 1745091) (lf 58830516477995) (lf 15369420854)) (node (lf 102815948431499) (lf 15906611405) (lf 136905641320629) (lf 136355146301546))) (node (node (lf 11745222791) (lf 8929043885775664726162) (lf 1777753) (lf 3318163)) (node (lf 14698373275) (lf 32989308600346) (lf 8929260084949279064226) (lf 131951865233436)) (node (lf 30239724199943) (lf 118210990497927) (lf 7315742797) (lf 136351925076026)) (node (lf 3288702989) (lf 663569) (lf 136905641238745) (lf 3288702989))))) (node (node (node (node (lf 1335431) (lf 11611234445) (lf 5436416017) (lf 7852630109)) (node (lf 2951695242168969052168) (lf 7852171315) (lf 66526426882073) (lf 3309929)) (node (lf 3394471143134332141588) (lf 846779546229620890) (lf 893029) (lf 12214255651)) (node (lf 88859811120682653817520134) (lf 5436416071) (lf 110016382146554406048989228) (lf 1876035))) (node (node (lf 9597689991) (lf 96768768688294) (lf 118211795902611) (lf 3350935)) (node (lf 12013707411) (lf 1499191) (lf 50583642456138) (lf 100065222246416)) (node (lf 1310874) (lf 4094009373) (lf 127558852821190) (lf 15704342563)) (node (lf 2751782921) (lf 15638012041) (lf 16175177905) (lf 128657222615126))) (node (node (lf 10403029131) (lf 132503030849709) (lf 6241853525) (lf 3244331)) (node (lf 1253401) (lf 3825655861) (lf 6241869853) (lf 95667712540696)) (node (lf 10805780625) (lf 614467) (lf 132506789404873) (lf 126455514972206)) (node (lf 58827831877675) (lf 6241755211) (lf 1099011914909499570) (lf 16108003440))) (node (node (lf 1140973579) (lf 92487031319405306755432466) (lf 47834326425623) (lf 3342661)) (node (lf 12550643867) (lf 136901614297241) (lf 6174736464) (lf 95667980976156)) (node (lf 1417385) (lf 1876173) (lf 130307900334283) (lf 136351656640566)) (node (lf 129205167022219) (lf 5033746447) (lf 66528306077785) (lf 129205167022219)))) (node (node (node (lf 1597579) (lf 15906349229) (lf 1728595) (lf 7785513052)) (node (lf 7674638247921714299016) (lf 7852236853) (lf 5973286937) (lf 3285391)) (node (lf 121508719730843) (lf 846779546229620890) (lf 1941733) (lf 1597475)) (node (lf 100616656707719) (lf 7047094345) (lf 1067481769849749676) (lf 15704342595))) (node (node (lf 13355835527) (lf 1450033) (lf 133605361377491) (lf 3293467)) (node (lf 14161436819) (lf 30790016974886) (lf 121510733439131) (lf 117657408552976)) (node (lf 1318945) (lf 103916399599773) (lf 1908841) (lf 16241279011)) (node (lf 11879653543) (lf 7181393995) (lf 64329148555315) (lf 14630559834))) (node (node (lf 13624270987) (lf 132503030833297) (lf 14564368595) (lf 3244337)) (node (lf 119309428007049) (lf 66524279136297) (lf 6241755165) (lf 13087473688)) (node (lf 319523) (lf 1663171) (lf 8855486620552901755048) (lf 136351119769646)) (node (lf 58827831861259) (lf 5436448781) (lf 66528306159669) (lf 16644874360))) (node (node (lf 3154239495) (lf 102816485367955) (lf 47834259308566) (lf 3244363)) (node (lf 102814874558603) (lf 1116994424494424216) (lf 1859683) (lf 13087506460)) (node (lf 1876141) (lf 5839069255) (lf 129758144512170) (lf 119859250413626)) (node (lf 8633913991695749628042) (lf 4966629390) (lf 66528238960728) (lf 8633913991695749628042)))) (node (node (node (lf 1105927) (lf 26941189349391) (lf 50033618214931) (lf 2040049)) (node (lf 1204243) (lf 16443154611) (lf 119311441764505) (lf 3252619)) (node (lf 6936696433977169445004) (lf 4094124077) (lf 57731273482279) (lf 14362632278)) (node (lf 127005875364007) (lf 14027399367) (lf 62129722695729) (lf 16241279043))) (node (node (lf 110511187435657) (lf 7583703087) (lf 8043744303020015894674) (lf 3227941)) (node (lf 954862087250813074) (lf 101717107957927) (lf 120960977551514) (lf 126453501706256)) (node (lf 2214830097) (lf 4094042145) (lf 66527500755017) (lf 100067235512366)) (node (lf 12416589993) (lf 129207314784459) (lf 63779392733234) (lf 131956025983066))) (node (node (lf 7453250302387237781643) (lf 32439284441139) (lf 14832836821) (lf 3211577)) (node (lf 972878685320454280) (lf 3825541145) (lf 121510666338508) (lf 15369175064)) (node (lf 1368227) (lf 11953940565911115726914) (lf 59930565173323) (lf 117659958689846)) (node (lf 102816082665643) (lf 13758980237) (lf 8121131061) (lf 136354877866086))) (node (node (lf 96216999387271) (lf 133602945163411) (lf 14497276114) (lf 3293523)) (node (lf 14698111123) (lf 32439015923739) (lf 106994141370980030466244642) (lf 15369207836)) (node (lf 30239724216359) (lf 6912794631) (lf 129207784521898) (lf 128655343566906)) (node (lf 3020251149) (lf 663625) (lf 16712114409) (lf 3020251149)))) (node (node (node (lf 2617368583) (lf 26391433494542) (lf 102158438002440724053245970) (lf 3260675)) (node (lf 3422773267) (lf 12685058197) (lf 1117012018962530504) (lf 85771570872336)) (node (lf 8117414157133615890572) (lf 4094124077) (lf 56631426072614) (lf 1335397)) (node (lf 8486285992611741450374) (lf 14564335817) (lf 62129655578672) (lf 119861129461846))) (node (node (lf 5033287691) (lf 7583703081) (lf 1744981) (lf 3162407)) (node (lf 47830433718291) (lf 101167352135846) (lf 6241869909) (lf 136349106503696)) (node (lf 270361) (lf 4026925088) (lf 108807456308923179341512744) (lf 117659421818926)) (node (lf 15637749897) (lf 981896882577490058) (lf 133605898215603) (lf 15436914790))) (node (node (lf 112711552966797) (lf 63225610002451) (lf 14832803989) (lf 3195205)) (node (lf 10404224881745549475850) (lf 101717107974297) (lf 6241853521) (lf 133051108442136)) (node (lf 10773348927599370633250) (lf 1679561) (lf 59380809351242) (lf 126456051843126)) (node (lf 129205167038635) (lf 14832738445) (lf 134706483601589) (lf 133057014022256))) (node (node (lf 783705509597364358) (lf 8929061900174174208146) (lf 5973401685) (lf 3162467)) (node (lf 120409073868947) (lf 32438948806682) (lf 8929278099347788546210) (lf 133051376877596)) (node (lf 56628540203047) (lf 127008023044231) (lf 7315742765) (lf 14362001475)) (node (lf 7315267629) (lf 7583965201) (lf 136905641107641) (lf 7315267629))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a923f2c42f08e5 0xfa23f3c241046e 0x124436e47e987f6 0xe7c25047eb8fc2) (w 0x1fbe27c85268fdb 0x17ba24dc49b06d5 0xb1415e47f18a62 0x1fd60da85528fe7)) (q (w 0xb0a3fbc2770579 0x1fe613b85c90a4a 0x86a3fdc1e30459 0x9d415e47fd82fe) (w 0x200613a83088fff 0x1bf2401c2370681 0x1bf2402c7b7098a 0x3d418548078632))) (q (q (w 0xd4c2b6480984f2 0x3dc25a480b869e 0x203e0e5821c901b 0x13b4408c5ed0b45) (w 0x66429548138682 0x56c13c8014902b 0x194634c8650902f 0x9960af82650c66)) (q (w 0x170240cc2cd055d 0x109440dc47708b2 0xe6c2918550903b 0x207e18d833a8aa3) (w 0x1842410c29d0bc5 0xea411c5d7063a 0xe5c1c1403b8052 0x8a40278572904b)))) (q (q (q (w 0x20a6148827a904f 0x52415c1970a51 0x52416c7810e2e 0x1cdc3aa870900f6) (w 0x3b40788014905f 0x20c63b5870d0ede 0x1c6e3c2871b0029 0x20c407980eb01de)) (q (w 0x1dac38680149063 0x20ce07180e50e1b 0x18f41ab86270ccd 0x126e24b849a906b) (w 0x1c861b587210029 0x20de07b80fb0029 0x20e61a783510965 0x1c263aa87090029))) (q (q (w 0x20ee3ab82cd0f59 0x1d9a41ec1970585 0x21063ab883f8906 0x57c32b869b0c69) (w 0x99c31086528caf 0x1c5c0b946218c72 0x19741ab46538f46 0x57c313863c8e2f)) (q (w 0xd5c14586670c4f 0x18f603d81288517 0x170a421c0f5024d 0x211e28588458a22) (w 0x212618580510611 0x4b2425c04d0621 0x10c423b484d81fa 0x55c0ad82c2909f))))) (q (q (q (q (w 0x3e407a871a90a3 0x1ec096485381fa 0x11ea42bc0f910ab 0x15ca42cc34d06a2) (w 0x2ac00a485b83c6 0x217e27c856e90bb 0x14aa430c0f7024d 0x8b2431c18d0a92)) (q (w 0xcac19f4865832e 0x21a619586fa90cf 0x21ae1a683530a59 0x195e3e6865705b9) (w 0x21b6382873d0029 0x2164428c8510029 0xa5614a80b890df 0x21c628585110b81))) (q (q (w 0x11da439c1e10451 0x55c0cf4875884e 0x21de13982bc833f 0x21e639f84830e9d) (w 0x21ee102820f0ae5 0xc8443ec1cb05f9 0x220611a834090ff 0x49a441c40f0975)) (q (w 0x5b417648858286 0xd4423a488782ce 0x44c1984475869a 0x222e07181269113) (w 0xc2a2c7c50f0b1d 0x186a446c2910532 0x4319888f8d32 0x7140e6889182be)))) (q (q (q (w 0x225629785f09127 0x88244bc3130615 0x186c00048998396 0x17342dc461b8c3a) (w 0x226e22884dc8c3b 0x227616582cd0dc1 0x227e3be81cb0e9d 0x12d2450c2cd0e6d)) (q (w 0x5fc28f48a381fa 0x57428584fc914b 0x144029857689fb 0x1340278576914f) (w 0x22ae16683409153 0x22b6028804d0251 0x57c33986990c65 0x22c607f84b4915f))) (q (q (w 0x22ce102820b0451 0xbea45ac1af0451 0xd4425d48b784ba 0x1a6433948b9869e) (w 0x19b245dc65d0ce7 0x8d435d466d8d32 0x84c11b88bd8e96 0x22f63f388bc917f)) (q (w 0xc42460c57b0c29 0x10bc25d48c38382 0x231e2bd85a0918b 0x232611480510251) (w 0xdaa465c03108f5 0xe6423b48cd88ae 0x23461e984b4919f 0x94a469c0f70259)))))) (q (q (q (q (q (w 0x95416148d582da 0x23660b382ee91af 0x8b246dc4870be5 0x6c40cf48dd83ca) (w 0xb0c470c2bd11bf 0x239609380ab11c7 0x1b1636786c50029 0xd5c000888f0cb9)) (q (w 0x95c12d8890911f 0x5860b0801491cf 0x170a474c0710251 0x9d416148eb89de) (w 0x23be13a831091db 0x13ea41ac83502bd 0xe641c044fb8a16 0x13641b284da91e3))) (q (q (w 0x136e217847689b3 0x1702479c49b08f1 0x10a425a88f588ba 0x233e467847a91ef) (w 0x12ea310c62102bd 0x9d42e448d191a2 0x23ee29284fc91f3 0x17ca135c26b0579)) (q (w 0x130c25348fd8b9a 0xeac1d8888e91ff 0xe841cb852a9203 0x12cc02983c08743) (w 0xcac19e4903896a 0x241e07e830a920b 0x157a484c56b0621 0x1044447490b8af6)))) (q (q (q (w 0x14d40c1490d882e 0x17ca487c51f0a32 0x5ca488c4e9066a 0x6640c6801503b2) (w 0xa5c15083089227 0xdac21183be922b 0x130c2554917869e 0x22d645a822c9233)) (q (w 0x167a48dc1470255 0x57c29a891d847e 0xd5c332867d0c76 0x1854224828f0652) (w 0x9d42e1491f8c1e 0x248e146833c9243 0xcdc30a4925864a 0x2494308492789d6))) (q (q (w 0x10142ce4925864a 0xfec2d049298a66 0x247629e891c9257 0x13aa496c0e90251) (w 0x162c2a9492f87f6 0x24c62ef85db02e6 0x24ce03881470245 0x13a249ac3fb0b39)) (q (w 0x79c4774937898a 0x24ee2a485289273 0xfdc276493d8322 0x250624884e8927f) (w 0x13a24a1c4c309d1 0xb8c160494589a2 0x199c1ab4947831e 0x172c261860e8ccf))))) (q (q (q (q (w 0x162c0c781729293 0x1fc4162874b0582 0x1c142e585df0be6 0x64c49d494b8e8a) (w 0x14a249dc1730b22 0x24c4293894d8062 0x17042ef893b02ce 0x153a49dc36509f2)) (q (w 0x153a4a7c59102ce 0x20a40b486050c2e 0xc6c39c482984f6 0x254e09f894292a3) (w 0x49a4aac0c108d9 0x249c2d04957825e 0x15e43a583fb0986 0x139a4acc617124f))) (q (q (w 0x1d2c4adc3fb0986 0x240406c891892bb 0x30c06283f7024e 0x250c097846d09ce) (w 0x1d0c381873b0e6e 0x18524afc3730986 0x9d439c89618636 0x10fc2e284c312be)) (q (w 0x4aa4afc5791292 0x25964a18963825e 0x257a4b3c1e7102d 0x11ec4ac873f10f2) (w 0x1d1c3a0873d0706 0x9ec00581e892b3 0x25ae1c1847292d3 0x25b6382873d106d)))) (q (q (q (w 0x1d1a4acc9590976 0x176c43c874112be 0x257e39f85670b82 0x257c1dd885d0969) (w 0x172422c845d12d6 0x159c39e87050b82 0xb44158485d92b2 0x254c36349598182)) (q (w 0x11dc23e8477092e 0x257e09f84e892a7 0x25940a080750d49 0x259642e87411286) (w 0x39c3738139125d 0x1d2c2c8820f061a 0x1d1438288290c2e 0x25ae2ed84c306ca))) (q (q (w 0xb9c30285a5129d 0x17042e2856912d6 0x21e424285db0d8e 0x1cfc00283650e8a) (w 0x259423e885d12a6 0x4e4274494f8e82 0xc8417d49658dce 0xb9c07e882892d7)) (q (w 0x16440b3854f0c0a 0x143a287050c2e 0x259443c84850d8e 0x117423b85c50e7e) (w 0x12cc25e84d308ae 0x253c42e83650976 0x1c1407e827a9053 0x176c3a788791296))))))) (q (q (q (q (q (q (w 0x11dc00285df0e8e 0x17042e488f708b2 0x21744a788290ace 0x217618281e89053) (w 0x206a4a5c3090e71 0x149a40dc82909f2 0x59c498894f8702 0x15244a7493189f2)) (q (w 0x206c498859102e6 0x1d1449d83650e7a 0x13e42e085df0e0a 0x24a448f45df9052) (w 0x1d0c381873b09ce 0x206e1fd87470e96 0xf0c2bc84c30e96 0x177c1b585891053))) (q (q (w 0x2172498c7450e7a 0x12cc3a0485d80a2 0xdac1ee83d51262 0x24c63a2873d0bbe) (w 0xc40c8896712d1 0x178c2a685270a52 0x17242bb829702e6 0x163449884f90b82)) (q (w 0x1c142ef836b07aa 0x206a2efc73d0e8a 0xbe240dc74b0af2 0x24ee0e089318636) (w 0x1854189831b1295 0x130c10485770b7e 0x15e43a288290b22 0x3644ab48298bbe)))) (q (q (q (w 0x253e1b984689297 0x109439f861710f2 0x1d14414858906d6 0x1d1c2ef840f0e7a) (w 0x177c20788fe9053 0x1b9a414c8290752 0x206c268896581d2 0xf541e183dd096e)) (q (w 0x1d04214836b0b12 0x1d1439e85df1052 0x19fc34c865c9037 0x14c428c465d86ae) (w 0x259e0db82c09053 0x17741b5858d02e5 0x7a42bb496988a6 0xf542c6800b12df))) (q (q (w 0x14a24b8c36b086e 0x170a4b9c54d0322 0x12da4bac5dd04da 0xf742c6857710ba) (w 0x13e4214836b07aa 0x1986330835690bb 0x14429481930029 0x25a42bb84b70a9a)) (q (w 0xdac2e183d507ba 0x1d04214843510ba 0x1cf43a28705124e 0x249e40d84f90bbe) (w 0x149c29480310701 0x25de0b3855312d3 0x1fd629387f50a59 0x15dc02680510259))))) (q (q (q (q (w 0xdac00a83d512f3 0x1c14212843306fe 0x13e42ef873d0e8a 0x25f6150830a92f7) (w 0x2b405785c30bc6 0x1cf4382843712e2 0x1fd44bd84a30bbe 0x249c40d874509f2)) (q (w 0xd944bb859092e3 0x1fd44bd873d12e2 0x249c40d874509f2 0x542a9894c92e3) (w 0x12dc2f1805102d2 0xf541ee85c30aee 0x10a421a836b10ba 0x249c3fa89710e82))) (q (q (w 0x177c39e87450e0a 0x25ba42ec81b09f2 0x6742964927877e 0x9c449380030702) (w 0x25a42a4817304da 0x109422985c309f2 0x162c2c4836b0852 0x1cf43a2870510ba)) (q (w 0x177e40d84f90bbe 0x206e23b847d12b9 0x11dc1fd847d09cd 0x1d041db84b3097a) (w 0x1d1439e836b1036 0x30c237481b8e96 0x147c0c0890d1202 0x199433e868109ee)))) (q (q (q (w 0x120423f83b106ae 0xfec1b984e70fd2 0x1d0c381873b10bb 0x1cf41b583c30aaa) (w 0x1cdc3a3874b0e8a 0x232493c4c30e7e 0x1a9441b8035806a 0x4bc09b80650d8e)) (q (w 0x139c27583ed090a 0xdcc1fd873d0e0a 0x13541ef83d90dce 0x23441db84b3097a) (w 0x1cf41b589270e82 0x1d1c39f874b0e8a 0x49c06c84aa811b 0x232493c901106f))) (q (q (w 0x147a046c81b0b5a 0x190c27b890f003e 0xd5c332867d0d02 0x139c1f6848108fe) (w 0xdcc3a187030e76 0xfec273464387f6 0x25760da854e921f 0xf0c2aa85ad0c85)) (q (w 0x1cfc15387470e96 0x12f4321496f8986 0x25bc3a083b70966 0xdac1e185550b5a) (w 0x206c39f87450e7a 0x23415387470e96 0x1cec42e8736811b 0xd5a321c7430e06)))))) (q (q (q (q (q (w 0xedc259481b8cca 0x25be27785c090bb 0x17042e482970bc5 0x25de1b9851892e3) (w 0x11da4bdc6170119 0x1d400a497f88fa 0x1a94072812b01c6 0x4e40a081270dce)) (q (w 0x1c1639e8705025e 0x11dc23e898189d2 0x104401189269307 0x11b428f83f7082e) (w 0x13a409784e708d2 0xdcc3a187030e76 0x260c39f841190f2 0x25c427787470986))) (q (q (w 0x260a20bc74512f6 0x1d041db84b3097a 0x1d1439e836b082e 0x22ee45d8356924f) (w 0x21e4274497b8842 0x13543738139124e 0x185c1db84b3097a 0xdac04684170e82)) (q (w 0x11da046c7450e7a 0xeac3214417892a 0x1ce413a83730fd2 0x16b42b981c11262) (w 0x1d2c12a85df0aaa 0x185c3a3873f0986 0x14642ca891e8c87 0x13ac24084630802)))) (q (q (q (w 0x1c41df446389d2 0x4bc0a086a50252 0x246425380d908c6 0x1d2c26186430752) (w 0x1d0c381873b0c2e 0x1cfc25183650e7a 0x170427784170e8e 0x118e04685db0b8a)) (q (w 0x1ce22cac1010975 0x364321c30505fe 0x9542b984bb0382 0x249e09784ea923f) (w 0xea44c1c3730fd1 0x176c2e2891f130b 0x185c3a584170e7e 0x1d1c2ef84630e82))) (q (q (w 0x130c2084417811a 0x13bc20b873f0e8e 0x1541df44118b82 0x184a231c56f0ada) (w 0x19f434685870402 0x19961f983570cca 0x1cec4ad84e707ee 0x252426185550e86)) (q (w 0x10fc20885cb10f2 0x232208c417011a 0x25ea208c41112a6 0xfa404e853707e6) (w 0xdcc23684690a32 0x1cec48f83a91293 0x1d0421f85ad0e86 0x17042e284ef10f2))))) (q (q (q (q (w 0x105c3a7808d0bbe 0x247e39f84110e8e 0x16b43a1873b1291 0x105c3a7808d087e) (w 0x10fe20887470752 0x15bc12a81c10c85 0x21e421f84ef0b92 0x117425984b501b2)) (q (w 0x105c04685df123e 0x10fe39f84110e82 0x1b9c07989510679 0x4fc27484d10c87) (w 0x126c25a86c705b6 0x1d1423b847d08ae 0x105c3a783650e7a 0x2342088741087e))) (q (q (w 0x10461b983e8811b 0x105e180820503d1 0x25a443c852f0bdd 0x172c23b874f0e7a) (w 0x13e42e085db08b2 0xdb43f4443f811a 0x247e3a587450fea 0x17e42fb847712d1)) (q (w 0x17de2e0873d123e 0x10fc2fb861712e1 0x13e42b683a90e8a 0xb0a046c5df011a) (w 0xdb41f6443f8062 0x13f61a984fc8bef 0xa5201dc1b30075 0xd3447d40a7814e)))) (q (q (q (w 0x13ee0ae84fa852b 0x67213fc15b04fd 0xd4421b419d82ae 0x178628885e0886f) (w 0xe0227fc15d09fd 0x56c13e4381869a 0x10ee1a8843a84fb 0x7b20f4c15903d1)) (q (w 0x5640f541ed82b2 0xefe1a783be83d7 0x10f221cc3510871 0x55c0d0443d86a2) (w 0x154628685508343 0x9ea1c1c34d0705 0x1444410427b82b6 0x178e28885e29043))) (q (q (w 0xf020f7c15903dd 0xd3c1de43c1869e 0x153e286854e877b 0x16422a9c50d0aa5) (w 0xd3447845918a1e 0x105e0ad841691e3 0x14fa0e9c15103a5 0xd141bc453f8a0a)) (q (w 0xed61a383b486f3 0x15020eac15103a9 0x14142a145418a0a 0x176628485d88a87) (w 0x98a133c15304cd 0x53c0c1426382a6 0x161e28385868307 0x1072210c3490841)))))))) (q (q (q (q (q (q (q (w 0xd2420f441d8692 0x7460a881d0883f 0x6120c3c14f030d 0x55427a4185829e) (w 0x13ce0aa84f289eb 0x237227bc15509ed 0xd3441248dd80f6 0x9960a98264904b)) (q (w 0x244a32bc7330cad 0x54444948fb82b2 0x24061a389009127 0x2552486c3491219) (w 0x188c0004913890a 0x189631280008c47 0x57a000c61f0001 0x18d40af461f8c66))) (q (q (w 0x18d631b815e8c67 0x57a31bc63902bd 0x197c1ab415f8c76 0xd5e33183568c73) (w 0x19a231dc6990cfd 0x1a64315465f8d32 0x18fe34c863e8c57 0x18ca322c6990c89)) (q (w 0x1a6c31c46338d36 0x18d634b86348c73 0x1902330c6970cc1 0x1a3c00046418d1e) (w 0x18de34786368003 0x18a21abc68f06ad 0x19f431746298cfa 0x198e33e86768c5f)))) (q (q (q (w 0x206a311c67d0c45 0x196c31846698cfa 0x192e32d864a8c63 0x196232ac65b0ca9) (w 0x196c31246598cb6 0x55e0ab80148c4b 0x520b2c1650029 0x53400a415d82ba)) (q (w 0x5660ac8014829b 0x520adc15b0029 0x1c4400a416382c6 0x19de38f80148cb7) (w 0x5233ec7250029 0x1cb400a467f8e62 0x1a5e37280148d1f 0x5234cc7350029))) (q (q (w 0x1a8c00a469b8e52 0x1e0038172802b 0x5ca006c00d02e5 0x1c4c0b940118022) (w 0x13d61a584f482e7 0x13da279c34b09e5 0x140c27a44f78696 0x13ce28184f289eb)) (q (w 0x13ea27bc50309ed 0x142c27f46a386a6 0x15460da855089ff 0x5320aec35302b9) (w 0xd0c32d414d8e1e 0x19de3c486768cb7 0x19f20b9c78b02e5 0x1e6433f467d8f1a))))) (q (q (q (q (w 0x1a3e3ca868e8cff 0x1a6234bc6ef0d2d 0x1e4434d46998f3a 0x5635680148d37) (w 0x10da372c36d08f1 0x1c46057815b06fe 0x25aa208c3af0821 0xccc2f8471381ba)) (q (w 0x56a38fc59f0c22 0x12b2392c00d000e 0xc6419e4729875e 0x1cc61d784a68e5b) (w 0x20d239ac38d1069 0xb0a40dc5370a72 0x1447148df91be 0xc2c10281ea923f))) (q (q (w 0x2c05689498622 0x255615e88a092a7 0x23d24adc1750581 0x114c2e448f588a2) (w 0x242c3a5497b8b86 0xca431349878e92 0xdd41b7888e9313 0x25be207896e86eb)) (q (w 0xb024c5c0af086d 0x1c436498d8336 0x17124c7c00d0022 0xffc2d04991881e) (w 0x265600281029327 0x20d24cbc0650255 0x9544754999838e 0x266e12a87f291d7)))) (q (q (q (w 0x12d2321c9050c85 0x267e06c899d881e 0x21b44d0c37f08f5 0x1a41bb83ec9347) (w 0x269e1b683e8934b 0x183a4d4c0d9024d 0x26ae25385b50aae 0x184c38985b10951)) (q (w 0x16c62d886128e27 0x15b24d6c0e7024d 0x269c23949af8af2 0x11da239c40f094a) (w 0x8242c849a7881e 0x26ce060846a9363 0x1a1a4dac02d02ad 0x1a1429f49b78cd2))) (q (q (w 0x1d409549b98c66 0x26f607e84b69377 0x190e32182c512a9 0x25562c185811069) (w 0x1c4a4dfc57b0b39 0x247a389c4c701ba 0xbc23d491f815e 0x263e3a2898e9383)) (q (w 0x14fa010c02106f1 0x270e2f985ef035a 0x129a4e2c9a70e61 0x13e4207856d0752) (w 0x19ac01049c7811a 0x137c31c83eb07d2 0x4fc19e49c9891a 0x27362e6860e9397)))))) (q (q (q (q (q (w 0x14f42d181a90be1 0x274638284ea939f 0x38c43649d387f6 0x4ac093804b00ea) (w 0x1a9627681410d4a 0xb542dc82850679 0x8ec11f815f0b9e 0x138423986691026)) (q (w 0x1a9423e8879091a 0x130425f84c50dce 0x1c0c3a783fb13a6 0x204a239c7430e76) (w 0x1b9c36381490fce 0x13ac27684c50922 0x1d3c1fd8473025e 0x184c100858688e7))) (q (q (w 0x1a2c2c345cf8c1e 0x1996332860e8b0f 0x1c142e6868b89d6 0x1224246873b0e86) (w 0x151c29346a58e9e 0x271435247e786f6 0x11ce239847d10f2 0x1a962e689110c25)) (q (w 0x11ce261874f08e6 0x1f9a488c9d30e95 0x28420f47e789f2 0x274e194815e883f) (w 0x129a4eac7e70bbd 0xfa220fc919083e 0x1462010c3eb0042 0x1a0420f84f707c6)))) (q (q (q (w 0xfcc1ab86690cea 0x1d1c30784eb0bce 0x1cec3a1857913aa 0x12244e287490e9a) (w 0x275623e848d0906 0x16ac4ebc22f0681 0xf8c28c852f0bda 0x13ac3a383f10a33)) (q (w 0x23420788ff138e 0x27661bf8478938f 0x19a434084f7138d 0x234212836b0786) (w 0x1cec3a187450e7a 0x12244e287490e9a 0x271e4ea847d091a 0xd5c33a8519083d))) (q (q (w 0x13bc27583f107e6 0xd7c3f384630e8e 0x27143a489d5138e 0x128c39d87430e7a) (w 0x120c246847d0e9a 0x21e448887050912 0x107e4c084730e9e 0x15b2239c4f912e1)) (q (w 0x130c20f451989f2 0x1c1638284ec883f 0x60a4e3c37b0a55 0x17d40d38019055a) (w 0x14dc1ca83ed0a3a 0x1d0c320835707ee 0x19a44e940198e76 0x18440d685370512))))) (q (q (q (q (w 0x10842e688fd0bde 0x15e426680190cea 0x110c381873b0e86 0xdcc234846d013a) (w 0xf2c1e383e88307 0xfc00e8624834f 0xcfa156c3ed07d2 0x16ac11782d513a6)) (q (w 0x199c15683f109c6 0x6b429785370cd2 0x10842e688fd0bde 0x60c0d380190cea) (w 0x11a42368443013a 0x1c0c39d874306e6 0x21e439f841f0e9e 0x11b404e84208033))) (q (q (w 0xab433c418388d2 0x11a4236809d0842 0x177c2a387ee813b 0xab42af8748855b) (w 0x13d40c1836d07c6 0x19a438b86810ce6 0x1d1c39d874307ee 0xf021cac74d0af2)) (q (w 0x4a425b804f07aa 0x4bc1b680e9055a 0x1d341ca84ed013a 0x1d1c3a087030e76) (w 0x57c1fb8668855b 0xb5419a832909da 0x173447e861105b2 0x133426486e7055a)))) (q (q (q (w 0x1cec3a1857909a2 0x12f420f874f0e06 0xab600c88790e7e 0xe561fb836f0139) (w 0x263a210c0e90969 0xaf42a481f104da 0xb1445085ab02be 0xcfc19e822f0352)) (q (w 0x138c4e185d70c16 0x164c381874307e2 0x19449644438e8e 0x3a425b4641825e) (w 0x13b432083eb0752 0x1a1426886e70886 0x12f43a186390cd2 0x1c0c1ca87410e9a))) (q (q (w 0x270a221c4cd0e76 0xfb2450c6390d0a 0xfdc1b784ed0c82 0x13342e686e71142) (w 0x1cec3a1844309a2 0x1cfc20f87410e9e 0xab400c859310f2 0xeec25b40198992)) (q (w 0xd5a221c0f1055b 0x103c33a808d070a 0x1cec3a184690306 0x10a404643578e9a) (w 0x19063a2873d06d6 0x160c2d081fb0c21 0x13cc2db828302be 0x17bc29d86690d02))))))) (q (q (q (q (q (q (w 0x19d62e688fd139e 0x263e2ce86070bdd 0x1d341ab836d0fdd 0x1cec3a185550cea) (w 0x23f24e7c7470e06 0x208c0e849d38672 0x15841d981f302be 0x16844e984f5130e)) (q (w 0x1d0c4e787490af6 0x14c4340874b0e06 0x14ec33086690c8e 0x13244c7852f0a7a) (w 0x13b439d8743099a 0x21e400c874b07f6 0x6620f874f0e7e 0x16dc2da80a30839))) (q (q (w 0x10bc3f3808c8a7b 0x16241db856c8fcf 0x10c4078886c9047 0x1c124c3c4b3096e) (w 0x1d0c2e688a107ee 0x1c1628985930e76 0x12d41dc80ed1345 0x10bc3f389030966)) (q (w 0x1d3c39e87050e9a 0x107c3a08019097a 0x134437384c9099a 0x18440ff833e8e0b) (w 0xb540af83290fcf 0x263e381874309c6 0xfb41f4803f0769 0x14f428a84f1076b)))) (q (q (q (w 0x1c5c3378673131e 0x14e429b86610cd2 0x1d0c47e85cd0bde 0x263e26484cd0e76) (w 0x1b9c25e842f0841 0x263c450442189a2 0x1cec3a183f707f6 0x22862e684c9099a)) (q (w 0x1d3c382898f0e8d 0x64210874d08c2 0x1682382c41f0e82 0x1fc433a857b13a6) (w 0x228427687050e96 0x1324210874d0b9a 0x1c0c39d8743099a 0x118420f87410e9e))) (q (q (w 0x27644c346758032 0x1d0c3a389c90752 0x11f424484610e76 0x1cf44794705897a) (w 0xed23f8c3b70e8a 0x137c38284f10dca 0x1cec3a186610cde 0x1d0423e848d0912)) (q (w 0x14f426886e7099a 0x13342e687170ce6 0x1234230873b0e86 0xf1c2af46e58912) (w 0x1b9400c470587a2 0x1d343a78675083e 0x6433a847d09b6 0x1a2200cc41f0e82))))) (q (q (q (q (w 0xedc32046758c4e 0x17cc19a86128dcb 0x260600c89809143 0x173e334868d0b9d) (w 0xdac346c37b08f1 0x25fc21185cf0786 0x1d0c3a2873d0aaa 0x1224246847d0e76)) (q (w 0x173e2e685930e82 0x954321830b12a1 0x17344bf840f0b72 0x155c01084e50626) (w 0x1c5c33586730a7a 0x183c309857d0c72 0x1d0c28985cf0e92 0x120c24687410e76))) (q (q (w 0x863a685cd0912 0x245c436837d0fe1 0x1b1c3a2897f0862 0x15b41dd83b70922) (w 0x13962e6860f0af2 0x13c42be88bb0a79 0x13f430784e50e92 0x1d342e680210e8e)) (q (w 0x12343a0873b0e86 0x25fa010c4890906 0x21e400c8021085e 0x1d3c4c0841f0e82) (w 0xfec00c89d08043 0x49a00cc0210e96 0xd7c2c8402181fa 0x14642bb85df0412)))) (q (q (q (w 0xe6c294441f89f2 0x208415e44e58a5a 0x190e15085e28b9f 0x13e428c83d308c5) (w 0xc34149827c88c7 0x11e23f8c3110cd7 0x154186487986fa 0x2546077830c9177)) (q (w 0x2b421c497f83ce 0x2ac15e4981896e 0x263e18d833e930f 0x184a4d1c40f08d1) (w 0x2bc4a949c98bd6 0x273e3f7874692a7 0x16424e8c23f0675 0x274e2bb856d03be))) (q (q (w 0x4924eac3c1096d 0x13ac03284d112ca 0x624b2c37307da 0x133433349db8c2e) (w 0x16840d5854093bb 0x103c2da86070b3a 0x1a1c4b284b509e6 0x19a40a180e90c76)) (q (w 0x133436386e70e2e 0x121423f848109a2 0x1d2c1fd84ed09d6 0x179439d874313b6) (w 0x1b1e3a685550032 0xfac4b2c0650249 0x1b9c07484b70752 0x1d2c1fd812f0272)))))) (q (q (q (q (q (w 0x1b1e36389df93b6 0x27864ed892f0e95 0x278e26a84d306d5 0x1b9c4f2c0e9024d) (w 0x26c24f3c12f0272 0x26c62b6857707ba 0x1b1c25e89e713c1 0x18d432381d28d8f)) (q (w 0x245c43c886c8c8f 0x12dc21883b70776 0x11f437380e9096a 0xfec27584ed09a2) (w 0x279c3a289db0e96 0x1d1425e89e08e8b 0x11da436c6c70e7e 0x243c23e8957095e))) (q (q (w 0x12f443689db0e96 0x12be363873f0e8a 0x19b61da866d0e2d 0x260c2408373078e) (w 0x1d02363c44707f6 0x26dc2a044af895e 0xe4426484cd0e8b 0x168427584ed0356)) (q (w 0x1d2c1fd857b0b3a 0x1cec3a185130c2e 0x21b63a480190bca 0x49a43cc6070abd) (w 0x21e42da4917828a 0x12d425b840f0752 0x278426886e701d2 0x1d04436874709e2)))) (q (q (q (w 0x1344275486d8e92 0x12bc436874c90f3 0x276e30b874a90db 0x25b44b249e787f6) (w 0x149c1b6803107da 0x15ec2ce852f0a52 0x27a609786170e96 0x21b63a089df10d9)) (q (w 0x14a429380310339 0xb04148827e93bf 0x27b60cd89eb8586 0x147c23c83730e7d) (w 0x1cdc16181750062 0x13aa4f7c25504ba 0x279c00c874913d2 0x25aa4f4c4bd0032))) (q (q (w 0x3a439c86e713de 0x255c06c80fd12da 0x27844f384e708fa 0x644f4874709e2) (w 0x11e239cc4bd0e92 0x21b24b5c37b0932 0x1cf425784ff0e72 0x17da257c7410e9a)) (q (w 0x1ce6096847900ca 0x126624c849506d5 0x15dc2c6805103d1 0x152c293486d8ada) (w 0x132423f84e692db 0x149c1cc896893c3 0x14d411d862693cf 0x24942ce85a10cce))))) (q (q (q (q (w 0x1c0c39d87431252 0x26064c084b2924b 0x1d124f4c31b0679 0x16841c889ef8356) (w 0x3b425a49f18b3a 0xc34055827c93e7 0x166430a49f58612 0x187c32281d093ef)) (q (w 0x27e613982c283a3 0x244600c86171221 0x12be25789fb8986 0x15d2150c2a10bc1) (w 0x243c4ed45758752 0x27fe20a894e93fb 0x280600c84c313f9 0xe644f384710119))) (q (q (w 0x11c639e87ef09f2 0x107e2a586e5083d 0x12ca372c4350b91 0xc2a4f3c3dd07aa) (w 0x11f45004a0384ea 0x6421089fc9403 0x12bc500874108fa 0x14644a787468843)) (q (w 0x177c320840f076e 0x26fa046c741011a 0x268c2e045df87f6 0x15143a384fb06e6) (w 0x2343a485df0e96 0x1cf429783a50bfa 0x12bc500847d0032 0x272046c4210e7e)))) (q (q (q (w 0xfec1b9890f0992 0x16b4381873b013b 0x11c43a38a0108fa 0x108439f84af011a) (w 0x177413885c4811b 0x6404689da88e3 0x13341ca89ee811b 0x27448789e10b42)) (q (w 0xe561fd857b0bbe 0x1cfc046874913b6 0x1cec3a18a010842 0x12bc2d685e50e06) (w 0x273a046c47d0032 0x272210c36d06e6 0x1d2420f87470d8e 0x1cec3a185930bbe))) (q (q (w 0x136c39f85ad0e06 0x27ec3a080191222 0x276c297808d095e 0x1204330409d8032) (w 0x10841da83570cde 0x16b439d87430aaa 0x27c4270892486af 0xd5c3a4857b072a)) (q (w 0x1c0c39d874307f6 0x133426485ad0bca 0x6448884db0e7e 0x23425789fb0e82) (w 0x6600c89db013a 0x170a046c65d09ed 0x187a04ec5c11316 0x1c4a1abc4f70c76))))))))) (q (q (q (q (q (q (q (q (w 0x8240f443958642 0x10860d28834883f 0x12be12186330c99 0x18122fec4851365) (w 0x12da320c5cb058a 0x1734309464d93c6 0x8ec11f86268cc3 0x14e40bd851a8cdf)) (q (w 0x1b1e141826482f7 0x1a4e33486930bb1 0x1a4a381c3d31199 0x11da389c28f0892) (w 0x176c2e0473b8866 0x1854389860e8bb7 0xd7c1b2849e8e27 0x1cf60298128893f))) (q (q (w 0xc423a1c5790b55 0x9542e1474784f2 0x1d2e24184ec8e93 0x10ea488c43513e5) (w 0xe943fa4925889e 0x166c1a0498b8a4e 0x11aa4d9c4ed0bea 0x38c09249cf882a)) (q (w 0x27be40b830a93b7 0x195613186550ccd 0x27c61d281bb0aa5 0x12a21ebc3d700c1) (w 0x66427d49f381ba 0x75227dc1e30456 0x13a2322c61f0c8a 0xc343a849fb897a)))) (q (q (q (w 0x169c11449fd8626 0x7841864a018ae6 0xf3c225828a940b 0x42408381a903fa) (w 0x1d44458708820f 0x1a9c374812b00e2 0x42609781410272 0x7f602580e30e11)) (q (w 0xa2e19f898f13f9 0x49a1e7c109046a 0x8720fec14303fa 0x4bc145c28b0382) (w 0x39c374444b824e 0x263c19f87510656 0x8d422589fd8212 0x1f403a87370d4e))) (q (q (w 0x12c1e7444b80ca 0x112c03f83cf809a 0x250a503c0810426 0x1d8c30b88410212) (w 0x3dc3ac89fd046e 0x251437449fd88c2 0x49c505c1451413 0x118430b88410212)) (q (w 0x283e24284ec941b 0xfec09381470d92 0x27f450687630212 0x1a9c22580710e12) (w 0x42427649fd940e 0xcac3744a0787fa 0x121436481fd067e 0x185c3b182410212))))) (q (q (q (q (w 0x1a9c2258a07107e 0x7f64fe873700f2 0x4dc09380e30dd1 0x20403f444b825e) (w 0x20600580050426 0x282241fc2db0ecd 0x424505812701c6 0x1fa040c0810d4e)) (q (w 0x2c00281098426 0x1d8c11b828a93fb 0x1b2424887670c2e 0x49c09789fd028e) (w 0x20423e8477015a 0x2060fe875700ca 0x1c2403883cf0d4d 0x11f450340818102))) (q (q (w 0x1d401784790d4e 0x2060fe87570102 0xa2e23b847d09d9 0x13aa1e7c1e30621) (w 0x10c43ac89fd8986 0x1a9c1fe844b0516 0x1cdc03e882f00f2 0x2060fe87570102)) (q (w 0x18520fec4f90aed 0x704114444b8642 0x282a39bc73705fa 0x4bc30b87670922) (w 0x20409581470d92 0xebc255482f8d4e 0x28261fd8878940f 0x1ba4097882f0ec6)))) (q (q (q (w 0x1a9c040812b028a 0x282e20784a8905f 0xc6419f4a0d88ee 0x284e1fe84ea9423) (w 0x1cda50ac4c3105e 0xc6419f822f046a 0x3f407487510dd2 0x3640408a150eb2)) (q (w 0x4b40408963105e 0x79c18840818102 0x20be04f82648e6f 0xcf250ac58f0b55) (w 0xc9419e4a1785b6 0xa343094a1985aa 0x187a50dc325067a 0xcf250ec2310466))) (q (q (w 0x57a50fc31505a6 0x12ea510c2310466 0xa4c1884a2381fa 0x343844a25861a) (w 0x289e003875d0022 0x28a622c844f0b81 0x8a2515c0770455 0x78c1864a2d849a)) (q (w 0x28c627c8a28945f 0x12ca519c2470451 0x8aa51ac4b7015a 0x6342944a37849a) (w 0x12ec0f183c09473 0x159251dc31111a2 0xf541df4a3d875e 0x29062bb8a3f8ade)))))) (q (q (q (q (q (w 0xc2a513c75d144d 0x6d40d04a4384f2 0x9c42ee85c2948b 0xeb61d68562948f) (w 0x4ac524c02f08f1 0x25be4b7890a9497 0xc22526c18d044d 0x21fa527c30d0156)) (q (w 0x5d4116487f81ba 0xdac22b84b494a3 0xa4c1984a5391a2 0x295e492847894ab) (w 0x17242e0829704f5 0x296e2bf861094b3 0x11dc52ec3990705 0x29862188a5f88f6))) (q (q (w 0x10bc2e082970b91 0x298c13d85c894c7 0x7843f84a63885e 0x299e120898e94cb) (w 0x8b2534c1970581 0xd02535c15902ae 0x6d40ce4a6d8596 0x1b4a0cec5270a5a)) (q (w 0xf742c84a6f827e 0x15dc20f856c94e3 0x6c413f82bc883f 0x29ce4f5819f02d2) (w 0x15ca53ac4f10b69 0x9741574a778af2 0xd2c281889094f3 0xe941cd84789123)))) (q (q (q (w 0x29f62a7860494f7 0x29fe104821100ad 0x11ec23b802f14b9 0x2a064d884b694bb) (w 0x27aa541c20f0b21 0x14b2542ca73005a 0x1872543c02d005e 0x294a544c40f04aa)) (q (w 0x216423d847706f6 0x2a2e11a898e94a7 0x165421c8451096d 0x2a3e2288438951b) (w 0xbe2548c5450a51 0x235a549c257063a 0x13c42db48d782ea 0x15bc1ea8576952b))) (q (q (w 0x2a5e1b983ec87ab 0x15ba54cc1410d75 0xfec1f54a9b8b16 0x15bc541830c953b) (w 0xea43f44a8387aa 0x1c33f4a9f8aee 0x1c32550c7cb001a 0x2a8e3b9800d000e)) (q (w 0x4aa552c0fd0621 0x55c1134aa780fa 0x5cc006800702b2 0x89c02589b49553) (w 0x4455149b58452 0x2aae07c830c9547 0x2aa2556ca4f1369 0x2ab41864aa98022))))) (q (q (q (q (w 0xb0a557c1d7155b 0x25ec4104ab1832a 0x1f44594ab38b86 0x2ade07a812c956b) (w 0x2ae603d807d02c9 0x8ac0ec807d02b1 0xbb255dc247044e 0xbb60d88291056e)) (q (w 0x49a55ec4e50701 0x14aa55fc2c30156 0x14b2560c3a7073a 0x13e42944ac389f2) (w 0x2b1e14c8308958b 0x2b260db81b1044d 0x12a2565c1471375 0x23441e04acd882a))) (q (q (w 0x1fc0964acf8976 0x2b4e03e812c95a3 0x22ce0eb88b30619 0x232563c291158d) (w 0x65c03f408d8a6e 0xd942064ad594ba 0x1c0424886c0881b 0x1eec24886d295af)) (q (w 0x2b6e1fe84ec95b3 0x2b7623b85ff0b81 0x13d256fc4c50dd5 0xfa2570c6270d06) (w 0x10cc52f4ae3875e 0x1e403d801495cb 0xc452b4ae780fa 0xc141164ae99196)))) (q (q (q (w 0x10c45674aeb8586 0x3f445c8ad302b2 0x21ba576c1e303c2 0x2702577c07100ea) (w 0xc3252bc02f14ae 0xbc0964af181fa 0x130c26886f295e7 0x24c1ed806295eb)) (q (w 0x78c52040638116 0xf6e0f185768127 0x8aa4c8c5cb1321 0x28aa520ca870332) (w 0x76c54d4af78316 0x15bc02a856c95f3 0xe4c00d803295f7 0x6c314815e8037))) (q (q (w 0x6e042808703ee 0x7b2019c3610819 0x2b24042c22b009a 0x21e0db81b102ce) (w 0x8dc0f6c5310b3d 0xe4e1d783ea83ef 0x13aa206c3c50841 0x3cc25a442187e2)) (q (w 0xe941cc87ee8c53 0x2bfe2a6852895fb 0xaf2580c1bd0581 0x180c1604b039566) (w 0x1946328861e960b 0x147a536c13f14d9 0x121c34c4b0789e2 0x12143704b098d8a))))))) (q (q (q (q (q (q (w 0x12443684b0b8906 0x2c3e1b9851c961b 0x2c4607b80fb02ad 0x2c2e5858b0d0f59) (w 0x21ba586c86f1059 0x11dc15e807b015e 0x89a589c12d15a6 0xe0c23c4b15809a)) (q (w 0x209e0f28826962f 0x8aa58acb150455 0x2c3258cc1bb036a 0x2c6e09680f901ea) (w 0x2bd258ec07b10e5 0x1d1258fc4bd096a 0xdbe282834506de 0x1d1626188a11285))) (q (q (w 0x228618c8139067d 0xf5a27fc35309fd 0x14344ae40498092 0x1c0e1a7870287af) (w 0x1c42392c0110e49 0x554448471186a2 0x257600488f29123 0x25c241cc8391205)) (q (w 0x144f6490390e2 0x1a4e284869292e3 0xdba4f6c1391289 0x141c4aa436f86e6) (w 0x206e282881a92ab 0xefa56ac02d15a9 0x2c862b6856f00aa 0x2992392c1730e49)))) (q (q (q (w 0x4fc50b4a658016 0x13ee00484fa942f 0xdcc1fe806b07d9 0x2a8e3b98aa29647) (w 0x178e4bd85e30b85 0x12d2592c19513d5 0x25341c04b27897a 0x26524a6c7ef09f2)) (q (w 0xff434f49958006 0x2cae2618acc9653 0xb0a149c2930579 0x13942a94b2d84ee) (w 0x261c0934b2f8a52 0x1ec07281289663 0x232603d88c89667 0x13f259ac4c50d61))) (q (q (w 0x1540f44b378b7e 0x150259cc56f0ada 0x2a1409646758cea 0xb040ca81569677) (w 0x15bc1ea8590967b 0x2d060088a6a967f 0x1c00680110d31 0x2af42964b438f9e)) (q (w 0x2442c882c957b 0x2d1e2e687aa968b 0x19fa5a4c1db044d 0x9d45594b2b9656) (w 0x2d3620a85b49697 0x2d3e3e785cd0f95 0x4434c85cd1541 0x2a865a78007001a))))) (q (q (q (q (w 0x1c006801102b9 0x9a43924b4f8a16 0x2d4e008815696a3 0x1f7a229c4530bc1) (w 0x131c3dd4b558b9a 0x7425acc70116af 0x1d9a022c04503ea 0x14c42f841d18b9a)) (q (w 0x2d760f18aac96b7 0xd4c1a7835b13a5 0x2d7e21785c093a7 0x2d425b0c0f3096d) (w 0x2d8e188830d065e 0x2d961968269060d 0x2d9e0c78b510579 0x27725b4c66f0ccd))) (q (q (w 0xe6446649dd8c4e 0x233623b847b10b2 0x2dae351837f0a55 0x2d925b6c02d0581) (w 0x9cc1844b6581de 0x2cfc106856e96df 0x2dce0cb82ba96e3 0x184a5bac40f164d)) (q (w 0x26d24c8c4a91322 0xdcc28f4b7781fe 0xb4406082b296f3 0x2b1c5648b4e96f7) (w 0xb841728b4e96fb 0x25f64be892096ff 0x2e0602880551189 0x5625c1c9530b89)))) (q (q (q (w 0x150a5c2c011000e 0x70411349b7936e 0x25043654b8782ea 0x2e2e4a086de9713) (w 0x2e3634b84c50e35 0x4de34b81370029 0x19f25c7c00d0029 0x1efc0068011000e)) (q (w 0x1d9c0bf87d69723 0x234446684b49727 0xe943f248cd885e 0xe7c3f243a58736) (w 0x1c0c23b4397872e 0x10bc25a88c5074a 0x15dc59b8310873f 0xe962ca810103ce))) (q (q (w 0x206428d85cb11d5 0x17ec49045958be2 0x77c40045fb9696 0x171422c88208e07) (w 0xc340e0821a88b3 0x23ae11b833e8fcb 0x2dc259bc3b70ae5 0xad22d3c56f0b4e)) (q (w 0x1040e94b9584b6 0x16420e9c2f905f6 0xebc3e843e187c2 0x2e5e1f683eb06e6) (w 0xd4c1a8835d1205 0x2e6e13a85c49733 0x2cf25cec0af08ed 0x1e45164b9f90ee)))))) (q (q (q (q (q (w 0x23660b688d89743 0x8aa5d1c3ff118d 0xa04448418b8316 0x8cc118803f0bc6) (w 0x88404d801d04aa 0x5fc15988190436 0x179427787571076 0x9d4498876c807f)) (q (w 0x179401f8b0304aa 0x13c43d5855d09de 0x155c2b687a6807f 0x155e1d484ef0af2) (w 0x17c25d2c3fb0f51 0x13dc34186270bae 0x2d1c2f84ba78b5a 0x1eb438a87a1174e))) (q (q (w 0x20b44308b20974f 0x2b2c2d58afb0816 0x102c2bc860e8817 0x206a205c7a709de) (w 0x122426684e11432 0x52448286f09753 0x2c2c5d4840b025e 0x1eb438a877f0bce)) (q (w 0x175c2f9440b8a5e 0x13dc34186271753 0x20ec5d3840b11fa 0x2e9e3d687150f42) (w 0x4ac03888e51619 0x17ac19e4bab9596 0x9d45814bad8c12 0x13dc1e689cc975f)))) (q (q (q (w 0x187c0af863b0cd2 0x12342448a1909d6 0x2ece0978baa9763 0x2ecc50c89dd1761) (w 0x1dfc244848d1616 0x2ed63d687150f42 0x13a44af8bb30da1 0x17bc2e684f6976f)) (q (w 0x2ee630f881b0c76 0x13245dc82d51751 0x2e9c5da8bb7099a 0x8cc11882350d5e) (w 0x1c543d0877f0426 0x2e9e11787ad0a26 0x23264648b311679 0x172c5a389210ed9))) (q (q (w 0x2ea619e85f10636 0x2ed63c082df1191 0x9542e585c3168d 0x2ea25dbc8190be2) (w 0x2edc3ab8bb5025e 0x14e40d282d91552 0x8bc3d687a30346 0x175c1ab47a395f2)) (q (w 0x2d743b643578b9a 0x2be63c083130636 0x184c30a81ff06ad 0x17ac0ff8610976b) (w 0x19a450c833d02be 0x12245da84cd09c2 0x1e843bf87a3091a 0x1cfc57c87ad0e2a))))) (q (q (q (q (w 0x13bc3d3822f174e 0x17d23d1c7a91616 0x2eee3d6853905b2 0x2325dec4c90cd1) (w 0x1972046c5f511fa 0x18442e684f707ee 0xce45dc84ed03fe 0x1334264808d05aa)) (q (w 0x1e843bf8bbb176a 0x1cfc57c87ad0e2a 0x1e8c3d3822f174e 0x161430a408d8f52) (w 0x13dc3408669099a 0x123424485cd06ae 0x161427086128b0b 0x5044c74585867e))) (q (q (w 0x9340f186af0eda 0x4bc464465d8b4e 0xcec19f82c51076 0x13bc32e878115f2) (w 0x197604687a90f4e 0x7041898801168d 0x1db410d833b0be2 0xb645db881f0eae)) (q (w 0x1eb427781790a72 0x5e632e873f011a 0xcd4357840b0be1 0x19a42668bb10282) (w 0xc94194835702be 0x1c543d0877f0b0a 0x12342448179011a 0x2622205c7ad0f52)))) (q (q (q (w 0xcd45d847a3864a 0x145c33485f1099a 0xca410d835702be 0x169c2c281c1064a) (w 0x1dfc244848d0816 0x1eb427787150f42 0x1cfc0bc808d0f4e 0x2ecc357440b8cba)) (q (w 0x285c41d81410da2 0x16163d6833b067e 0x1e7c28b80f30fc9 0x1db41ab87450bde) (w 0x1614189831b0652 0x5e420589ed0de2 0x1c543d0865d0e7e 0x23604687ad0a26))) (q (q (w 0x2340bcc5930c31 0x78c2d38aac811b 0x1e04189831b0eda 0x1976072882c8817) (w 0x1abc3a2c0790255 0x1aba3f2c12f0282 0x232609781411756 0x2ab24c4cba50b45)) (q (w 0x15bc59f85a7041e 0x24845a34ba783c6 0x26b43784bab8b96 0x2ece3ff876c9763) (w 0x7045dac0790451 0x2eee0e085629773 0x1a525dfc2af0ead 0x4e45d84bc18cde)))))))) (q (q (q (q (q (q (q (w 0x2f0e1a08bb1825e 0x1db25e2c2790dc9 0x16125e1c81f1786 0x2ecc18d898f0fca) (w 0x16165e182c51076 0x1cfc0e589a905f9 0xc6c19e812f0fca 0x13ac2068bb6978f)) (q (w 0x2eb430587570ac6 0x17c45d48489091a 0x1c543d0877f0bea 0x103619e81fb1432) (w 0x15e430684210b55 0x2eb6266881a9753 0xff427684eb0912 0x14e431a864f0486))) (q (q (w 0x7ec55681c1081a 0x1f9450c833d0626 0x1c543d0877f0426 0x2f1c3b6822f0f02) (w 0x1d5c0bf8bb6881b 0xcf25dbc5f11756 0x9545df4bc99762 0x158c0e083091002)) (q (w 0xc4c19b8ba9007e 0x2edc29785171792 0x2f1c3b6840d0e7e 0x1ea42c2822f0f5a) (w 0x23427887ab02f2 0xbf201fc4ef0a26 0x15640ff8931105e 0x72c2038242881b)))) (q (q (q (w 0x18d40af864f0cd2 0x13b412a893103e6 0x17542f584cd0b86 0x103430886150b96) (w 0xccc16c82cd09de 0x20ec5d9833905aa 0x5e42c2803f058a 0x144c38a87a10efe)) (q (w 0x23427887ab0f5a 0x23601e81d4807f 0x1d5c0bf8997043d 0x1f94368873f1192) (w 0x144c4c7812f027e 0x185c4c487a88487 0x70454f440d807e 0x1ea428a85170436))) (q (q (w 0xfc30b8ba70e7e 0x1db4206878109de 0x13aa121c7a70486 0x9644aa440d93ee) (w 0x1fa40e083891262 0x1dfc2bc85570ade 0x185c3d484ef0e2a 0x14543364557807e)) (q (w 0x1eac2ab859d1252 0x2e943d487a10efe 0x145601f86170f4e 0x19bc2abc28303a5) (w 0x16b427b86830c96 0x13245d284ed0a2a 0x1e8420684c3099a 0x1db411f823b0e2a))))) (q (q (q (q (w 0x1f9419e8781174e 0x90c11b873f0816 0x1e9c01f86170f52 0x138c460424389de) (w 0x102e463831b131e 0x1ea428ac3fb118d 0x1616121803f0c2e 0x1334264828d0d25)) (q (w 0x15ec4608611067a 0x133426486668c9f 0x10042248692905f 0x20bc275860f09d2) (w 0x24a432783250cde 0x2f042ec464f8af6 0x1f9432748c9851a 0x13c42c282370e7e))) (q (q (w 0x1c543d0877f0486 0xfc30b87a90bca 0x90e2e58748807f 0x20ea2c2c1c1167d) (w 0x7a2327c2c514d2 0xeec2bb4749915a 0x86c046821e915b 0x262655982ba811b)) (q (w 0x24fa4fbc4c30f3d 0x13345de4a9f891a 0x1e7c430882c974b 0x184c2bc84c315f6) (w 0x19740934bb38c22 0x19763788acb1116 0x4e43688bb78d5e 0x263c097813f0282)))) (q (q (q (w 0x20b25dfc76d177b 0xb243ab8877131a 0xca4378862712fe 0xcfc18983250656) (w 0x1c543d08bc3058a 0x1e9c3d28bbf1762 0x25fe01f84f30d06 0x1ea45d382370e7d)) (q (w 0x123429f4ba78f02 0x155c19e4bc18be2 0x8ec337873f0fca 0x1e8430b87a9046e) (w 0x155e18d864b0e2a 0x1cfc3f2864f0679 0x25fc2ab831b0f4a 0x193e01f84f30d06))) (q (q (w 0x285c3688acb1765 0xd5c3578a19025e 0x8cc11a8231143a 0xc6c2ab87ad0c9e) (w 0x1e9c27787150f42 0xfc279863b0d06 0x65c41d435792fe 0x78c57c8227067a)) (q (w 0x2ec450c8a1d0e7e 0x1db45d386170f5a 0x13bc38a87a106ae 0x13cc31d87a70f4a) (w 0xd5e4bf822f007e 0xbc41682771311 0x65c2968b150456 0x193e01f87a509de)))))) (q (q (q (q (q (w 0x25fe2e685d715c1 0x13b2205c40b06ad 0x20bc20289bf0722 0x184419e828d0cde) (w 0x1e843bf87e51182 0x8dc39f857b0e2a 0xd5c3d4840b1313 0x2eda205c76d0636)) (q (w 0x263c09781410272 0x193c41d833c95c3 0x18ec50e873f0fca 0x2d1c2e685d709ea) (w 0x1eb401f87150f42 0x2dcc41d464f845e 0x2dce3f2833d058a 0x49a5d3c38f0bdd))) (q (q (w 0x1bc411a86af0292 0x3645b9873f09a2 0x1564498825505fa 0xfc3d286110c26) (w 0x1b44570864f06ae 0x102c30b87ad142e 0xcfa205c76d0636 0x185c3d48bb11312)) (q (w 0x12345d384ec95c3 0x1cfc5108613174a 0x193c162883b14d2 0x2ec419f8a19067a) (w 0x1e843bf8ae10f5a 0xd5c01f87a50e2a 0x6b433a464f8816 0x2f0c463859f080a)))) (q (q (q (w 0x2b862bd87150f42 0x12f42618b610f3d 0x7042b183a9125e 0x8bc11b873f155a) (w 0x1ea45d8857b15c2 0x2b863c085e50c2e 0xca419586f10c32 0x102c3278313064a)) (q (w 0x1e925b9c357007e 0x61a5d9c03f14d2 0x7e10d821d003e 0xc3430780f313ed) (w 0x1cfc00f81c10ab2 0x2eac30f863f1766 0xb1441d82cd05b2 0x13bc38a87a11786))) (q (q (w 0xcac3788ae10f5a 0x193c18983250652 0x7e01f83570816 0xc2a0c3c5491471) (w 0x20b22acc0eb04de 0x61c32985591482 0x1e0455681e103ae 0x156601f87a509de)) (q (w 0x189c2f986891781 0x156439f823312fe 0x8bc1998b730b26 0x1bc457087ad003e) (w 0xc4c192832b0652 0x1c543d0840b0c9e 0x61200fc357007e 0x2c6459740238046))))) (q (q (q (q (w 0x2c04597403f8a52 0xb1416041858a52 0x98e328826286af 0x20bc205c3890769) (w 0x13b427584c3099a 0x156633887a10efe 0x13aa327c2c50ffd 0xcfc1fd85a10c1a)) (q (w 0x1ffc41d497f9762 0x25fc3b649f7858a 0x102c276497f977a 0x155c333867107f6) (w 0x103426184cd0992 0x1f943d0877f0636 0x10364bf82370e7e 0x10343b681e31769))) (q (q (w 0x1abc11b873f045e 0x10363d3897f0482 0x3642abc0790251 0x5e620681789473) (w 0xe02206c0790455 0x2b86272852d150e 0x1584192831b0089 0x1e842bd89891216)) (q (w 0x8fc11b801f0e2a 0x13aa022c17912fe 0x1cc4394179898a 0xe961dd83a490e7) (w 0xb6419480a304c5 0x2f0c19f8a190b6e 0x1c543d085b51156 0x193c5e140a3803e)))) (q (q (q (w 0x185c3d688ab0eae 0x1143d48bbf1762 0x2ec417880a284c7 0x98c5a387ab177e) (w 0x1143d486170f5a 0x2db40ca822a8147 0x18441f8874284c7 0x14bc2f685e909da)) (q (w 0x20b458a81750a36 0x1fdc53487a504c6 0x7c19e82c51076 0x28c11786170f5a) (w 0x1ea43f2876d0636 0x7fc457464f808a 0xcf4308853d0352 0x198426184c91432))) (q (q (w 0x1f9432787ab168e 0x1eb400f87150f42 0x1db418d80a30c2e 0x13a229ec0450f52) (w 0x189c417864f9392 0x1f9650c833d153e 0x197241dc0e511d1 0x1b443f2812f0272)) (q (w 0x1c543d0877f142e 0x1db418d86170f5a 0x8d435782310466 0x1ea4051853d0e7e) (w 0x27dc19e453d808a 0x1ea429e8bb10c2e 0x1224274465d808a 0xfcc368cba50cd2))))))) (q (q (q (q (q (q (w 0x1eb43bf8559153e 0x288429e8bb10c2e 0x2be439f82330c4e 0x1e84051822f0f4e) (w 0x197419287150652 0x2ea22acc0450f52 0xaba44ac609112a 0x1cfc3ab8255042a)) (q (w 0x70455688010612 0xccc2ac88950ac2 0x7c3c0865d0626 0x28c11786170f5a) (w 0x1143d4853d1762 0x1e7c31486f08ab3 0x12f426184d1081e 0x7c19e864f0b6a))) (q (q (w 0x1eb45a3853d1762 0x1ea42ac87ab0c2e 0x6ac0af401f808a 0x12343078ba50be2) (w 0xca419985f3112a 0x15645a3801f064a 0x28c117853d1762 0x1eb438a87a10efe)) (q (w 0x7e02287a90c2e 0x13b2022c02d11d9 0x63457f40a387f6 0x161a2acc4f90a7b) (w 0x15ec2b045878c6a 0x193e117881e8c6b 0xdaa32ec589166d 0x364096473f806e)))) (q (q (q (w 0x17244bd84368eaf 0x25fe1fe86ae915f 0x262630a855b0955 0x2da24e4cba502bd) (w 0x13144f949f78802 0x18fe31f861e93e7 0x150a57cc237131d 0xe2c2a14aff87ee)) (q (w 0x146a2a1c51b0a3e 0x72c17c4b0189ee 0x2cde0e1821a9633 0x20b25b9c0af04f5) (w 0x2ea6091893300ea 0x28825d5c4f91579 0x19ec2494bb1974a 0x8342b944938c72))) (q (q (w 0x27c363420d8406 0x24ba31cc2fd05f2 0x13c42dd467b8986 0xafe0ba82be8d8f) (w 0x1b92407c997101d 0x173437f46e584ee 0x2ede16686e89767 0x22aa5dec4c30f75)) (q (w 0x7844a84bbf846a 0xc44102833092a3 0x24bc3f04bc18616 0x19a41e686149787) (w 0xd025e3c2c71442 0x2f2e1648bc9847a 0x15ca5e6c4c30c25 0xdcc452458d8b1a))))) (q (q (q (q (w 0x16360ef858c979f 0x284c27484830d7d 0x1c04594874a97a3 0xe25e8cbd109a2) (w 0xfec35d4bd3874e 0x15342954bd587fa 0x2f66117833e97af 0x9160eb82450451)) (q (w 0x20fe44e883f0d91 0x2f6e12481890455 0x2e160b9800d1709 0x13925eec17f043d) (w 0x9443924bdf8326 0x21c43e5424f849e 0x11fc267883484a3 0x1ac10e4be18902))) (q (q (w 0xb343534be3846a 0xcf411a8be58d7e 0x8dc4954be7867e 0x2fa61dd85729257) (w 0x14aa5f5c1570575 0x1ac25f6c52f0702 0xcac37e4bef8986 0x1c945c2831097e3)) (q (w 0x2fd63348a2097e7 0x2fde26784cb0ccd 0x2a6a5fcc2d90f45 0x95417d4bfb8382) (w 0x2ffe1c3818297fb 0x300628485050bdd 0x87c1a0817506ad 0x300e0e0822086af)))) (q (q (q (w 0x30161a9834d0a4d 0x130427583c50955 0xcf44018bf0980f 0x302e3d1882e9813) (w 0x2e3e0038011171d 0x2faa05ac0b501a1 0x227c3ee4beb82b6 0xb7c13682bc913f)) (q (w 0x303e1c78692981b 0x15ca608c2371155 0x50434f4c13877e 0x2c8c3eb4c158272) (w 0x1f8c2628acc982f 0x57260cc7ad0e02 0x2c3a60dc6a30336 0x120c2fa4b0f82fe))) (q (q (w 0x1d40914c1d859a 0x2ede5db87008247 0x289e51382cd1685 0x3400380110d2d) (w 0x24ce0728932983f 0x1a3a49fc481127d 0x308600680070022 0x308e12e84150b75)) (q (w 0x1ebc38c87831069 0x1f143c98834984b 0x130c3da48358e56 0x3c1a7841e984f) (w 0x80c5c24c2986a6 0x1c9400888ae9857 0x1df40e587dc985b 0x30c639288ae985f)))))) (q (q (q (q (q (w 0x1f74380887f0f75 0x72c3ec487f8efa 0xea425c4c338ef2 0xd3c1dd81608973) (w 0x30de09f86dc986b 0x30c60088b4f1861 0x4400680070e35 0x30863e38c209873)) (q (w 0x30e261dc3730fa5 0x12443be4c398f62 0x30fe248869c987b 0x13a427583fd0d7e) (w 0xff459a8b289883 0x1ad635a8b8e966b 0x14660fe82090a31 0x1c025c7cc3d0d95))) (q (q (w 0x130c6204c3d89a2 0x311624286d89887 0x1bf2623c06b0d61 0x243c099c6dd0266) (w 0x1afc60b87ac9893 0x1eb45a38612982f 0x46c22f80b69897 0xc452f4117822e)) (q (w 0x240a08dc2c108f6 0x2b6456d4a299452 0x310e6208c4317de 0x1f7a626c3650941) (w 0xff435e4c4f87f6 0x27ac0188a7298a3 0x14342934c53923e 0x5cc0038b528a4f)))) (q (q (q (w 0xe642504b53801a 0x17d21ccc47708f6 0x2b7c3b74c558a62 0x67e018819e95bf) (w 0x1f7c3ec8b551529 0x2d562bd860e952b 0x260260fc6f7183d 0x315e1b283b71362)) (q (w 0x1ea262cc4d11651 0x1bf262dc6dd090a 0x1eda62ec69f0812 0x12143b64c5f9182) (w 0x12143784c618d96 0x2db45f54c638d82 0x1fdc093812b01ca 0x1c407d812898cb))) (q (q (w 0x31a64c68bea98cf 0x4aa39ec0710e79 0x31242744c6b95de 0x31b65c4877c9893) (w 0x10bc07d88711199 0x31be21789c090e3 0x19f434c8c550d1d 0x31ce072812698e3)) (q (w 0xf8263ac06b0d7d 0x14341cf42118422 0xf860a1888a873f 0x2c6a5a2c00f1689) (w 0x51441d4b1b88c2 0x25f6134897c9077 0x19d2149c2990525 0x9e45c146758a0a))))) (q (q (q (q (w 0x161e28385869707 0x239a326c8b90c99 0x51c5d448e782a6 0x6e0a8801a9753) (w 0x2d1263bc4f90b81 0x208c62b4b458026 0x31e61fe83ea98af 0x2a3263dc3fd152d)) (q (w 0x2a543e94c7d809e 0xd944ea4a958fc2 0x10e6567843908a2 0x2ba458d49d598fa) (w 0x1a7a090c12101fa 0x2e12574c6b1098a 0x2c8c3e94c7f8412 0x80e10181ea9647))) (q (q (w 0x12c5988b6d10dd 0x31f2640c1270256 0xd442e04c7d8016 0x32165988c689907) (w 0x273c643c3730f65 0xffc54b4c8988da 0x32361078b3e9917 0x121e3d384870db5)) (q (w 0x1db2647c27302b5 0x274c556476d8906 0x25143754aad83c6 0x269e23e89a69923) (w 0x2d0a042c085044d 0x1ea2649c6530906 0x1df264ac7e10906 0x235c28f4c978eda)))) (q (q (q (w 0x11e4207836d0b76 0x75c5c248d788ee 0x326e0ac8b3e9933 0x1b1264ec3fb152d) (w 0x8dc10d4c9f85b6 0x328e0a08ae69943 0x178a652c13f0d95 0x24e4653c6a312fa)) (q (w 0x2384476493984ea 0x9cc47148e184ea 0x4bc651812a9953 0x32b60a388429957) (w 0x2e943d18a21067d 0x2552657c4e9105e 0x2faa658c7270f1e 0x2d2e5cc815d1696))) (q (q (w 0x1dea659c0791235 0x17ac2e6833d0636 0xb0c05789ea996b 0x32e641d868e996f) (w 0x52403980590121 0x24603c814a80b3 0x56265dc0710259 0x32f6186830b04e6)) (w 0x32fe07a80e70d2d 0x342660c91f0969 0x7a661c0b30292 0x331623e848308ee)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,1425454),(13,1115158413742489773173568690765327174625009678),(15,1753174),(16,14698373280),(17,10847144907794660253719),(25,14295900304),(26,62870046267194771252543623),(29,109962371203209),(31,74962256293718159898493070),(34,1094477526070321287),(36,111611974123661),(44,62870636662090919568351371),(49,435806883542358030672054009992),(64,1490998),(66,8633913992795529773222),(67,1053944579802652841),(70,90068884532268669761585190),(72,788218455946100879),(73,8670987648018593210506),(78,9003105606939157643476),(81,7584022560),(83,116560246309013),(90,6789217058629136621704),(131,9135411188751258165245873797788206449078548275226),(132,648596970684858415),(139,465519862336850895076083253388),(141,1035946125889568951),(144,599227965676834873488524402834),(145,87971266175111),(153,1080949682677350433),(155,5756041755717075517473),(166,80273610948643),(171,873790146729820294),(172,873792345753075846),(173,873796743799586950),(174,124804368777350),(175,14905419600110310195234),(176,873791246241448070),(177,873793445264703622),(178,873797843311214726),(185,107214464712872),(188,50033148035101),(189,544992186337779753),(193,102158438020457321854566470),(194,9150666051479267631270),(195,1085494518957334697),(197,792729753027199111),(206,8523413684433464967302),(207,1035937327380496551),(208,1035927981128999046),(211,6241755206),(232,1116992770998689846),(233,90068884541281916531621932),(234,10994736881380184383498),(244,837765199746654346),(245,1053937981860438154),(246,544997684567400496),(247,1053944579064422538),(251,544997684567400495),(254,1094503917571096746),(257,1053939631262097546),(262,129206173704365),(264,16108069005),(289,133605830336563),(290,842269349196734606),(295,8892357563211104788625),(296,15369650290),(305,828762948562706567),(306,282280554095039643588122443794),(307,11289920815357093109778),(309,101167352160403),(317,837769598330101906),(318,1089971177462849682),(319,1089973376486105234),(325,118211593502752),(329,12685074613),(330,133056142303399),(336,134706416484541),(342,1058466873409224843),(351,101167352135719),(374,136351858450599),(427,824185123242246158),(439,36271648796553706417479720),(442,2028456387322249135360833805762570),(444,12027736550504451858438),(448,117661167575174),(449,126457260597382),(457,58829979648014),(458,63228025987101),(459,1094495120404390089),(460,1117010919316668568),(463,1094502817254269082),(464,127007620407462),(466,1058472370967634059),(470,59380809179178),(474,12175328519692197920838),(478,128657491853515),(479,119860459298954),(480,128656552321162),(487,1058448728716075162),(490,129207784546474),(491,1080992019110232231),(493,1058470170803527855),(496,10537345171),(517,99740291233323433438314569),(518,96768768655505),(520,481941791085092944),(523,851278747542053002),(526,12470404365078758055954),(527,8670987639222433071242),(528,14026506272),(539,981902380739747986),(540,73148646149317537614151818),(541,1089990970819895442),(542,1089990970954113170),(543,109413689344135),(545,1058466873409249419),(549,59379802398749),(553,134706416476340),(556,9150679554580494622898),(561,73450951463264434129682626),(568,1121529911972421813),(569,74962366992199753001500882),(570,14497276099),(579,8634040080387332194393),(585,2434136767347830231678982132613144),(588,9187505488733838868674),(589,8412692696941886718105),(591,136354006221005),(599,2271877479334687806636249575604240),(604,990912328638873675),(620,14832844956),(621,133605361385687),(626,127008761258150),(633,194620672491619),(634,194621209362531),(635,194621209395299),(637,68613440138143526198296711),(638,16242229475),(639,16242262243),(650,7584178224),(652,1094503917571096749),(659,127008962789574),(670,1121523315976298665),(671,13282160193960348811304),(672,13282196222757367775272),(673,108807751488354105707266086),(679,1080992019110232232),(680,136355079839911),(681,1117024664621220008),(683,96218006110353),(684,9187573052624927580329),(698,1062978719843696715),(706,1080993118353195051),(707,277331515939561726010775109666),(710,1058458625931436205),(711,130307833036972),(712,131957301805228),(714,73446708122085549928800294),(723,129207784317098),(728,517964540253012019),(743,1117027411990864050),(748,13724918087124272185396),(749,1121529913046376658),(751,7584178280),(752,134706416484532),(753,1117026313418735794),(763,13355319310),(765,1094498966815842487),(766,47834259185689),(781,14351864145614343323654),(782,66528171671602),(783,14315123789751604543522),(784,2312442300355490579888528234397714),(785,14942159955973048975366),(786,15089733908562725388294),(787,15089887040847405711394),(788,990912328639144093),(789,3186971),(791,3318043),(792,3350811),(793,14499591230488700059682),(794,62129588420650),(795,14794739135668052885538),(796,2312442300960211771139970346336296),(797,3187043),(798,96218006110347),(799,10884029392041627942946),(800,1121523865060548665),(801,136355885252797),(802,2150183023526277184971203076702218),(803,2150183021712667094620374800023562),(805,3350827),(806,8412701696994047139994),(807,11878752312),(808,11326751249810657181730),(809,963869287847886934),(810,16617053857906804222975521130776256530),(811,614054529363309102598229131288),(812,3350841),(813,80273610948675),(814,1085496717511073962),(815,3187015),(816,66528171753532),(817,3318099),(818,2353036844632617677339224235900994),(819,15052993570294320398402),(820,14942313105852063088706),(821,73146911988722182323912850),(822,2150183033198864495656684560629826),(823,15089945614031377539106),(825,3187027),(826,297137347494716228791800496162),(827,80273610948709),(829,7584047136),(830,1035908187906162790),(831,1089951383434608754),(837,2353036844632617677339223631872032),(838,127008090284233),(839,1080944184179867760),(841,297140974714950986839901093940),(843,702641815480746012),(844,1116972981198831736),(845,1053922586415644778),(849,15705358563),(850,66528171753560),(858,810742502202146832),(866,684627416971264024),(867,517972787932577842),(872,122408203798448790661775392),(882,1094498968963309715),(897,8966176069101918019757),(898,58830449516621),(900,819735405792378934),(902,837749804301860922),(904,69823509818040105039192202),(905,2434171435411844410366175868420162),(907,14315123807345938333762),(909,981864992377716826),(911,544999334170427496),(912,64080595611984007657504902),(914,1026919683100868776),(916,58829979664410),(918,32439351377949),(920,58830046847058),(922,16617155289764583561958767352223170594),(923,1058448728715903115),(924,118761685467216),(925,133605160050835),(926,111611168825483),(927,68916594056362102688456841),(929,1085495067505197165),(930,11745362065),(931,1094477525197996179),(932,837765199746654368),(933,66526292607008),(939,1163291),(950,963872582959571002),(977,1842027227269890082),(1010,299611715087792850154199203872),(1011,63775701311520),(1012,7583907910),(1013,1117024659184681049),(1014,1117012018828288152),(1015,1094503917638443206),(1016,8929066404872709161106),(1017,12282380345),(1018,74962256293719262832951494),(1019,133603012305043),(1020,8966158066798841749651),(1021,1058448728514674830),(1022,463901001410535466),(1023,133603213639863),(1024,1094478076094898346),(1025,62126165450784),(1026,1080983767806247005),(1027,1080949679992578107),(1028,133603280773267),(1029,15839617219),(1030,120960977617043),(1031,720634768211181615),(1032,4464621021529240969264),(1033,544997682687901728),(1034,1044962120431952007),(1035,8965991420966902775942),(1036,66524144877606),(1037,2454431560583041301546289728946210),(1038,133605831139541),(1039,3959881776),(1040,136355885252793),(1041,1085496717980950733),(1042,126457864577158),(1043,1062978716488294539),(1044,544997684231815238),(1045,1044962122311065775),(1046,963850593868234838),(1047,1837523629790265410),(1048,707150362641645626),(1049,837755852756664378),(1050,594245071879327059109264850984),(1051,87967104983114),(1052,1053963273782313164),(1053,10537279627),(1054,127005875388591),(1055,136351656902713),(1056,1117010367546597430),(1057,12550668435),(1058,133606032556210),(1059,16309330098),(1060,103366643826827),(1061,842270997189091467),(1062,14698373262),(1063,120411020517523),(1064,873798942822842502),(1065,102814740168794),(1066,11745312907),(1067,12550791307),(1068,1761475),(1069,1062978718233223343),(1070,1058466873409683661),(1071,1094504467595583658),(1072,14698152083),(1073,1085494517078286505),(1074,1040432130981970062),(1075,3221487645),(1076,128653330300989),(1077,15503745190),(1078,71032730754029767500349595),(1079,968374534997622918),(1080,133605361377419),(1081,842269899086766219),(1082,118761685950611),(1083,102816686727315),(1084,5368971293),(1085,129206173802669),(1086,481918149437284378),(1087,74962034874220488720056367),(1088,30789479956497),(1089,120410080493651),(1090,10537353369),(1091,136351858475181),(1092,995399433578709153),(1093,10738704531),(1094,102816753819802),(1095,2028448957264014187361744988487686),(1096,29922832695026112912244742),(1097,2170465435547780508135207559380998),(1098,72844274430690835927859232),(1099,102816283836477),(1100,481917598876090382),(1101,121510196510876),(1102,136349642858551),(1103,9150639005139001606187),(1104,3959816221),(1105,120960977617083),(1106,463924642386993199),(1107,129207784136843),(1108,129207784038539),(1109,66524144861216),(1110,1058470171944239243),(1111,8966135553199758000274),(1112,990912328639144083),(1113,842269349196808334),(1114,96218677321870),(1115,517946946456313882),(1116,14698438810),(1117,914334090999840907),(1118,131953073455153),(1119,131951059410991),(1120,62129588371516),(1121,102816283836459),(1122,1094495120404332698),(1123,62129588273200),(1124,2434178864865948503441732438204450),(1125,118211594215559),(1126,1094500068475199642),(1127,14430126281),(1128,120410617782426),(1129,14698045582),(1130,1080963428250878096),(1131,7969961814375443259490),(1132,136351858401432),(1133,544999332425170969),(1134,129204361674891),(1135,8486335540454718029958),(1136,8966153550553756844166),(1137,1035928531555958918),(1138,8486326528306452783238),(1139,2028404386284037923462673126735878),(1140,87971266175115),(1141,62126433886240),(1142,133603213631654),(1143,1094477526070542490),(1144,119311374540934),(1145,8412683683694915371161),(1146,133605831188693),(1147,1094498968963555482),(1148,1094498968359362743),(1149,571997214079711165617330774162),(1150,66528171720760),(1151,6107578442),(1152,247615514018863101733507317766),(1153,1117026313418997970),(1154,3758358557),(1155,120409141239986),(1156,8670992143371883397274),(1157,62129588420682),(1158,2028466291749516060052333485178886),(1159,7584055384),(1160,1094495670428213395),(1161,47833453879321),(1162,134702725243050),(1163,10537353361),(1164,6107512858),(1165,10268844174),(1166,66528037666857),(1167,1035943925054292115),(1168,1099011914909311159),(1169,64325457190944),(1170,1089990971155439762),(1171,10805280848),(1172,62129655570505),(1173,7584186415),(1174,120407261945998),(1175,7584055328),(1176,3959832618),(1177,86321931624587),(1178,7584186472),(1179,50033684906013),(1180,74962366969657562588463243),(1181,11476099122),(1182,1085494518957400233),(1183,5839069216),(1184,66526627758105),(1185,6107627552),(1186,5905842205),(1187,100616656593031),(1188,8633918497494601515146),(1189,270363),(1190,8966176093294126874824),(1191,56630755123282),(1192,846779546028187787),(1193,1053958323832209555),(1194,279807395206457740615961870370),(1195,1261601),(1196,544983387359035417),(1197,12349530151),(1198,8412683683694915035271),(1199,6174736409),(1200,7248511035),(1201,1163297),(1202,10738679823),(1203,100617193595046),(1204,8560329705974331408578),(1205,136904701567177),(1206,1121523315976511686),(1207,9003105544809300516938),(1208,1089998115900416135),(1209,1121523315976364201),(1210,1121529913046130869),(1211,57181517660247),(1212,129207784521867),(1213,133605831123122),(1214,8966135536155247419546),(1215,117657408553041),(1216,8929215044004330766538),(1217,62129319895114),(1218,111608014364759),(1219,101167351947411),(1220,3948017612971368079386),(1221,74962256293719262833090758),(1222,127005942538375),(1223,3959816224),(1224,8965919311140156309530),(1225,62129655119889),(1226,981886983818403975),(1227,1310735),(1228,145657470096019569166547312004427082432546),(1229,12281389107),(1230,120960977158227),(1231,120960976576539),(1232,127008023134343),(1233,116004383023174),(1234,56630217678855),(1235,14429134931),(1236,1310747),(1237,4280162597887810429010),(1238,12550668445),(1239,129207784521837),(1240,1080993118353596618),(1241,544997683224838176),(1242,7158129430352400441490),(1243,2434166482744992868098160277864488),(1244,2271889873848535090615370251567138),(1245,10738606215),(1246,120960977551547),(1247,62129588469840),(1248,118211594018951),(1249,108807788399861599707005000),(1250,972895724193415259),(1251,1044962121573015718),(1252,247616118039010507887974088738),(1253,4026990617),(1254,66528171884636),(1255,517963990832963606),(1256,62126433959977),(1257,131957167513787),(1258,599233709255209286277610487951),(1259,11878727712),(1260,127008090284167),(1261,87971467518094),(1262,2028471242602572963445848871862306),(1263,8560329705972183711912),(1264,5839167568),(1265,8412710713539151020189),(1266,14698152093),(1267,130306826453197),(1268,3959881760),(1269,1089973376687325330),(1270,720925),(1271,73449401725068866288173190),(1272,1117024664621359281),(1273,50033282474013),(1274,8929070911221921120426),(1275,2292159898610926742703633380810786),(1276,102816619479187),(1277,14831779872),(1278,6107562016),(1279,517970588104065111),(1280,8892389100502855794830),(1281,1094478076094898330),(1282,846779546028163211),(1283,58830046847002),(1284,7583563805),(1285,116004651491354),(1286,972895723186774042),(1287,47834124779545),(1288,32438814507037),(1289,6174277649),(1290,72846414752957380297097388),(1291,8120664089),(1292,8120606752),(1293,6174449696),(1294,14315123789751940145186),(1295,32439150051353),(1296,14905419600110645796898),(1297,120410617757883),(1298,102816485294234),(1299,9150404814659709632569),(1300,1117026313419038930),(1301,792729752825897095),(1302,1085463728873414798),(1303,1058449279075868826),(1304,1094503917571219669),(1305,1085463729074946190),(1306,120960977551507),(1307,1085463728604979342),(1308,96218006036507),(1309,66196437098682903925309578),(1310,58830449500202),(1311,8670987648019666911370),(1312,1040455770549117063),(1313,1094478076094660755),(1314,1049465169229701254),(1315,1121529913046163637),(1316,118761685377159),(1317,118761685516423),(1318,1040428282691272873),(1319,103366643761299),(1320,96218677100583),(1321,8523422703179806687386),(1322,103915862720668),(1323,8929206034601488801927),(1324,8966135548799832473746),(1325,63778855551021),(1326,126458267320463),(1327,126458267320454),(1328,1035948325248065670),(1329,73450582456316567458594962),(1330,8929066404873044705419),(1331,62126366654481),(1332,127005942538415),(1333,7158124910807975280774),(1334,3691380761),(1335,119856968712225),(1336,131957301944492),(1337,73148498426729119146459270),(1338,522480785875066962),(1339,129206173646957),(1340,517946396499173414),(1341,15638126793),(1342,616567892894588971334980010152),(1343,8744666513181148037259),(1344,8855495625552529277082),(1345,8855495625550381531290),(1346,73148498426729119146459279),(1347,127008760782983),(1348,116010490208371),(1349,32438747398161),(1350,599229175598864247485581377675),(1351,1089992620221554834),(1352,1121528813870399654),(1353,32439284441130),(1354,74962330121231253120090162),(1355,56630687957006),(1356,131951059927073),(1357,1085496717980573866),(1358,7583907854),(1359,8120770592),(1360,9150675030637351862389),(1361,837768498281513018),(1362,120409074057386),(1363,11745362055),(1364,8412526042313250930856),(1365,103366643761291),(1366,8855495604659660652719),(1367,7158183480145401471149),(1368,100617260753031),(1369,1117026313418776754),(1370,103915594293383),(1371,12550561934),(1372,873797845257437327),(1373,8892204438074592379026),(1374,1040455773099180166),(1375,100616455323795),(1376,127007083249801),(1377,1094503917571063974),(1378,1094503917638443174),(1379,102816753819818),(1380,101716571013289),(1381,10268844167),(1382,517964540790104090),(1383,1053962723422060682),(1384,783711007222612102),(1385,11745312903),(1386,64987511261047826846703754),(1387,1116978479696125980),(1388,1117012564556595289),(1389,5905842193),(1390,9187573047676051800249),(1391,981886983817895994),(1392,1040455773099180175),(1393,58829979648070),(1394,1094501167717834886),(1395,96217066496016),(1396,981870490338172944),(1397,6899906538517589876878),(1398,986406528444915883),(1399,968374534997680271),(1400,120409141239978),(1401,13355925639),(1402,14631010397),(1403,792729753027223687),(1404,62126366777376),(1405,129758144512139),(1406,1094503917571219657),(1407,13282196226605859872808),(1408,13060808272824979218470),(1409,1117026313418760370),(1410,136904835522726),(1411,517972787932479526),(1412,74959009283906837427200087),(1413,136353804386393),(1414,824239005419749462),(1415,468430991934283823),(1416,986394982230483078),(1417,7969961814929763066010),(1418,96768768655499),(1419,1035946675981058182),(1420,481918149437308975),(1421,968376736503939206),(1422,102816149790859),(1423,115459191160925),(1424,1062978719844090060),(1425,8855473044873370001425),(1426,8929061901823173083271),(1427,120410617364573),(1428,85771571306524),(1429,73145399157525010222604314),(1430,133602945056915),(1431,9150666051479267508390),(1432,101167351988371),(1433,96218006134923),(1434,981870490338173009),(1435,265738769448411174),(1436,8707921672960638042284),(1437,73148498426729119146524818),(1438,7158165463547801387146),(1439,1080993118353195178),(1440,4624869764775942602002249773301894),(1441,1116991675178483832),(1442,1597526),(1443,1089988765688963158),(1444,1058442681200779430),(1445,74962366776000577105117318),(1446,522480785270988887),(1447,124806650757288),(1448,8412557571359201657000),(1449,1026919682631073959),(1450,63779258589276),(1451,1117012562409136157),(1452,1117012564825276509),(1453,544999334170386488),(1454,8670843516337842946223),(1455,1099011914909573335),(1456,990912328102273181),(1457,68915671624569631903293594),(1458,6899906541816393212043),(1459,68915671629080378624761991),(1460,2292159898610742275262896285294626),(1461,8634121186418619629703),(1462,101167351849095),(1463,846779546565165203),(1464,1080993118353236138),(1465,950361788171845811),(1466,120406858768467),(1467,66195846802871445708161179),(1468,56631426211878),(1469,544983387358937113),(1470,8375664084311025746090),(1471,1121521114201645228),(1472,1094495120404078731),(1473,9003105611335123452051),(1474,1026919682631098536),(1475,96768767647783),(1476,6862873409089941487648),(1477,8928908745346887942176),(1478,8043483057952845250653),(1479,1116994972370542650),(1480,1035926881885814886),(1481,9150620988537844391975),(1482,265742617134940179),(1483,8634112104443983560718),(1484,16644989123),(1485,1099011913835569335),(1486,118761685672083),(1487,7158178974896976421002),(1488,132502896590993),(1489,62129588011025),(1490,1824012830908153922),(1491,544999332492484681),(1492,7895900102012741754966),(1493,8966176092743229816966),(1494,2454431560583373378968413519839266),(1495,1117026313418793143),(1496,247616118039010507888309690402),(1497,1089956879851757596),(1498,96768768688273),(1499,1116992773615460380),(1500,96768768483371),(1501,94015492808778),(1502,136354072559709),(1503,544965794635972625),(1504,842272098311438490),(1505,1117024657037033504),(1506,1094498968963342483),(1507,1115162497796095071634168033266692056919957538),(1508,30789077303313),(1509,30239321489425),(1510,7785373756),(1511,463924643527843887),(1512,1116978479159238688),(1513,1049431081818857606),(1514,16107307089),(1515,1121523314097201318),(1516,11878760480),(1517,824254950418817166),(1518,463901001410535438),(1519,1040455772226789511),(1520,16617236431784211581225751566692401181),(1521,3154460689),(1522,1116992772810154000),(1523,9150404794860983148576),(1524,1062978719373934731),(1525,7158165463545855164550),(1526,8523359642336374079593),(1527,119856431865872),(1528,131951865233469),(1529,8412557569709464420506),(1530,2028448957264014187371642673815586),(1531,15052993575241854238749),(1532,15089981642829000548386),(1533,1085496717980573739),(1534,98410317701146),(1535,836881924263586380632608612425),(1536,8121000024),(1537,94011398602766),(1538,15571148995),(1539,50032946708506),(1540,1080949676234367008),(1541,30226576909058900492615714),(1542,133602945179801),(1543,2434178864865653283477311055216692),(1544,544997681010171936),(1545,8707921668563799457930),(1546,10470162465),(1547,9150621006131641647151),(1548,74962330004094774472826906),(1549,8634098644228005576842),(1550,66527433515063),(1551,810742502202245148),(1552,1080962878159519856),(1553,4243192539750297198647),(1554,539769061058762446553242501160),(1555,128657491050589),(1556,129205704016046),(1557,1026919682966642856),(1558,601707776203323071159241900200),(1559,9150639005135377129515),(1560,73450656238788712510881960),(1561,8855491099955487432747),(1562,8670956114573656211590),(1563,131951596797985),(1564,981883686357368922),(1565,1080990361923018823),(1566,136349911810141),(1567,684626316318416912),(1568,1116976280136024096),(1569,1117012564557037600),(1570,1035911484024758359),(1571,981863889644150799),(1572,1080949682677186648),(1573,9150675049323680153660),(1574,1117012018358452376),(1575,133057014022225),(1576,133050571571281),(1577,73148498539327906729353390),(1578,544997684231733304),(1579,8929282601847367581901),(1580,85771571404881),(1581,1080981568514555993),(1582,1080949682140225564),(1583,8855418998929398382652),(1584,963872585039945786),(1585,963856092365529116),(1586,8965991419317903949981),(1587,120407261847691),(1588,8523269561548874596490),(1589,968374535937212561),(1590,9150422813659686715424),(1591,1094495120403849351),(1592,614090803520885369427733446712),(1593,10738704523),(1594,1116971880478531599),(1595,1099011915513651410),(1596,4966195214),(1597,56630687440910),(1598,73148092724462484783751307),(1599,1067478468093370536),(1600,118209849516192),(1601,134156727894211),(1602,8523269561548874711178),(1603,1035947767103152199),(1604,8486484121852985401366),(1605,508963388580306958),(1606,8855504637700055998634),(1607,7158178974346951868550),(1608,837755298503933984),(1609,9150548929847785488473),(1610,1117024663345430617),(1611,1117010367815032890),(1612,8412557569709665771688),(1613,594282251587687005627819835526),(1614,62129319895054),(1615,5608467799828595679289),(1616,62125561430054),(1617,96217066496033),(1618,102264782405665),(1619,614091710363202362299313963162),(1620,8486344547653704114310),(1621,11745247265),(1622,102814606057617),(1623,2028458859575181226817184011141152),(1624,579390094561829717740479741992),(1625,11745304721),(1626,8929061867734419841056),(1627,1089987120784138406),(1628,8855144300796162654320),(1629,10335953035),(1630,58639839069354975732777094),(1631,842258351731556380),(1632,69521352181622545134600339),(1633,6789108968389117878408),(1634,14093852761)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576964,get4 s2576964 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576964 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22b2663c0f710dd 0x9cc1884cc983ca 0xc4c65e4ccb83c6 0x11041418b68999b) (w 0x13a460382fb080a 0x3740bc89f3067a 0x110618c84c51142 0x301e27489a70951)) (q (w 0x62414d80cb05dd 0x1fdc39d82c30162 0x1a62667c2770866 0x25fa668c0f501f2) (w 0x13a42418b0b1752 0x25fe57a800b09d6 0x25fc4428b0b1285 0x334e454812c9753))) (q (q (w 0x22d45b282471871 0x2d960f0807b163a 0xb6c5b288810e81 0x22145d486d30d62) (w 0x25fe30c897f1076 0x10ec1b0844f162d 0x21544708a5d089f 0x25fc58bc00b025a)) (q (w 0x106c1e6865492ff 0xc944d5860f0b6e 0x1e843bf8c4b168e 0x1cc51649ab8f56) (w 0x2d962f58bcc945b 0x2ea645485a70451 0x13aa61ccca910dd 0x1e9c26184f11356)))) (q (q (q (w 0x122424687a50f56 0xa9c4d5c9430906 0x1b1e20a86c69897 0x25fc61c82f11895) (w 0x2d1c261868a9897 0x1224246877f0f42 0x312c2aa89430906 0x25fc61c86190b26)) (q (w 0x15dc1a7815a8d17 0x312e66581e30622 0x26aa66ac9ff0df1 0xbc44bf84fd1896) (w 0xcf2345c68b054e 0x21bc43b82c5199a 0x1a2e4bf868b10b2 0x9d418881e3194d))) (q (q (w 0x1a2e34588e11357 0x17bc16c8537195d 0x329e2e688fd1432 0x1d0461c879f0906) (w 0x1ecc38c87af0f06 0x333634587b912fe 0x17bc2db85370ca9 0x1c142e68a190992)) (q (w 0x1e0c17882a709d2 0x1ecc27880970f5e 0x120c46b879e8a6f 0x1ed4278853708fa) (w 0x13f43dc8ccd1896 0x1a2c4bf871b0f66 0x14dc4d58ca88a6f 0x14de4bf868b0e36))))) (q (q (q (q (w 0x297a32ac00b14e5 0x14dc32a444f889e 0x235e44286da8d17 0x1a2a4bfc2d91791) (w 0x120c4a1468b90aa 0xb5451049ab803e 0x1cc426f8ae29793 0x235c37d4ccd8eee)) (q (w 0x333426189f30e62 0x331423c840f06da 0x14dc4d5847d0922 0x28841a048d79286) (w 0xf1433286690bd6 0x130c50c88ff09d6 0x3314207848d0912 0x1dc43b4870b1286))) (q (q (w 0x6430c85550b26 0x335e1198638999b 0x9542df893b0aed 0x103c47f83a911c6) (w 0x235c6668943198a 0x2ea2345c5370d16 0x2154345493b83ca 0x247e48f8a5e8d17)) (q (w 0x7c23c8c531989 0x14dc4a1847d0906 0x5940ad85e29753 0x2b944d54ccd82ba) (w 0x235c5d48c29199a 0xefa46bc68b0a6e 0x162c2d54ba987a6 0xb7c3bb8aa3048e)))) (q (q (q (w 0x1dec5c78825160e 0x27a2412c36d0eea 0x15444128aa3858a 0x32dc15e81750312) (w 0x11f46628479015e 0x14dc4d5886f1286 0x154630c88d70d16 0x26ac412cccf10dd)) (q (w 0x154634588d70aa2 0x17bc30881ff1035 0x173418d898f1432 0x13b427483cb0992) (w 0x1ecc38c87830d17 0x120c46bc7b90ede 0x62411349ab803e 0x12345d84ccf8496))) (q (q (w 0x329c4c78a190cc2 0xb646124cd98636 0x7fc244848d099a 0x2864330833d0c22) (w 0x173418d898f0d16 0x1ee43d987190f06 0x336e29b85510ede 0x2884657866317fd)) (q (w 0x263c2648a190466 0x2ffe24184ed09d2 0x1dbc38c87af0f06 0xe1c28e4cdd8b5a) (w 0x1e0c40d8c2519bf 0x1643584ce18e32 0x2c540ba8ce10472 0x1c6a02cc22f07e2)))))) (q (q (q (q (q (w 0xb6436980590fee 0x286419e8a17058a 0x263c57a84cd0992 0x6418d84e909da) (w 0x1ecc00f848319ba 0x85467040598ede 0xcf411882330c72 0xc6c4c78a190992)) (q (w 0x13a427683cb0f5e 0x33763d985ad054e 0x28842f58ba50c25 0xc6c4c78a19067a) (w 0x6466e8ce1891a 0x1dbc38c87af0f06 0x337442a882499bb 0x14dc2a88cdb00b2))) (q (q (w 0x1540058a8c8a6f 0x154645c8af1197a 0x2a32412ca051979 0x332c6258a058776) (w 0x1e5c39787e49997 0x32ba671c5cd19b7 0x16e41c787970e5e 0x30042768ce30bde)) (q (w 0xb5419f82330462 0xc441898255067a 0x19fa657c055061a 0x19f40a6865b194e) (w 0x103c4a98caf19cb 0x12f425a84b71802 0x8a2673c01909d2 0x13c02a8bd997b2)))) (q (q (q (w 0x1d0a546c00b151a 0x1d0e2f786110a5e 0x19fc2b182731185 0x1d0c2e686070fb6) (w 0x13b419f83f1045e 0x186425b83a909d2 0x14dc45c88250626 0x20941898a8d13f6)) (q (w 0x230e29b88b919ce 0x3392502c00b1409 0x12f46604a8d8cee 0x1d0a660c5cd0c26) (w 0x8bc118823319c6 0x1f24276833f07e2 0x281400c8a8d1982 0x230c66585510626))) (q (q (w 0x230e29b84fd0c32 0x12d425b840f195d 0x30e400c84e9097a 0x2f62502c8c30a6e) (w 0x10c443781e1009e 0x13a425e84b5096e 0x22e450288250626 0xcfa461c8c30a6e)) (q (w 0x286418986131762 0x1c543bf87a1168e 0x154624684830aa2 0xc3438ac04d0259) (w 0x9542dc8cda940b 0x12dc20780550622 0x184425e8507096a 0x8c411985eb0c26))))) (q (q (q (q (w 0x2814189833f067a 0x14dc00c85511872 0x26742da45519186 0x1e9c33084f1097a) (w 0x26763d287ab168e 0x12f4275866118a1 0x28b45ec804f096e 0x2674427886f03c2)) (q (w 0x18642a888250626 0x120c23e85371172 0x78c45648c39186 0x13f446185511896) (w 0xe741c145518a6e 0x19562a88654915b 0x230e30e8153194d 0x1dd44c78a191761))) (q (q (w 0x1cbc5ff499d8e46 0xe1c4ce88c30ef6 0x13a400f8469068a 0x2a32461cc0109da) (w 0x103c32a88c30862 0x128c27484bd096a 0x195629b85510032 0x1dda461c3731339)) (q (w 0xc6c3ba877b14ea 0x1dda502ccb50c26 0xd2c28184f119b2 0x28b630e85b502a6) (w 0x1f243cb872f19c1 0x140c4ce4a758ef6 0x29d42da8a2d0696 0x26762468cb5140a)))) (q (q (q (w 0x26764ce840f1989 0x15e425e8cb50c1d 0x19fa502c56d096e 0x19dc0a6865b19b2) (w 0x2812516c67d0e1a 0x213c4ce8a2d0776 0x195423e8483003e 0x14dc2a8801909fa)) (q (w 0x1e8c3f386268cab 0x16d40aa834b105e 0x300425a838f081e 0x12f416a82d90bde) (w 0x173427484ed11fa 0x5d466f8ba48fcf 0x7040e3822702be 0x181c2f483a90ac6))) (q (q (w 0xcf43a184b705b2 0x8bc25e83f11432 0xc6c4c784e909da 0x1f243cb872f0fb6) (w 0x17a63f3877b0faa 0x3144215873f1985 0x1b7c16283bb0cfe 0x285c19e84b5096e)) (q (w 0x13b44a284bd0dfe 0xc6c3e588b909d2 0x13f441187e70ef6 0x2bc15e45e98bd2) (w 0x15442f486548c0f 0x21ba2a8c6190a6e 0x7c23e884f10aa 0x14dc32a85510906))))))) (q (q (q (q (q (q (w 0x17a649c8b4a8aa3 0x19561a288c3003d 0x13b46008469070e 0x6400f848309d2) (w 0x5740ad8b028e7f 0x17a439f88b910aa 0x12d42078435085e 0x7a2f4c5370aa2)) (q (w 0x13a423e848309b6 0x17a425e85370aa2 0x171422e88208a6f 0x14da2a8c2770fee) (w 0x2cac41645e981f2 0x1cfe06c80f50e36 0x17a439f80f510dd 0x250c4d545e98a6e))) (q (q (w 0x1cfe005844f0bd2 0x1cfc241844f003d 0x250c46b473f8016 0x2b466245e98bd2) (w 0x1cfc2f48483161a 0x251434b45e98a6e 0x1f2e07b80e90e7f 0x196c33e814d0d15)) (q (w 0x1d0a345c70d0cfe 0x6a40f982650b9a 0xbf419e8283045e 0x300418d82fb067e) (w 0x3b464884ed07e2 0xa9c07d868b012e 0x331a076c0fd01b2 0x120c00f868b81f6)))) (q (q (q (w 0x14dc30c85e901da 0x9960f9826481db 0x178a2f4c40f1071 0x10dc4378051122a) (w 0x23e4490897b015a 0x1a8c076853704ea 0x120c4a180588e87 0x1663a180ed003e)) (q (w 0x3643eac4c3180d 0x3b466e80590a6e 0x263c3b747e78e86 0x144114822f0faa) (w 0x14dc06c886f0096 0x1663a187e700b2 0x1d0e05580ad0b91 0x1a8c076853700b2))) (q (q (w 0x120c07d87ca80b3 0x1a2c02c8537003e 0x1ffa02cc53700b2 0x212443d8331158e) (w 0x2d2c029805101de 0x250c66e47cb84ea 0x14dc3e5801f0906 0x17ca3eac0ed00b2)) (q (w 0x17142e58cc50fe6 0x1f543f3c0ab015a 0x1f2a3eac0ed0a6e 0x16fc47148c39952) (w 0x33744a188a7198a 0x1f544618859199a 0x230e29b80ed00b2 0x1f5446180ad14bd))))) (q (q (q (q (w 0x14450047d58a6e 0x304a461c0530096 0xd945a7858b03b6 0x171414e88210312) (w 0x2b43a182bd0586 0x2e644618ccd0156 0x16430c85370faa 0x19544d1429d81da)) (q (w 0x12f460084b3127e 0x195600f848309d2 0x13743eac45708ed 0x162432a842f0966) (w 0x14c02880f10ae6 0x1f2c00c8c29199a 0x3b402c86190a6e 0x3b429b87e7053a))) (q (q (w 0xa761f885aa81e3 0x230c5cc87e71999 0x14dc076805901e2 0x4fc34e40598c32) (w 0x255c02c40ed8282 0x3e409c8cbe81e3 0x4bc025812a8a6f 0xebc20f869a8b13)) (q (w 0x1941b983ef0752 0x2c3433e871b0256 0x14dc2c488e502ba 0x195602c80f1025e) (w 0x3a43e5c1390d2d 0x4bc43089570b12 0x28f22c4c0590caa 0x23d426b465589e2)))) (q (q (q (w 0x4ac03c8c148fcf 0x3c40978cab01c6 0x2cea02cc58900b2 0x1d3c34c8c17162e) (w 0x263c3be40f180b2 0x1afc11a80f11272 0x1643a7869912ae 0x215402c86991976)) (q (w 0xafa078c0590d32 0x2a2c3a742bf858a 0x301c60c45898efa 0x51438084c501ba) (w 0x32a43be85890d7e 0x3c409387bb12ae 0x237c3fb482180b2 0x2086078882104ee))) (q (q (w 0x26941f683891201 0x13ac27684bf18f2 0x1f5c04b87cd0e66 0x1e435f83fd00b2) (w 0x3c409680651042 0x3c64ab80590f76 0x1afa410c71515e1 0xc4c19f82351976)) (q (w 0x230e3a786991042 0x230c65d85890d7d 0x16434c80f112ae 0x230e02c869910aa) (w 0x2c2c49f8bf709d1 0x235e3e6879b0f5a 0x189c46b843114b9 0x228450f82310466)))))) (q (q (q (q (q (w 0x5140a387010dc2 0x32a43be85890d7e 0x21844ab87cd0e66 0x1d3c461812d01e2) (w 0x213c00f458980b2 0x255c276847d152e 0xff43eb806501e2 0x162409680790d7e)) (q (w 0x3262078c0591186 0x1626115822d036e 0x1baa3a7c03108f1 0x1452b48c38656) (w 0x237e453812c91af 0x13c43748e39152 0x297c09684b70862 0x40425b49018d16))) (q (q (w 0x149c4c549158772 0x22c621888b08a4f 0x2c6c13a80f91095 0x20e41dd84b29097) (w 0x24e62bd8cb08967 0x2cba49fc1631935 0x20324c5c15702c2 0x57449f499d886a)) (q (w 0xab607d82ac927f 0x1a3a4c9c2411325 0x29624d1c0f501f2 0x26ae1a983510026) (w 0x2da500c42508ed 0xa6c05c4a058152 0xef2516c0d301ae 0x317c3da43bd87a6)))) (q (q (q (w 0x285e18d8a1694af 0xe0a53ac7dd0db6 0x2a3609684791492 0x285e3dd8a170da5) (w 0xc6c0a088c10d75 0x2c6e0a086b0962f 0x2302595c1410d71 0x15ec2b18a0705ea)) (q (w 0x4fc36d4b3b875e 0x2d2e18d8a56968f 0x24cc56580e30e19 0x32940a086a9024e) (w 0x2ff44c84bb1825e 0x2f6616689e89323 0x135a5ffc7bb0eb2 0x1fa603c35f06c2))) (q (q (w 0x2b2c34d4c139492 0x306641f89e8982f 0x4b40438ab905dd 0x42c0a18c191626) (w 0x5742f1408785e2 0xe0c0728ab90e22 0x11e4093812b08a2 0x301c26c8477154e)) (q (w 0x136404387118e76 0x50c38840878e76 0x185c043471189b2 0x1aac3f286be810f) (w 0x1f9618d86a10d66 0x29d241bc3af106d 0x51441d8837182e 0x8d411982310fca))))) (q (q (q (q (w 0x12f40438019131e 0x21e30b873b09b2 0x1c442748ce10031 0x1ebc38c87bb142e) (w 0x185c25e80870f06 0x1c443a280ec810f 0x39460947e5825e 0x4bc41bc1270256)) (q (w 0x285c565871a94eb 0x20ec4ab80d91322 0xc6c04387e514ea 0x185c39d84d9097a) (w 0xe0c2df8ab0810f 0xf741e984630ada 0x11dc23c845109ae 0x1c463888c19180e))) (q (q (w 0x10fa41bc143106d 0x118c2b683830b7e 0x114426b83dd07a6 0x10fe603847708f2) (w 0x136438888371831 0x292c666443f887e 0x10fc0a287119076 0x21c39d84d90c2e)) (q (w 0x1f943888a74810f 0x1364043812f0c2e 0x5fc11040878e76 0x13e41ee87e6887f) (w 0xc6c4c8446388c6 0x1bf459d86fa8e23 0x1f9e12086b88fcb 0x90e17d82430c25)))) (q (q (q (w 0x2f542758b171655 0xe0c0858a4a906f 0xc8406e8990942f 0x2d542f389be9323) (w 0x2a32525c3fb121e 0x27143ec4a7581b2 0x494038869a938b 0x5144e2857b13b2)) (q (w 0x20dc18d86150e76 0x1c444c880d90fca 0x1f962318087097a 0x11dc2078a750951) (w 0x1f963f28c07097a 0x20de5468a1708f1 0x2d2a4c8c2e70579 0x1f9404384bd08c6))) (q (q (w 0xe0c5248034938b 0x4bc58d8a6f08f2 0x135c1ec83df09d6 0x271425e847708a2) (w 0x1f943db83fb180e 0x26a43884035810e 0xb42df82c2810f 0x118458689c1150e)) (q (w 0x21e0a1808687b3 0x115c25084d9097a 0x2ffa388c035180e 0x1c6c1ec80751636) (w 0x50c093812b01ca 0x1364250871107c2 0xf6601a8457180e 0x1c464af890f0db9)))))))) (q (q (q (q (q (q (q (w 0x1f9627488c1186d 0xc6c3f2890f0fb1 0x118c1ec849d0c2e 0xf6601a847d097a) (w 0x170c038807502b5 0x184c06c85cb024a 0x13a40978b1b0486 0x240c21980870636)) (q (w 0x21e250847d0d46 0x1d2406882c3110d 0x16fc03e8027005a 0x1340868a5d199a) (w 0x15b42b981270256 0x1284043814307c2 0x301c26c82f1097a 0x115c26b83d307ba))) (q (q (w 0x1c42043c3d9006a 0x185c24e847d097a 0x31aa01ac035010e 0x1ac00a40879116) (w 0xf661fd87b68487 0x1d263dd8a070fb9 0x1b6a3f2c37d12b9 0x12f439887dd1282)) (q (w 0x1b4c56c895e9283 0x25043988b46938b 0x34a4a0c4bd138a 0x4e437949c58166) (w 0x29d611b833a942f 0x243c546c1390df9 0xd7426b4ab989d2 0xd601a8b1386b6)))) (q (q (q (w 0x173e49082750b9d 0x2d5439885cb12dd 0x1d3c470496f875e 0x5fc353474f91da) (w 0x1ec02b4b178d6e 0x2cee50986a880af 0x2cec186871502b1 0x128259dc73b13b2)) (q (w 0x2cec60384570c2e 0xd425e8143028a 0x13640858113025e 0x9c40eb87248217) (w 0x27be4a889ee9677 0x12f450987450d51 0x50465986a89697 0xd40858b4b194a))) (q (q (w 0xc3459d830a9697 0x28ae0cc8a2a9677 0x136408589ad1695 0x13a44d387309697) (w 0x269e01a84bd0eee 0x26b25aac8171291 0x13644d3810b8216 0x2ffe0cd88ec934f)) (q (w 0x12341f98a1b1849 0x13ac11982310912 0x1eec3ac88ab09d2 0x20c44258948982f) (w 0x1dbc60b827517fe 0x12f44d386170e82 0x20c65a584d9006a 0xd45d8810b09b1))))) (q (q (q (q (w 0x62a085c4d91062 0x27bc59d807d0496 0x62e07389ad0226 0x36420788851281) (w 0x12f4481840f0952 0x42c35188f509b2 0x1ec40c548318c2e 0x14e410086508317)) (q (w 0x17c4307861304ce 0x170c2f185cb0502 0x206415982550136 0x173c3ac82cd02fe) (w 0x12f43dd818b0e82 0x1c643d788f50b5a 0x2fd20c5c7b30ede 0x257c247848b1436))) (q (q (w 0x1e0c3698a6f14da 0x2212133c7190f5e 0x1dbc133865181ce 0x20c430b818a84cf) (w 0x136401a810b0d46 0x276431e815c8217 0x704187418b81ce 0x27bc075815c9063)) (q (w 0x42c30c494192a2 0x269e1fd87d892bf 0x13d4341866f118d 0x23041fd83251216) (w 0x1ddc3b88779075e 0x25025a5c5130e16 0x1cec4ec818b0226 0x15341528b4e8317)))) (q (q (q (w 0x205408681d70c06 0x2504185830906fe 0x572086c5bd0b7e 0x78447d854d16d6) (w 0xcb41978311170a 0x10cc2df810d021e 0x62c5a5410d8a16 0x20520c5c4bd0b5a)) (q (w 0x39c02b42a586fe 0xa944a0815d0602 0x18041ef85c504f2 0x142c0c584990bf2) (w 0x12f42d68b4b021a 0x4360c68bd680af 0x62e1bf81990a59 0x205c07581590611))) (q (q (w 0x2fca075c95113de 0x3ac087832f0a7a 0x291c26b83670316 0x12f45a5805711ea) (w 0x42c1de80350b5a 0x13a202bc4d912be 0xebc4d3410f825e 0xc061b683ef07da)) (q (w 0x1de400c82370a29 0x2f5449343bd8eee 0xef40738127028a 0x19410e43bd897a) (w 0x16f609683df8382 0xef240ac113024d 0x42c26c803500ae 0x12f452587ba80af)))))) (q (q (q (q (q (w 0x2cea1dec7b70f6a 0x3ac1bf810d01ce 0xc4c52b40eb8f62 0x24ac3a040eb81d6) (w 0x1edc2bd83bd01d6 0x12f402b876f0f6a 0x15e08584d9006a 0x2b4a075c0e70259)) (q (w 0x12f44b743bd81ce 0x56247dc7790eee 0x2d1c497492783c2 0x250620787310fb2) (w 0x25042e0495188ee 0x1a8c32889510bf2 0x13644af88fb097a 0x23ee0858057006a))) (q (q (w 0x243c4df85330e25 0xfec2bd87af0f06 0x16b425e84d70786 0x1edc3d985e511ea) (w 0x1a8c4af88fb0f6a 0x250a02bc10b00ae 0x136441b847d1762 0xd402b8463180e)) (q (w 0x1f5622887d48217 0x20de1ee83d310b5 0x165242dc7d509ad 0x29240754595859a) (w 0x23d623b8433199a 0x1f5447a86510941 0xf741e9857303ce 0x42c26c87d509ae)))) (q (q (q (w 0x2d3a47ac057180e 0x23b4250818f181a 0x15cc0f38c390e9e 0x173c1ee83d30b1a) (w 0x118c60387d509ae 0x11745cd45cf80ae 0x2054186445188a2 0x5fc3b1445d81ce)) (q (w 0x87411b874f8fa6 0x70407580650442 0x20dc30b801908ba 0x135c47a84d90216) (w 0x3ae02b84630faa 0x42c2c68b7f0ffd 0x135c1ee83d30ada 0x3ac02b88f50faa))) (q (q (w 0x42e30b87b681d7 0xf0c41b82670e81 0x136442d876f097a 0x3ac3ac803500ae) (w 0x29bc497810a84cf 0x9d425e85cf1322 0x99c22884d7106e 0x3ac02b80350ede)) (q (w 0x15e09c86fa806b 0x24609380910259 0x3ae50180511001 0x12b201acb130069) (w 0x8a400c410b81b2 0xf4e032806b04cf 0x30b2228c3531905 0x6222ec09d0bba))))) (q (q (q (q (w 0x2e5c3d344638456 0x80433a44d9875e 0x199a2c6c5a30b42 0x622e7c48b091e) (w 0xcf4162874194d2 0xf442d047d591d6 0x13aa40ac40109d6 0x114a260c3f30982)) (q (w 0xa5e15e8477052e 0x153a229c4bd1181 0x3cc5b1454f94f6 0xa2e1fd828a906f) (w 0x245a42dc005123d 0x185c3f148f581ce 0x247e0d6867491f7 0xb0214bc2970c09))) (q (q (w 0x11e414b839b07ae 0x19fa4a0c49d05ce 0x2b2c4a8c12701c6 0xc5419d49339266) (w 0x724311815f058e 0x8740bb817d0386 0x1c433f495f843e 0x24cc35e496f80ea)) (q (w 0x1b7c09c86ff0282 0x139a499c12f027e 0x1ec51949a78906 0x1cde07c873693df) (w 0x22d2525c0710255 0x72c17f4a5783c6 0x2c4e19588ea94df 0xd0419e81a50f45)))) (q (q (q (w 0x2d8e30b8b3e9697 0x32229c31308a5 0x2dae0f088b3116a 0xb025bfc1970a59) (w 0x48607a87ff0242 0x2e5e2b7858b1505 0x2d02256c4150959 0x2e12006c00d000e)) (q (w 0x1de2174c2eb05d2 0x15146024b4184ba 0x1b8406087668a8b 0x2ec611c86269737) (w 0x524b4cc0512d1 0x22025ebc00f0026 0x20441a0413b8276 0x136626c83ea9023))) (q (q (w 0x1842059c0b30231 0x17dc29541198af6 0x293411681bb00ca 0x2bc13e45f7831a) (w 0x2fd604d862097e7 0x12aa5ffc2850c41 0x9045d14c07898a 0x26e60d589b89747)) (q (w 0x26d22b1c3af0ac5 0xcb45544c1781ea 0x10543944aa9865e 0xcfa394c7590ec2) (w 0x15f439a4c19825e 0x13ac27485d10afe 0x199a2bec6130c2a 0x199a39ac47f0902))))))) (q (q (q (q (q (q (w 0x301a1fac3f907ea 0x22d40d043f981ba 0x4d45084c07845a 0x28461b9846c826b) (w 0xaf2612c90d08d1 0x1f1c5a88c210532 0x6544d14c298312 0x174c58f857c985b)) (q (w 0x9542dd85b7081e 0xcf40d582c5057a 0x1f6427888670a36 0x5d43e2872b0f26) (w 0x1f7c37e83130fa6 0x23bc27e856f151a 0x83c102832f185a 0x20922bec1971852))) (q (q (w 0x268c2be81950f2a 0x30a6160857d832a 0x89c564820b1841 0x30a40f0857d0532) (w 0x8b402588249593 0x78456480030f2a 0x1f42c44ac98afa 0x1f1c61482690afa)) (q (w 0xb0c56482730d1e 0xb343be457d8afa 0x1cdc0f3866a9593 0xbfe12e82fe8cd7) (w 0x176239bc24b1499 0xc6c4b08611089a 0x3fc4a98ace9843 0x13f40494c298016)))) (q (q (q (w 0x78c1248073149a 0x79c555407394ae 0xb7c13482bc985b 0x8bc11b84629873) (w 0x12dc44d84ba98a3 0x317e12387249137 0x320e1348ccf044e 0x11aa648c4850d39)) (q (w 0x231a5bac4e916ea 0x2fc419f4c99846e 0x4040778af497e3 0x329e195869e9937) (w 0x316a654c1e30add 0xe3c48f4cab87f6 0x22345c24caf8b3e 0x15143ca4cb18362))) (q (q (w 0xf5e29183d6996b 0x2112291c03111d9 0x23bc1028cb1169e 0xa6614c81b104ea) (w 0x5640ae835111f1 0xb0c14c8a02908b 0x30a214cc275057a 0x120c2744c298426)) (q (w 0x330e0a381269983 0xb02663c0fd15a5 0x63e0c78ccb85ca 0x30ca63fc50f18fd) (w 0x3e465f4cd9846e 0x336e0ef8a9a997f 0x245a135c2df04d5 0x145304cdd81c6))))) (q (q (q (q (w 0x7660ec89ee94c3 0x1f92425c0031095 0x1447247e586be 0x360b9800c91cb) (w 0x26e20b9c1510c8d 0x3e441046478a0a 0x26e607c8b6a9043 0x2d2a335c00b0cd5)) (q (w 0x4e422049ef829e 0x2d2e1998bc68883 0x1625b5c1e30451 0xd8c3f240598bca) (w 0x4860908c808fcb 0x26e25e3c10118f9 0x78c5cb49b980f6 0x31f624e84da972f))) (q (q (w 0x22122c7c20f0b1d 0x120c2f94cdf81d2 0x338e118864699c3 0x11ec07b837f02b9) (w 0x21c62178871119a 0x1e7a18fc31f14b5 0x136626c83ed190e 0x1aea1cdc39b07ad)) (q (w 0x21e463143d780d6 0x31642744a5b89da 0x130c3694c5989da 0x318e27684eb090a) (w 0x2c82643c2cb0679 0xb6c3be4ce58b22 0x263c3544ce78d96 0x259e0d7896699d3)))) (q (q (q (w 0x1d42408c2411021 0xb343f04ac99592 0x28c3f04ceb8ec6 0x271624d89c499db) (w 0x230a677c241067d 0x206c32348c38636 0x317e1258c5e99e3 0x12ea679c1451375)) (q (w 0x15da547c4b7151e 0x2a7263fc56d18fe 0x30436c4cf580ca 0x33de4a7846b0ebe) (w 0x24fa67cc06507dd 0xfec3bc4cfb9596 0xf1c1a3866c99fb 0x2a5c3e943c787d2))) (q (q (w 0x33fe0a1892c8cdb 0x20ba45ec8bd067d 0x340627484ed07ee 0xbe402081f302e5) (w 0xe3408341f385f6 0x256e4ad851c820f 0x1f72681c06b152d 0x34a682c7611156)) (q (w 0x4d214dc0d70536 0xb2c3694d07846a 0x1f6436387d29a13 0x342e3d487df0f6e) (w 0xbf2686c2370b41 0x344606e8d0f8632 0x2b92689c1410d7d 0x2cd42764ae5800a)))))) (q (q (q (q (q (w 0x3045084b3589d2 0x1c040a286be9a2b 0x346616d86c09a2f 0x346e1a9834f0aed) (w 0x2cdc30f4d1d83c6 0x2cde16382c9143a 0x347e0e4806d087d 0x157a5cac0c31729)) (q (w 0x168a1e2c3c5079a 0x1d0a2afc58d0722 0x125c23b4d2189f2 0x22744e54d23884a) (w 0xaa440f4d258dc2 0xc6c0e58b190436 0x34a609c86c09a4f 0x34ae3bb84f10ee9))) (q (q (w 0x32c618881df1961 0x223a696c817079d 0x104c51e804106ee 0xfbc1e283870836) (w 0xe4c39884f1140e 0x24b460a4377875e 0xb242af4413825e 0xd0460884ed0512)) (q (w 0x106e0a08019117a 0xdaa2afc1bf17a5 0x269a447ca3115fa 0x4f42764a318986) (w 0xcac37c413d87fa 0x1f245a687a095fb 0x1e8628485030f5e 0x1bca5a6c48308d1)))) (q (q (q (w 0xae25e9c4ad10ce 0x34be6158b5105be 0x704698c22f0435 0x124108856c9a67) (w 0x8460028b248093 0x2d209ac2410269 0x2b414c40b585be 0xb7e13a88f9115e)) (q (w 0x6540eb8247044d 0x641178aae91f3 0x30241a083131186 0xc4c19f4aaf867a) (w 0x6445f830d164b 0x1a5c42b8071009a 0x4b4093802d025e 0x2b343784d358c2e))) (q (q (w 0x3f409086f315ea 0x1bfc1608d3501b2 0x34d615e827304ea 0x263c275859912c1) (w 0x1bac30b86fd1a6f 0x181c58f89571a6a 0x2ff415e4d39930e 0x36469a86eb1186)) (q (w 0x34ee03d801897fb 0x34e434b8bfd1975 0x34f65b6812c9a73 0x34f469c8a670d3d) (w 0x34d437586170dfa 0x213a533cbfd12ae 0x321c3604bfd893a 0x1a7c03c812b028e))))) (q (q (q (q (w 0x1bf411b82410032 0xc6c53386e90c2e 0x8dc4af4d35931e 0x4ac03280790032) (w 0x34a45658697012e 0x34d4097813f182a 0x1bf437686e30dea 0x34d653386e90c2e)) (q (w 0x49a69cc12f1085 0x6269ec005197e 0x1bf40488d3f9006 0x34e40028cbf0c2e) (w 0x299c37486c10596 0xc2c1898cee8123 0x2bc58f84ea9a83 0x32b434f8c5d1a82))) (q (q (w 0x1bf465f8d390122 0x1469a86eb0c2e 0xf3c52a8a2e8123 0x101419289f694ab) (w 0x13b4536833d0992 0x1b04165813f09d2 0x1b8c37a847d093a 0x1ba430b86fd0dda)) (q (w 0xfec37e49f794ce 0x5a41518a7c98bb 0x1b0222ac4550172 0x314422a80d514da) (w 0x11e4018837d0056 0x292453386e90dfa 0x185c048869713ee 0x24434b89f713b2)))) (q (q (q (w 0x1bac03e87fa86fb 0x1bec20d84558332 0x1b8c34f8241118e 0x1b0220dc5130dfa) (w 0x1ba41a082cb1596 0x8dc53380910d2e 0x34a24fbc6170dfa 0x1bea53ec13f1596)) (q (w 0x115403b8c51118e 0x29f44fb80190332 0x185c37e8c5d0836 0x34d404886970dd2) (w 0x2b2c34b441b94ce 0xdcc48986c10122 0xdf43788a670dd2 0xc242df843c88ab))) (q (q (w 0x2d740f180fd0b4e 0xc4c00c86fb145e 0x9046778d03118e 0xfec22a8c150d3e) (w 0x34d437580910dde 0x185c37e837d0de2 0x30521bec41b0df2 0x228c57a441b94fa)) (q (w 0x34d437584eb097a 0xdf404886970836 0x24630b86fd07f6 0xdf625e84b715e9) (w 0x10f657a842f163d 0x1156097873d1829 0x169e0978a4b1829 0x12f457a80fb096d))))))))) (q (q (q (q (q (q (q (q (w 0x185c49786fc8e7b 0x27de04884551227 0x299e117823704cd 0x2bd41dd86fb118e) (w 0x24402a804f13ee 0x1cf430b86fd07f6 0x169c27549f78122 0x1bf404883fb13ee)) (q (w 0x21cc34f40918c2e 0x8bc12080190dd6 0x1bf41a08c0913d2 0x21ce04882c50c2e) (w 0x52c69e49f78b4e 0x162403e80790d2e 0x1bdc60f82eb0362 0x34e448942eb8122))) (q (q (w 0x1a5c20d892e8b13 0x185c37e89f70b12 0x27de162833c8b13 0x6253ec8c30122) (w 0x3054095807914ea 0x16244618913025e 0x24416286170dfa 0x106c63386968b13)) (q (w 0x2bd451a812f182a 0xcf2489c589097a 0xb144de8c5d9186 0x12f457a89130122) (w 0xbac00c45898b12 0x1bbc6048aaf10e6 0x21ce04882c50c2e 0x223407e89190de5)))) (q (q (q (w 0x16241d4809110e6 0x115469c869690e7 0x22ca22ac5890836 0x36444682eb00fa) (w 0x34fc048845510e6 0xb1430b86fd0d2e 0x1a7a175c4550122 0x200c00c80791426)) (q (w 0x1bf40578b1f025a 0x22345e082c50c2e 0x24422a887301b2 0xbac027812c8123) (w 0x21cc06c85890122 0x4aa048ca7d08aa 0x1bf4048812f19ea 0x2462c483a90c2e))) (q (q (w 0x1862175c16911a9 0x26e222ac5930122 0x8dc4094589944a 0x4ac0a3869e90e7) (w 0xdb41f6806500d6 0x120c56b801f08f2 0x2356048870108fa 0x3ae18980eb1185)) (q (w 0x263c19e8ba51791 0xdac00c86eb070a 0xee4214886511de 0x12dc58f8055009e) (w 0x1bdc25e8af501f6 0x1bb437186f50dde 0xc048870100b2 0x15fc66b43b981d6))))) (q (q (q (q (w 0x72c4b0898f067a 0x23bc37d80190dd6 0x15402783bb10ca 0x1c0402c82a70dea) (w 0x3ac2d680030122 0x1bc22bfc0fb0772 0x3ec2bf88c51982 0x15fe1dc80910e02)) (q (w 0x244e19e8b6509d1 0xee407580910e02 0xcc2075c57f0de6 0x13bc2db43b98526) (w 0x212412a8b51127a 0x3ac5d986ff0772 0xc048870100b2 0xee637b84550dfa))) (q (q (w 0xee61dc81dd1555 0xc4c3308c9b06f9 0x1bfc04887010772 0x1cf4330437d81d6) (w 0x3ac37f80910e02 0x1c02075c37d1186 0x1bca1bec0910cc2 0xdf437f857f1226)) (q (w 0x230a1bec0910e02 0x27221dcc313061a 0x8cc11882d5153e 0xee41be833f067a) (w 0x15402788650032 0x1bd402c80eb00a6 0x24438086ed0dc6 0x2edc19e40eb8006)))) (q (q (q (w 0xee604880eb06fb 0x245464d88bb1135 0x2bd41dc83131186 0xeb433443b9897a) (w 0x22ac1178a21112a 0x1bec2748489091a 0x7040f081e70032 0x1c0437686e30dea)) (q (w 0x2440758bb70dd2 0x1bf446183250772 0x230c1898aab08aa 0x2440758bb7067a) (w 0x106c65f40eb8b4e 0x16a429443ad867a 0xee60cc8a870456 0x1d0c21a88f71205))) (q (q (w 0x244670870088ab 0xb143038bb68aff 0x15fc37845a78122 0x2bc2e185cb0866) (w 0x230c1be457f8b4e 0x9dc3a1895706fb 0x15fc2e4809104f2 0x2ebc5db8ce08aff)) (q (w 0x1bea2d4c0910e02 0x1cf658c893117f6 0x9541368019183e 0xb044a38b03032a) (w 0xcf41628d19176e 0x106c2d486eb1186 0x1c04075857f0d2e 0x1cf400c45a98122)))))) (q (q (q (q (q (w 0x251c1608c1f032a 0x24438082c51a32 0x2edc13686eb1186 0x1a5c20d86eb13d2) (w 0x95404880eb0afe 0x1cf62d485cb0b86 0x2edc19e860b09d1 0x120c2d4873d175e)) (q (w 0x1a5c20d80910e02 0x13a22d4c0eb0afe 0x165239ec42f15ea 0xf0c40d866713de) (w 0x348c4ec836b0df2 0x2b5c24684890fca 0x1bd437786f708fa 0x24438086ed0dc6))) (q (q (w 0x206e51484768fcb 0x1ba45db87e509d1 0xc944618329175e 0x206c2178af50836) (w 0x244075857f0d2e 0x2bd448985a9003e 0x206c21786f30836 0x7c075857f0d2e)) (q (w 0x16a604887010b52 0x7c430f863b1601 0x9b400c8c1f1632 0x5d40ca853104aa) (w 0xb0437586f9057a 0x2edc3ff898d128e 0xb1468c82d505b2 0x24438086e30dea)))) (q (q (q (w 0x3ac2bf86970b5a 0x18a16cc5a90dfa 0x299c34f808b040e 0xcec097822f0482) (w 0xb401480eb067a 0xb64075857f0d2e 0x1b9a031c5a90dfa 0x90411b869f00ee)) (q (w 0x1a5c031833b18a2 0x16a437e80eb0afe 0x2ebc461406385b2 0xfa045c0630122) (w 0x7b201fca870332 0x31443fd86fb0af6 0x5d403e80910e02 0xfc37c85310b2a))) (q (q (w 0x1c0404586e91186 0x3ac2bf86970122 0xfe03185a90dfa 0x2ebc374817f0b29) (w 0xfc00c80631186 0x1c042d486fd0a62 0x66c0c2403f8122 0x14a40de8b2e80c7)) (q (w 0x22c1768ab28117 0x29c15185c2830b 0x2dec36080d50172 0x149c1b089d90de2) (w 0x5d401480310fea 0x61437487010dee 0x16a401f86f900c6 0x244075857f0d2e))))) (q (q (q (q (w 0x14bc60e86f0814f 0x29c296852906fe 0xfc37c80630dd2 0x15fc34b80910e02) (w 0x154a01fc5a901d6 0x682031c3a7037e 0x29e01481b300b2 0x11ea05cc8ad08f5)) (q (w 0x10cc05c41858866 0x1bca05cc0eb0d2e 0x11ec23e842f1286 0x2e4015841b08f2) (w 0x11ec23e873c8173 0x686015841b08f2 0x2ac4ab843d09d1 0x2edc2f985cb0b8a))) (q (q (w 0x1c0423b87f908fa 0x1a5c0c284330122 0x2e607580b90342 0x61616282c1176d) (w 0x14ac37c85310bea 0xa4015859300c6 0x24438086f10906 0x61604881848343)) (q (w 0x106c0dec8ed18b9 0x7b601481bf830a 0x1bc42418a3718b1 0x1b9a151c0910e02) (w 0x1ba415182d9979e 0x106c378802703da 0x13bc05c81a10dfa 0x17d20d0c029007e)))) (q (q (q (w 0x7b637c852b0a5e 0xa424181850342 0x2e437887010056 0x252c17e40298122) (w 0x1bac46181cb13d2 0x1b9c2f985cb1706 0x3ac01486970df6 0x1c0405c86f10906)) (q (w 0x2fb42fa402b8122 0x2e437887010906 0x2f720d0c0290122 0xa7454b42a3846a) (w 0x89c2b48c8b0dfa 0x2e437882a30dce 0xfc0d086a30df2 0x3ac34b8b2d0dd2))) (q (q (w 0x6e42af869f00ca 0xb62151c0290072 0xfc27782a300f2 0x68437c80b90de2) (w 0xa434b8b2d0dd2 0x2b5c68a42a381d6 0xb6604881470d82 0x22040dc822b0dcd)) (q (w 0x4bc16c869f0072 0x1be437882a30256 0x2cb437480b90342 0x68607580290d2e) (w 0x293c18883130759 0x5fc69841b984f2 0x78c2b486e70b56 0xe8c30c81b90382))))))) (q (q (q (q (q (q (w 0xfc35186f9074e 0x16437480eb0d2e 0x24438081a11582 0xdc36041b98052) (w 0x284419e80c1182a 0x16437481b91186 0x2b0437c87010906 0x1bc404880290342)) (q (w 0x255c59a40378172 0x1b0405684351966 0xacc12a80c10b8a 0x5d42f985cb055e) (w 0x1ba405c86f10906 0x24438080a7032e 0x3ac0148697006e 0xdc05384f90056))) (q (q (w 0xae048803f0e02 0xac16287f7176d 0x3ac04880290d2e 0x299c03c869e8053) (w 0x326446386e70482 0x111c307402b8382 0x1e8c33385d50be6 0x1fdc34b40378676)) (q (w 0x2441628bb7131a 0x14ec01b40a781d6 0xe345b440378b3e 0x1c7c2fa85d50bae) (w 0xac1e280370b36 0x1c0437686e30dea 0x24742bd85610122 0x15542bd86a3014e)))) (q (q (q (w 0xfc27780910e02 0xde33783f48057 0x1b8c37a859f0b3a 0x24438085310dda) (w 0x255430489d08173 0x11241c485d70172 0x1bb43718c5516b6 0x5d40c280910e02)) (q (w 0x1be429888290a36 0x1c0401586fb09f2 0xae01f84ef0122 0x11f4241873b003d) (w 0x6f205cc0910e02 0x68620d80a70336 0x13a417d80d9163d 0x9d466286eb1186))) (q (q (w 0x24438082550b7e 0x23520dcc41b007e 0x20bc2f384890cca 0x1e8c54f851b1a02) (w 0x1bd41a0833d0466 0x24438086ed0dc6 0xfc351855509de 0x6e415e82c502ea)) (q (w 0x1be40df81950dce 0xae015841b0342 0x3ac34b82771079 0x244380802b00b2) (w 0x2b44ab8c5c8343 0x17cc2e585c51706 0x2e427c80a70342 0xac34b805904ee))))) (q (q (q (q (w 0x3ac01f80910e02 0x34422c80d28057 0x1b0405580a5015a 0x106c09f89570d2e) (w 0xa40758091025e 0x2edc2f987008053 0x17142e580910056 0x2960488701198a)) (q (w 0x29e048802b06f9 0x3f43798af50951 0x294053840f01b2 0x225c62e40a58052) (w 0x2440158bb7067a 0x13a2052c0a50052 0x331401480a7963e 0x1c0401f80a50b7e))) (q (q (w 0x27a437540b98122 0x2e42748af501fa 0x3314014802b176e 0x1c0401f80a50b7e) (w 0xc2c46140298122 0x2ecc57a86130626 0x10c405680910e02 0x3ac34b8b9d0052)) (q (w 0x1b9c4eb822a8057 0x273201fc1851006 0x8bc44a85f1175a 0xcf41a08329064a) (w 0xfc37e8bb3030a 0x29244ec80310df2 0x7c66284790056 0x1bb437184830912)))) (q (q (q (w 0x24438080290dfe 0x1384330402b88fa 0x1bfc04887011186 0x1a5a01fc02b0052) (w 0x4bc075841b1086 0x4b2015c03f0056 0xfe03e819515d6 0x307c13981d70621)) (q (w 0xfc1718697197e 0x3ac61c86ef173e 0x27e46588948814b 0x2e607a827310ee) (w 0x4bc068c06506ad 0x34e11a8127025a 0x1a7c11a812f0681 0x27fc0f64185858a))) (q (q (w 0xbc46b802d0de2 0x1bfc16281850256 0x1bcc01580910e02 0x2b2c34f80d301fa) (w 0x3ac37b80b90d2e 0x61601480a50dce 0x4846348cd50de1 0x34c07e86f3030a)) (q (w 0x2e434b8acb0d3e 0x1bbc37b80a50dce 0x3ac01580290dfe 0x2e647e8700814b) (w 0xac01486ff0122 0x1c040528d1901a7 0x169c05340a58122 0x31741628b6d0d2e)))))) (q (q (q (q (q (w 0xac0968127025e 0x2ca427640a781d6 0x261c34b8acb182a 0x24438082c51a32) (w 0x29405380eb0056 0x2e437f40a581a6 0x2945db802b0052 0x32342b740298122)) (q (w 0x3dc07e8a628057 0x1a62048c8cd10e2 0x31da052c0e501c6 0x127423b40a78bf2) (w 0x34e24a8a008173 0x25c2075c06507d9 0x6160cb8abd007e 0x40a0d0c2250259))) (q (q (w 0x6e627c8d21114e 0x16bc0dec6951841 0x2a4c2b089310cde 0x6fe18d81190af6) (w 0x167a0dec66f0379 0x24c40df85af181e 0x4642268a930ac2 0x15ec4b083cb0636)) (q (w 0x7b41c7899883db 0x231c2cf82c90796 0xc6c08c844d103e 0xfa20f6c57b12c2) (w 0x7423642a38aba 0x28420e862307da 0xa8c2dd890b094a 0x1ccc333838b0722)))) (q (q (q (w 0x46422687cd0f36 0x73c2bd89610636 0x19d2151c6790efa 0xa8c1aa870509e2) (w 0x6f433789610b36 0x8ec0af877d0af6 0xa8e3e6823f0e66 0x22dc15183f5137d)) (q (w 0x6fc33781bd04ba 0x1f343cd873303da 0x258418d8119089a 0x6fe3be87dd0af6) (w 0x27a4151c94b05f5 0xc6c0df82c704ae 0xdcc00f41bf8efa 0x2bc3f18ad5160e))) (q (q (w 0xcf416287f30fee 0x65403d87d70d32 0x89c1148175032e 0x1df417a87dd176a) (w 0xb6644f81c1045e 0x188c01283fd07d9 0x1e6c39982c702be 0x6a404c87670f9a)) (q (w 0xf4c0ba82af056a 0xbb63b3822f044e 0x2ee41178c190aad 0x1df417a80d90d7e) (w 0x255c19f4355913e 0xbb44ab82d886fb 0x73c0e0835506fa 0x3643ee81c7113e))))) (q (q (q (q (w 0xb663be82f505ee 0x2542176c0f90cfd 0x2dc455642f59076 0x8b2015c1e30056) (w 0xe8e0cc835580fa 0x3e40ae43a783c6 0xc3452784fd074e 0xbb409443a783c6)) (q (w 0xbb6421896f1596 0x1d321d6c8610cfd 0xf2e16d813f1006 0x11341c783f319e1) (w 0x17d4276828f03f6 0xcf45c583410be6 0xb6c09f87970e5e 0x1b7c1e586df0922))) (q (q (w 0xf4e07989168797 0x24ba1fac6170fbd 0x1f8c1fa86df027e 0xf2c47d441b8796) (w 0x1d34306892a8797 0x1d341e587df11d6 0xf2e20d86df027e 0x13b425f83f70ccd)) (q (w 0x106e26085cf09d2 0xb5e11982d70681 0x17c220ec3130679 0xea41f5443d8c8e) (w 0x51c17a44598976 0xeb217ac3cb1596 0xf2c0a38acb18ce 0x1dec32886fe875b)))) (q (q (q (w 0x12561e5831b0656 0x8d425fc933067e 0xbd63a682f50d7a 0xeb435e8235067d) (w 0xeb624a89330e9a 0x251443c81070679 0x1dec06e852789a2 0x8d435e814705da)) (q (w 0x1bfc1d687b9097e 0x1e5c397849505ea 0xf2c499874d0f92 0xe442f689b685db) (w 0x2ccc4a842f5835a 0xeb61768143154e 0xfa21e5c60d067d 0x11941f64495894a))) (q (q (w 0x20f2232c0a307f6 0x4e40bc42918522 0x129649989fc82f3 0x19bc3d189230231) (w 0x13b41c8882f097f 0x26fc0d5879709d6 0x1f2449987db118e 0xc743bd45318e5e)) (q (w 0xc4c0fd8b5d02be 0x1cbc0d585970c22 0x7ee17687990f92 0xc7649983cb0b41) (w 0x179c30589230d25 0x13b4223831d03f6 0x1e5c5d284cd0a62 0x7ee3e4893309d6)))))))) (q (q (q (q (q (q (q (w 0x13f40f18b771505 0x1d940e98a690ef6 0xcf416282c70506 0x155449982130f32) (w 0x7fc0e9c66f05da 0x7ec2ce85a30c1a 0x1cbc5d2882f0c92 0x24cc27587c90f2e)) (q (w 0x14c425287b90b26 0xa0e33883b483f7 0x7fc141864b03a5 0xe442ce85a30c1a) (w 0x1cbc26681fb0712 0x24cc27584ed0f92 0x1ee429885550b26 0xcf20e9c3f5094a))) (q (q (w 0xa0e3d181fb859a 0x1f8c24883ad0dbd 0x13b443c86ff03a6 0xc402c41d39266) (w 0xc7623c8a690582 0x22ac1a08765058a 0x74c117847d05da 0x24cc27684830f56)) (q (w 0x16841fa43ad8fc6 0x8bc1d6833f0c1a 0x74e49984eb03a6 0x15ec3ed83a70055) (w 0x1e5c3ef88150e26 0xcfc18982ed0f92 0xe34499898f0ef6 0x179430b81d309be)))) (q (q (q (w 0x1eac18e8764874f 0xe9c3f184831156 0xd0416282ed08fa 0x2eec3ed431d9266) (w 0x3cc1d48a2f061a 0x1ee425e860d16c2 0x1dec18e894309d2 0xbb4195898f0dfe)) (q (w 0xc76499833f0626 0x57a1d3c07905d9 0x8e420384030da2 0x1621d6ca1912fe) (w 0x1dea1dac195032e 0x24144f486ff11ea 0x8ac1da8765059a 0x1af4176822f074e))) (q (q (w 0xc7430b87e3075a 0x1e5c3e4893303a6 0x74e0e98c4f0e5e 0x6be0dd81af0a55) (w 0xac0f18295044d 0x12dc229830c852b 0x242c2b083a90382 0xc8433042ed8af6)) (q (w 0xe9e2e68118863b 0x97453c8b8705f1 0xf2e56181d2875b 0xfd607280e302b1) (w 0x37c279809f0b75 0x1cd438b86310c76 0x1cc425383ab0762 0x4e4240847f09c2))))) (q (q (q (q (w 0x1254273409f882a 0x114e09789ba8807 0x114c41d888b0d89 0x125609780ed1a52) (w 0x129611882330b0d 0x97453c821505f1 0xbfc4cf85b88a63 0x223c26d453b84ba)) (q (w 0x1b7406087628aa7 0x1aec035866c8abb 0x15fe52e812c8abf 0xbe22cac5c903a5) (w 0x16cc2ca459b91ce 0x15922cec40f09de 0x18f20e7c1cf0766 0x1f3c2c443b381f6))) (q (q (w 0x1f741c987ba8b4f 0x2ad445a8b428b53 0xc342d3881700fa 0x169e3ce8311144a) (w 0x16be5698a4f0d31 0x2bc3638a5f0f59 0x74c3eb8ad30d32 0x1eea2d9c2550b4e)) (q (w 0x2bc3ee85b3159e 0x18522d9cad30d32 0xdcc3d688b1097a 0x2d0c52b806507de) (w 0x32a41d48579041e 0x1f5c2d983db0126 0x1a6413785a709fa 0x16242d7831315a6)))) (q (q (q (w 0x184a1edc3110f9e 0x2d0c189832f16b2 0x19a22c4ca25061a 0xfbc1f583c3070e) (w 0x74c1d483bf0ba2 0x82c42f887b104e 0x941bc45a7841e 0x1cc41f78467070e)) (q (w 0x169c3ee85a9075e 0xb2430f815f0cbe 0xad41578589051a 0x144c39987cd0f36) (w 0xc4412a87bb03e2 0xcbc5ac88b300ca 0x89c0cb876702ea 0xf6c5a1830d0416))) (q (q (w 0x1f841ff85f686f3 0x1cc39b86bf08cf 0x78c1ed8a2506f2 0xf6c39b846680e7) (w 0xcc2d5437983c6 0x2fcc451861909ba 0xedc11381970a42 0x21ec105820f065e)) (q (w 0x2894188830d1686 0x78c1ed84f900e6 0x4b2039c6bf06f2 0x22cc5a1420f80f2) (w 0xde60f18a2514ae 0x2d0c5cb807900e5 0x1ce1bc81e3144a 0x8bc186831306f9)))))) (q (q (q (q (q (w 0x78c03983db149a 0xde603e8cd080e7 0x8944fc407380e6 0xde4139883d07b6) (w 0xdf603d807d0d32 0x13c43f081870fad 0x1eec2d48a3d07fe 0x2bc1378b85159e)) (q (w 0x290c0e984ff0616 0x75c0e087dd0f9e 0x21e466f870088cf 0xff40a08d250b52) (w 0xde403284670626 0x1ec03e869900e6 0xdf43b380790d7e 0x2b3c0578aa486fb))) (q (q (w 0x119c1fe85a888cf 0x1cc1bc806506fa 0x1afc03d807d0d32 0x1d1c0e9437980f2) (w 0x119e57281d286fb 0x170c4bd86431485 0x13a2290c2790e86 0x16c42544589998a)) (q (w 0x14543bc45a785f6 0x274c3c845a98eee 0x16c62e685b48b5f 0x7ca2d9c32d169d) (w 0x17260d4825d058e 0x2c5a2e8c2471691 0x217c0e945e780d6 0x10be21781d28bdb)))) (q (q (q (w 0x74a13fc5ad04fd 0x9c40e9426d84da 0x17762ee81d284e3 0x74a2e1c5c303a5) (w 0x17140e945c18b82 0x171e2e381d28b8b 0x178227cc4f903a5 0x205c0e945e18b5a)) (q (w 0x13fe2d684fe8bef 0x9f22dfc5bf03a5 0x16b421d427d8b5a 0x109621281d28877) (w 0x74a214c42903a5 0x10d40e9442d885a 0x10ce21981d2886b 0x74a13ac27503a5))) (q (q (w 0x9dc0e9427984f2 0x182640481d284ef 0x13f231ec8c503a5 0x23dc0e944fd8b5a) (w 0x197e48181d28c87 0x74a336c8ed03a5 0x1fbc0e9447388e6 0x19e63fb81d28ceb)) (q (w 0x260233fc5ad12e1 0x2740e946958b5a 0x1af639d81d2813b 0x74a363c91103a5) (w 0x16b453946d194c6 0x1b8e2d689ea8dbf 0x2992373ca4703a5 0x16b415046f58b5a))))) (q (q (q (q (w 0x1bfe2d68a848543 0x74a382cadd03a5 0x2acc0e9471f9486 0x178e2f181d28e5f) (w 0x74a39bc94d03a5 0x2d7c0e944db89b6 0x1cf63ff81d28e77 0x74a3a3c5ad1541)) (q (w 0x20040e9474d9242 0x1dee5cc81d28ecb 0x74a238c47103a5 0x2e040e9479794b2) (w 0x1eae4be81d28f33 0x74a381c70303a5 0xe5c0e9439f873e 0x1ee646681d2872f))) (q (q (w 0x74a2fdc5fb03a5 0x25d40e947c9978a 0x1f7e45781d28fb7 0x74a0fec1fd03a5) (w 0x30340e945598ab2 0x146628c81d28fc7 0x314a3f2cc7703a5 0x31940e947ef8b5a)) (q (w 0x1fe62d68a948fef 0x2f1a3ffc5ad18ad 0x15440e948018b5a 0x202647081d28aa3) (w 0x235a372c6e503a5 0x16b465b48178b5a 0x20a666681d2904f 0x74a227c5ad089d)))) (q (q (q (w 0x1d0c0e948499096 0xd601a81d28e87 0x74a425cb3b03a5 0x2d540e9485f9356) (w 0x22564ce81d290e3 0x10e244bc8ef03a5 0x16b414b44398b5a 0x227e2d68940852f)) (q (w 0x27d2457cc3103a5 0x11740e948b58b5a 0x114622881d288bb 0x74a45dcac503a5) (w 0x16b433548c59406 0x211642281d28cd7 0x1fc214cc29903a5 0x16b449247f18b5a))) (q (q (w 0x235663e81d2919b 0x74a022c04503a5 0x148c0e94847908e 0x176e2ed81d28a47) (w 0x342a46bc5ad151d 0x2440e948e18b5a 0x23b669081d28123 0x74a447c88f03a5)) (q (w 0x16b43d041b98372 0x8462d682108f43 0x74a0c2c5ad0309 0x20740e948ef9a5a) (w 0x23de69181d2903b 0x74a47dc5ad17e5 0x34c0e9481b9036 0xb7e16f81d281a7))))))) (q (q (w 0x74a22ac45503a5 0x2cb40e940a7814e 0x244663781d29207 0x74a14ac5ad0529) (w 0x154c0e949139756 0x16b62d689d48aa7 0x1ff20e9c52103a5 0x1a1c0af854103f2)) (q (w 0x168c1e883910cd2 0x1f343cd87331a1a 0x201c3bc41f9846e 0x1a6c0e5870c87a3) (w 0x4ac032804b0442 0x521824e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,8412526041763293757582),(8,1026919682631073939),(10,657604719695413264),(12,1425454),(13,1115158413742489773173568690765327174625009678),(15,1753174),(16,14698373280),(17,10847144907794660253719),(20,1277980),(21,1080993118353318063),(25,14295900304),(26,121510666362994),(27,279804675123404140096965189666),(29,109962371203209),(31,102816619552903),(34,842273745229897842),(36,8855495625549374685325),(43,128653330300961),(44,126456119214201),(49,136355549880457),(57,9150643509288452087928),(64,1490998),(66,8633913992795529773222),(67,968374535937302673),(69,9150666051479267647654),(70,90068884532268669761585190),(72,8523422703179806457970),(73,8670987648018593210506),(78,9003029041347177382002),(79,19109721492803252346760051480368259099),(81,7584022560),(82,1116979029653635192),(83,9187537021627946123378),(89,66496823744058005826723980),(90,6752323570481717518472),(92,136903627784345),(104,824237350111797280),(105,136903627808882),(117,9597222982),(118,10201727009),(120,1117019163707261062),(131,1115162498626862554142646482961081441754259482),(132,648596970684858415),(133,85218258731082),(134,1121523314097250473),(135,10805280856),(139,465519862336850895076083253388),(140,63779258589244),(141,1035946125889568951),(144,968376736571383963),(145,87971266175111),(153,1080949682677350433),(154,62126366629905),(155,5756041755717075517473),(157,30789479899153),(158,5905784849),(166,80273610948643),(171,873790146729820294),(172,873792345753075846),(173,873796743799586950),(174,124804368777350),(175,14905419600110310195234),(176,873791246241448070),(177,873793445264703622),(178,873797843311214726),(185,262473513392659557448776220682),(188,6107562013),(189,544992186337779753),(193,102158438020457321854566470),(194,8523413693229625106547),(195,1085494518957334697),(197,1040455773166362759),(199,136901479964807),(206,8523413684433464967302),(207,1035937327380496551),(208,96218744414362),(211,6241755206),(215,127006882013353),(220,71032915280008501645238386),(222,2434171436923296868801944423374882),(223,9150639005135377670199),(231,58830449238027),(232,1116992770998689846),(233,1117016964952383602),(234,10994736881380184383498),(236,132502896615563),(244,837765199746654346),(245,1053937981860438154),(246,19940712114008344720112716849116217378),(247,1053944579064422538),(249,2150183024130998385228195511517224),(251,544997684567400495),(252,337580048697650298455405906063481494691880),(253,66524480462880),(254,1058472919582457970),(257,1053939631262097546),(262,129206173704365),(263,11745312913),(264,837770147750010995),(289,5387097863744825712655),(290,842269349196734606),(295,8892357563211104788625),(296,15369650290),(305,828762948562706567),(306,2312442299146564760276648040136722),(307,96768432914478),(309,100617461899411),(310,100617462112370),(312,102816485367922),(314,102816619585650),(315,100617327632498),(316,102816350888050),(317,837769598330101906),(318,819754100241612915),(319,837768498751094899),(321,123617129618051872816644128),(325,118211593773088),(328,1040433231030558895),(329,12685074613),(330,72544220042911535968149619),(331,75264192533156596718952563),(332,102816619380850),(333,972877036053012616),(334,1085497268139065425),(336,134704403030131),(337,32989308665889),(338,1044962121572802695),(342,129207382007947),(351,100617259786279),(363,25841274978329),(364,9150639005135377096731),(367,8338910223695779127410),(372,9187505471138766872729),(373,131953543487632),(374,8080516162085081407586),(378,277330306792439746886575341625),(383,517946396431958042),(384,1080992566784778254),(398,544998783004925981),(399,63778855542829),(426,96218677297287),(427,824185123242246158),(439,36271648796553706417479720),(442,2028456387322249135360833805762570),(443,2332742054721878788405403396096014),(444,1116995523670302840),(446,842266599142613106),(448,117661167575174),(449,126457260597382),(457,58829979648014),(458,63228025987101),(459,986406529921523826),(460,1117010919316668568),(461,131957033328807),(463,1049459124130234482),(464,127007620407462),(465,127005338452103),(466,1058472370967634059),(467,544998784414605372),(470,53199192941416428486459447),(473,120408268603531),(474,100617059360889),(476,1085494518957334663),(478,102816082534535),(479,119860459298954),(480,128656552321162),(482,58830449418317),(483,262473514905490751869279600710),(485,1058472919313989746),(487,1058448728716075162),(488,1080966175620202557),(489,120409073885329),(490,129207784546474),(491,1080943082922696719),(492,131956025802833),(493,74961887160650264221007992),(495,94017841135663),(496,10537345171),(506,873792346491412614),(508,50032745603101),(513,409875950173028422),(517,99740291233323433438314569),(518,96768768655505),(520,481941791085092944),(521,120406188081185),(523,851278747542053002),(525,15052993574141939679257),(526,12684034080),(527,8670987639222433071242),(528,14026506272),(530,118211795902578),(532,120410819158130),(534,117112149532786),(535,120410953375858),(537,118211661160562),(538,120410684416114),(539,981902380739747986),(540,70730241085215083955568755),(541,981901281160478835),(542,20106926473090275236347991073147420706),(543,463901001343385614),(544,34155844162791870029905949),(545,1058466873409249419),(549,59379802398749),(551,8486484176832459489395),(552,16376160370),(553,9731891233),(554,1117016967099867250),(556,986403777450475534),(558,5050884560279532621497785340199026),(561,96768164479022),(562,508954588796346382),(563,126458266804338),(568,1121511768487010418),(569,74962071826278524797993074),(570,14497276099),(579,8634040080387332194393),(585,2434136767347830231678982132613144),(586,10200817688),(588,9187505488733838868674),(589,8412692696941886718105),(591,136354006221005),(594,277331515939561726011110711330),(598,517963990765748250),(599,2271877479334687806636249575604240),(601,990912328639283339),(604,990912328638873675),(607,1012669108237898796818969673760),(608,6107537440),(620,8634112174271494750222),(621,120411020517490),(626,127008761258150),(633,194620672491619),(634,194621209362531),(635,194621209395299),(636,129208120270962),(637,68613440138143526198296711),(638,15436898419),(639,15705333875),(650,7584178224),(652,1058472919582482546),(656,70729023356907440394592294),(657,896319142465953906),(659,247607957346929680281940238362),(664,34758831188952601950822447),(667,102814740168737),(669,66499000275189672045895722),(670,1121523315976298665),(671,13282160193960348811304),(672,13282196222757367775272),(673,108807751488354105707266086),(674,136905372786883),(679,1080992019110355112),(680,9150580471538589524082),(681,581901642342913178178569126002),(683,96218006110353),(684,9187537021625127215218),(686,8855256894083166822423),(687,72544035327731581707747375),(689,59380809293866),(698,1062978719843696715),(702,1080966727188471920),(703,126458267320474),(706,1080993118353195051),(707,277331515939561726010775109666),(708,115456841842720),(710,19940712101622899919530775388484861986),(711,130307833036989),(712,131957301805228),(714,124258908258418),(717,16616688734915927820970547124394606598),(718,97863179329587),(723,4243165518150721036314),(724,1080992565912092720),(726,579422134970230590950306078835),(727,131954483093610),(728,66528171802706),(729,8375673092609590755485),(734,94018579333167),(735,124808731189362),(736,134155586912370),(737,134155586650226),(738,134154512908402),(739,1099002567986659442),(740,2332739577933629964770504813715502),(743,15052993573043099418649),(744,1085496714558021798),(748,13724918087124272185396),(749,1121520566325100658),(750,136905640812658),(751,7584178280),(752,134704402956403),(753,1117016964482875506),(755,8486322008206566809615),(756,1053963273782263891),(758,1062978720179241074),(763,7158178972145177116786),(765,1017916332539568242),(766,47834259185689),(771,116010826260627),(772,103366643572850),(781,14351864145614343323654),(782,66528171671602),(783,14315123789751604543522),(784,2312442300355490579888528234397714),(785,14942159955973048975366),(786,15089733908562725388294),(787,15089887040847405711394),(788,990912328639144093),(789,3186971),(791,3318043),(792,3350811),(793,14499591230488700059682),(794,62129588420650),(795,14794739135668052885538),(796,2312442300960211771139970346336296),(797,3187043),(798,986406529451376754),(799,10884029392041627942946),(800,1121523865060548665),(801,1017933926604423282),(802,2150183023526277184971203076702218),(803,277330306866150144393750085666),(805,3350827),(806,8412701696994047139994),(807,11878752312),(808,12550643865),(809,963869287847886934),(810,517972787932651562),(811,614054529363309102598229131288),(812,3350841),(813,80273610948675),(814,1085496717511073962),(815,1117016966630621298),(816,66528171753532),(817,3318099),(818,2353036844632617677339224235900994),(819,15052993570294320398402),(820,14942313105852063088706),(821,8670811987839701573747),(822,102816619479154),(823,15089945614031377539106),(825,3187027),(826,1058473471284658290),(827,80273610948709),(828,101167351881842),(829,7584047136),(830,1035908187906162790),(831,1040433780785995891),(837,986406528176316550),(838,127008090284233),(839,1080944184179867760),(841,297140974714950986839901093940),(842,8117553798412569755763),(843,702641815480746012),(844,1116972981198831736),(845,1053922586415644778),(849,15705358563),(850,66528171753560),(858,810742502202146832),(862,118761685409906),(866,684627416971264024),(867,990912325082046578),(872,68312389450507019835555954),(879,69520097640890996618215539),(881,837770147146121331),(882,1017933924591100018),(883,1121520564580032626),(890,6899902034917157068915),(895,69520097640890996618289267),(897,8670816494190054449266),(898,9187496480434736799858),(900,819735405792378934),(902,837749804301860922),(904,131951596634200),(905,2434171435411844410366175868420162),(906,11476877451),(907,14315123807345938333762),(909,981864992377716826),(911,846779544618819698),(912,64080595611984007657504902),(914,1026919683100868776),(916,70730204047590304023756826),(918,32439351377949),(919,1117016964818419826),(920,58830046847058),(922,15052993573043837698114),(923,8671014676764995158130),(924,118761685467216),(925,1099002568590942322),(926,102816686727282),(927,5756041752418271821856),(928,127005942538286),(929,124255217016946),(930,11745362065),(931,9150395803062139527283),(932,9150639022727563542554),(933,66526292607008),(934,1099002566443196530),(935,8855473083357954695207),(939,1163291),(946,846779546565165170),(950,963872582959571002),(957,16644595826),(971,8338874179505261527154),(972,986406527370879090),(976,119861129666661),(977,1842027227269890082),(981,8338770595064497520754),(988,1026941125993382002),(996,1017933924859535474),(997,702641815480746017),(1002,1040432126820319264),(1005,1121520564311597170),(1007,8338910223695174844530),(1009,100617461899378),(1010,1099007517198532722),(1011,1053921485226065969),(1012,7583907910),(1013,1117024659184681049),(1014,1117012018828288152),(1015,69521020050158875686846579),(1016,6899902032168378056819),(1017,12282380345),(1018,74962256293719262832951494),(1019,7158165463546794844274),(1020,74962256307231153776885810),(1021,1058448728514674830),(1022,463901001410535466),(1023,8670987648570161209459),(1024,8080637777418975797363),(1025,62126165450784),(1026,1080983767806247005),(1027,1080949679992578107),(1028,8486344547653704007794),(1029,15839617219),(1030,120960977617043),(1031,720634768211181615),(1032,4464621021529240764433),(1033,544997682687901728),(1034,62127574745120),(1035,981902925864427635),(1036,66524144877606),(1037,1117016966831947890),(1038,124259244089458),(1039,3959881776),(1040,120409141239947),(1041,1085496717980950733),(1042,58639839069354977142194310),(1043,950361788238839923),(1044,9150458839161258426482),(1045,1044962122311065775),(1046,963850593868234838),(1047,1837523629790265410),(1048,846779546229489707),(1049,837755852756664378),(1050,594245071879327059109264850984),(1051,68916852234211894783967389),(1052,1053963273782313164),(1053,10537279627),(1054,127005875388591),(1055,136351656902713),(1056,1117010367546597430),(1057,12550668435),(1058,56524034345510701504708722),(1059,15369388146),(1060,968376736503914610),(1061,68915708536074926610923634),(1062,14698373262),(1063,120411020517523),(1064,873798942822842502),(1065,102814740168794),(1066,11745312907),(1067,12550791307),(1068,1761475),(1069,1035946124077547667),(1070,1058466873409683661),(1071,107214867447922),(1072,14698152083),(1073,1085494517078286505),(1074,1040432130981970062),(1075,3221487645),(1076,128653330300989),(1077,15503745190),(1078,71032730754029767500349595),(1079,968374534997622918),(1080,579414578187675272741955616882),(1081,544997682687893536),(1082,118761685950611),(1083,102816686727315),(1084,5368971293),(1085,129206173802669),(1086,481918149437284378),(1087,74962034874220488720056367),(1088,30789479956497),(1089,120410080493651),(1090,10537353369),(1091,136351858475181),(1092,995399433578709153),(1093,10738704531),(1094,102816753819802),(1095,71032915325061543570718834),(1096,29922832695026112912244742),(1097,2170465435547780508135207559380998),(1098,120960977100914),(1099,842273747041992818),(1100,481917598876090382),(1101,986400482137440410),(1102,136349642858551),(1103,75264487744112170787610739),(1104,3959816221),(1105,120960977617083),(1106,463924642386993199),(1107,129207784136843),(1108,129207784038539),(1109,66524144861216),(1110,126457192980614),(1111,68916815462319288170643570),(1112,990912328974688403),(1113,842269349196808334),(1114,6936818044912748806259),(1115,517946946456313882),(1116,14698438810),(1117,1058473471284396146),(1118,1080959577744703520),(1119,131951059410991),(1120,62129588371516),(1121,12483526717),(1122,846779546565034098),(1123,62129588273200),(1124,2434178864865948503441732438204450),(1125,118211594215559),(1126,981904029939548275),(1127,14430126281),(1128,120410617782426),(1129,14698045582),(1130,1121516718168154226),(1131,8080637785666051260531),(1132,136351858401432),(1133,544999332425170969),(1134,129204361674891),(1135,129207784030347),(1136,594281949503914164038923059250),(1137,15772434571),(1138,1035928531287408787),(1139,2028404386284037923462673126735878),(1140,87971266175115),(1141,62126433886240),(1142,1058472916428152946),(1143,581890458266250536891381235826),(1144,119311374540934),(1145,8412683683694915371161),(1146,12550643857),(1147,118211795427442),(1148,8892172917275381571719),(1149,950359589014364275),(1150,66528171720760),(1151,6107578442),(1152,8486493186235368398982),(1153,100616455217266),(1154,3758358557),(1155,120409141239986),(1156,8670992143371883397274),(1157,62129588420682),(1158,2028466291749516060052333485178886),(1159,7584055384),(1160,986406525491798130),(1161,8671010163816297185394),(1165,10268844174),(1167,297137347494716231541116469282),(1171,7158178969948368552070),(1172,62129655570505),(1173,7584186415),(1174,120407261945998),(1175,7584055328),(1176,3959832618),(1178,7584186472),(1179,50033684906013),(1180,70726329902555008782991400),(1181,129207784300683),(1182,1085494518957400233),(1183,8855495607955443761286),(1185,6107627552),(1186,5905842205),(1187,100616656593031),(1188,8633918497494601515146),(1189,270363),(1191,56630755123282),(1193,1053958323832209555),(1194,279807395206457740615961870370),(1195,1261601),(1196,544983387359035417),(1197,828762943730278470),(1198,8412683683694915035271),(1199,2028404386284037909953523109478414),(1200,7248511035),(1201,1163297),(1202,10738679823),(1203,12282372265),(1204,1044962122311319752),(1205,136904701567177),(1206,1121523315976511686),(1209,1121523315976364201),(1211,57181517660247),(1212,129207784521867),(1215,66523205206033),(1217,62129319895114),(1218,111608014364759),(1219,101167351947411),(1220,3948017612971368079386),(1221,614090803558139176332473483398),(1223,3959816224),(1224,136901480038553),(1225,7584186385),(1226,981886983818403975),(1227,1310735),(1229,12281389107),(1232,127008023134343),(1233,1080966725309087856),(1234,56630217678855),(1235,66526628208720),(1236,1310747),(1238,12550668445),(1239,129207784521837),(1240,1080993118353596618),(1241,544997683224838176),(1242,7158129430352400441490),(1244,1026923531458699403),(1245,10738606215),(1246,120960977551547),(1247,62129588469840),(1248,118211594018951),(1249,108807788399861599707005000),(1250,4624921765511848427887129443590280),(1251,1044962121573015718),(1253,4026990617),(1254,66528171884636),(1255,517963990832963606),(1259,11878727712),(1260,127008090284167),(1261,87971467518094),(1262,2028471242602572963445848871862306),(1263,8560329705972183711912),(1264,5839167568),(1265,8412710713539151020189),(1266,14698152093),(1267,130306826453197),(1268,3959881760),(1270,720925),(1272,1117024664621359281),(1273,50033282474013),(1275,12415631392),(1276,102816619479187),(1277,14831779872),(1278,6107562016),(1279,517970588104065111),(1282,954879131560116373),(1283,58830046847002),(1284,7583563805),(1285,116004651491354),(1286,972895723186774042),(1287,47834124779545),(1288,56630755123222),(1290,72846414752957380297097388),(1291,119857237147681),(1292,8120606752),(1293,6174449696),(1294,14315123789751940145186),(1295,32439150051353),(1296,14905419600110645796898),(1297,120410617757883),(1298,102816485294234),(1299,9150404814659709632569),(1301,1040428282691068039),(1302,65289816399338940839116936),(1303,1058449279075868826),(1304,66526561099856),(1305,1085463729074946190),(1306,120960977551507),(1307,1085463728604979342),(1308,96218006036507),(1309,66196437098682903925309578),(1311,8670987648019666911370),(1312,1040455770549117063),(1314,1049465169229701254),(1316,118761685377159),(1317,10738606219),(1319,103366643761299),(1320,96218677100583),(1321,8523422703179806687386),(1322,8670811983992618975386),(1323,1058448728514699406),(1325,963856092365455392),(1326,126458267320463),(1327,126458267320454),(1328,126458535796883),(1331,93468018745393),(1332,127005942538415),(1333,7158124910807975280774),(1334,3691380761),(1335,481917599077490714),(1336,131957301944492),(1338,62126433959983),(1339,129206173646957),(1340,517946396499173414),(1341,15638126793),(1343,8744666513181148037259),(1344,8855495625552529277082),(1345,8855495625550381531290),(1347,127008760782983),(1348,116010490208371),(1349,32438747398161),(1350,131951865233441),(1352,1121528813870399654),(1353,32439284441130),(1355,56630687957006),(1356,131951059927073),(1357,1085496717980573866),(1358,7583907854),(1359,8120770592),(1361,12415623200),(1362,120409074057386),(1363,11745362055),(1364,68915745429563624255717533),(1368,100617260753031),(1371,12550561934),(1372,131951865069656),(1373,8892204438074592379026),(1374,1040455773099180166),(1375,100616455323795),(1379,102816753819818),(1380,1116994974383554617),(1381,10268844167),(1382,517964540790104090),(1383,1053962723422060682),(1384,783711007222612102),(1385,11745312903),(1387,1116978479696125980),(1388,1117012564556595289),(1389,5905842193),(1391,981886983817895994),(1392,1040455773099180175),(1393,58829979648070),(1395,96217066496016),(1396,981870490338172944),(1398,986406528444915883),(1399,968374534997680271),(1400,120409141239978),(1401,13355925639),(1402,14631010397),(1403,792729753027223687),(1404,62126366777376),(1405,129758144512139),(1406,126454307012669),(1407,13282196226605859872808),(1408,13060808272824979218470),(1410,136904835522726),(1411,517972787932479526),(1412,74959009283906837427200087),(1413,136353804386393),(1414,824239005419749462),(1415,468430991934283823),(1416,986394982230483078),(1417,62125561348125),(1418,96768768655499),(1419,8486322008206566809616),(1420,481918149437308975),(1421,119856431841313),(1422,102816149790859),(1424,1062978719844090060),(1425,8855473044873370001425),(1426,12683968544),(1427,120410617364573),(1428,85771571306524),(1429,128652524994593),(1432,101167351988371),(1433,96218006134923),(1434,981870490338132000),(1435,960671695807917995167299452962),(1436,8707921672960638042284),(1438,7158165463547801387146),(1439,1080993118353195178),(1440,8855274888140710928435),(1442,1597526),(1443,128653061865505),(1445,136128234594249886674092763986476698820642),(1446,66526292623430),(1447,124806650757288),(1448,8412557571359201657000),(1449,1026919682631073959),(1451,1117012562409136157),(1452,1117012564825276509),(1454,8670843516337842946223),(1457,1121525514999529642),(1459,68915671629080378624761991),(1461,1058448728581857422),(1462,101167351849095),(1463,846779546565165203),(1465,950361788171845811),(1466,8080367507011749019670),(1467,66195846802871445708161179),(1468,56631426211878),(1470,8375664084311025746090),(1471,1040455772025577647),(1474,1026919682631098536),(1476,6862873409089941487648),(1478,8043483057952845250653),(1479,1116994972370542650),(1480,1035926881885814886),(1481,9150620988537844391975),(1482,391845606865551379),(1483,8670987630975357657242),(1485,9150404799263056519191),(1488,132502896590993),(1489,7584178193),(1490,1824012830908153922),(1491,544999332492484681),(1492,121510666264714),(1496,123616354638624696366809105),(1499,1116992773615460380),(1502,136354072559709),(1503,544965794635972625),(1504,842272098311438490),(1505,1117024657037033504),(1509,30239321489425),(1510,7785373756),(1511,463924643527843887),(1512,1116978479159238688),(1513,539789009478533761199761522714),(1514,16107307089),(1515,107212048482320),(1516,66524413354016),(1517,824254950418817166),(1518,463901001410535438),(1519,1040455772226789511),(1520,16617236431784211581225751566692401181),(1521,3154460689),(1522,1116992772810154000),(1523,9150404794860983148576),(1524,1062978719373934731),(1525,7158165463545855164550),(1527,119856431865872),(1528,1080949679992471584),(1530,2312442300355490579888528234397719),(1531,15052993575241854238749),(1532,15089981642829000548386),(1534,1121516718168154259),(1535,2312442301262406305528384630046738),(1536,8121000024),(1537,94011398602766),(1538,15571148995),(1539,8486322025257252274310),(1540,1080949676234367008),(1541,30226576909058900492615714),(1544,544997681010171936),(1545,7969961809429587419274),(1546,10470162465),(1547,7158178970498392998043),(1549,8634098644228005576842),(1550,66527433515063),(1553,4243192539750297198647),(1554,16617195864489124568339110882378334214),(1555,128657491050589),(1556,1053962721878499375),(1557,1026919682966642856),(1558,129205234262155),(1559,9150639005135377129515),(1561,8855491099955487432747),(1562,8670956114573656211590),(1563,131951596797985),(1565,1080990361923018823),(1566,136349911810141),(1567,684626316318416912),(1568,1116976280136024096),(1569,1117012564557037600),(1570,1035911484024758359),(1571,981863889644150799),(1572,1080949682677186648),(1573,581900129672843494267743715462),(1574,1117012018358452376),(1578,544997684231733304),(1580,85771571363872),(1581,1080981568514555993),(1582,102265050824736),(1583,8892357563211104788655),(1584,963872585039945786),(1585,981868287489605664),(1587,120407261847691),(1588,8523269561548874596490),(1589,968374535937212561),(1590,9150422813659686715424),(1592,614090803520885369427733446712),(1593,10738704523),(1594,1116971880478531599),(1596,4966195214),(1597,56630687440910),(1599,1058470170803470504),(1600,118209849516192),(1601,596756014607177867081553363110),(1602,8523269561548874711178),(1603,32989040082969),(1604,8486484121852985401366),(1605,508963388580306958),(1607,7158178974346951868550),(1608,684626314170916880),(1609,9150548929847785488473),(1610,1117024663345430617),(1611,1117010367815032890),(1612,62129588273199),(1614,62129319895054),(1615,5608467799828595679289),(1616,62125561430054),(1617,96217066496033),(1618,102264782405665),(1619,85771571142672),(1620,1062978719843836079),(1621,1080981568514367569),(1622,102814606057617),(1623,19940712116484829814986598075997716514),(1625,11745304721),(1626,136904701403248),(1628,8855144300796162654320),(1629,10335953035),(1630,58639839069354975732777094),(1631,102814740168732),(1632,66526628208672),(1633,10336018577),(1634,14093852761),(1635,120409074032775),(1636,1058470171944280203),(1637,136901479964838),(1639,1085468127255675049),(1640,1116995522328051832),(1641,129207784128651),(1644,8855491099951259574315),(1645,1085496717980688557),(1646,10537296017),(1647,14698127513),(1649,277330306866150144393750110242),(1650,8855495625552462184620),(1651,1116994972370288697),(1652,837748698749599760),(1653,1117024661197946937),(1654,1117024657037000736),(1657,10537279623),(1659,8486322012607365177426),(1660,9597173830),(1661,72544220020374844120113290),(1662,131953878245434),(1663,120407060586638),(1664,1837523629454671904),(1666,9150639002935414358048),(1667,32438747373585),(1668,981868287690743863),(1670,62129655382063),(1671,32438411829274),(1672,50031738830877),(1673,136349106503713),(1675,1116981226327212048),(1676,702645112874147868),(1677,15772180650),(1678,129205704024239),(1679,463903200903553035),(1682,1116976278525149239),(1683,481917599413043247),(1685,8634112156672665083962),(1687,4624852434522160758367318917300377),(1689,97318255058982),(1691,62128581468192),(1693,9597706286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576964 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf6248ac0e31829 0x13a4275847d141a 0x185c09580d9025e 0x3f403e83bd15ea) (w 0x11f4087491795a6 0xc423c807d0256 0x2b4c07e83bd15ea 0xa44558b56821f)) (q (w 0x36445587489233 0x8ac3fd822f1232 0xef40408917021e 0x4ac0978ad301fa) (w 0xc3201fc03f00fa 0x281a087c71f124e 0x39c19843bd898e 0x3e401f816302ca))) (q (q (w 0x249c0ad830901ea 0x216407c803f01ea 0x1fc442c81588e93 0x245e01f82a70e92) (w 0x56a48cc42f159d 0xd440ac491d90b2 0x245c48e83110b2a 0x245e01f815d0e92)) (q (w 0x1cc30b829508f5 0xcf419f82cd045e 0x210c0978749025a 0x23ec48b8a4f0626) (w 0x1d2451282a70622 0x1f7405c86da80e7 0x1cc19e82cd0596 0x2894188831311f6)))) (q (q (q (w 0x4bc3a482a7149e 0xc02039c9171086 0x19452e847b030e 0x1ed427f8749025a) (w 0x245c1378b8515da 0x1cc0f187c303ae 0xa7c08883308173 0x2e418581878162)) (q (w 0x1d2448b81d71086 0x185c3ec40b980e6 0xcfc16687e70fba 0x2bc1858313067a) (w 0x4bc03981e30172 0x245c09680791086 0x75c0c340738e92 0xdf413c871f0866))) (q (q (w 0x1d2448b884300e6 0x44414f80ba80e7 0x11dc05880c908b6 0x26fc1c987b68173) (w 0x11f430240c997aa 0x2f54150811189da 0xb1416683790c2e 0x2bc1858313067a)) (q (w 0xc2a0c3c433084e 0x2f5427640b98172 0xa5623e812f0c2e 0x5d414a881906f1) (w 0x95413c84ff0a52 0x61c52e84770172 0x155403c8843025e 0x1d2448b812d00e6))))) (q (q (q (q (w 0xde430b80c88173 0x2bc185831303f6 0x194421812f0862 0x14bc3a4812d00f2) (w 0x61e16685f48193 0x11dc23e860106f2 0x3243a4852f025a 0x1ce48b80730172)) (q (w 0xc1a05cc86f0e11 0x27e41628225083a 0x4bc040887704e6 0x1cc05c8843025a) (w 0xfe42b8749007e 0x131c190898905f9 0x10c4529407381ba 0x79460340c981ee))) (q (q (w 0x215213cc00300f6 0x21540ab429581ca 0xd02150cad310b2 0x13c42b04301907e) (w 0x116e4f987008643 0x125238fccaf0b41 0x28c3bc4749827e 0x247656f84e8922f)) (q (w 0x3132490c25d14dd 0x134418e492386be 0x634124840c863b 0x24961628340881b) (w 0x302a015c4f90055 0xb6417c4933835a 0xa7614e83e885b3 0x24724a0c1390dd5)))) (q (q (q (w 0x1eea4a6c77d0eda 0x1d2c5ac445b88b6 0xc6445b495189d6 0x1c0406e87ba92df) (w 0xac401182ae92e3 0x25d600989c48047 0x14da4bdc48318a9 0x49c0738c151596)) (q (w 0x1d0c3dc497d825e 0x1a1c4e146d18da2 0x1d4c3ad8ba503a2 0x294415747438ece) (w 0x22dc17f83350382 0x14344b4498184ba 0x32ac274498986c6 0xb4447e498d89d6))) (q (q (w 0xb4606089cf0f76 0x173447e82ab0b71 0x1b4c3708415139e 0x27c56642ab8d92) (w 0x130c1fd890f13fa 0xc6c32783ac813f 0x193e07c86f4875b 0x2400381991575)) (q (w 0x1fec27f490f800a 0x26760a080149333 0x245a4c4c50b1311 0x1ac1ab499f98c2) (w 0x26de30b8bd49357 0x26324cfcca5133d 0x684527498d95ea 0xebc34d41a181ea)))))) (q (q (q (q (q (w 0x36407a8853095a 0x2af24e1c12d095b 0x10542dc49c589fe 0x16b438d85cd1393) (w 0x78c4e245ad895a 0xd842f08604938b 0x6bc47883810c32 0x28945a78c5f0376)) (q (w 0x57407a8b7d079e 0x1f44c48abd09fe 0x1f44e2822700f6 0x95413785ac835f) (w 0x2d720ddc4ad060e 0x2e8c65a45ad9a3a 0x9bc57381570d36 0x12b40dd830706f2))) (q (q (w 0x89403d807d0b5a 0x29520ddc01f0446 0x2892137cd1d182e 0x6ec554826f095a) (w 0x88c00f898916a6 0x1ec0d7818d044a 0x6644e141af80fa 0x6ee1158b1d16d6)) (q (w 0xcec19f897d107d 0x29ac68e84ac8447 0x3d407c83030746 0x6ec117822284df) (w 0x55a0ddc01f0626 0x1fec61681a10746 0x7a0d0c1e31a3a 0x215c0cc81a11386)))) (q (q (q (w 0x2f4c1d787ba8447 0x4bc3948d051156 0x4ac06c80fd01ce 0x8bc0d0801f025a) (w 0x6bc0dd82230456 0x1d2407e898c8377 0x94c65988f5025a 0x13fc29e822b1522)) (q (w 0x66442b89c28447 0x2892111c01f0446 0x295c0d08b5304de 0x262411181e30ff6) (w 0x6860d7801f0376 0x6840cb89990309 0x1c320d0c019035e 0x21420ddc0f701f6))) (q (q (w 0x10443e142238cfe 0x143c1b3850b1642 0x15ec190426f8f62 0xc1e4c28c7e8607) (w 0x2062190c0651099 0x644ef8b9102fe 0x5c40b5850d0a16 0x1b5a256c75d02de)) (q (w 0x1bdc15880c119be 0x185c5138c9313da 0x1cec329884704aa 0x1d740b5817102de) (w 0x16b628585110e9a 0x178666284bd0d49 0x1f0c2b78305096a 0x18742db840f09e2))))) (q (q (q (q (w 0x1d1c3e7850f0a16 0x9540b5816f02e2 0x103c2f084b28d4b 0x66c15b8beb0b72) (w 0x9cc35287bf0a52 0x14341b3850b04aa 0x185c3e787470f16 0x5c40b7816b0b5a)) (q (w 0x12ce3f988fc856f 0x4041908c030621 0x11f4649884f0e42 0x5ac1b181710966) (w 0x1e2c1b4836702de 0x11e40ba80310f9e 0x12cc23e8c930586 0x1f3c0b7816b02e2))) (q (q (w 0x16b430b82b70032 0xb141da82ba856f 0x11f423b8c928577 0x16dc12a82bb11fa) (w 0x1f0c27885b5081e 0xadc4158ca91722 0x142c30b87cf0e8e 0x5ac2d6850f0a1a)) (q (w 0x324a15bc17102de 0x5c40b588fd007e 0x289c3e785ad02de 0x5bc15b816b02e2) (w 0x34cc1d4829c8577 0x2c1c3e1856f18fe 0x11f4649847906da 0x277c5c888fd02fe)))) (q (q (q (w 0x1f3c51382bb0032 0x1d74287850d0a16 0x5bc0b585ad056e 0x1bda14ec61702e2) (w 0xcac15bc6d70ca2 0x130c47e86610922 0xa743d886170f9e 0x198419a85888577)) (q (w 0x1f3c51388770876 0x5c40b583690c2e 0xb143d884c302de 0x1f0a15dc29d0576) (w 0x1f3c2568ca90e62 0x1d3412a840f0c2e 0x130c15d884704a2 0x1444285829d0f62))) (q (q (w 0x7041aa429d8a1e 0xed414e87731262 0x954057827b00b2 0xa740b8884704a2) (w 0xaee30b87cf0a26 0x9543ae8ab100b1 0x12f428989310a76 0xc6c5e687b10cc2)) (q (w 0x13c42f485b48643 0xc840e0856f0f86 0x19845e684bd0f62 0xd9c28582bb0e8e) (w 0xa743b9831b0a1e 0x1f3c0b8816f02d6 0x103c25c42bb8c2e 0x12f42da85650f62))))))) (q (q (q (q (q (q (w 0x1d1c33084f1179a 0x21f412a80d90b86 0x2ce43e18b190396 0x144428582bb0032) (w 0xa743b9831b0a1e 0x1f3c0b8816f02d6 0x12344ee42bb8c2e 0x12cc33082590912)) (q (w 0x95411982310b86 0x14442858b190436 0xc6c3c3871d0a02 0x2ce44ef87c30396) (w 0xa743b9850f0032 0x185c3e7816f02d6 0xaec3df852902ea 0x94212cc50b0a1a))) (q (q (w 0x9460b8884716e6 0x20ac3ae8a27075a 0x185c15d87bf04b2 0xa743b9850d0a16) (w 0x9660b8816f02d6 0x36409f88850dad 0x21f419f829d8dee 0x155a15dc0191142)) (q (w 0x50437b86b501d2 0x5c40b5812f0272 0xa7469b432182de 0x140426185a70882) (w 0x1dcc18d87870e3a 0x1d7214ec2590f8e 0x9fc15e86d70596 0x12d43028431093a)))) (q (q (q (w 0x34dc4f484bd058a 0x5c4286851112ae 0x96430c87c70ee6 0x1b5c3f989ca86ab) (w 0xbec3ae82551322 0x18641aa80d9116e 0x1ec412c87730636 0x24a4417429d853a)) (q (w 0x1c74280857b097e 0x9643e3823f0f0e 0xd5418387c286ab 0x1dcc2858d37131e) (w 0x5c40b582590f8e 0x130c51c85a6860f 0xc6c03c8cff0f62 0x1bdc09f86d7025e))) (q (q (w 0xc1c0a086b50272 0x2e443b9829d0ca6 0xa760b8816f02d6 0x143c0b7850b1671) (w 0x8dc15d87c306ab 0x9643e3829d0032 0x24c214ec7730636 0x1dcc12c83638b0a)) (q (w 0x1d7412e850b02de 0x143428583551056 0x4421aac29d0ee6 0xabc1908037058a) (w 0x1d740ba825d03da 0x1444285882b0a52 0x1e1c38e850d0a02 0x13241d387cf053a))))) (q (q (q (q (w 0x130c3d881190ba6 0xc6c1aa87c31182 0x44612c87c70ee6 0x44400c82370575) (w 0x9643e383550f86 0x24b2088c7730636 0x2e44183812f1946 0x95458c80191056)) (q (w 0x94442386530dca 0x13443d886f70e76 0x144428588c10986 0xc6c12c87c70a1a) (w 0x1dcc0b7817102d6 0x9541b141ed8222 0x4440f687c3108e 0x1dcc0b782590a16))) (q (q (w 0x4fc09c82b68223 0x127414b41ed8222 0xfc088425185ce 0x1f1c0f6892e853b) (w 0x101449942b784b2 0x14043068d0d0b3e 0x23ac11b87870e3a 0xa7400c81ed1006)) (q (w 0x7b615b82590f8e 0xdc337873509d9 0x140419e833f051a 0x194c3e387870e3a) (w 0x5ac26684c903da 0xc8412c817102de 0x142c65487c30232 0x44412c87c70a1e)))) (q (q (q (w 0x2792146c4c30f62 0x64475829d825e 0x1ec412c87c7051a 0xa3626886f70986) (w 0x1540308a050239 0xf4c45189bd0286 0x5bc0b8802115e2 0xc4c079836906ce)) (q (w 0x13443d886f7051a 0x8608884bd0986 0x286c30280371249 0x13ac23e8c9308fe) (w 0x1434280851109d2 0x9643e387870e3a 0x5c40b781ed0ca6 0x1bda010c02102d6))) (q (q (w 0x84097813913ca 0x274137809e8043 0xda4288850b07f6 0x9643e387870a02) (w 0x7b4329811105e2 0x1ec40b5817102de 0xf0444d40218042 0x1864018778806f)) (q (w 0x1df204fcbef09d5 0x50c599411188b6 0x1a6c0bf8b0682d7 0xd20b7c7090cfa) (w 0x5c61b284d50876 0x7b610d85e70439 0x96615582d10101 0x9be1b283b70d29)))))) (q (q (q (q (q (w 0x126a146c02106d5 0x844ae42ab8042 0xaee01087f4856f 0x42183c02108e5) (w 0x8400340118042 0xc860108498800f 0x23ca1aac02113c5 0x8439243638042)) (q (w 0xda60108a5286cf 0x2d9a1b5c02116a1 0x843dc43a78042 0xf060108b84875b) (w 0x212a1e9c0210c99 0x84127443b8042 0xba601082e8849f 0x22ba006c0210019))) (q (q (w 0x8422e44418042 0x117601089b888b7 0x2aa2239c021106d 0x8461544998042) (w 0x12b60108b528937 0x317a259c0211905 0x8404844b98042 0x1356010888e8123)) (q (w 0x154a280c0211a5d 0x84064450b8042 0x143601089748193 0x243a287c0210da1) (w 0x113446440218042 0x464460833d067e 0xb841d382c0889b 0x33e411443a782da)))) (q (q (q (w 0xd1c1a285650382 0x185c3cd42298696 0xfbc1f480831156 0x9343558347068a) (w 0x22aa041c229045e 0x85c30b879b12c6 0xd142b283ef00ca 0x20c00c834b068e)) (q (w 0x13e4411850a8107 0x185c5a6879a8453 0x142e3bf8349068a 0x8a4288c8ff0f05) (w 0xd241a183470a16 0x1e6a041c0830f1e 0xd2c04186170b62 0xd2c2d840838692))) (q (q (w 0x136c28842298692 0x144623e8349068e 0x139c12783fd0d55 0x159c1888a250b56) (w 0x18f41cb865f0ad6 0x12f41aa84d3073e 0x10bc1a1862901e6 0x3a444286cc81e7)) (q (w 0x1da418d833d027e 0xd1c47f878301e6 0x14444f686ed0692 0x10bc40d40f38c2e) (w 0x3cc35188ff0f06 0x3ce30b8349068e 0x8a40798b4d0efd 0xd1430b879b059a))))) (q (q (q (q (w 0x1912041c0830692 0xd143f440f383ea 0x20c114c793068e 0xd241a284688107) (w 0x11f44f686ec849f 0x142c1d684db01d2 0x92c11542298452 0xd1c085812c8687)) (q (w 0x33e411487830692 0x1ce2085c347068a 0xff4114c4ed08fa 0x49c09781450d56) (w 0xc44668478868b 0x38c371865b1196 0x42c07480e701ca 0xd161a280830ea6))) (q (q (w 0x93e1a2824f0efd 0x1b344c882550b75 0x93c24184850f36 0x20c3a983490696) (w 0x93e08583450efe 0x16ea1a2c1450aad 0x95408583490696 0xaf416289048217)) (q (w 0x93c37681390216 0x55a041c0830ea6 0x332468e8c4b01fe 0x63c1e0410b832a) (w 0x10dc183418f874e 0x28fc0fe424f86c2 0xd2626e8838868f 0x10ea1a1c18d0685)))) (q (q (q (w 0x7041ea434b8b66 0xe5e03a812c86c3 0x295c4598a250019 0x10cc0ac400d83c6) (w 0x21e0a28086873f 0x2b421d3c1410d59 0x38c005800519ba 0x8c4142862689a7)) (q (w 0x106c158833d05ae 0x20c09f82cb14da 0x144627c85e28a17 0x1a32294c1310e59) (w 0x14ee42c828d09aa 0x216423b89d9073d 0x1eec0c38758873f 0x19d429789631286))) (q (q (w 0x11ec0cd842f0c02 0x2a1c23e86750796 0x61e27c89d906fe 0x13e4219881d060d) (w 0x1f845ec877886ff 0x109423b45538ec6 0x109642c84d50a76 0xdfc0ac805119a5)) (q (w 0x10941ea818710b2 0x13e4471405189f2 0xe7c21980a686ff 0x2164028837f02b2) (w 0x13e421283d5030e 0x23ac675833c80a3 0x24bc22381f8814f 0x30441648ced07f6)))))))) (q (q (q (q (q (q (q (w 0x29c40182890102 0x1bc036861a830f 0xc243bc41f98106 0x7e411081c105e6) (w 0x95404d8285143a 0x33ac15982af1156 0x1cac3b1874f0fc2 0x29c18981870f8a)) (q (w 0xbce0a289da814f 0x20c20d82d70c4d 0x30dc36e872b0f8a 0x1d8c2ae82b086ff) (w 0x1de407389c9118a 0xc54142828f0dfa 0xca41bf82d30646 0xa1618986dd0f52))) (q (q (w 0x332a147c40f0b89 0x137c1f441898312 0x50c5e8437f894e 0x10962e585c2873f) (w 0x2de4391444784aa 0x324229dc14f02aa 0x159e52d8c5907fa 0x2a5a1bac08306e9)) (q (w 0x29ec4e3456f97aa 0x16261d788fe8b0b 0x7f427c80531505 0x40434741fd83ce) (w 0xf4419e45a781fe 0xcf40d486388b5b 0x3dc1d641a9867e 0x157462d8b748b63)))) (q (q (q (w 0x16c62d887a901ee 0x12f42758cc317a9 0x10d407b85b1096a 0x16c409788608b63) (w 0xc6c2e586128b63 0x1de421a82770b8a 0x16c407b84b5097a 0x24242ca4277886a)) (q (w 0x9dc00980050bee 0x2c07b84350976 0x10d407b800b159e 0x14fe344853e84ef) (w 0x51c0328bd508b1 0x2bc07b8861025a 0x16c662d871088b3 0x2bc07b84b5097a))) (q (q (w 0xda453045b388b2 0xda61b48a5e8b6b 0x16ca2e2cbd509d5 0x2bc00280f706d2) (w 0x16ce07b830b06d3 0x45403f8cad0175 0x2c4426829f08be 0x2c6451800b000a)) (q (w 0x2561f8822f0129 0x84c07b80b10b65 0x2c451d80188163 0x4f2058c0f70016) (w 0x2ee35d86dd18b6 0x1f4a08ac8f519be 0x1403f81af0ade 0x10c43d482770016))))) (q (q (q (q (w 0x81405888d300ca 0x20d20d7c5b3154a 0x8c4169838705ae 0x283c1f984690996) (w 0x316c2d8821d1396 0x83c65680190dba 0x4bc08a86fd035e 0x2a9409380650382)) (q (w 0x103c21887a911a6 0x16cc18980f70162 0x10ac14640b186d2 0x4c1aa84b504de) (w 0x6be4c88618822b 0x9be21880f70b69 0x9de05889e90ef1 0x8e42768be109d5))) (q (q (w 0x1f143958bd51142 0x51c37e80830d76 0xb1c16481270286 0xa7c5fe87a8853f) (w 0xa9c4ab827719d6 0x9de07b80b10ef2 0x9dc3b18459035d 0x8c41fb8834835f)) (q (w 0x228450784cb099e 0x134c16b86fd0b62 0x21840978a1f0032 0x6bc36e80b10ef2) (w 0x283a058c26f0f52 0x1ea4058820f17aa 0x3dc430812f04de 0x1712058c1af0dba)))) (q (q (q (w 0x32b40978143100a 0x22820d7c0b11086 0x13ac274833d020e 0x1f1439588050272) (w 0x1de437e80dd07a2 0x6bc05880830f6e 0x131c3db41af910a 0x6bc07186fd0162)) (q (w 0x2284083817884df 0xf445468ab90b5a 0x38c3bc86fd04de 0x140d780d91346) (w 0x2c43db87c50e56 0x65c48141af8106 0x201409984e884df 0x9de097888a8267))) (q (q (w 0x14a414fc99b05f5 0xbc437e83d101ba 0xda6165852886ab 0x106a099cc5b0265) (w 0x29b45e58a1f1762 0x222c09781450d76 0x6bc36e87c50e56 0xe1e04180b10f6e)) (q (w 0x2ee0d78cdd0175 0x2ec0438bd50451 0x38c1c3876304ee 0x6bc1aa86dc8177) (w 0x8a605887b70176 0x1bf40d783690db9 0x2ee11487630176 0xfcc19183271069)))))) (q (q (q (q (q (w 0xb5c643848b091e 0x1bf44028c4909d6 0x2c002807f11ea 0x4b405881af0dba) (w 0x4bc01f801901ea 0x1fe05d87791086 0xcf418988310441 0x21dc4fc82c502ea)) (q (w 0x19403f876304e6 0x210c0968019025e 0x2ec3bc80f5007e 0x1edc61b894280ff) (w 0x6bc03f8c5b0162 0x2ee041889280ff 0x188a000c0830001 0x20c31242298106))) (q (q (w 0xc9e04186688647 0x199a1aac0830e2d 0x20c30d43698106 0xf460418712870f) (w 0x2552215c0830d25 0x20c5d244318106 0x117e041882e88b3 0x2fda234c08311cd)) (q (w 0x20c5a5448b8106 0x133e0418664891f 0x257a2b7c0830b9d 0x20c24945ad8106) (w 0x16c604187348927 0x3402083c083020d 0x20c1bb45b38106 0x106e041841a86ef)))) (q (q (q (w 0x149a17ac08305e9 0x20c60545278106 0x20e041859a8b6b 0x1d8c00c874f0565) (w 0x1bf40988c088b37 0x6409d86bb11ea 0x4c63b182cb007e 0xeb22e7c0e7112d)) (q (w 0x244442645a78b4e 0x148c09845a78b4e 0x64117822a8263 0x2a343288c368bc3) (w 0x1442c487d88bcf 0x103c2d387b70706 0x29da2f4c47708f2 0xeac3ec83d103ce))) (q (q (w 0x1f1447f87310752 0x250c26185e5081e 0x1a3c2f483850c32 0x11dc21985e70f6e) (w 0x246c5ea41e78b4e 0x169c2f387b713fa 0x79c52481310dba 0x250c3db413188f2)) (q (w 0x4c423e85e70b4e 0x79e28282f48263 0xcfc19e824117c9 0xe16268861285eb) (w 0x1d843bb8bd90fb9 0x12d621784b48867 0xcfc0d683150b19 0x28da2c6c5a30682))))) (q (q (q (q (w 0x10417d407780ee 0xd3415d45a785f2 0x13e43cb42bb86b2 0x17a62bd85628bcf) (w 0xbfa302c85f02b1 0x1c340e0860d8eae 0x5641a6852d044a 0x107c0f7461b82ba)) (q (w 0xd3c0ae861b0c47 0x221408b461b82b2 0x1d545bf8622822f 0xd3c1a6815d0c36) (w 0x14640f4461b82b2 0x186c3028b7f03de 0x5641a7834d02ba 0x1ab42428ada83df))) (q (q (w 0x4bc0a181450d8a 0x14645c687308a33 0xd44511871b082a 0x1cc228ccb45069e) (w 0x131e38d8697098e 0x146426380e7022d 0x288c5a2871b082a 0x1a6c0b6834f06a2)) (q (w 0x21140ef8207040a 0x301208bc15903de 0x328434742078b4a 0x15b400c81c1040e) (w 0x7ac2968175069e 0x5640ae834d16fe 0x6d42564117822e 0x674602852d03ae)))) (q (q (q (w 0x9c42ca41b5869a 0x682103c351036a 0x6740b68213007e 0xd340ae8207036a) (w 0x45e08b81ef02b2 0x13c421f83e70ac9 0x1c240e0869b02de 0x5be00c81170cfa)) (q (w 0x27340dac6170f39 0xd44511871b0986 0xd3c0ae856d0af2 0x5fc6508018840f) (w 0x5bc103868f0032 0x45c33e81c10e12 0x5740ac834f0c46 0x8dc28a85ae82df))) (q (q (w 0x1643ce86170d1e 0x5741a7862302de 0x5be0ac81170032 0x211438481c1087d) (w 0x5740ac834f0c46 0x6408b867d02de 0xfc42d58794840f 0x2c3c20889830a5e)) (q (w 0x17e425044c7875e 0x20b448d84750b82 0xd741ac815d098e 0xd3c1a88a230e36) (w 0x82410380650486 0x6434d81eb0406 0xd3c31188450e12 0x19f40b7815d02b2))))))) (q (q (q (q (q (q (w 0xc140964203822e 0x130c30785cb0b8e 0x288c38d843f00ca 0x704101856d0af2) (w 0x188c422870906a2 0x5bc0ae8159069e 0x5be00c81170cfa 0xd440ae82a70f2d)) (q (w 0x7fc0d4420382b2 0x130c18d898f12c2 0x1c3433b81c10406 0x29142d541a98e36) (w 0x1e54356824d146e 0x260c2bc83f107fa 0x20b41d785630822 0x211468e803f0d36))) (q (q (w 0x45c33e81c10352 0x5bc0ac871b00ca 0xdfc1f289fc8353 0x20b41b989ff082a) (w 0x1834384420390de 0x1e440f1870d0406 0x19f40e081a90caa 0x5bc38d8065022e)) (q (w 0x4bc4cb41a982b2 0x149c19f41a98352 0x343c34b42038656 0x70445c80d901d2) (w 0xd3c1a88a230e1a 0x6a60ac81a9040f 0xfba103c20702b1 0xfc416420986e6)))) (q (q (q (w 0x45c33e83af0412 0x56468e869b0352 0xdfe103871b02de 0x76c5ed845b0ef5) (w 0xff43c886ad15ce 0x2e41048a97075e 0xd740ae82a7168a 0x5bc103871b0352)) (q (w 0x1e5c08b867d02b2 0x5641bf835102ba 0x130c4d7896082df 0x1c340b786550f22) (w 0xd3c0ae81c106fe 0x81c38d81170cfa 0x7945f4411782b2 0x1ec53f8a7082df))) (q (q (w 0xab40b783bb01f6 0x5be30089f080f7 0x45a0d4cb410ec5 0xe4448f437f8026) (w 0xd04051828908eb 0x145c2db44c7867e 0x124e1c684928a2f 0x131a148c29114d1)) (q (w 0x8062d185a10402 0x16dc1c385090c3d 0x54412e81c30392 0x70c0e484688a33) (w 0x277a234c2fb05fa 0x103c2ca452789f2 0x138627085f28ac7 0x57a2d0c37b0519))))) (q (q (q (q (w 0x158c25445a588b2 0x56c2f1456382ba 0x127452445af82ba 0x2fbc39886b08b83) (w 0x2a6c595833b046a 0x17c08f8313040a 0x1c2df82c50196 0x251c05a82c30582)) (q (w 0xadc0168027025e 0x205c4e0840f182a 0x9e01785c10c32 0x8cc19b84690d51) (w 0x207c3ba405f846a 0x14bc295805f17ba 0x20460082cd0bea 0x5c466f8651004e))) (q (q (w 0x270460a8d1308fa 0x49c06c8479056e 0x2a9c00c8017000a 0xb403a8065025e) (w 0x11ea013c5c1005e 0x1ada02fc479119a 0x9c09540758282 0x114c0764027825e)) (q (w 0x6dc24d4027804e 0x143a05ac22b045a 0x57434b808112de 0x3ec074868b0376) (w 0x2184013895701b2 0x230c45b40cb825e 0x87a0b8c0d9023f 0x12b402e83ed012a)))) (q (q (q (w 0x5d40c880cf06da 0x2afc59888e508f6 0x4bc0b8808104d6 0x19465980191282) (w 0x2b423b80130556 0x1d2460a80cb0206 0xfbc1d7805680bb 0x119c476847b06da)) (q (w 0x40c056806500ba 0x4bc09580cb142e 0x3054525812f024e 0x248447b4057825e) (w 0x328c34d84950032 0x222c06c8833027e 0x9c09781270256 0x17602b80870102))) (q (q (w 0x109c0ae81170aed 0xefc013849708ee 0x32c02e874906ca 0x2ca02ec0571076) (w 0x13842b1409581c6 0x1a6a059c699144e 0xc6c17e80510396 0x2cc24e84790706)) (q (w 0x10946598019004e 0x57438d835f010e 0x5840b1815b02ca 0x4bc02d809506b6) (w 0x22da059c0271076 0x32c05980cf8636 0x25438680870102 0x9c41d812f00b6)))))) (q (q (q (q (q (w 0x1a6a02dc12f1352 0x15c412e831b1632 0x222c0ae81170e1a 0x16c5d4803507ba) (w 0x4bc3a48cb30032 0x20ec0438081004e 0x329202dc0570196 0x256097870d012a)) (q (w 0x2ce42c88cf0519 0x1cc453a83c90949 0xc6c4b088ff103e 0x5fc15782570986) (w 0x103c06b867d058a 0xa34155837b073a 0x6442c83630166 0x1c6c0a687491966))) (q (q (w 0x32c013812f04ee 0x40e41d80870102 0x25417980890a19 0x4bc081870d194a) (w 0x15c02e883b004e 0x32c02d84d700b6 0x9dc4ce405b80ba 0x16c0978c73004e)) (q (w 0x2e8400c405780ae 0x176126801880b7 0x9c0978537024d 0x185c34c402780ae) (w 0x8dc347805797b2 0x265c33e802717ba 0x4aa044c88b0e1a 0xe241f64095828a)))) (q (q (q (w 0x8dc1fd80a30b1a 0x9c02b40cb9822 0x194065868f1116 0x640448513012a) (w 0x5343868709004e 0x5144dd888b1076 0x23d40a28745010e 0x394071869a80af)) (q (w 0xbe2044cacb024e 0x187c59b81c30552 0xb1c19a85ad03f2 0x1bea04ac3390592) (w 0x2d1c59581390112 0x11f40514089825e 0x10c2b240cb89b6 0x91c00c40418082))) (q (q (w 0x38e0eb80188087 0x2872081c8f90031 0x43400c417183f2 0x6de18d8c86821b) (w 0xad40ebc2550b39 0x1d7a102c17f179e 0xcfa115c75913fe 0x3400c4247862e)) (q (w 0xd2c197843a801b 0xae0158018849b 0x1f52135c3751849 0x19cc1aa42778636) (w 0x69c26483f70306 0x32220d3c4e909da 0x62115c22b0182 0xccc2e442b79466))))) (q (q (q (q (w 0xd5605187d28697 0x27a21adc1a911c1 0x2be41bac98f0696 0x5440a7822086f7) (w 0xe2605a8a688707 0xe021cec31b0899 0xdcc20143c986be 0x13b403a8b1b129e)) (q (w 0xb9c53443ef97aa 0x10964bb80748807 0x1a0a011c63f0045 0x87a213c4f70646) (w 0x1f32226c22119b2 0xa441c444539802 0xf942554389832e 0xb6c29443e589d6))) (q (q (w 0x11ee1628c5c85b7 0xe0221ec3290879 0x2dfc27280510772 0x1d9a24bc4f9032e) (w 0x2b2447e40cf819e 0x325c4a1449b8efa 0x9042048812894b 0x1df456489b28813)) (q (w 0xfec26385a289af 0xe261c48018898f 0x138628285070b3d 0xfce1f984cd09d5) (w 0x189c286c56f0b65 0x1982169c3f305a6 0x1bac461852989a2 0x15be11486488ac7)))) (q (q (q (w 0x10f22b8c8ab0ef9 0x126c19e848d064a 0x1df42e68ac90e16 0x21ca21ec7510ae2) (w 0x8fc011457187f6 0x131a2c6c317062a 0x125c00c4247848e 0x10a447685e6892f)) (q (w 0x126a214c4f90c86 0x2dfc00c459d992e 0x17066608bc28b3f 0x24d22e3c5b10b65) (w 0x7ea2e4c5050a0e 0x12242d9458d8b1a 0x17e61f98a9f06d2 0x10aa300cba70e85))) (q (q (w 0x13ac4b08613079a 0xc7c31343cd8636 0x191c2fa431f8856 0x53c650872a8857) (w 0x33ac16681be8c0b 0x3c4056844e8c1b 0x30442c6460f94be 0x1d7c12e88ab059a)) (q (w 0x16363e987bd0e46 0x250c244848d099d 0x1582244c4c313fa 0xf920e3c1c703fe) (w 0x9b405a41ff898a 0x640ca8ab10582 0x17e400b8322816b 0x141c308401780b2))))))))) (q (q (q (q (q (q (q (q (w 0x8fc1a0426d8a12 0x12364fe876e87cb 0x19021f2c2c907c9 0x26fc08c89e90a5e) (w 0x33f424641198636 0x66c58288ba891b 0x31fc1dd8617127e 0x13e44b986e50fb6)) (q (w 0x141e3e08374899f 0x1c9a100c201067d 0x15860a881550c6a 0x1846276894307b1) (w 0x11dc23c84230b41 0x1352155c2ab0b43 0xd4c15d449f893e 0x10a4411828c8577))) (q (q (w 0x140c28d44d589f2 0x10041e8461b8a0a 0x5560aa84268c47 0x23fa213c5cd0911) (w 0x12943b74489882a 0xdcc2e483c6894b 0x120423f83fb125e 0x2c4553868e878f)) (q (w 0x18965c789168163 0x235a314caa70d31 0x18d600580fb0776 0x17045de84830c21) (w 0x32c1e3801e8c73 0x18a613c86288c7f 0x554062820508dd 0xdcc5e78d1f172a)))) (q (q (q (w 0x4aa0aac55502fe 0x319c3474205950e 0x11be5ea83fb1596 0x33f41ec80730df9) (w 0x1ce57a84eb125e 0x1592320cb8f1239 0xf8c1b9868109ea 0x120c66081a708b2)) (q (w 0x69a1f1ca9f0e96 0x45c68d41a79286 0x15960098009001e 0x16ea225c4d10895) (w 0x2e3c4a2464589e6 0x2e3c09e46498dd6 0x4f2326c6cb0d52 0x4f6360869f15ae))) (q (q (w 0x1aa437583fd10f1 0x4f42688c408ca7 0x29e428b85f0827b 0x24fa268c25d0b9a) (w 0x218400c83b3154e 0x1df41ca87ba8767 0x145e2bc8574872b 0x622bac15d1315)) (q (w 0x76c00c41e583ca 0x78e0f1801883b7 0x620cac1950031 0x1f400c41998332) (w 0x89e113801880fb 0x7a2125c24b0031 0x84c0f541e98426 0x8b6116801883d7))))) (q (q (q (q (w 0x620f0c1e10031 0x1e400c4197832e 0x896112801880f3 0x620c6c18d0031) (w 0x237400c42498492 0x105e10984168cab 0x277a32dc21312a5 0x84c43646658426)) (q (w 0x19a643180188ccf 0x107a27dc4fb0031 0x84c36f441f8426 0x19d653580188ce7) (w 0x672340c6f50031 0x84c37f419d8426 0x1a3655380188d13 0x62349c9b50031))) (q (q (w 0x1fec00c40938126 0x1a5e55880188d2b 0x62352cae70031 0x2cf400c46ab962a) (w 0x1ad643280188d5b 0x62360cb770031 0x84c59c426384c6 0x15662ac80188d8b)) (q (w 0x1fba122c2450031 0x84c40446cd8426 0x1b5e10988e48da3 0x6236fcccf0031) (w 0x209400c46e590aa 0x1bd649d80188ddb 0x6237bc8570031 0x14f400c443b8876)))) (q (q (q (w 0x1bfe10989488a7b 0x62384c21310e1 0x28ac00c418b8316 0xa9615280188e23) (w 0x67a2abc5570031 0x84c42d419f8426 0x1c5e51780188e27 0x621e7c3cf0031)) (q (w 0x117400c471d972e 0x7660ec801888bb 0x6224cc4990031 0x15f400c4721907a) (w 0x1c9665980188afb 0x62394ccc70031 0x2b4c00c44b38966 0x1ce610988bc8e6b))) (q (q (w 0x6225cc4b90031 0x290400c473b95ee 0x6160c280188e87 0x623a2ca370031) (w 0x2ccc00c474791de 0x1d5e52a80188ea7 0x621dcc3b90031 0xde400c43db87b6)) (q (w 0x83e107801886f3 0x304a2e8c5d10031 0xed400c475d8426 0x1d7e4938018876b) (w 0x620b5c16b0031 0x260400c42a18542 0x103620680188ec3 0x62087c10f0031)))))) (q (q (q (q (q (w 0x8400c427984f2 0xe8e1d180188043 0x6201fc03f0031 0xa5400c464f8c9e) (w 0x1da66518018852b 0x62042c0850031 0xd0c00c410b8216 0x93612680188687)) (q (w 0x62269c21309a5 0xd1400c426f84de 0x166e109859a868b 0x62201c4030031) (w 0x1dc00c407b80f6 0xa46148801880ef 0x62109c2130a4d 0x18a400c41898312))) (q (q (w 0x2c605880188a4f 0xdfa00cc2110031 0x7a108c009001e 0x2e34255437f804e) (w 0x1de44cb8c9c8957 0x1a3409b46298eea 0x1d4c3864773825e 0xb42386c68d07c2)) (q (w 0x319c67d42d1890a 0x308c27c477b90c2 0xf241df477f89de 0xbe20cec41f033a) (w 0xa3c23543bf8a32 0x236c06082550b96 0x1b6c00f848712b2 0x1dd44bd8778851f)))) (q (q (q (w 0xd040ba85e08793 0x1e435f446b94f2 0x121e1a0846b0482 0x30442f0c7250d51) (w 0x31541bf8409171e 0x1df43bc87750792 0x1cd21e4c2a71592 0x1c941f74409932a)) (q (w 0xfbe3468c7110c2 0x222c33ac7690ce9 0x1254392868d182a 0xf223c1c12f027e) (w 0xfba3c3c2cd13d2 0x31411443ef84f2 0x166c0af8b951a3e 0x8cc39587d30e9e))) (q (q (w 0x207c2eb8a750462 0x17cc60083ef0636 0xa9c09f8483092a 0x1e1c166837f025e) (w 0x51c3bd42298792 0x34dc17a8bbd0793 0xc6c3f0879d054e 0x29d45ca809485eb)) (q (w 0x194179852702fe 0x344c09c8701193a 0x349417a812f06fe 0x1f343f087d70636) (w 0xa9c114877d0e66 0x17d402b8c968453 0xa0c11e85390d52 0x22ac19e88c30bf2))))) (q (q (q (q (w 0xb3438587710eea 0xbce02b86b6847b 0x10fa11ecbd90479 0x36417b812500ca) (w 0x84402d83a6824b 0xbd613c82118f06 0x188419482310675 0x175c40c82b30136)) (q (w 0x17d447e85f30a72 0x1c2c3b8877502fe 0x49423442f7859a 0x206415980c5024b) (w 0xb3419d823302fe 0x198c5188182874f 0x191c510838b071e 0x175c11883a70e46))) (q (q (w 0x17cc19d85050baa 0xb3424185f511fa 0x164c17b83a78636 0xbd41bf8483025e) (w 0x8f61538229047a 0x102217bc88b1829 0x1af429388290286 0x9e400f879d09b6)) (q (w 0x1f342aa847d06ea 0x8a417a89e9113a 0xfbe11e82a70efa 0x13a411c84070b49) (w 0xfbc203c98f09da 0xb2416387250d7e 0x1f3439989e9113a 0x8a411e82f50efa)))) (q (q (q (w 0x50c29343ef854e 0x12f45de8c3d0d8e 0x15541538375079a 0xf3623f84810f9a) (w 0x1eec35f807919fd 0x25144a184070e02 0xf34203c7cd0e66 0x27a444e82c9058e)) (q (w 0x8a415382f507de 0xfb217ac23d0efa 0x2244012851d15fe 0xad42d38099042e) (w 0x13dc12e88b71262 0x18ec31986850a86 0xb241638b370462 0x1f34399833d131e))) (q (q (w 0x8cc09240258636 0xacc19d82af018a 0xdfc5ca8095024b 0xbd45c98025025e) (w 0x1ccc3e687d70636 0x8a42c9823d0efa 0xaba012c555054e 0x1a343474217888e)) (q (w 0x8f609783b28453 0xacc06087250d95 0x90423186a902ea 0x91a17ac341045e) (w 0xf407943cd8696 0x1c2c3ba8bdd0ffa 0x142428185b681e7 0x75404d856e87db))))))) (q (q (q (q (q (q (w 0xf400e815103ea 0x1ff453c82af0566 0x8dc53a817f17ba 0x90403c86a8803b) (w 0x3ca01ec34105ea 0x8dc47583e5058e 0x3ce3b8877900c2 0x9040eac0570d51)) (q (w 0xf41a086eb003e 0x50c37542f5920a 0x1b2c2468a090766 0x1dac3bc82f50596) (w 0xdd61f683748767 0xecc1f2c25d0aaa 0x112c26180e087df 0x18ac2c3809912c2))) (q (q (w 0x22dc1188233058e 0x2cdc15a83f31a3e 0x1d3c18d898f13d2 0xfb457c872b0fa6) (w 0xa9c1f780f304ba 0x20cc1a243ef8aaa 0x25040a0868d0d52 0x3643b04447825e)) (q (w 0xc6c4d488b68897 0xfbc234c12f088e 0x278429984308a07 0xb1c67e8b0f1256) (w 0x1dd43bc801d0592 0xfbc1bf85550e16 0x1064322401d8a06 0x189c30f83870d06)))) (q (q (q (w 0xc6c4a588b68a07 0xe1a00ec3ef003a 0xad45ca80c50b4e 0x18fc05143ef966e) (w 0x128c2aa87750ef2 0x1adc1e486d88a0b 0x165c34184f70a36 0x155412081bd0cde)) (q (w 0x80a293c31b04da 0x50c39a802901b2 0x1fc05886dd0d1e 0x7cc0a982a90a4e) (w 0x27a413682c9058e 0x141418d81b7131e 0x7442f85e50aaa 0x2c601282a704f2))) (q (q (w 0xf840a1868d127d 0x146c4fe87b28a0b 0x16642cb868309ee 0x9b44c781bd0cde) (w 0x141420444f78636 0x13dc03f86dd0d1e 0xb1c0f981530552 0x263c4f4826d0592)) (q (w 0x2c4246831b036e 0x9442f85e50aaa 0x2c61538279003a 0x1b740aa88d5003d) (w 0x7457c81b70fa6 0x155401280b101e6 0x13de2c389608813 0x8cc16383f30986))))) (q (q (q (q (w 0x27a439587b70462 0x3cc2048af9131e 0x1252058c5550162 0x4e409f80290a0a) (w 0xa9c42f827901e7 0x18a2204c0b1003a 0x1416058837f025e 0x2c41bf840902aa)) (q (w 0xe44236401d803a 0x254218836f0186 0x168c2c082c9058e 0xfec4958a7513c2) (w 0x7439187d3046e 0x1794282831b04da 0x102401280b106fe 0x337c3928652803b))) (q (q (w 0x1a34445867c812b 0x185c00e40b18286 0x4316401d804a 0x169c06180c501c2) (w 0x7a000c2b105f6 0x2f3c3ba4025818a 0x189440885e082ab 0x33f43bc877d09ae)) (q (w 0xa940b7846286df 0x15d44ec819900fa 0x15d203dc0c900f6 0x5be0a1816b1116) (w 0x1fac2438241187d 0x27640b7883f0602 0x15c15384ed08fa 0xa20b7c05717aa)))) (q (q (q (w 0x13ac4028ae9026a 0x20fc235413597aa 0x5bc09a80790e4a 0x74153836f00f6) (w 0x1f841e6848680f7 0x144c2aa874b0e66 0xa9c1b7825d07da 0x5be5ea8135803a)) (q (w 0x4d426f82cd19d9 0x5bc03c85c108d6 0x4d600f82a706de 0x7409a82bb00f5) (w 0x6940a7802280f7 0xd0453c8317062a 0x8e12e83ed067a 0x19d2060c0c10dc1))) (q (q (w 0x1a3432a8725122a 0x206424a817512ae 0x9741bf812f12b2 0x1e42258556826b) (w 0x111c09781351a26 0x1c3203dc56500f6 0x2e3c2f941358286 0xa9c564877d026a)) (q (w 0x230c1c286ea82df 0x5be3be85cd02de 0x29409341a587ca 0x842152c1430d1a) (w 0x1d2215dc12f0ea6 0xaec180cc150e4a 0x1de203dc07b034a 0x69603d877d1822)))))) (q (q (q (q (q (w 0x154a15dcaf90fc1 0xaec03d82a71822 0x23f20d2c07b034a 0xb340d28027192e) (w 0xcdc10c85ac86df 0x255c06c82fb05fe 0x30c53c83ed029e 0x53e12e837f0562)) (q (w 0xb340d2807b06de 0xc6c298881e8433 0x53c19a82a2866f 0x69410c877d04ba) (w 0xa9c21e41a580f6 0x8662c9801d0a26 0x197415542a397b2 0x1462155c05712e2))) (q (q (w 0x26415584f3004a 0x85431382b50d06 0x8c411982c70382 0x27a449886bf1a4a) (w 0x33c545831b131e 0x9741f682a30e66 0x144c2aa82a70432 0x960d2807b003a)) (q (w 0x167204cc0e907a5 0x5f415a40cf804e 0xb340a741a5818a 0x8660e18502842b) (w 0x24c416482c70b4e 0x854399814f0636 0xdfc2aa81a507da 0x1ec15380cf04ba)))) (q (q (q (w 0x159400e80250a26 0x8c418a842a804b 0x22ac19e872b192a 0x17d203dc2cd1006) (w 0x1ec64a874b071e 0x1ee166801f1006 0x2af40968225068d 0x20a402888ed08aa)) (q (w 0x1bd430c84f90772 0x1ec03040cf89f2 0x33c0288513059a 0x7401282a710be) (w 0x18415d877c80c3 0x94153885f019e 0x9ec2884061803a 0x151c21a866502d2))) (q (q (w 0x13e421484d5060e 0x129203dc85f019e 0x144166833d0636 0x74012806100f6) (w 0x11fc2474215854e 0x27f44c7833d0902 0x1ccc3e6831b1286 0x8543dd8bbd0efa)) (q (w 0x14400f806100f6 0x74012885f019e 0x85c2f94061854e 0x5d429788ba842b) (w 0x85627c82150bea 0x18c45d81b30cc9 0x6c4256406389f2 0xa9c06b829b110e))))) (q (q (q (q (w 0x6c404580d68363 0x4bc27c813f092a 0x9c24f82a700c6 0x9442f80cf00c2) (w 0x852031c2a7003a 0x184166837f0906 0x272045c01d004a 0x15e42e58b2106ca)) (q (w 0x2ef418d8961179a 0x1ec045877d0f76 0x9427c82a700c6 0x960308027003a) (w 0x1594030c3210b41 0x1ee12e837480c7 0x8041f9866f0b61 0x1dc43bc891719fa))) (q (q (w 0x25b408a408b8e16 0x1d0c1f4893f06da 0x230c1a2825317aa 0x97417f82f901b2) (w 0x15942f285130116 0x14f41e082810382 0x7c00e8617167e 0xea42b2823d004a)) (q (w 0x1b1457d80630ada 0x7401286170b22 0x199c0c581ee80c7 0x2a044d88a35114e) (w 0x208c1db83d50ffe 0x220a031c01d00c6 0x97417f85bb01b2 0x33f411b8200813b)))) (q (q (q (w 0x9206bc70b0ef2 0x18600e856500c2 0x13bc0e0856b0139 0x22c163803c813b) (w 0x179400e85130ef2 0x155411e807b004a 0x194209403d8aca 0x8dc54e83c90402)) (q (w 0x1c2c3bc899f19fa 0x8cc28c407b8aca 0x6942e9898f1262 0x9742dd84190b6e) (w 0xb1c16483be8117 0x22c12e814f066a 0x9740d285bb0832 0x7a42b983a900f6))) (q (q (w 0x1794289803d0c6a 0x74012806309de 0x1644030803d803e 0x1baa030c0250c2e) (w 0x2743bc8a090132 0x18c2b9803d004e 0xf603083b706be 0x16ec12e83a30375)) (q (w 0x15a420784b7003a 0x13bc01e89e707ba 0x1ee03083b700c6 0x103c2dd892b0351) (w 0x1ec01e857913ce 0x18403184ef054e 0x1dba01ec0250c2e 0xf9424640618912)))))))) (q (q (q (q (q (q (w 0x3ca03dc03d00c7 0x1dfc58d8a171076 0xdfc405801d1642 0x1ec2238591007a) (w 0xd1406c82fa80f7 0x22e50b831b1636 0x22c3bf83611261 0x18c223825d06fe)) (q (w 0x1ee01e801d00f6 0x9741f6837b0f6d 0x169c0a88218813b 0xcd416382c905f2) (w 0xdfc0d283ed066e 0xb1c27b40f384ba 0x130c39581c30466 0x1304498898f066e))) (q (q (w 0x123412e809d15f2 0x5dc2a0409d8aaa 0xc9c3258687011a 0xeac2c184810b62) (w 0x24ac4f084e70b46 0x33f403082370986 0x1e8407987790ede 0x1ec04e802706fe)) (q (w 0x179400e85130aaa 0x9430b803d004a 0x3a41a286a8807b 0x80437582370482) (w 0x1c2c3bc8cfd1412 0x19c4205836880f7 0x1ce41e486dc811b 0xc6c1f28af9036e)))) (q (q (q (w 0x144c2f2807b0aca 0x18a03dc01d004a 0x9430b807b013a 0x5041e486a880c7) (w 0x140a03dc565194a 0x169c1f682f902a2 0xcd416382c9034a 0xdfc2aa823d066e)) (q (w 0x7c4289807b04ba 0x742b28063007a 0x145a03dc0250c2e 0x105430a84a70efe) (w 0xdfc045831b0986 0x740ed844704ba 0x22e03d8063007a 0x13bc06f825f0b75))) (q (q (w 0x14bc2d886650c62 0x168c1d583b1159a 0x4e4261841509ce 0x1dbc67e8061046e) (w 0x22c07987a10ef2 0x742898555054e 0xdfc013803d02ce 0x9430b807b00c6)) (q (w 0x18621685da807b 0x24fc12a84350b29 0xb1c164874303e6 0x263c13689e9045e) (w 0x13e437a85550636 0x15e40ed85ec80c7 0x1fc03081bd08b6 0x7cc49f815300a2))))) (q (q (q (q (w 0x8bc16382c90e86 0xc6c4c7826d13d2 0x15642f2855500c6 0x217c1d984f90dea) (w 0xf4153801d004a 0xb1c31385c680c3 0x9b439582310466 0xc6c57c898f13d2)) (q (w 0x14400f80d707e6 0xf42f2851300c2 0x1b12030c01d004a 0x23b409340638b22) (w 0x13e437a82050cea 0xf4153801d10be 0x2a0203dc061025e 0x18a045c3bb01f6))) (q (q (w 0xa342a5821302ce 0x10a4045841f076e 0x3392031c85f09f2 0x10dc13d836502da) (w 0x22e27c85e70fbe 0x22c002800b0339 0x9c03d806309f2 0xa9c00e802500c2)) (q (w 0x760128617007a 0x70403c8a670b51 0x1de45d183030d52 0x9600e87750eee) (w 0x2f5201ec58d0fad 0x3a408f406180ae 0x13440df406381b2 0xa9c3fc860d007a)))) (q (q (q (w 0x24ba01ec25d003a 0x13c42dd840f164e 0x8ec23a407b84ba 0xd5412382c70bbe) (w 0x141c2b0807b0046 0xe344d2407b8bca 0x20d425783870b66 0x187c31384450142)) (q (w 0x73c45b82c70592 0x71c1f985bb0b6e 0x263c278831b13d2 0xf403d872b0fa6) (w 0x974031850707da 0xd1201ec025003a 0x2fbc45b8af501b2 0x141c5d1831b1a6e))) (q (q (w 0x18e012801d007a 0x1edc039806113f9 0x141c153806306b6 0x96012801d007a) (w 0x4bc43087690255 0x1e45ea84d8807b 0xf4013896300ca 0x22da012c01d004a)) (q (w 0x97400e81fb05b2 0x242c1f3844c807b 0x1ddc3bc817f114a 0x9400e87751a56) (w 0x7457c87d880c3 0x24c2031c061004a 0x1ee12e80738396 0xc6c0bf83ef06fd)))))) (q (q (q (q (q (w 0x1c9c3e88063066e 0x18412e83ed00f6 0x2b8a012c01d004a 0xa94380406186da) (w 0xb3401e889d0632 0x11e2031c5130046 0x91c23e834b00c2 0x18616683fb0146)) (q (w 0x1e409782f70ed1 0x155c0dd848c8117 0x1aa436581471596 0x1ddc17a8ba30596) (w 0x38204ec779003a 0x18bc04b8a0900c2 0x364113815f0542 0x169c117823b0382))) (q (q (w 0xc6c4c78931116e 0xb1c12e83ed0ac2 0x99a011c0230592 0x24c469d822f0382) (w 0x8c03f868f131e 0x13fc289825d0316 0x19423282b48047 0x704113826702ea)) (q (w 0x9744c78931045e 0x99c69d868e80c3 0x24c411781c10e86 0x7c030807f131e) (w 0x7401284ff0046 0x8e234809d04ba 0x1c7a030c1510c09 0xb1c04bc57b0652)))) (q (q (q (w 0x8dc40188eb1822 0x144c38587770ef2 0x9600e8023004a 0x2863ec82371a09) (w 0x9741f6837b0fb1 0x8c012825d00e6 0x8dc2d44025803a 0x35e3bc801d0046)) (q (w 0x7401280730111 0x8e06b825d0046 0x13a2012c4490bb1 0x100416485b507a2) (w 0x231c40188eb080a 0x8c2bd8c11046e 0x743bb87710e16 0x1ce223809d0ef2))) (q (q (w 0x1cc11b801d0b51 0x156c1f540738ef2 0x2f8c4c9806b07fe 0x1fc3a98228813b) (w 0x4bc045812a81af 0x6041b8851c81bf 0x20c49c85970fa2 0x6f41ce84c902e6)) (q (w 0x263c2b08d370476 0xb24163831b04da 0xaa458040e193d2 0x169c2cb86830fa2) (w 0x3840de866f073a 0xc6c136898f0ac2 0x27f2070c9e9058e 0x143c39287b717aa))))) (q (q (q (w 0x120423f831e81e7 0xdcc0d381158b62 0x1b741f980f3003e 0x38439587d30fb2) (w 0x27a413682c70592 0xa9c351831b036e 0x179400e80730046 0x23427640e18c32)) (q (w 0x132426184cd0b32 0x34dc0de866f073a 0x9b44c785e50ac2 0x27f43db408d8636) (w 0x2463928bd50122 0x2f540a4846f0c21 0x4544a284ed0dfa 0xfcc03f8091003e))) (q (q (w 0x23439587d90dba 0xcf416382c904da 0x7401182a7036e 0xc6c07086190bca) (w 0x96c0fc408d80e6 0x27a421f8931166e 0x1f143e98c330e9e 0x1cc153806115f2)) (w 0x91a048c01d011a 0x18642f280730ac2 0x8dc0488513003a 0x91811a)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1825632284031550256575039469273116),(3,98967590600839),(6,1058448727105191982),(8,98967590600851),(10,657604719695413264),(11,569507730892084740232633794570),(12,837770145065492526),(13,1115158413742489773173568690765327174625009678),(14,15772106807),(15,1753174),(16,8892371074009248358446),(17,131953878523959),(18,13724918087124272226356),(19,1761313),(20,1277980),(21,8855495628299160141870),(25,14295900304),(26,121510666362994),(27,8634062626975120572554),(29,109962371203209),(30,74960263522849375241297952),(31,14429937710),(32,58830448975883),(33,132503030833198),(34,842273745229897842),(36,8855495625549374685325),(40,129208120172658),(43,14429692049),(44,126456119214201),(45,132502560841774),(46,132503030603822),(47,981902929555505267),(48,16106512419),(49,614088081814338103001190088736),(57,131953878057015),(58,126453501706273),(59,1085458779393286190),(60,9731956782),(61,517972784979566639),(62,9597673518),(63,16107331696),(64,1490998),(65,2028389531003566467373077434023942),(66,8633913992795328397358),(67,118209782194321),(68,15704342561),(69,9596944417),(70,1080966168841666592),(72,1080966172734054432),(73,8670987648018592907310),(74,8080511657932006735904),(75,2434168959229608032049081369362466),(76,120410080870557),(78,62129588002833),(79,981863888972939280),(80,74962256307204764893306912),(81,7584022560),(82,1116979029653635192),(83,9150666050926557913120),(88,8486209423169792294958),(89,118211728785612),(90,824236806195003438),(92,968354193495605302),(93,264949393471234821048244518918),(96,9150269673679834505239),(100,127008291610771),(101,986406523545460768),(103,9150643533478982729774),(104,824237350111797280),(105,136903627808882),(107,1080951882036150318),(111,376865),(113,102815948431406),(117,9597222982),(118,10201727009),(120,1117019163707261062),(129,8892172917275247042606),(131,136128234695661931065241579828655627149338),(132,648596970684858415),(133,71032730817071915744944174),(134,1121523314097201198),(135,58639839069339031471800366),(136,9150566947543755718738),(138,163354479791455840014004064435528811216930),(139,94018043199622),(140,75263601773416095785902112),(141,1035946125889568951),(144,968376736571383963),(145,87971266175111),(146,26586649251501797787657512950042058790),(152,1080982120619196528),(153,8855419057757565943920),(154,837755852621824046),(155,5756041755717075517473),(157,30789479899153),(158,1116978479696576544),(166,80273610948643),(167,4243016880121228681249),(170,69520097258037193629687855),(171,873790146729820294),(172,873792345753075846),(173,873796743799586950),(174,124804368777350),(176,873791246241448070),(177,873793445264703622),(178,873797843311214726),(181,86321931575342),(183,9150422793316439875630),(184,30225064172451617707278351),(188,6107562013),(189,544992186337779753),(193,102158438020457321854566470),(194,8523413693229624614958),(195,9150666024533648334880),(196,136901479964718),(198,127004935774254),(199,9187320822454533054599),(202,100616522227758),(203,127005875298350),(204,127004801294382),(207,1035937326977835055),(208,8523359635189950996526),(211,4206308057152865484832),(215,131951664193648),(218,16174833784),(220,71032915280008501645238386),(222,2434171436923296868801944423374882),(232,1116992770998689846),(233,1117016964952383602),(234,968376185002606608),(235,6644457523),(236,132502762119214),(240,102815813951534),(241,129205167022126),(242,129204093018158),(243,4132543599405718667321),(245,1053936882281431087),(246,8486322008206633984042),(251,544997684567400495),(252,1751926095852224527),(253,66524480462880),(254,8855495628299160346738),(255,409845160223129615),(256,36271944012010679278256160),(257,450378656582443034),(258,127008760922247),(259,986382336437338246),(260,56630687907854),(262,129206173704365),(263,10335952942),(264,132500412547105),(265,71032952232041246001872943),(273,69822624257215579949187187),(274,94019452526638),(275,96768433111086),(277,69521278227975674916429849),(278,93469629595694),(289,5387097863744825712655),(290,842268247806033966),(292,97318121644078),(293,132503030800430),(294,68613440102104832433602606),(295,614089292400828640247793467506),(296,9187523502030688821363),(300,74961444416261848979669079),(305,828762948562378798),(306,2312442299146564760276648040136722),(307,96768432914478),(309,136128068521894910881833218537491131351046),(310,827452),(311,1040432129102463022),(312,102816485367922),(314,102816619585650),(315,1040432126820311072),(316,1058472368484212782),(318,819754100241612915),(319,837768498751094899),(321,123617129618051872816644128),(322,72543445067950020289339439),(325,118211593773088),(326,116561924391106),(327,579420621525262547955529220151),(328,127005875413038),(329,12685074613),(330,10537230382),(331,75264192533156596718952563),(332,102816619380850),(334,14698127393),(335,824191721117523994),(336,968365739441537070),(342,129207382007947),(347,1085462629361762350),(351,100617259786279),(360,9150566908506461888537),(361,30225248617370508375359513),(363,25841274978329),(365,66524413141017),(367,8338910223695779127410),(372,1121498023584948377),(373,131953543487632),(374,8080516162085081407586),(377,1035946122332127248),(384,10469359649),(398,66528171483165),(400,1121515618656944322),(401,1841990940500246534),(411,517946396499173423),(417,1085494515131858990),(418,86321998733358),(419,71032915316054891789631602),(420,8634062631376791371932),(427,824185123242246158),(433,968386083359834265),(435,98968060395688),(437,842273747646120104),(443,284758551601791844287768707086),(444,1116995521522630702),(446,842266599142613106),(447,704545),(448,117661167575174),(449,3154403342),(452,127005875093550),(457,58829979648014),(458,9150566947541339758621),(459,10335953031),(460,1117010919316668568),(461,131957033328807),(463,9150310224222248165408),(464,127007620407462),(465,127005002620974),(466,1058472370967634059),(467,569500779568676028449278058543),(470,120410952908914),(474,100616522113070),(478,58829979230234),(480,98967590625448),(482,58830449418317),(483,34156065577777146226204704),(485,1058472919313989746),(487,1058448728715903022),(491,1080943082922696719),(492,131956025802833),(493,74961887160647514367918126),(495,94017841135663),(496,10537345171),(497,299615947840974684677510348832),(505,630816),(506,873792346491412614),(508,50032745603101),(513,1121523313090437166),(515,5030416427628657072639853977731104),(518,127004935594030),(520,481941791085092944),(523,851278747340455983),(525,1837523629655719961),(526,12684034080),(527,8670987639222432776239),(528,14026506272),(530,8486150849433917120545),(531,36574249298940924825133088),(535,120410953375858),(537,9150639005139538362400),(538,120410684416114),(540,70730241085215083955568755),(541,6936818037214422122542),(544,8043744285425212391538),(545,1058466873409249419),(547,102258474074145),(551,8486484176832459489395),(552,16376160370),(553,16643825752),(556,222657816272968),(558,102816417931310),(559,224307083714632),(561,96768164479022),(563,126458266804338),(564,837732756300873761),(568,1121511768487010418),(569,8080516178031825715357),(573,102266997800992),(581,1837523629790265373),(585,297135835857889432578336325656),(586,10200817688),(587,8892389116446310809646),(588,6973711529760827613230),(589,9150422830153904881722),(594,9150566962938931265568),(597,539789010622461610338984476698),(598,98967590600871),(601,72844680538322124657705006),(602,990912328974418034),(604,1085466478256726062),(607,1012669108237898796818969673760),(608,6107537440),(611,36271944011993086823776288),(615,75264303281177233081163890),(617,10537295919),(620,8634112174271494750222),(621,120411020517490),(624,7584129072),(626,127008761258150),(634,194621209362531),(636,129208120270962),(637,68613440138141325228826670),(638,15436898419),(639,15705333875),(640,463044889579901707345624088729),(645,30226503045510964816584726),(646,1837523628649087001),(647,8338914727845095194738),(650,7584178224),(656,70729023356907440394592294),(657,896319142465953906),(660,66528171491357),(667,102814740168737),(669,15435751459),(671,15053047625036465766440),(674,136905372786883),(679,1080992019110355112),(680,9150580471538589524082),(683,87971266175022),(686,8855256894083166822423),(687,72544035327731581707747375),(688,15704399907),(689,837755300718993466),(690,1925315),(691,7895909108662105989152),(696,66528037167136),(702,1080966727187955758),(703,126458267320474),(706,127008023060646),(708,7181394002),(711,130307833036989),(719,1040455772025577518),(727,74960558963535814675447922),(728,1837523629521952844),(734,94018579333167),(735,124808731189362),(737,134155586650226),(738,131951059763232),(740,925797),(743,842273747042017394),(744,1085496714423746606),(750,136905640812658),(753,1117016964482875506),(756,62129588363306),(763,7158178972145177116786),(764,224308493058080),(765,1017916332539568242),(766,47834259185689),(768,337590350376933861483492345715724347121718),(771,116010826260627),(772,103366643572850),(775,74961887300283843774300275),(781,6913040422),(782,66528171671602),(784,2312442300355490579888528234397714),(785,2434171436923296868820088848523336),(787,15089887040847405711394),(794,1058466323317743731),(795,14794739135668052885538),(796,1117024663613661216),(797,3187043),(798,986406529451376754),(800,74961444434278448995188768),(801,1017933926604423282),(803,277330306866150144393750085666),(804,9150422815862736502816),(806,1116994972370993210),(807,842273195205484590),(808,12550643865),(810,129203757473838),(811,614054529363309102598229131288),(812,3350841),(813,1053958323831988271),(815,1117016966630621298),(816,66528171753532),(817,3318099),(818,8560329705972183662639),(820,1085494517078237230),(821,8670811987839701573747),(822,102816619479154),(825,69520097640875602649964591),(826,7157994302020197400609),(827,80273610948709),(828,101167351881842),(829,7584047136),(830,1035908187906162790),(831,1040433780785995891),(832,6899902023371278147630),(836,69520097640875603253944367),(837,986406528176316550),(838,10738524206),(839,1080944184179867760),(841,7158129427602614665262),(842,1058448727910498350),(843,100617260425262),(844,1116972981198831736),(845,1053922586415644778),(849,15705358563),(850,80273945772048),(853,96768164454446),(854,7158165463545855164462),(858,1040432130646196270),(864,66195846802871445372493870),(870,69521020050158875686363183),(872,8486344547651019489327),(875,1035928530347778095),(879,1085468126920122414),(881,837770147146121331),(882,10335903790),(883,1121520564580032626),(886,58639839069354975732744238),(891,12550496302),(895,8633918497493259206703),(897,8670816494190054449266),(898,9187496480434736799858),(900,579414578187585191953046585391),(904,1040428280677720110),(905,1035946124077326383),(906,11476877451),(907,1058449279075696686),(909,981864992377716826),(910,8670987630975223283758),(912,127005875388462),(914,10268844078),(916,120409073705006),(918,32439351377949),(919,1117016964818419826),(920,58830046847058),(922,10335871022),(923,8671014676764995158130),(924,1080943079433035808),(925,792726452881645614),(926,102816686727282),(927,5756041752418271821856),(928,127005942538286),(930,1085458779393343534),(931,581890458266155952502844833838),(932,1245217),(933,66526292607008),(934,1099002566443196530),(935,8855473083357954695207),(937,87971467452462),(939,8670811982342277775406),(942,7969961792936845852719),(943,7158178967747667476526),(946,846779546565165170),(950,963872582959571002),(953,5756041755717074796577),(972,986406527370879090),(976,119861129666661),(977,1842027227269890082),(981,8338770595064497520754),(996,1017933924859535474),(997,702641815480746017),(1007,8338910223695174844530),(1009,100617461899378),(1010,1099007517198532722),(1011,1053921485226065969),(1014,1117012018828288152),(1016,6899902032168378056819),(1017,12282380345),(1019,7158165463546794844274),(1022,463901001410535466),(1024,8080637777418975797363),(1025,62126165450784),(1026,1080983767806247005),(1027,1080949679992578107),(1029,15839617219),(1030,120960977617043),(1031,720634768211181615),(1034,62127574745120),(1036,66524144877606),(1040,120409141239947),(1041,1085496717980950733),(1043,950361788238839923),(1044,9150458839161258426482),(1046,963850593868234838),(1050,594245071879327059109264850984),(1053,10537279627),(1055,136351656902713),(1056,1117010367546597430),(1057,12550668435),(1060,968376736503914610),(1062,14698373262),(1063,120411020517523),(1064,873798942822842502),(1065,102814740168794),(1070,1058466873409683661),(1072,14698152083),(1075,3221487645),(1076,128653330300989),(1077,15503745190),(1079,968374534997622918),(1081,544997682687893536),(1082,118761685950611),(1083,102816686727315),(1084,5368971293),(1085,129206173802669),(1086,481918149437284378),(1087,74962034874220488720056367),(1088,30789479956497),(1090,10537353369),(1092,995399433578709153),(1093,10738704531),(1094,102816753819802),(1098,120960977100914),(1099,842273747041992818),(1100,481917598876090382),(1103,75264487744112170787610739),(1104,3959816221),(1105,120960977617083),(1107,129207784136843),(1108,129207784038539),(1109,66524144861216),(1110,126457192980614),(1112,990912328974688403),(1114,6936818044912748806259),(1117,1058473471284396146),(1119,131951059410991),(1120,62129588371516),(1121,12483526717),(1122,846779546565034098),(1123,62129588273200),(1128,120410617782426),(1129,14698045582),(1131,8080637785666051260531),(1132,136351858401432),(1135,129207784030347),(1140,87971266175115),(1141,62126433886240),(1146,12550643857),(1149,950359589014364275),(1150,66528171720760),(1152,8486493186235368398982),(1154,3758358557),(1155,120409141239986),(1158,2028466291749516060052333485178886),(1161,8671010163816297185394),(1164,8634062633022300176498),(1165,10268844174),(1166,8043618171435868438560),(1169,136354006147224),(1172,62129655570505),(1175,7584055328),(1176,3959832618),(1179,50033684906013),(1182,1085494518957400233),(1183,8855495607955443761286),(1184,102265050841121),(1185,6107627552),(1186,5905842205),(1187,100616656593031),(1190,74961444560395731504414752),(1191,56630755123282),(1192,9150566931046450462752),(1195,1261601),(1197,828762943730278470),(1202,10738679823),(1203,12282372265),(1204,1044962122311319752),(1205,136904701567177),(1212,129207784521867),(1215,66523205206033),(1219,101167351947411),(1223,3959816224),(1226,981886983818403975),(1229,12281389107),(1232,127008023134343),(1233,1080966725309087856),(1235,66526628208720),(1237,824185123242246161),(1238,12550668445),(1243,16711286865),(1245,10738606215),(1246,120960977551547),(1248,118211594018951),(1252,522480784801194034),(1259,11878727712),(1260,127008090284167),(1268,3959881760),(1270,720925),(1275,12415631392),(1276,102816619479187),(1277,14831779872),(1278,6107562016),(1283,58830046847002),(1284,7583563805),(1285,116004651491354),(1287,47834124779545),(1288,56630755123222),(1290,72846414752957380297097388),(1291,119857237147681),(1292,8120606752),(1294,14315123789751940145186),(1295,32439150051353),(1296,14905419600110645796898),(1297,120410617757883),(1298,102816485294234),(1302,65289816399338940839116936),(1304,66526561099856),(1316,118761685377159),(1325,963856092365455392),(1326,126458267320463),(1327,126458267320454),(1328,126458535796883),(1334,3691380761),(1335,481917599077490714),(1338,62126433959983),(1341,15638126793),(1344,8855495625552529277082),(1345,8855495625550381531290),(1347,127008760782983),(1348,116010490208371),(1349,32438747398161),(1350,131951865233441),(1353,32439284441130),(1355,56630687957006),(1356,131951059927073),(1358,7583907854),(1359,8120770592),(1361,12415623200),(1362,120409074057386),(1371,12550561934),(1375,100616455323795),(1379,102816753819818),(1380,1116994974383554617),(1381,10268844167),(1382,517964540790104090),(1383,1053962723422060682),(1387,1116978479696125980),(1388,1117012564556595289),(1392,1040455773099180175),(1399,968374534997680271),(1400,120409141239978),(1401,13355925639),(1402,14631010397),(1406,126454307012669),(1411,517972787932479526),(1412,74959009283906837427200087),(1413,136353804386393),(1414,824239005419749462),(1416,986394982230483078),(1417,62125561348125),(1419,8486322008206566809616),(1420,481918149437308975),(1425,8855473044873370001425),(1426,12683968544),(1428,85771571306524),(1432,101167351988371),(1434,981870490338132000),(1442,1597526),(1447,124806650757288),(1457,1121525514999529642),(1462,101167351849095),(1463,846779546565165203),(1466,8080367507011749019670),(1476,6862873409089941487648),(1478,8043483057952845250653),(1479,1116994972370542650),(1485,9150404799263056519191),(1499,1116992773615460380),(1503,544965794635972625),(1504,842272098311438490),(1510,7785373756),(1512,1116978479159238688),(1514,16107307089),(1515,107212048482320),(1516,66524413354016),(1519,1040455772226789511),(1521,3154460689),(1522,1116992772810154000),(1523,9150404794860983148576),(1525,7158165463545855164550),(1528,1080949679992471584),(1530,2312442300355490579888528234397719),(1532,15089981642829000548386),(1535,2312442301262406305528384630046738),(1540,1080949676234367008),(1546,10470162465),(1549,8634098644228005576842),(1550,66527433515063),(1554,16617195864489124568339110882378334214),(1555,128657491050589),(1556,1053962721878499375),(1558,129205234262155),(1559,9150639005135377129515),(1561,8855491099955487432747),(1562,8670956114573656211590),(1565,1080990361923018823),(1566,136349911810141),(1568,1116976280136024096),(1569,1117012564557037600),(1570,1035911484024758359),(1571,981863889644150799),(1580,85771571363872),(1581,1080981568514555993),(1584,963872585039945786),(1585,981868287489605664),(1588,8523269561548874596490),(1589,968374535937212561),(1590,9150422813659686715424),(1592,614090803520885369427733446712),(1594,1116971880478531599),(1596,4966195214),(1597,56630687440910),(1600,118209849516192),(1602,8523269561548874711178),(1603,32989040082969),(1605,508963388580306958),(1607,7158178974346951868550),(1611,1117010367815032890),(1612,62129588273199),(1614,62129319895054),(1615,5608467799828595679289),(1616,62125561430054),(1619,85771571142672),(1621,1080981568514367569),(1622,102814606057617),(1628,8855144300796162654320),(1629,10335953035),(1630,58639839069354975732777094),(1631,102814740168732),(1632,66526628208672),(1634,14093852761),(1640,1116995522328051832),(1641,129207784128651),(1645,1085496717980688557),(1646,10537296017),(1647,14698127513),(1649,277330306866150144393750110242),(1650,8855495625552462184620),(1651,1116994972370288697),(1652,837748698749599760),(1653,1117024661197946937),(1654,1117024657037000736),(1657,10537279623),(1659,8486322012607365177426),(1667,32438747373585),(1668,981868287690743863),(1672,50031738830877),(1675,1116981226327212048),(1676,702645112874147868),(1682,1116976278525149239),(1683,481917599413043247),(1685,8634112156672665083962),(1691,62128581468192),(1693,9597706286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576964 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x96c15481710441 0x1cac498833d04ae 0x30cc693831b0f8a 0x23403980910fb2) (w 0x95c000408d803a 0x130c4638339037a 0x15842bd88c109c6 0xdfc18d826d0272)) (q (w 0x406b8a8c8003 0xaca048c089025e 0x48c65c40d782fa 0x22fc54680d900fe) (w 0xc6c693800110fa 0x17940488089025e 0x7401180730c32 0x31406b4001811a))) (q (q (w 0xaa40fc88988047 0xcfc58c8a1d04b6 0x34ac0aa4073858e 0x2ec118821a811b) (w 0xa1c04d80c50c42 0x17cc29c88190566 0x1dd464b8c1d02fe 0x246166870b0ee2)) (q (w 0x53c12e83351631 0x71411887fc8137 0x2c60b580b08177 0xf60b7831b0079) (w 0x2efc64b81d50ac5 0x1ec153877d0936 0x741538433007a 0x111a01ec0010c2e)))) (q (q (q (w 0x7401e837f011a 0x1ec234803c811b 0x7401e8089011a 0x2e2430585f2807b) (w 0x7ec4618135171e 0x1ee153877d1592 0x2fd2046c0010c2e 0xabc15983250466)) (q (w 0x206bc33d0682 0x185c56440e18c2e 0x2340bf80bb01ae 0x1c2c3b887770eea) (w 0x7401e8001054e 0x143c08a801e811b 0x2f3430987bb099a 0x8e431b8691004a))) (q (q (w 0xb2439284070d7e 0x27a43998d25058e 0xc6c1368bd9131e 0xf435182a70866) (w 0x430b808d003a 0x27a439980728177 0x1ce18d826d17b2 0x234153801d0866)) (q (w 0x23600086170176 0xf422380910ef9 0x74044837f004e 0x37c046403d811a) (w 0x4bc0bf81248123 0xe9c3eb40bb86fe 0x9b469383390176 0x164c01e80910636))))) (q (q (q (q (w 0x2241bf812f0002 0xf6070808d003a 0x184c3dd8cdf1879 0x8e431b408d979a) (w 0x1c9401286bf0d22 0xb1c1648407011a 0x263c4f487331a4a 0x18c18d826d17b2)) (q (w 0x17e2012c03d00f6 0x1df445582330506 0x1cc012870b0ee2 0x94153801d0866) (w 0x86a031c0df004b 0xb3c0bb85f50356 0x198c1c5818280e7 0x1ee1188a210c8e))) (q (q (w 0x87a046c7a30a7d 0xe3c046817712ca 0x1ec19d860b134e 0x175c60e84a301d2) (w 0x1ee16685f30baa 0x31406183c504d5 0x199415981cd09de 0x2340d1817700e6)) (q (w 0x28c41c78ce30676 0x175c2ea807b0ede 0x307424d85f30a5e 0x1c2c3b889410eda) (w 0xf42898593054e 0xdfc013812f0002 0x9400e808900c6 0x8c0414073859a)))) (q (q (q (w 0x1a0c011c4f50082 0x21f413681530c4e 0x24c454982310466 0x72c19b8d270636) (w 0xf428982cd00e6 0x74044806306fe 0x18ec0114041804a 0xce4118823310fa)) (q (w 0xc6c549809b143a 0x1f343998c2f1a4e 0x144c04480410efa 0x941bf801d007a) (w 0x6000861700c6 0x763ec8c271a6d 0x27f44a189290c45 0x1dd43b7857b0986))) (q (q (w 0x8e3b887770ef2 0x961cb8cf31329 0xf640182bf1941 0x3740bc810709d1) (w 0xc64450872d098a 0x294031c7010083 0x3c43e687330f76 0x8d410e407380b2)) (q (w 0x225203dcc2f0d7e 0x23f2041c4350aa2 0x2362e689c91336 0x170a048c289012d) (w 0x25e228815d02b6 0x20200aca8b0029 0x240404f409b8002 0xd044618241010e)))))) (q (q (q (q (q (w 0x12f414b82c5067a 0x153c27684eb08fa 0x26c00c86190312 0x65c413828a813f) (w 0x27e1fd809b013e 0xf1c37c80b11889 0x2c627689fd10f2 0x2c4201827718c1)) (q (w 0x2ee00f83fb09da 0x26c30c8555013e 0x298434582a08187 0x117c11f84be818b) (w 0x172424080b10a2a 0xfec29d80a3125e 0x13fc04f801f030a 0x113a04fc09b0186))) (q (q (w 0x643718197018a 0x34ec0f282668187 0x27a411782c50d5a 0x31603f8795131e) (w 0x1f6458381750dc5 0x1de43e98c3b018a 0x27c03f80c3003e 0x195427f40e18136)) (q (w 0x65c33f81850d1e 0x27c03f80c301c2 0x1874676409f8136 0x67c207847908fa) (w 0xb043f982550236 0x30ba070c803058a 0x17c29285770ae2 0x19fc634868b00a6)))) (q (q (q (w 0x70413f816901c2 0x5d40968ca1130e 0x1fcc1ab82c100ca 0x11845a28803058a) (w 0x14e04f82370136 0x67c02f80e91185 0x144c26340e182d2 0x328413f81f501c2)) (q (w 0xaf409681750156 0x18416280650582 0x8dc40188eb06ae 0x14c2f2809b013e) (w 0x2ae46188ea80a7 0x325c24283170cad 0x21cc2d181ad0512 0xfec40188eb0146))) (q (q (w 0x8dc029801f0002 0x196416e40e1813e 0x283c10085b10a6a 0x20541fd80a30b46) (w 0x138440188eb0512 0x1794051c061046e 0x4029801f01c2 0x8c441a4053813e)) (q (w 0x1bf41fb833f0996 0x13b427483c3100e 0x17c23e832101d2 0x4b416b8a1f08f2) (w 0x19cc34486dd0062 0x1de43ca809f113e 0x1864029807f0dc6 0x22fc4c740e18136))))) (q (q (q (q (w 0x1a2c0968aef01e7 0x23a083c07f0ef2 0x4b440280470842 0x8bc45f8aef010e) (w 0xf5c1ab404780fe 0x21c403833e811f 0x94401d8047011e 0x1a3c083805f0736)) (q (w 0x1b8c070867f12d6 0x14c03f8779013e 0xbea01dc09b0c32 0x201c06c894f03ae) (w 0x33cc1cb851f18b6 0x1b8c33981751596 0x1f4c61d8b230d76 0x11e00f807f0ef2))) (q (q (w 0x30cc5f18cbb0d75 0x19fc347863501f6 0x26c04f803b008e 0x1ce2047c05300fe) (w 0x39441d8885050a 0x23c3db80410dfa 0xec023867f0d1e 0x1cac3e2877900fe)) (q (w 0xee04f809b00a6 0x32a023c07d0169 0x11c43740538076 0xfec2758af5052a) (w 0xec04d846700a6 0x297c52e80b4808f 0x34ec5864053885e 0x11c137838900fa)))) (q (q (q (w 0x11e01d84610136 0x26c30c85550175 0x254365408f808e 0x2c4507847d0232) (w 0x186400f83fb09da 0x11f408c4047808e 0xfec011801d09da 0x23c01d86190bca)) (q (w 0x34ec0ad401d808e 0x8e1c4872100fa 0x740cb826f10d6 0x217200ec03b0136) (w 0x2cc23e86a313f6 0x10bc26d811b0e0a 0x26ac674404781a6 0x8dc04d80ab010e))) (q (q (w 0x4051408f803a 0x23c00f86190bca 0x2684345401d803a 0x1de2047c42f075a) (w 0x400e8763018a 0x21c1fc86fc812b 0x1edc1d789fd17aa 0x79c4ad405380a6)) (q (w 0x11fc4f483f305ce 0x7c61d81a718b6 0x1de43e287d300a6 0x186401d80010ec6) (w 0x8c00e80950fb2 0x743b1807f0f2a 0x11c3b140538002 0x186401d8001003a))))))) (q (q (q (q (q (q (w 0x740798778808f 0x282c52f409580a6 0x1bf409680dd132a 0x130c04a808715de) (w 0x43b1807f0f6e 0x11e023801d0ef2 0x992043c0fb1975 0xbf417d833f017e)) (q (w 0x201c16b8a1f1422 0x33cc36e8c5b01b2 0x1f1401d8acb072e 0x1aec00087d30ef2) (w 0x11c00f80531646 0x51c099409f803a 0x1c441d80870256 0x2c8c35d809f0d1e))) (q (q (w 0x7403f8047003e 0x201c17e404780a6 0x1a3c1cb8cf301b2 0xec2678c33010e) (w 0x1d8c03f87790f2a 0x18640298001003a 0x237a029c095008e 0x180c45d409f80e2)) (q (w 0x27c3478c690336 0x27e03f879509f2 0xfe437e8cf31971 0x1edc04f87d9075e) (w 0x1de401d809500a6 0x400e876300fe 0x8a00ec0470c32 0x2984061402384de)))) (q (q (q (w 0x118c03e868e8077 0x1cb2023c07f0d56 0x1a7c18c80dd053e 0xc437140538d62) (w 0xc6389805f089e 0x25666e883b10a1 0x4ac598804b17d5 0x1d2404fc2e7024e)) (q (w 0x1a22051c12f1376 0x4ac35687f7190a 0x222c44280e505ce 0x4bc0518c1501da) (w 0x7430c80010102 0x15e40fb878c8157 0x5d440586e31226 0x194407821f0f22))) (q (q (w 0x4bc392812b046e 0x4c3ca876b004e 0x404080ab0012 0x29d42cf40b1803a) (w 0x2c2464f8c710636 0x1e541a683530162 0x1e740048013001e 0x204055876b06fe)) (q (w 0x1e32058c01d0002 0x1940848c8b0b3e 0xdfc0978bd70256 0x3c1a6800906a6) (w 0x1940ba821e8167 0x1c9409582370582 0x4fc36740b585ce 0x1e5405980b1016a))))) (q (q (q (q (w 0x7409780010102 0x1164510401d8156 0x286418d86610157 0x122a058ca9f131e) (w 0x8c416940b38c4e 0x143205ac98f13d2 0xfd41a240bb87e6 0x654588820e817f)) (q (w 0x7403c805d08c6 0x2bd40398c6c818b 0x26c0ca80bf018a 0x1e4392805d08c6) (w 0x7a062c01d00b6 0xec66f80cb97a2 0x16405240dd8136 0x2960a188850d1a))) (q (q (w 0x2f4400f80190c1d 0x6604d80dd014a 0x1f402c83fd1a2d 0x4142768127025a) (w 0x2c2c2b380dd81d2 0x6404d803b003e 0x6606280191886 0x1f7435c83fd0e95)) (q (w 0x31602c86988077 0x2c43b340e190c2 0x43a887070eb6 0x2b2c04380e08163) (w 0x98400b40e1828e 0xbec22981510392 0x12c406c8cc505fa 0x107c1cb88c30c92)))) (q (q (q (w 0x13f402c800319e6 0xb5c05a401781c2 0x1df43e687330dc2 0x5e0708017016b) (w 0x11f41b186cd08ed 0x337c5e88c59003e 0x13f400e80171046 0x4b2079c0190162)) (q (w 0x3a426980fb8d12 0x2c400b80f3027a 0xb6c36d40178032 0x36443e87770df6) (w 0x33cc1cb88c30c92 0x2d607080b500b2 0x87c27682d50035 0xff4440897f17c6))) (q (q (w 0x1dc4354806b046a 0x1ae468386fa8037 0x1cb44cd82f881e7 0x72c5f1869f0632) (w 0x31d403d40f381e6 0x158c66f864c80f7 0x3cc07480fa820b 0x1ec02c8005020a)) (q (w 0x640588017016a 0x33046798af4802f 0x33cc380407b80b2 0x129403d839500e6) (w 0x1ee0588031003e 0x50c05ac6890255 0x7c6218bd109a6 0x5c03d80b10062)))))) (q (q (q (q (q (w 0x15ac36f40178032 0x209c0c28b4f0976 0x214406480f70522 0x19fc00e85d10caa) (w 0x3341774019832e 0xa4455f884f0063 0x24f40c280c30e82 0x26c0cb801909fe)) (q (w 0x24da00cc01d002e 0x1d6436486e90922 0x2fc3a281970ece 0x1e4392805d0e22) (w 0x17600e800100b6 0xcc1d083990701 0xb8c49e85690b56 0x12e436f86690a92))) (q (q (w 0xa4439088270022 0x174432a874110a2 0x460cb867f003a 0x11dc1488031157d) (w 0x6140618741104e 0x65c00884ff127a 0x5c00c805d0136 0x21844284011803a)) (q (w 0x21ba00cc147010e 0x2512018c0c9010e 0x25401480311616 0x26c00b867f0032) (w 0x1d4454586a68063 0x2a243f940338002 0x31644618cc5067a 0x8d435c405d99be)))) (q (q (q (w 0x1940ba83571132 0x54221812d0dc6 0x4f425e80e909a6 0xcc082805d1882) (w 0x1df454586be802b 0xc4019867f002a 0x31aa00ac0170022 0x11f423b8127015a)) (q (w 0x2534320891d028e 0x1b0c36a80408063 0xce2488ad915ae 0x254018831d0051) (w 0x5404d80170cfe 0x1ccc03187ba8083 0x25401880410f9a 0x5c00a809b0cfe))) (q (q (w 0x3944428c428083 0x19fc00884d310a2 0x5402080170136 0x1df4248801a802f) (w 0x1ac11a83568037 0x2cd400d805300bb 0x5400880170037 0x1aa2008c0410136)) (q (w 0x344434f401580ba 0x19d200bcbe30d62 0x4bc346888b0ea6 0x14e00880418602) (w 0x204269812f0169 0x88c040405d8002 0x2214072805d0002 0x4402984d30e92))))) (q (q (q (q (w 0x2bd45668a1680a7 0x30544dd837f0032 0x4bc3a4812701b2 0x14c00880010102) (w 0x1a7463d86d88023 0x7430b801080a7 0x8c416a80b28023 0x228419e84e90466)) (q (w 0xb145b6405d8632 0x13c32689e91052 0x12dc093812d028a 0x3a444284e9097a) (w 0x374031c4d30022 0x221400883ad1616 0x46a03dc09b01d2 0x4404d842f08f6))) (q (q (w 0x17468c40ad80f6 0x1ab458886e480bb 0x8bc16282c104c6 0x26c041833f067a) (w 0x2c603d88c30022 0xfdc29d805d1879 0x339c52d845309d2 0x7c5e880e11616)) (q (w 0x6202ec8c3067a 0x17405840199596 0x176056807b0136 0x50c00a8aa31901) (w 0x17402b8c43014a 0x1cc01840158136 0x2654579407b804a 0x11e4207811100b2)))) (q (q (q (w 0x1ec59a847d08ee 0x5604d805d002a 0x50c4f482c50fed 0x129403980251886) (w 0x54008809b00ba 0x1cc03d8bd080e7 0x5400f809b00ba 0x1760128094802b)) (q (w 0xb1446c89d70109 0x743a08197092e 0x5404d80e9110a 0x2c2c03140738022) (w 0x23c074888500e6 0x18e04d80150022 0xb145e8808718d1 0x18c4618083067a))) (q (q (w 0x54008808f003e 0x8c00a40638136 0x1aa2011c09b0022 0x3214162888113d2) (w 0x310c442814301ca 0x54031805d0046 0x6e466940738136 0x4433c8c6909f2)) (q (w 0x1c448d803280f7 0x6c43f84e90062 0xb1433c8c6900f6 0x1cc57a88c3067a) (w 0x18c04d80150022 0x33cc04a40158046 0x8e14e80148037 0x8c60a80190e91)))))))) (q (q (q (q (q (q (q (w 0x6600080150102 0x13bc2d5852f0849 0xea41f8841f041a 0x162c03a8209152e) (w 0x8e1bf801d0796 0x22453781410d51 0xbc16182550046 0x21444a3802d000e)) (q (w 0x4ac06c80e500ca 0x134c07688850fc6 0x4400c812f00ba 0x5402080010102) (w 0x230c43e80888047 0x12c42886d70372 0x94093812b01b2 0x1040118c151282))) (q (q (w 0x2040088019025e 0x7430b8001002a 0x7402c81b48023 0x400887550012) (w 0x337c3e5873e802b 0x14bc24185f5193e 0x542a289690f3a 0xd4c00e886f003e)) (q (w 0x4c00783590012 0x6600880010eaa 0x1e141a8808d0fc9 0x14bc00c85ef0b96) (w 0x120c1ac835312d2 0x7400a85450f3a 0x4c004886f003e 0x40088755001e)))) (q (q (q (w 0x50c0a380168047 0x8c3c885210396 0x14bc24185f5193e 0x14b44b4879d02ea) (w 0x7c00a85450b3e 0xd4c00e801910de 0x3c1a683590012 0x1dac00087550026)) (q (w 0x4617880018022 0x5611788670051 0xc4434088fb159d 0x200bc001144a) (w 0x9c4000401984d2 0x8e1968000803b 0x2012c1df0001 0x17dc000403183c6))) (q (q (w 0x10608080008067 0x202cc0ff0001 0x3e4000405d81fa 0x1ce182800080c7) (w 0x203dc0ef0001 0x3d4000408381ce 0x2361848000810b 0x2047c30d0001)) (q (w 0xc2c0004095861e 0x29618880008137 0x2056c2750001 0x78400040b181c6) (w 0x2d613980008167 0x205fc1dd0001 0x210c00040c3865e 0x386429800081bb))))) (q (q (q (q (w 0x2071c66d0001 0x13ec00040e58cb6 0x3a61be800081cf 0x2077ca830001) (w 0x1a0400040f38dce 0x3de578800081eb 0x207cc9f90001 0x24c00040fb956e)) (q (w 0x3f634a80008127 0x207fc88d0001 0xdac0004101958e 0x41e3a68000820b) (w 0x2088c7650001 0xe94000411588e2 0x46e3d580008233 0x208fc7030001))) (q (q (w 0x17ec000412396de 0x4ce3e48000824b 0x209ac6c10001 0x20040004139848a) (w 0x4fe3688000827b 0x20a0c8770001 0x32b400041458dda 0x53e37b80008293)) (q (w 0x20a8ccbd0001 0x32fc000415599a2 0x57e21d800082bb 0x20b5cbc10001) (w 0x26b4000416f9346 0x5ce328800082e3 0x20bbc6ff0001 0x225c00041798e12)))) (q (q (q (w 0x60647a800082fb 0x20c1c8b50001 0xf3c00041858e2e 0x67645180008317) (w 0x20cfc71d0001 0x11cc00041a388ba 0x69e4de8000834b 0x2090c1210001)) (q (w 0x15f400041a98932 0x6b646280008357 0x20d8cc290001 0x30b400041b38cd6) (w 0x6de4588000836b 0x20dcca230001 0x12cc00041bb8e52 0x6fe14c8000837b))) (q (q (w 0x20e1c7f10001 0x241c00041c599b6 0x1160228000838f 0x20e4c5230001) (w 0x140400041cb8e8e 0x73e3ab8000839b 0x20eac2df0001 0x212400041038206)) (q (w 0x76e176800083af 0x20e9c1d30001 0x289400041dd87b6 0x7861bc800083bf) (w 0x20f1caa50001 0x14dc00041e59042 0x7a63af800083cf 0x2087c10f0001)))))) (q (q (q (q (q (w 0x193c000403f807e 0x6860d0800083df 0x2015c02b0001 0x323c000410b8216) (w 0x63e0c7800083e3 0x20f9c24d0001 0x213400041f58b9e 0x36006800083ef)) (q (w 0x20fcc1fd0001 0x1cf400041318262 0x6304800083fb 0x35a106c01117fd) (w 0x282437d40118022 0x1f1410186fc81af 0x92439d42158e56 0x6f427e810a842f))) (q (q (w 0x42e018818b02fa 0x4040b281950571 0x10c082808d0662 0x42c0208059026a) (w 0x10601886df034a 0x118c12a861d03c1 0x29840f481950d2e 0x2cc567840f0c2e)) (q (w 0x27dc30340598082 0x10e400281450626 0x1040598acf00b2 0x7741da822680b3) (w 0x178a02cc61700b2 0x40630b80ad0236 0x92c0828b250135 0x40402c822f0086)))) (q (q (q (w 0x24a020c0410d46 0x3d40494043914e 0xa2021c4fd0086 0x5ec3d140598656) (w 0x1ed40fd84f10bf2 0x1eec38c87af0f66 0xec3d340938eb2 0xf0417082c08077)) (q (w 0x3d60c480b1044a 0x406058818f03d1 0x20340938113039d 0x6140e181df11f6) (w 0x174018819f0316 0x120c1f08cf68217 0x234c10781e117a2 0x7c5678439081e))) (q (q (w 0xfc08581ef00ba 0x218421c411b89fa 0x7bc085811b025e 0x42e01f84fd00ba) (w 0x10542c484270fb9 0x7c31c85930126 0x42c01f80430f42 0x49c04181368127)) (q (w 0x1c9434680dd029e 0x7c04082d1092a 0x42c049803f025e 0x72c03e800c8127) (w 0x1f4414410b84f2 0x197c21a81f7029e 0x17408586a30c86 0x2e34660411b8126))))) (q (q (q (q (w 0x214031808302aa 0x7ec0f0812c826b 0x24c39a810f0626 0x4de58584e88127) (w 0x4d45e88af51596 0x7c04080930106 0x255c049c03f0236 0x5741de80e08237)) (q (w 0x1e4095413581b2 0x18c04281558ee6 0x24c097811b0106 0x17402086188127) (w 0x1cd407840418126 0x1e7c1de86f08237 0x92c0e6417b8f4e 0x1dc11684630296))) (q (q (w 0x25441fd81ab0206 0x65434680fd02f6 0x18c04280c500fa 0xfc08d80d90106) (w 0x1f469d81f081fb 0x3f2081c00d0316 0x10606f80930082 0x42c27e819f16c5)) (q (w 0x24e02e80410062 0x35401c835f006d 0x5ac62c816908fa 0x17f40298cdf05d2) (w 0x234c10780650102 0x2b3c20780af0152 0x5c0f780b103d2 0xfc02e801f0082)))) (q (q (q (w 0x7a40f140378126 0x34ec5678033086a 0x24c02e803703ee 0x10c08540378376) (w 0x1044db84d88073 0x19401f80370072 0x8aa01cc12d00f2 0x543494043890a)) (q (w 0xe404280830062 0x3845c68acc802b 0x214031808301b2 0x1b4c56586b08063) (w 0x2bd42758acd07fa 0xdc00f80430062 0xfc01c808301b2 0x2f545658caa8087))) (q (q (w 0x2bd401984eb09d2 0x1a8c02186170fbe 0xdc01f8041002a 0xe404280630106) (w 0x55201bc957002b 0x18c0418015025e 0x7da00ac037010a 0x53c0f8403781ea)) (q (w 0xde0dd803703c6 0x9040a086a50259 0x6ac19e833f058a 0x2c40c740398c2e) (w 0xe4189808f028a 0x1ab201cc0150082 0xc441640438282 0xd04117826700fa))))))) (q (q (q (q (q (q (w 0xb140428063007e 0x1104105869280a7 0x40417080530222 0xe403180850086) (w 0x5401b8189007e 0x27c07640378082 0xdc09780a30d1a 0xf0200ac041002a)) (q (w 0xde05881e9042e 0x58c0b281610881 0x6a406182528073 0x1f9c2f486b08083) (w 0x1ba2021c6b903b6 0x19a2029c7670a52 0x16aa049c343005e 0x634116409f8b1e))) (q (q (w 0x23401983670096 0x23a025c0150662 0x3052020c3450082 0x58a051c12f0aae) (w 0x18c00a80b10746 0x2f541f540a9810a 0x341d4806500f2 0x5b4058818310f6)) (q (w 0x4e2006c03f0342 0x2bd4275407980f2 0x5c0208bd501ab 0x2c40548167001a) (w 0x5401f81a100f2 0x4bc0458128801b 0x540d080a9001a 0x3ac231400d807e)))) (q (q (q (w 0x2f54189833f045e 0x43c19883e101da 0x6341b6873503d2 0x18641e0810d081a) (w 0x5e0588015001a 0x25a020c2410085 0x10403f80470332 0x10600a822f041e)) (q (w 0xc4c02080a3067d 0x17740af84ef03e6 0x2cc00b816901e6 0x3401586190382) (w 0x68c0ad4017802a 0xe8c0ef80e9014a 0x5e0068015002e 0x2bd401b8c150b89))) (q (q (w 0x5c042808300ba 0x12a41ec8a5a8057 0xbac2078acb0e92 0x1f4073802b022a) (w 0xfc03981e90fbe 0x17457a808501b2 0x186400b8083001a 0xe8c0b2804a8057)) (q (w 0x18c04280a90056 0x5400680170106 0x30c0fd8052801b 0xadc0f0808f0626) (w 0x5e01f81a10162 0x58c00b812f01b9 0x76405486170042 0x540d0816d02ce))))) (q (q (q (q (w 0x200bc00d007e 0x7a41af83a1013e 0x92c33480930702 0x2c41e0818d0a92) (w 0x5c30b80cf007e 0x3a2000c00d002a 0x41d185af010a 0x5c30b80150346)) (q (w 0x1c945e84001801a 0x8c189833d107e 0xfc00f816902be 0x3400b86170002) (w 0x5c0af80230146 0x2f42000c00102d2 0x860cc8077182a 0x21401080631051))) (q (q (w 0x5c30b80010106 0xfc00a801f001a 0x40c27f8ae08003 0x68405880a90d6a) (w 0x540008197007e 0x54000819701c6 0x1d2c3008cc08003 0x7443b3801f1082)) (q (w 0x64401284ac801b 0xaf416180a501fe 0xb4c3d1833c802b 0x5e05d82310466) (w 0xccc330826d0155 0x286454f8ce30be2 0x2fe41a040218b9a 0x862fc8021067e)))) (q (q (q (w 0xa45f5807b011d 0x5d465081c10246 0x2c4c16283130582 0x8e000880311d6) (w 0xc4c04681c10079 0xae0f8800111d6 0x5aa01bc9430f75 0x5640e1403d8526)) (q (w 0x4084812c8083 0xc4c2de808e8087 0x2c4c0c08028808f 0xe5c000804100fe) (w 0x244434404b8366 0x60411b88eb1006 0x4030804100fe 0x32ec02585130bca))) (q (q (w 0x9f40b681ea8097 0x12a029c1770386 0x16f40e1404b872e 0x1c540e14061800a) (w 0x18402580430016 0x12e000804b117e 0x1fc11b804711d5 0x11c65d8040808f)) (q (w 0x19ec34740478002 0xe5c02340618e36 0x1ce0e081ec808f 0x7040e1800b0085) (w 0x11c45f804b03da 0x1cc0e140438002 0x11c0218005117e 0x852021c0010096)))))) (q (q (q (q (q (w 0x11e0418af5125e 0x10c025c0d900ba 0x26c05f81048087 0x22fc19f8313011e) (w 0xb1460440739976 0x2d426982bd00ef 0x4b445f80d080f3 0xac347407b872e)) (q (w 0x5d41eb821e8057 0xb9445f82c10046 0x1e401580731976 0x403d80010086) (w 0xc2011c04b0086 0x20c60a87491596 0x49c015c37f00ba 0x3ea011c023025e))) (q (q (w 0xc600581490212 0x3da011c0230c31 0x23ac10e83130382 0x12e30b80228087) (w 0x102039c32b1651 0x2b5a020c1c30e2a 0x15c57a84e9120a 0x32403cc83f1886)) (q (w 0x137422b887480f7 0x1f603c81b71046 0x13f403e80e514b9 0x2c084805700f6) (w 0x71a03dc12d0062 0xcf40ce8313015e 0x2c2c41f84e9097a 0xc4025802300f6)))) (q (q (q (w 0x7c12c80010082 0x12c011807b1616 0x10600080410062 0x12f467b840f0339) (w 0x1f612c807b89d2 0x11f42b5809918b1 0xb44ec8585150e 0x1fc11a8b1680ff)) (q (w 0x4b4032821d0442 0x70c0e08001072e 0x23f4060407f800a 0x50c41f8b0b16ea) (w 0xe5c0938bd1001a 0x2c2c03e400d803e 0x2b2c1cf407d803e 0x34289812700fa))) (q (q (w 0x1042c9807f003e 0x17a006c04b0046 0x96203ec00515e6 0x49a03fc01f1616) (w 0x1fc565808b873e 0x12c006807d003e 0xc00080530082 0x2222006c041000a)) (q (w 0x7941dd82ad10f6 0x32400a88510032 0x4640624041824e 0x10600080410e26) (w 0x13b41fe861d0d7d 0xb0c207847d04aa 0xe5c01689c11492 0x8c30b812d0082))))) (q (q (q (q (w 0x134c01e4041801a 0x442881f102a2 0x15240d28bd080a7 0x2a1c295801f0ad6) (w 0x1ada016c02d005e 0xb463c86af0412 0x235c09683a900ca 0x18d40298005072e)) (q (w 0x3401186170082 0xc4c4fb82c0805b 0x17c45481b50a4a 0x4b400a80b503e2) (w 0x4da00ac61701e2 0x23a4020c14715ea 0x22c62140539076 0x7c401e815080fb))) (q (q (w 0x7c03e801b00a6 0x340118617002a 0x109c3d64015805a 0x17c3d0807d0f3e) (w 0x141cb812d005e 0x15542c9802d002a 0x124a00ac0230c2e 0x13ac28484490bd6)) (q (w 0x31c2dc833d18b2 0x95426e814b0786 0x103c21184bd0226 0x12ec0d381e30626) (w 0x21c027804d03ca 0x118409680b9024e 0x4b2016c1b1054e 0x6c40168439027a)))) (q (q (q (w 0x29ec4b38a14805b 0x1fb425082ef11b2 0x2db406686171246 0x49c3ae84230032) (w 0x2b3c21c8177025a 0x6c40168003072e 0x5400680230002 0x8d433086be8007)) (q (w 0x8435f4019867e 0xd5c1c182350d66 0x1942278aef0a26 0x12b414980948043) (w 0x50446c893d03d6 0x2d4018871301f2 0x4b402580210016 0xc27f85930002))) (q (q (w 0x2e011800d002a 0x102010c07d003d 0x12c09380210036 0x2e00680030016) (w 0x1e7c3d28af506ed 0x310c03e803b110a 0x185c54387a10706 0x4b4032802f00be)) (q (w 0xc0058005072e 0x8c000801509fe 0x19dc0a682028007 0x21403180d902ba) (w 0x2b2c0398018800b 0x185c57a84eb00f2 0x1402e80830002 0x1bca002c0230006))))))))) (q (q (q (q (q (q (w 0x2bd456687190406 0x364002801f0f42 0x16001805d0106 0x48416289050051) (w 0x2b2c065400b8106 0x2144274800b1616 0x18c011861715ea 0xc02e80850106)) (q (w 0xac4ab8003800a 0x329c19e40038006 0x27467540059102 0x18c09a869a8017) (w 0xcac5db400d810a 0x2f92002c00517ce 0x22fc05083410016 0x13e409281fc8017))) (q (q (w 0x5c53640158006 0x8600180508033 0x6fa011c08312ad 0xeb2015c00300ba) (w 0xf7c052402d80ba 0x11a017c001025a 0x12408e403181b2 0xe5c01284170296)) (q (w 0x22a405b893f01de 0x15fc01785bf003a 0x8dc0698127025a 0xb401a80010262) (w 0xc4001802108ce 0xc6001802d004e 0x81c1468bdf0781 0x4cc32183b7004a)))) (q (q (q (w 0x7e454080ef01e6 0xaca01ac00309f2 0x8dc021403b8596 0x194000812f007b) (w 0x10602e812703ee 0x1b742ae874f0075 0x7c00080410ec6 0xc402e80350077)) (q (w 0xd7c2a687368083 0x3cc0128ce50782 0x13e40fc834709f2 0x1d241fd8c62804b) (w 0x11e28587b68087 0x1b743e2872b0aba 0x10e00080430ec6 0x1864018801f0082))) (q (q (w 0x10601388028063 0xd2407b81130251 0x24644688055009e 0x174217863d096a) (w 0x1044fe8d088093 0x204024802707f6 0xc4000813101a6 0xfec50740318006)) (q (w 0x12436182008093 0x62024c23707f6 0x1d8c36e87c50e56 0x144c01d80428033) (w 0x17943a480190092 0x66018801f0002 0x6441f80410001 0x2dd2018c0030262))))) (q (q (q (q (w 0x1cac2ae804700ba 0x200c3b186dd0f8a 0xc400f87491616 0x660008019107e) (w 0x832018c2f315f9 0xabc05e81530c36 0x8c4018817f0566 0x29b409d82d7190e)) (q (w 0x9c00180010596 0x5e00b833e8063 0x4201dc6170031 0x1b0c36c832902fe) (w 0x84018833d0daa 0xc04080270002 0x3dc3cc89188023 0x15c02c403180ba))) (q (q (w 0xc4c01880271886 0x440138003067a 0x25e2008c03b107e 0x84c0c98829186a) (w 0x208c146854709ca 0x74c000805d0c86 0x1cda018c00309f2 0x741b38549049e)) (q (w 0x7140e980310fbe 0x1ea00ec00309f2 0x74585801f0e92 0x6600c803b0022) (w 0xcf42f9860b1981 0x20fc3a48031806e 0xec0088b0b003e 0xf8c14740198032)))) (q (q (q (w 0x70412a82b11736 0xc4c22980f7038e 0x2c2c00f8003067a 0x1d2401d883f0946) (w 0xc404080110032 0x4400f8b0b0e92 0xac008c03b107e 0xaf404180768033)) (q (w 0xc0568001037e 0x27b2015c7490022 0x724014847908fa 0x40df813f0106) (w 0x27b401440318006 0xc458581bf0106 0x5600180150c2e 0x41c39785ff08f1))) (q (q (w 0x2140ab8c1b0392 0x75c0bb80e3057a 0xc600180ad0002 0xb14031808518d1) (w 0x1a8c0148905037e 0xc6018800303aa 0x1a7435986a1002d 0x6b40e0831317c6)) (q (w 0xc404181f50036 0xac00080150032 0x463a480030022 0xd200ac41d023d) (w 0x24fa00bc61700ba 0x7e427c80dd040a 0x1ac01e40198006 0x1864028801c8037)))))) (q (q (q (q (q (w 0x5c012401d8006 0x35a00bc0030042 0x49a010c237118e 0x44012cacb001a) (w 0x40b880208057 0xae00b802b17aa 0x51c0008bd50041 0x5c008802b0286)) (q (w 0x5bc65d868e802f 0x2fc2010c1af1596 0x5c01088bf02e6 0x2a00bc0110002) (w 0x4400081870042 0x92005c017003a 0xcac5f34017828e 0xa40088001002e))) (q (q (w 0x185c00e801102e6 0x32ec0bc400b8016 0xc0008acb001a 0x326454c400d8022) (w 0x224000800d17aa 0x185c005812f0032 0x340b88c14802f 0x2c0978017003a)) (q (w 0x19f40328c9c8017 0x2b2c0a38cbb0252 0x3600f80110292 0xc031805d0071) (w 0xc019802e802f 0x7600580a68033 0x28b2010c0210021 0x12740698479115a)))) (q (q (q (w 0x2b2c0a3800302e6 0x62012c0110292 0x2b2c01280171976 0x8411b80110292) (w 0xb406a40178002 0x66001801102e6 0x440b9801b0d3d 0x2a5a00dc0011626)) (q (w 0x27f400d87b3188e 0x2f540008019003e 0x7a00cc00b002e 0x2f5400c81310abe) (w 0x400580170006 0x3200bc001003a 0x2c565802103ce 0x360088017004e))) (q (q (w 0x2f5454b808312c9 0xdfc0068075182a 0x2e0058017025e 0x2b2c48d80711051) (w 0xc30b80110292 0x5cc002400d8016 0x3430b80010022 0x8c60a40018016)) (q (w 0x1a8a000c00d0002 0x33423c81d5002a 0x2b2c0cd812b182a 0x214400380450392) (w 0x20c04282c505c6 0xaf43f1806300ba 0x405680e3037e 0xd4c000c0110006))))) (q (q (q (q (w 0x1600480008007 0x2003c3510001 0x3c000400986ba 0x3600980008017) (w 0x2007c34f0001 0x1e2400040118e1e 0x1400681168027 0x159400040158016)) (q (w 0x2c0dc8060802f 0x3c003800d000a 0x36404184aa8033 0x2a7409780650252) (w 0x1e441d7868f0032 0x2c0dc8785002e 0x1c000800d000a 0x2d140004019801e))) (q (q (w 0x6e44a187848037 0x3c00380010906 0x1cc420a865e803b 0x15143ce801d09c6) (w 0xe4c00d82090f1a 0x1e440dc8785075e 0x240018019002e 0xe0078001000e)) (q (w 0x106c0ff80db0645 0x246c02b86cf0dde 0x6e43c2837f0f02 0x4009801100ca) (w 0x1cc2004c00f000e 0xfdc4868c2509be 0x15143c683730822 0x1e14260801d0f3a)))) (q (q (w 0x6400b87910372 0x1c00080110026 0x2e345034011801e 0x4bc09480d90106) (w 0x1b403780090022 0x1e1400180650486 0x2c00b87910372 0x1c000800d000a)) (q (w 0x8440084003801e 0xebc63c806900ce 0x16c5eb81b90f0a 0x1e44001803f0f02) (w 0x40058019002e 0x3c0038005002a 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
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
  intro h31 h32 h39 h48 h55 h59 h61 h62 h75 h79 h95 h96 h112 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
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
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3392 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2576964 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z1094 18),(R u48 Z2025 48),(R u128 Z3114 128)⟩,⟨Z353,Z1288,(R u48 Z2228 48),Z3773⟩,⟨Z664,Z1478,Z2541,Z3959⟩,⟨Z937,(R Z1794 u103 103),(R u62 Z2767 62),Z4082⟩⟩,⟨⟨(R u1 Z101 1),(R (R (R Z1155 u31 31) u55 55) u151 151),Z2089,Z3324⟩,⟨(R u1 Z424 1),(R u82 Z1332 82),(R Z2275 u112 112),Z3898⟩,⟨(R u79 Z752 79),(R u62 Z1510 62),Z2624,Z4004⟩,⟨Z967,(R u98 Z1837 98),(R (R (R Z2883 u55 55) u64 64) u184 184),Z4116⟩⟩,⟨⟨(R u1 Z211 1),(R u32 Z1202 32),(R u34 Z2119 34),Z3503⟩,⟨Z522,(R (R (R Z1392 u75 75) u95 95) u123 123),(R u48 Z2331 48),Z3918⟩,⟨(R u48 (R u32 Z797 32) 48),(R (R (R u32 (R Z1631 u31 31) 32) u64 64) u160 160),Z2671,Z4024⟩,⟨Z1023,(R Z1901 u103 103),(R (R Z2959 u123 123) u125 125),Z4143⟩⟩,⟨⟨(R Z296 u66 66),Z1254,Z2170,Z3635⟩,⟨(R Z640 u15 15),Z1424,(R u48 Z2448 48),Z3938⟩,⟨(R u82 Z901 82),(R u98 Z1736 98),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4045⟩,⟨Z1063,(R u98 Z1950 98),(R Z3016 u126 126),Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u82 Z1109 82),(R u48 Z2031 48),(R u62 Z3195 62)⟩,⟨Z380,(R u18 Z1299 18),(R u48 Z2235 48),Z3800⟩,⟨(R Z695 u142 142),(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3984⟩,⟨Z948,(R u34 Z1801 34),Z2782,Z4089⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1179 u95 95) u119 119),Z2096,Z3357⟩,⟨(R u65 Z441 65),Z1343,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3902⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R u62 (R u32 Z1515 32) 62),(R (R Z2642 u119 119) u123 123),Z4008⟩,⟨(R u18 Z981 18),Z1852,(R u128 Z2903 128),Z4120⟩⟩,⟨⟨(R u65 Z227 65),Z1214,(R u34 Z2131 34),Z3524⟩,⟨Z604,(R u32 Z1399 32),(R u62 (R u48 Z2341 48) 62),Z3923⟩,⟨Z814,(R u34 (R u1 Z1668 1) 34),Z2680,Z4029⟩,⟨Z1037,(R u34 Z1911 34),(R (R Z2964 u123 123) u125 125),Z4147⟩⟩,⟨⟨(R u39 Z307 39),Z1262,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3642⟩,⟨(R u79 Z648 79),Z1436,(R (R (R u48 (R Z2458 u47 47) 48) u64 64) u176 176),Z3944⟩,⟨(R u82 Z907 82),(R u98 Z1742 98),Z2733,Z4051⟩,⟨Z1070,(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z3086,Z1070⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1121 82),Z2065,(R (R (R u62 (R Z3199 u61 61) 62) u64 64) u190 190)⟩,⟨Z403,(R u82 Z1316 82),(R u48 Z2242 48),Z3847⟩,⟨Z709,(R (R Z1499 u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),Z3991⟩,⟨Z952,(R u34 Z1813 34),(R Z2805 u126 126),Z4094⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1184 32),Z2103,Z3449⟩,⟨(R Z455 u75 75),(R (R (R Z1364 u31 31) u59 59) u155 155),Z2320,Z3908⟩,⟨(R u32 Z789 32),(R (R Z1552 u96 96) u126 126),Z2652,Z4012⟩,⟨(R u82 Z998 82),(R u39 Z1867 39),Z2922,Z4126⟩⟩,⟨⟨(R u65 Z237 65),Z1227,(R u98 Z2148 98),Z3553⟩,⟨(R Z612 u75 75),Z1404,(R u62 (R u48 Z2345 48) 62),Z3929⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 (R u65 Z1694 65) 98),Z2697,Z4034⟩,⟨Z1044,(R u34 Z1922 34),(R u62 Z2971 62),Z4153⟩⟩,⟨⟨(R u79 Z328 79),Z1268,Z2198,Z3670⟩,⟨Z653,Z1447,Z2499,Z3950⟩,⟨(R u82 Z914 82),Z1756,(R Z2749 u119 119),Z4057⟩,⟨Z1076,Z2011,(R (R (R Z3093 u59 59) u64 64) u188 188),Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1141,Z2080,(R u128 (R (R (R Z3316 u96 96) u112 112) u126 126) 128)⟩,⟨(R u1 Z417 1),(R u82 Z1325 82),Z2257,Z3866⟩,⟨Z719,(R u32 Z1503 32),(R (R (R Z2615 u55 55) u59 59) u179 179),Z3997⟩,⟨Z962,(R u98 Z1827 98),Z2875,Z4098⟩⟩,⟨⟨(R Z190 u66 66),(R u32 Z1196 32),Z2114,Z3493⟩,⟨(R Z510 u66 66),(R (R Z1388 u75 75) u95 95),(R Z2327 u125 125),Z3913⟩,⟨(R u48 (R u32 Z793 32) 48),(R u32 Z1623 32),Z2656,Z4018⟩,⟨(R u82 Z1008 82),Z1887,(R (R (R Z2935 u59 59) u61 61) u185 185),Z4130⟩⟩,⟨⟨Z275,Z1242,(R u98 Z2157 98),Z3587⟩,⟨Z618,(R u32 Z1412 32),(R (R Z2378 u112 112) u126 126),Z3934⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1730 98),Z2707,Z4040⟩,⟨Z1052,(R u98 Z1942 98),Z2989,Z4158⟩⟩,⟨⟨(R u79 Z334 79),Z1280,(R (R (R Z2221 u75 75) u111 111) u123 123),Z3706⟩,⟨(R u79 Z658 79),(R (R (R Z1469 u31 31) u61 61) u157 157),Z2525,Z3955⟩,⟨Z924,Z1770,Z2753,Z4061⟩,⟨(R u18 Z1083 18),(R u39 Z2017 39),(R u128 Z3109 128),(R u18 Z1083 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1103 82),(R u48 Z2026 48),(R u128 Z3115 128)⟩,⟨Z362,(R u18 Z1290 18),(R u48 Z2229 48),Z3774⟩,⟨Z669,Z1481,(R u34 (R u18 Z2551 18) 34),Z3981⟩,⟨Z938,(R Z1795 u103 103),(R u62 Z2768 62),Z4083⟩⟩,⟨⟨(R u1 Z102 1),Z1161,Z2091,Z3325⟩,⟨(R u1 Z426 1),(R u82 Z1334 82),Z2276,Z3899⟩,⟨(R (R u79 (R Z771 u75 75) 79) u95 95),(R u32 Z1512 32),Z2630,Z4005⟩,⟨Z970,(R u98 Z1838 98),(R (R (R Z2884 u55 55) u64 64) u184 184),Z4117⟩⟩,⟨⟨(R u1 Z212 1),Z1205,(R u34 Z2122 34),Z3505⟩,⟨Z528,(R (R (R Z1393 u75 75) u95 95) u123 123),(R u62 (R u48 Z2332 48) 62),Z3920⟩,⟨(R u79 Z804 79),Z1659,Z2673,Z4026⟩,⟨Z1025,Z1905,(R (R Z2960 u123 123) u125 125),Z4144⟩⟩,⟨⟨(R Z298 u66 66),Z1256,Z2172,Z3637⟩,⟨(R u79 Z645 79),Z1428,(R u48 Z2450 48),Z3941⟩,⟨(R u82 Z902 82),(R u98 Z1737 98),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4046⟩,⟨Z1064,(R u39 Z1959 39),(R Z3017 u126 126),Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1113 82),Z2053,(R u62 Z3196 62)⟩,⟨Z400,(R u18 Z1302 18),(R u48 Z2236 48),Z3813⟩,⟨Z701,(R (R Z1496 u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),Z3985⟩,⟨Z949,(R u34 Z1802 34),Z2783,Z4090⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1180 u95 95) u119 119),Z2097,Z3441⟩,⟨(R u65 Z449 65),Z1344,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3904⟩,⟨(R (R (R u79 (R Z775 u75 75) 79) u95 95) u111 111),(R u62 (R u32 Z1516 32) 62),(R (R Z2645 u119 119) u123 123),Z4009⟩,⟨(R u18 Z983 18),(R u39 Z1854 39),(R Z2908 u119 119),Z4121⟩⟩,⟨⟨(R u65 Z231 65),Z1215,(R u34 Z2132 34),Z3525⟩,⟨Z607,(R u32 Z1400 32),(R u48 Z2342 48),Z3924⟩,⟨(R (R Z829 u96 96) u112 112),(R u34 (R u1 Z1669 1) 34),Z2681,Z4030⟩,⟨Z1038,(R u34 Z1916 34),Z2965,Z4148⟩⟩,⟨⟨(R u39 Z310 39),Z1264,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3644⟩,⟨Z650,Z1440,(R (R (R u48 (R Z2459 u47 47) 48) u64 64) u176 176),Z3945⟩,⟨(R u82 Z909 82),(R u98 (R Z1745 u66 66) 98),Z2745,Z4052⟩,⟨Z1072,(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),Z3087,Z1072⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1129,Z2070,(R (R (R u62 (R Z3200 u61 61) 62) u64 64) u190 190)⟩,⟨Z404,(R u82 Z1319 82),Z2247,Z3848⟩,⟨Z713,Z1500,Z2594,Z3992⟩,⟨Z953,(R u34 Z1814 34),Z2859,Z4095⟩⟩,⟨⟨(R Z165 u2 2),(R u32 Z1187 32),Z2106,Z3488⟩,⟨Z486,(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R Z2323 u111 111) u125 125),Z3910⟩,⟨(R u48 Z790 48),(R u32 Z1617 32),Z2653,Z4013⟩,⟨(R u82 Z999 82),(R u39 Z1868 39),Z2932,Z4127⟩⟩,⟨⟨(R u65 Z238 65),(R Z1234 u96 96),(R u98 Z2151 98),Z3559⟩,⟨(R Z613 u75 75),(R u32 Z1406 32),Z2362,Z3930⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 (R u65 Z1695 65) 98),Z2699,Z4036⟩,⟨Z1046,(R u98 Z1936 98),(R u62 Z2972 62),Z4154⟩⟩,⟨⟨Z329,Z1273,(R (R Z2217 u111 111) u123 123),Z3697⟩,⟨Z654,Z1452,Z2511,Z3951⟩,⟨(R u82 (R Z916 u66 66) 82),(R u39 Z1763 39),(R (R Z2750 u119 119) u125 125),Z4058⟩,⟨(R u18 Z1077 18),(R u48 (R u39 Z2013 39) 48),(R (R (R Z3094 u59 59) u64 64) u188 188),(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z1151 u31 31) u55 55) u151 151),Z2083,Z3317⟩,⟨(R u1 Z420 1),(R u82 Z1328 82),Z2258,Z3868⟩,⟨Z721,(R u62 (R u32 Z1504 32) 62),(R (R (R Z2616 u55 55) u59 59) u179 179),Z3998⟩,⟨Z963,(R u98 Z1828 98),Z2878,Z4099⟩⟩,⟨⟨(R Z191 u66 66),(R u32 Z1197 32),Z2115,Z3495⟩,⟨(R Z511 u66 66),(R (R Z1389 u95 95) u123 123),(R (R Z2328 u111 111) u125 125),Z3914⟩,⟨(R u32 Z794 32),(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),Z2664,Z4020⟩,⟨(R u82 Z1009 82),Z1898,(R (R (R Z2938 u59 59) u61 61) u185 185),Z4131⟩⟩,⟨⟨Z288,Z1247,(R u98 Z2158 98),Z3613⟩,⟨Z625,(R u32 Z1413 32),(R (R Z2379 u112 112) u126 126),Z3935⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1731 98),Z2710,Z4042⟩,⟨Z1053,(R u98 Z1944 98),Z2994,Z4159⟩⟩,⟨⟨(R u79 Z340 79),Z1282,(R (R (R Z2222 u75 75) u111 111) u123 123),Z3726⟩,⟨(R u79 Z659 79),(R (R (R Z1470 u31 31) u61 61) u157 157),Z2537,Z3956⟩,⟨Z926,Z1780,(R u62 Z2755 62),Z4062⟩,⟨(R u18 Z1087 18),(R u48 (R u39 Z2019 39) 48),(R u128 Z3110 128),(R u18 Z1087 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1107 82),(R u48 Z2028 48),(R Z3121 u123 123)⟩,⟨(R Z377 u136 136),(R u18 Z1293 18),(R u48 Z2230 48),Z3794⟩,⟨Z671,Z1490,(R u34 (R u18 Z2557 18) 34),Z3982⟩,⟨Z940,Z1799,(R u62 Z2773 62),Z4084⟩⟩,⟨⟨(R u1 Z103 1),Z1167,Z2093,Z3327⟩,⟨(R u65 Z437 65),Z1337,Z2281,Z3900⟩,⟨(R (R u79 (R Z772 u75 75) 79) u111 111),(R u62 (R u32 Z1513 32) 62),Z2636,Z4006⟩,⟨(R u18 Z971 18),(R u98 Z1839 98),(R u128 Z2896 128),Z4118⟩⟩,⟨⟨(R u1 Z213 1),Z1211,(R u34 Z2125 34),Z3517⟩,⟨Z532,Z1394,(R u48 Z2333 48),Z3921⟩,⟨(R u79 Z805 79),(R u34 (R u1 Z1663 1) 34),Z2678,Z4027⟩,⟨Z1027,(R u34 Z1906 34),(R (R Z2961 u123 123) u125 125),Z4145⟩⟩,⟨⟨Z300,Z1259,Z2179,Z3639⟩,⟨(R u79 Z646 79),Z1429,(R u48 Z2453 48),Z3942⟩,⟨(R u82 Z903 82),(R u98 Z1739 98),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4047⟩,⟨Z1065,(R u39 Z1962 39),Z3071,Z1065⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1115 82),(R (R Z2059 u103 103) u112 112),(R u62 Z3197 62)⟩,⟨Z401,(R u18 Z1303 18),(R u48 Z2240 48),Z3816⟩,⟨Z704,(R (R Z1497 u95 95) u125 125),(R u98 (R u82 Z2583 82) 98),Z3986⟩,⟨Z950,(R u34 Z1810 34),Z2789,Z4092⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1181 u95 95) u119 119),Z2100,Z3446⟩,⟨(R u65 Z450 65),Z1349,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3905⟩,⟨(R (R (R u79 (R Z776 u75 75) 79) u95 95) u111 111),Z1532,(R (R Z2646 u119 119) u123 123),Z4010⟩,⟨(R u18 Z985 18),(R u39 Z1855 39),Z2912,Z4122⟩⟩,⟨⟨(R u65 Z232 65),Z1218,(R u34 Z2134 34),Z3546⟩,⟨Z610,(R u32 Z1401 32),(R u62 (R u48 Z2343 48) 62),Z3926⟩,⟨Z830,(R u98 (R u65 Z1689 65) 98),Z2682,Z4031⟩,⟨Z1039,(R u34 Z1917 34),(R u62 Z2966 62),Z4149⟩⟩,⟨⟨(R u39 Z316 39),Z1265,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3661⟩,⟨Z651,(R Z1442 u96 96),(R (R (R u48 (R Z2460 u47 47) 48) u64 64) u176 176),Z3947⟩,⟨(R u82 Z910 82),Z1746,(R (R Z2747 u119 119) u125 125),Z4054⟩,⟨Z1074,(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),Z3091,Z1074⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1130,Z2076,(R (R (R u62 (R Z3201 u61 61) 62) u64 64) u190 190)⟩,⟨Z405,(R u82 Z1322 82),Z2252,Z3849⟩,⟨Z716,(R u32 Z1501 32),Z2597,Z3995⟩,⟨Z960,(R Z1824 u164 164),Z2871,Z4096⟩⟩,⟨⟨Z172,(R u32 Z1190 32),Z2109,Z3489⟩,⟨Z497,(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R Z2325 u111 111) u125 125),Z3911⟩,⟨(R u32 Z791 32),(R u32 Z1618 32),Z2654,Z4014⟩,⟨(R u82 Z1000 82),Z1877,(R (R (R Z2933 u59 59) u61 61) u185 185),Z4128⟩⟩,⟨⟨(R u65 Z239 65),Z1235,(R u98 Z2152 98),Z3561⟩,⟨(R Z615 u75 75),(R u32 Z1407 32),Z2364,Z3932⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1719 34),Z2700,Z4037⟩,⟨Z1048,(R u98 Z1937 98),(R u62 Z2977 62),Z4155⟩⟩,⟨⟨(R u79 Z331 79),Z1274,(R (R Z2218 u75 75) u111 111),Z3703⟩,⟨(R u79 Z656 79),Z1455,Z2512,Z3953⟩,⟨Z917,(R u39 Z1764 39),(R Z2751 u125 125),Z4059⟩,⟨(R u18 Z1081 18),(R u39 Z2014 39),(R (R (R Z3096 u59 59) u64 64) u188 188),(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z1153 u31 31) u55 55) u151 151),Z2086,Z3318⟩,⟨(R u1 Z421 1),(R u82 Z1329 82),Z2259,Z3895⟩,⟨Z722,(R u62 Z1507 62),(R (R (R Z2619 u55 55) u59 59) u179 179),Z4002⟩,⟨Z964,(R u98 Z1829 98),(R (R (R Z2880 u55 55) u64 64) u184 184),Z4100⟩⟩,⟨⟨(R u1 Z206 1),(R u32 Z1199 32),Z2116,Z3496⟩,⟨Z515,(R (R (R Z1390 u75 75) u95 95) u123 123),Z2329,Z3915⟩,⟨(R u48 Z795 48),(R (R (R u32 (R Z1629 u31 31) 32) u64 64) u160 160),Z2665,Z4021⟩,⟨(R u82 Z1011 82),(R Z1899 u103 103),Z2946,Z4141⟩⟩,⟨⟨Z289,Z1248,(R u98 Z2160 98),Z3632⟩,⟨Z628,Z1418,(R (R Z2381 u112 112) u126 126),Z3936⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1732 98),Z2719,Z4043⟩,⟨Z1057,(R u98 Z1948 98),Z2995,Z4160⟩⟩,⟨⟨(R u79 Z343 79),Z1285,Z2223,Z3756⟩,⟨(R u79 Z660 79),(R (R (R Z1471 u31 31) u61 61) u157 157),Z2538,Z3957⟩,⟨Z934,Z1781,(R u62 Z2761 62),Z4063⟩,⟨(R u18 Z1088 18),(R u48 (R u39 Z2020 39) 48),Z3111,(R u18 Z1088 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1108 82),(R u48 Z2029 48),(R u62 Z3194 62)⟩,⟨(R Z378 u136 136),(R u18 Z1297 18),Z2233,Z3799⟩,⟨(R Z694 u142 142),(R Z1494 u95 95),(R u34 (R u18 Z2560 18) 34),Z3983⟩,⟨Z941,(R u34 Z1800 34),Z2776,Z4088⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z1177 u95 95) u119 119),Z2094,Z3328⟩,⟨(R u65 Z440 65),Z1341,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3901⟩,⟨(R (R (R u79 (R Z773 u75 75) 79) u95 95) u111 111),(R u32 Z1514 32),(R (R Z2641 u119 119) u123 123),Z4007⟩,⟨(R u18 Z973 18),(R u98 Z1841 98),(R u128 Z2900 128),Z4119⟩⟩,⟨⟨(R u65 Z225 65),Z1212,(R u34 Z2128 34),Z3521⟩,⟨Z565,(R u32 Z1395 32),(R u62 Z2339 62),Z3922⟩,⟨(R u79 Z808 79),(R u34 (R u1 Z1666 1) 34),Z2679,Z4028⟩,⟨Z1032,(R u34 Z1910 34),(R Z2963 u125 125),Z4146⟩⟩,⟨⟨(R u39 Z304 39),Z1260,Z2185,Z3641⟩,⟨(R u79 Z647 79),Z1430,(R (R (R u48 (R Z2456 u47 47) 48) u64 64) u176 176),Z3943⟩,⟨(R u82 Z906 82),(R u98 Z1740 98),Z2732,Z4048⟩,⟨Z1069,(R u39 Z1971 39),Z3085,Z1069⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u82 Z1120 82),Z2064,(R (R (R u62 (R Z3198 u61 61) 62) u64 64) u190 190)⟩,⟨Z402,(R u18 Z1306 18),(R u48 Z2241 48),Z3823⟩,⟨Z707,(R Z1498 u125 125),(R u98 (R u82 Z2586 82) 98),Z3990⟩,⟨Z951,(R u34 Z1811 34),(R Z2804 u126 126),Z4093⟩⟩,⟨⟨(R u65 Z127 65),Z1182,Z2102,Z3447⟩,⟨(R u65 Z452 65),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2309,Z3907⟩,⟨Z777,Z1534,Z2647,Z4011⟩,⟨(R u82 Z997 82),(R u39 Z1866 39),Z2921,Z4125⟩⟩,⟨⟨(R u65 Z233 65),Z1224,(R u98 Z2145 98),Z3547⟩,⟨Z611,Z1403,(R u48 Z2344 48),Z3927⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 (R u65 Z1692 65) 98),Z2696,Z4032⟩,⟨Z1043,(R u34 Z1918 34),Z2969,Z4150⟩⟩,⟨⟨(R u39 Z319 39),Z1267,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3665⟩,⟨Z652,(R Z1446 u96 96),Z2488,Z3948⟩,⟨(R u82 Z912 82),(R u39 Z1751 39),(R (R Z2748 u119 119) u125 125),Z4055⟩,⟨Z1075,(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),(R (R (R Z3092 u59 59) u64 64) u188 188),Z1075⟩⟩⟩,⟨⟨⟨Z88,Z1132,Z2077,(R u128 (R u127 Z3295 127) 128)⟩,⟨Z406,(R u82 Z1323 82),Z2253,Z3854⟩,⟨Z718,(R u32 Z1502 32),Z2598,Z3996⟩,⟨Z961,(R u98 Z1826 98),Z2872,Z4097⟩⟩,⟨⟨Z185,(R u32 Z1191 32),Z2112,Z3491⟩,⟨(R Z509 u66 66),Z1369,(R (R Z2326 u111 111) u125 125),Z3912⟩,⟨(R u48 Z792 48),(R u32 Z1620 32),Z2655,Z4017⟩,⟨(R u82 Z1007 82),Z1886,(R (R (R Z2934 u59 59) u61 61) u185 185),Z4129⟩⟩,⟨⟨Z244,Z1236,(R u98 Z2154 98),Z3582⟩,⟨(R Z616 u75 75),(R u32 Z1411 32),(R (R Z2376 u112 112) u126 126),Z3933⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R Z1729 u2 2) 34),Z2706,Z4039⟩,⟨Z1051,(R u98 Z1938 98),(R u62 Z2978 62),Z4156⟩⟩,⟨⟨Z332,Z1277,(R (R (R Z2219 u75 75) u111 111) u123 123),Z3704⟩,⟨(R u79 Z657 79),Z1464,Z2513,Z3954⟩,⟨Z922,(R u39 Z1765 39),(R (R Z2752 u119 119) u125 125),Z4060⟩,⟨(R u18 Z1082 18),(R u48 (R u39 Z2016 39) 48),(R u128 Z3108 128),(R u18 Z1082 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z1154 u31 31) u55 55) u151 151),Z2088,Z3323⟩,⟨(R u1 Z423 1),(R u82 Z1331 82),(R Z2270 u112 112),Z3896⟩,⟨Z723,(R u62 Z1509 62),(R (R (R Z2620 u55 55) u59 59) u179 179),Z4003⟩,⟨Z966,(R u98 Z1836 98),(R (R (R Z2881 u55 55) u64 64) u184 184),Z4114⟩⟩,⟨⟨(R u1 Z207 1),(R u32 Z1200 32),Z2117,Z3498⟩,⟨Z516,(R (R Z1391 u75 75) u123 123),(R u48 Z2330 48),Z3916⟩,⟨(R u48 (R u32 Z796 32) 48),(R (R (R u32 (R Z1630 u31 31) 32) u64 64) u160 160),Z2670,Z4023⟩,⟨(R u82 Z1012 82),(R Z1900 u103 103),Z2958,Z4142⟩⟩,⟨⟨Z293,Z1251,(R u98 Z2161 98),Z3633⟩,⟨(R Z639 u15 15),Z1423,(R u48 Z2446 48),Z3937⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1735 98),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4044⟩,⟨Z1058,(R u98 Z1949 98),Z3001,Z4162⟩⟩,⟨⟨(R Z349 u103 103),Z1286,(R u48 Z2224 48),Z3765⟩,⟨Z663,(R (R (R Z1473 u31 31) u61 61) u157 157),Z2539,Z3958⟩,⟨Z935,Z1792,(R u62 Z2762 62),Z4081⟩,⟨(R u18 Z1089 18),(R u39 Z2021 39),Z3113,(R u18 Z1089 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
