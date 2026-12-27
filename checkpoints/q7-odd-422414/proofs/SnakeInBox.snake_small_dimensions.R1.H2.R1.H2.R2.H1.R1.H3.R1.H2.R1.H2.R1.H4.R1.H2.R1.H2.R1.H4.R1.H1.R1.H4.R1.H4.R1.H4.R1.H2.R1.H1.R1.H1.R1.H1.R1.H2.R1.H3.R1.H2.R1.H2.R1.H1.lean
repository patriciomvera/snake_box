import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s2526713 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 95669055742090) (lf 120410953392339) (lf 102264245534736)) (node (lf 96216999387271) (lf 12416622771) (lf 1794139) (lf 126457662455886)) (node (lf 118209782145159) (lf 32989308665882) (lf 1941613) (lf 118209782145159)) (node (lf 2214830097) (lf 598087) (lf 7315628093) (lf 2214830097))) (node (node (lf 13355835527) (lf 26941189349391) (lf 7852499029) (lf 119856968712216)) (node (lf 1204243) (lf 30790016876566) (lf 761933) (lf 1884262)) (node (lf 101715094446217) (lf 4094124061) (lf 1974508) (lf 101715094446217)) (node (lf 88521156264080) (lf 1486230763086635018) (lf 3178789) (lf 88521156264080))) (node (node (lf 13624254603) (lf 62126769446959) (lf 48384350765078) (lf 136349911810076)) (node (lf 7748434236364146507923) (lf 66524816023607) (lf 57731273482279) (lf 7748434236364146507923)) (node (lf 6107127827) (lf 35737953509409) (lf 1099011914909499570) (lf 6107127827)) (node (lf 10847144912192706764806) (lf 15906611405) (lf 3178821) (lf 10847144912192706764806))) (node (node (lf 112711552868493) (lf 102816619602099) (lf 66526426882073) (lf 119859250413626)) (node (lf 5838675991) (lf 136901614297241) (lf 66528037642313) (lf 5838675991)) (node (lf 103914654638221) (lf 14228750536) (lf 66527500640313) (lf 103914654638221)) (node (lf 7046832169) (lf 647241) (lf 3309923) (lf 7046832169)))) (node (node (node (lf 9799024774) (lf 4094009387) (lf 133605361377491) (lf 119856431841296)) (node (lf 113811198697607) (lf 12685090997) (lf 50583642390554) (lf 136353267253326)) (node (lf 963870386017198214) (lf 12685107371) (lf 1639371844329504812) (lf 963870386017198214)) (node (lf 270361) (lf 598025) (lf 7248511036) (lf 270361))) (node (node (lf 84122371432583) (lf 26391433494542) (lf 16443416787) (lf 133051108442136)) (node (lf 5570224147) (lf 101717107859607) (lf 121510666338508) (lf 1966192)) (node (lf 119309428072601) (lf 4094074909) (lf 64329148424243) (lf 119309428072601)) (node (lf 160532187676712) (lf 120410282221707) (lf 3326245) (lf 160532187676712))) (node (node (lf 11476885643) (lf 62126769446953) (lf 119311441748119) (lf 102266795671606)) (node (lf 117108257235091) (lf 66524816023605) (lf 128108608643239) (lf 117108257235091)) (node (lf 85232590957988797898440714) (lf 35737886392352) (lf 66528306159669) (lf 85232590957988797898440714)) (node (lf 127005875314855) (lf 1695823) (lf 3342661) (lf 127005875314855))) (node (node (lf 1171471) (lf 102816619585683) (lf 5973286937) (lf 133053390143546)) (node (lf 47832446984211) (lf 106115288604825) (lf 136905372803303) (lf 47832446984211)) (node (lf 8117288054694580748428) (lf 118211393167559) (lf 66527433523256) (lf 8117288054694580748428)) (node (lf 15637749927) (lf 925769) (lf 3244397) (lf 15637749927)))) (node (node (node (lf 4764852231) (lf 7315365933) (lf 981902380739747986) (lf 133050571571216)) (node (lf 1187857) (lf 16443220149) (lf 990912328639266970) (lf 131955757547606)) (node (lf 3246879176145877778440) (lf 846779546229620890) (lf 15906472108) (lf 3246879176145877778440)) (node (lf 2214830105) (lf 13490512009) (lf 3227907) (lf 2214830105))) (node (node (lf 1138699) (lf 11745444006) (lf 14564368533) (lf 105563585773596)) (node (lf 12013707411) (lf 828762948696850582) (lf 6241853473) (lf 136355548954736)) (node (lf 7969822186296669536392) (lf 106115557187741) (lf 16443662563) (lf 7969822186296669536392)) (node (lf 12081004712) (lf 1679437) (lf 3309867) (lf 12081004712))) (node (node (lf 86321394720907) (lf 32439284441139) (lf 118761685926038) (lf 119858981978166)) (node (lf 99516339658901) (lf 106115288719541) (lf 127558852821158) (lf 99516339658901)) (node (lf 120407060603019) (lf 106115490054304) (lf 136905641320661) (lf 120407060603019)) (node (lf 127005875298439) (lf 43435675926542) (lf 3162443) (lf 127005875298439))) (node (node (lf 3154239499) (lf 1089973376486105234) (lf 136903762043093) (lf 119859653066816)) (node (lf 47832446984199) (lf 7084382990303170461848) (lf 136904835915945) (lf 47832446984199)) (node (lf 8117414157133615890572) (lf 118210990497927) (lf 136905574121656) (lf 8117414157133615890572)) (node (lf 32438747504683) (lf 63228026200147) (lf 3342709) (lf 32438747504683)))) (node (node (node (lf 11208302727) (lf 15906349229) (lf 1744981) (lf 102264782405656)) (node (lf 79724123619464) (lf 31339772796951) (lf 761947) (lf 1785946)) (node (lf 119307817394327) (lf 4362575931) (lf 7584161841) (lf 119307817394327)) (node (lf 88521223381137) (lf 1044953874296258696) (lf 3244303) (lf 88521223381137))) (node (node (lf 2885902347) (lf 96218677297294) (lf 9003002018649834406036) (lf 126454307012636)) (node (lf 14161207443) (lf 35737953558581) (lf 23757373539) (lf 14161207443)) (node (lf 3959660571) (lf 106115557073053) (lf 16309313747) (lf 3959660571)) (node (lf 56628540203047) (lf 7315628109) (lf 3211577) (lf 56628540203047))) (node (node (lf 112710479093899) (lf 63225878470707) (lf 5973401685) (lf 136351656640566)) (node (lf 1237015) (lf 106115288719513) (lf 66528037642343) (lf 1237015)) (node (lf 1286173) (lf 178126521466952) (lf 134706416484532) (lf 1286173)) (node (lf 3288670247) (lf 13893189774) (lf 3293523) (lf 3288670247))) (node (node (lf 5301985295) (lf 4094107701) (lf 136903762026649) (lf 133053792796736)) (node (lf 100615582834823) (lf 33539064487979) (lf 1117024664621465800) (lf 100615582834823)) (node (lf 2147663886) (lf 127008023044231) (lf 1990875) (lf 2147663886)) (node (lf 96218878664843) (lf 63228026183699) (lf 83572547584016) (lf 96218878664843))))) (node (node (node (node (lf 1138823) (lf 102266125508746) (lf 133605092925651) (lf 105562780467216)) (node (lf 113809185431687) (lf 12685058227) (lf 51133398278171) (lf 1687630)) (node (lf 819738705199775878) (lf 32989308600346) (lf 7584194637) (lf 819738705199775878)) (node (lf 4362346525) (lf 5973286983) (lf 7785513052) (lf 4362346525))) (node (node (lf 11208417415) (lf 26941189316623) (lf 6241820693) (lf 126454038577176)) (node (lf 1812111379) (lf 30239925518358) (lf 761885) (lf 131956831289446)) (node (lf 119307280490633) (lf 4362575925) (lf 1974504) (lf 119307280490633)) (node (lf 105563922071704) (lf 1486237360156401674) (lf 3195173) (lf 105563922071704))) (node (node (lf 10403045515) (lf 62125695688721) (lf 48384350666774) (lf 105564793733166)) (node (lf 10182981059645553156114) (lf 66524279136297) (lf 57181517660230) (lf 10182981059645553156114)) (node (lf 3959644171) (lf 35738154893360) (lf 2007157) (lf 3959644171)) (node (lf 100617059377319) (lf 14832738445) (lf 3195205) (lf 100617059377319))) (node (node (lf 112711552966797) (lf 100617462112403) (lf 8120901717) (lf 126456320278586)) (node (lf 47832447000599) (lf 106115288703129) (lf 66528037642281) (lf 47832447000599)) (node (lf 103914386137229) (lf 1630279) (lf 66528238960728) (lf 103914386137229)) (node (lf 7046897705) (lf 925775) (lf 3211625) (lf 7046897705)))) (node (node (node (lf 1105927) (lf 7315234859) (lf 120410953375891) (lf 126453501706256)) (node (lf 783705509597364358) (lf 12416622741) (lf 50033282596890) (lf 119861129461846)) (node (lf 963870385950048390) (lf 12550824107) (lf 132507057627309) (lf 963870385950048390)) (node (lf 4362346513) (lf 7047159881) (lf 3162371) (lf 4362346513))) (node (node (lf 92919001391241) (lf 25841342136334) (lf 14295916693) (lf 136349643374616)) (node (lf 3422773267) (lf 100617327796375) (lf 121510666338460) (lf 1982578)) (node (lf 6789122479188201341064) (lf 95507501207548606221221916) (lf 63228563054643) (lf 6789122479188201341064)) (node (lf 1417385) (lf 120410416439435) (lf 3162407) (lf 1417385))) (node (node (lf 13624369291) (lf 62126769446929) (lf 119311441649815) (lf 105565330604086)) (node (lf 99516339626131) (lf 66524816023593) (lf 128108608413863) (lf 99516339626131)) (node (lf 102814874558611) (lf 106115557171361) (lf 8121131093) (lf 102814874558611)) (node (lf 100617059360903) (lf 5302214671) (lf 3162439) (lf 100617059360903))) (node (node (lf 1140973575) (lf 133603213631667) (lf 8120901657) (lf 136351925076026)) (node (lf 3691175943) (lf 136902151184553) (lf 132506789404873) (lf 3691175943)) (node (lf 8117414157133615939732) (lf 127007486189767) (lf 136905641238745) (lf 8117414157133615939732)) (node (lf 15637881001) (lf 925713) (lf 3309933) (lf 15637881001)))) (node (node (node (lf 2617434119) (lf 12684992683) (lf 1089988771796639890) (lf 136349106503696)) (node (lf 88520417992841) (lf 16443154581) (lf 1810525) (lf 133055269191766)) (node (lf 101715094462613) (lf 1548349) (lf 1974385) (lf 101715094462613)) (node (lf 2214830097) (lf 15638143177) (lf 3293443) (lf 2214830097))) (node (node (lf 1812062219) (lf 96218677297294) (lf 16443482325) (lf 113260167282716)) (node (lf 14161191059) (lf 101167352037526) (lf 761889) (lf 136355683172466)) (node (lf 7969822190145161576584) (lf 103916399665309) (lf 16443662547) (lf 7969822190145161576584)) (node (lf 1368103) (lf 630859) (lf 3326251) (lf 1368103))) (node (node (lf 95117487743115) (lf 63225610018867) (lf 118761685827734) (lf 126456051843126)) (node (lf 117108525703317) (lf 101717107974297) (lf 127558852591782) (lf 117108525703317)) (node (lf 120409073868947) (lf 12953551008) (lf 136905641320629) (lf 120409073868947)) (node (lf 819750800968704134) (lf 113813078204559) (lf 3244363) (lf 819750800968704134))) (node (node (lf 5301723147) (lf 1482805) (lf 136903762043081) (lf 126456722931776)) (node (lf 84023517546404981246148614) (lf 9150418326558640242840) (lf 136905372803273) (lf 84023517546404981246148614)) (node (lf 1812127759) (lf 127008023109831) (lf 136905573990584) (lf 1812127759)) (node (lf 1342097980676988938) (lf 63228026216531) (lf 3252619) (lf 1342097980676988938)))) (node (node (node (lf 13355786375) (lf 1062952877763674252) (lf 5973385299) (lf 105563317338136)) (node (lf 87970662170764) (lf 31339772698647) (lf 6241869853) (lf 131956025983066)) (node (lf 101715094462601) (lf 33539064504349) (lf 62129655578672) (lf 101715094462601)) (node (lf 106113677893785) (lf 1663051) (lf 3178773) (lf 106113677893785))) (node (node (lf 5033385995) (lf 35737416622125) (lf 1761367) (lf 1277980)) (node (lf 12013756563) (lf 66524279136309) (lf 1884387) (lf 12013756563)) (node (lf 6107144219) (lf 851282596235411612) (lf 16309313715) (lf 6107144219)) (node (lf 56628003266567) (lf 14832738507) (lf 3277113) (lf 56628003266567))) (node (node (lf 112711552835723) (lf 63225878437907) (lf 5973401673) (lf 105565599039546)) (node (lf 1677910035) (lf 136902151184567) (lf 62129454243881) (lf 1677910035)) (node (lf 103914654638235) (lf 1679561) (lf 136355885252788) (lf 103914654638235)) (node (lf 3825541159) (lf 13893157006) (lf 3342675) (lf 3825541159))) (node (node (lf 81605370723237347941498886) (lf 7852204085) (lf 136903761928345) (lf 136352327729216)) (node (lf 118207768879239) (lf 33539064487963) (lf 1080992019110232232) (lf 118207768879239)) (node (lf 1745010702) (lf 963883583378350214) (lf 1990843) (lf 1745010702)) (node (lf 102815948431499) (lf 12470404365078758055954) (lf 85771570872336) (lf 102815948431499))))) (node (node (node (node (lf 1204359) (lf 1417261) (lf 118211795902611) (lf 113259361976336)) (node (lf 113811198713999) (lf 12148170901) (lf 50583642456138) (lf 131955220676686)) (node (lf 963853893275631750) (lf 32438948806682) (lf 7584194605) (lf 963853893275631750)) (node (lf 270365) (lf 729161) (lf 7785513020) (lf 270365))) (node (node (lf 13355901063) (lf 26391433527334) (lf 14564368595) (lf 1245208)) (node (lf 1812127763) (lf 101717107957927) (lf 121510733455517) (lf 133056342933606)) (node (lf 119309428007061) (lf 4362575917) (lf 1990771) (lf 119309428007061)) (node (lf 105563922038928) (lf 120410416455883) (lf 3227941) (lf 105563922038928))) (node (node (lf 11476787339) (lf 35737416605713) (lf 47834259308566) (lf 1425454)) (node (lf 86321931657363) (lf 66524279136281) (lf 57181517430822) (lf 86321931657363)) (node (lf 6107127819) (lf 35738154893344) (lf 8121131123) (lf 6107127819)) (node (lf 127005338443943) (lf 15906480269) (lf 3260741) (lf 127005338443943))) (node (node (lf 918828891648401546) (lf 133602945179827) (lf 5973385241) (lf 1523770)) (node (lf 3691175955) (lf 136902151184565) (lf 13282160193960348811304) (lf 3691175955)) (node (lf 121508719730837) (lf 56630687948871) (lf 66528238960696) (lf 121508719730837)) (node (lf 12416524455) (lf 647185) (lf 3309929) (lf 12416524455)))) (node (node (node (lf 1006706695) (lf 4094042157) (lf 133605092909203) (lf 1179664)) (node (lf 927820697673220230) (lf 16443187381) (lf 14832853203) (lf 126458199326806)) (node (lf 1253401) (lf 12550824091) (lf 16108069068) (lf 1253401)) (node (lf 270353) (lf 14564270279) (lf 3187075) (lf 270353))) (node (node (lf 900812294115631238) (lf 96218744414351) (lf 14832836821) (lf 100066027552796)) (node (lf 5570256915) (lf 101167352135846) (lf 121510666272924) (lf 2031736)) (node (lf 7969714099905612644488) (lf 106115557187765) (lf 63779392733234) (lf 7969714099905612644488)) (node (lf 1482921) (lf 113263389532298) (lf 3162411) (lf 1482921))) (node (node (lf 13624500363) (lf 91882494649641645356941328) (lf 118211661586583) (lf 113261912113206)) (node (lf 117108525670547) (lf 66524816023577) (lf 127008828350631) (lf 117108525670547)) (node (lf 120407060603027) (lf 106115490054304) (lf 8121131061) (lf 120407060603027)) (node (lf 127005875364007) (lf 5302181903) (lf 3293511) (lf 127005875364007))) (node (node (lf 3154255887) (lf 133602945163411) (lf 66526426767385) (lf 113262583201856)) (node (lf 5838659591) (lf 136902151184537) (lf 132506789404841) (lf 5838659591)) (node (lf 8117414157133615939724) (lf 113812943986823) (lf 136904835801273) (lf 8117414157133615939724)) (node (lf 15637749897) (lf 1728595) (lf 3285391) (lf 15637749897)))) (node (node (node (lf 4764917767) (lf 15906218155) (lf 1089990970819895442) (lf 85772107743256)) (node (lf 720655664502898824) (lf 9002857885867424759956) (lf 6241869909) (lf 136353804124246)) (node (lf 119307280507029) (lf 35738222026805) (lf 7584194665) (lf 119307280507029)) (node (lf 2214797329) (lf 14564270217) (lf 3326211) (lf 2214797329))) (node (node (lf 2885804043) (lf 11745443982) (lf 14832803989) (lf 117658213859356)) (node (lf 10403111059) (lf 100617260679318) (lf 729121) (lf 10403111059)) (node (lf 7969822190145161560200) (lf 103916399599773) (lf 16443662515) (lf 7969822190145161560200)) (node (lf 30239724216359) (lf 761933) (lf 3244337) (lf 30239724216359))) (node (node (lf 112709673787531) (lf 63225878454323) (lf 118211594469526) (lf 1490998)) (node (lf 954862087250813074) (lf 136901614297269) (lf 127008761233574) (lf 954862087250813074)) (node (lf 120409073868939) (lf 12953518240) (lf 136905641074869) (lf 120409073868939)) (node (lf 1035923583082487942) (lf 13893189830) (lf 3342667) (lf 1035923583082487942))) (node (node (lf 3154239495) (lf 3825639475) (lf 119311441666201) (lf 1572928)) (node (lf 100615582834835) (lf 9150449853405299277976) (lf 136905372803241) (lf 100615582834835)) (node (lf 2147696662) (lf 118211393151111) (lf 1121530463204868280) (lf 2147696662)) (node (lf 1342104577746755594) (lf 50033618214931) (lf 3187075) (lf 1342104577746755594)))) (node (node (node (lf 10134610055) (lf 1433647) (lf 6241820755) (lf 113259898847256)) (node (lf 87970662170760) (lf 30790016974886) (lf 6241869853) (lf 133055537627226)) (node (lf 119307280507017) (lf 33539064438813) (lf 16175169768) (lf 119307280507017)) (node (lf 106113677893777) (lf 50033081294923) (lf 3211543) (lf 106113677893777))) (node (node (lf 9597722763) (lf 35737416622121) (lf 48934106587159) (lf 131951865233436)) (node (lf 14161240211) (lf 35737953558569) (lf 1982691) (lf 14161240211)) (node (lf 50031738724379) (lf 1581121) (lf 16309182643) (lf 50031738724379)) (node (lf 56628540137479) (lf 15906480331) (lf 3326269) (lf 56628540137479))) (node (node (lf 95118293082253) (lf 11289668611578937106450) (lf 8120901719) (lf 113262180548666)) (node (lf 1677910023) (lf 101717107875993) (lf 66527500755017) (lf 1677910023)) (node (lf 103914386186389) (lf 1745097) (lf 2039929) (lf 103914386186389)) (node (lf 3825606697) (lf 113813011087502) (lf 3211609) (lf 3825606697))) (node (node (lf 96216999387275) (lf 4094074901) (lf 977398781112287384) (lf 117661569302606)) (node (lf 118209782161559) (lf 33539064422427) (lf 1117020816129196200) (lf 118209782161559)) (node (lf 1318945) (lf 1035941177416278150) (lf 1794235) (lf 1318945)) (node (lf 102816082649227) (lf 12470512451469814947858) (lf 95667175669776) (lf 102816082649227))))) (node (node (node (node (lf 1204363) (lf 3288703019) (lf 133604958691475) (lf 117657408552976)) (node (lf 113811198697611) (lf 16443154611) (lf 50583642456090) (lf 133054732320846)) (node (lf 963870386017198226) (lf 12685107379) (lf 7315497005) (lf 963870386017198226)) (node (lf 4362346521) (lf 860233) (lf 7785381948) (lf 4362346521))) (node (node (lf 13356032135) (lf 26391433527310) (lf 14832804051) (lf 131951596797976)) (node (lf 3422740499) (lf 101717107957911) (lf 121510733389981) (lf 136354877866086)) (node (lf 101715631349897) (lf 4362575901) (lf 64329148555347) (lf 101715631349897)) (node (lf 368681) (lf 113813212455051) (lf 3309861) (lf 368681))) (node (node (lf 13624270987) (lf 62126769446957) (lf 119311441748167) (lf 131953073193006)) (node (lf 99516071190675) (lf 35737953542169) (lf 56631426072614) (lf 99516071190675)) (node (lf 6107389979) (lf 35738154827808) (lf 66528306159701) (lf 6107389979)) (node (lf 100616656707719) (lf 1062970472097464460) (lf 3293509) (lf 100616656707719))) (node (node (lf 918828892453707914) (lf 102816485367955) (lf 8120901705) (lf 131953878499386)) (node (lf 5838659603) (lf 136901614280857) (lf 13282196222757367775272) (lf 5838659603)) (node (lf 6936696433977169445004) (lf 12027736546106405347334) (lf 66528238829624) (lf 6936696433977169445004)) (node (lf 11342766217) (lf 925773) (lf 3342697) (lf 11342766217)))) (node (node (node (lf 2617368583) (lf 7315267629) (lf 1089990970954121427) (lf 131951059927056)) (node (lf 927837190347636870) (lf 12685058197) (lf 14698569931) (lf 1753174)) (node (lf 3246879176145877778452) (lf 12550758555) (lf 16108069036) (lf 3246879176145877778452)) (node (lf 532513) (lf 15638012103) (lf 3195139) (lf 532513))) (node (node (lf 900812294652502150) (lf 96218677297294) (lf 16443449557) (lf 102265050841116)) (node (lf 10134659219) (lf 101167352135830) (lf 761945) (lf 133057014022256)) (node (lf 7969822190145161576596) (lf 106115557187757) (lf 63779392602162) (lf 7969822190145161576596)) (node (lf 1482925) (lf 119860459298954) (lf 3244331) (lf 1482925))) (node (node (lf 7453250302387237781643) (lf 1466419) (lf 118761685926086) (lf 117659958689846)) (node (lf 117110136283283) (lf 94300641436780481642561560) (lf 127558852821190) (lf 117110136283283)) (node (lf 102814874558603) (lf 12953551032) (lf 13724918087124272185396) (lf 102814874558603)) (node (lf 127005338427527) (lf 43435743043599) (lf 3342663) (lf 127005338427527))) (node (node (lf 5301739535) (lf 1089971177462849682) (lf 103972048106303450790821912) (lf 117660629778496)) (node (lf 5838921751) (lf 136901614182553) (lf 136904835915977) (lf 5838921751)) (node (lf 8117414155484147122316) (lf 127008023060679) (lf 136905574121688) (lf 8117414155484147122316)) (node (lf 1400875) (lf 63227757764691) (lf 3309941) (lf 1400875)))) (node (node (node (lf 10134560903) (lf 12684992653) (lf 1089990970954113170) (lf 100065759117336)) (node (lf 720655664502898824) (lf 1499191) (lf 6241869901) (lf 126458467762266)) (node (lf 101715631349911) (lf 35738222026797) (lf 7584194609) (lf 101715631349911)) (node (lf 4362346521) (lf 15638012041) (lf 3350935) (lf 4362346521))) (node (node (lf 5033287691) (lf 11745411214) (lf 16443416725) (lf 119857237147676)) (node (lf 12013723795) (lf 1515577) (lf 6174736416) (lf 12013723795)) (node (lf 1269787) (lf 106115557138589) (lf 134706483585203) (lf 1269787)) (node (lf 56628003282983) (lf 893005) (lf 3162419) (lf 56628003282983))) (node (node (lf 95118293049483) (lf 32439284424723) (lf 1777753) (lf 131953610063926)) (node (lf 954862087519248530) (lf 106115288719529) (lf 1908841) (lf 954862087519248530)) (node (lf 981886983751221386) (lf 696397) (lf 136355885498548) (lf 981886983751221386)) (node (lf 1035927981128999046) (lf 113813011087502) (lf 3162451) (lf 1035927981128999046))) (node (node (lf 5301723143) (lf 4094074931) (lf 136903762043033) (lf 131954281152576)) (node (lf 118207768879251) (lf 1531963) (lf 136904835670185) (lf 118207768879251)) (node (lf 2147696654) (lf 127007486173319) (lf 136904768684216) (lf 2147696654)) (node (lf 102816082665643) (lf 63227757748243) (lf 3219847) (lf 102816082665643)))) (node (node (node (lf 11208351879) (lf 26941189349415) (lf 7852466261) (lf 117657945423896)) (node (lf 87970662154376) (lf 30790016974870) (lf 761941) (lf 136354072559706)) (node (lf 119307817394325) (lf 4094124077) (lf 16175169768) (lf 119307817394325)) (node (lf 106113677861009) (lf 50033081278475) (lf 3326235) (lf 106113677861009))) (node (node (lf 11476770955) (lf 35737416622097) (lf 48384350765126) (lf 133051376877596)) (node (lf 14161436819) (lf 35737953558553) (lf 1892455) (lf 14161436819)) (node (lf 3959644179) (lf 35738222010417) (lf 133605898215603) (lf 3959644179)) (node (lf 10847144907794660253702) (lf 13758980237) (lf 3350935) (lf 10847144907794660253702))) (node (node (lf 112710479126669) (lf 11289920813158069854226) (lf 5973401625) (lf 117660227125306)) (node (lf 3691192343) (lf 136901614297257) (lf 66527500754985) (lf 3691192343)) (node (lf 103914386186381) (lf 1745101) (lf 66528305946681) (lf 103914386186381)) (node (lf 3288670217) (lf 647245) (lf 3318163) (lf 3288670217))) (node (node (lf 113809185431691) (lf 7852236853) (lf 1117012018828214424) (lf 119860592590926)) (node (lf 118209782145171) (lf 32989308665898) (lf 1117024664621220008) (lf 118209782145171)) (node (lf 2214830105) (lf 1035945575462789254) (lf 16242131130) (lf 2214830105)) (node (lf 102266259734699) (lf 12470512453668838203410) (lf 100065222246416) (lf 102266259734699))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x190e121824b0c85 0x190c2fe82410c05 0x1ac41f186888bfb 0x1ad603682268c87) (w 0x189a35bc46b0c45 0x5d235cc6b108d6 0x1adc35346bb828e 0x1af600e83da8d6f)) (q (w 0x182a35fc4d90ac5 0x169a360c6a307d6 0xd640d485c70bbe 0x1b1622683d48d87) (w 0xf52363c2b7055d 0x7a427f46c986e6 0x1b361f5860c8d97 0xaba367c04707b5))) (q (q (w 0xd82368c0f504da 0x10c1ec46d3874e 0x1b5e04183da8dab 0x184a36cc1b90449) (w 0x1b7635886db87d6 0xd2236fc01f07b5 0xd8c1ed46e18482 0x36415746e380d2)) (q (w 0x1b9e1f586028dcb 0x16da374c14702ed 0x97c2d085b78bea 0xc641a1425f8352) (w 0x156e146855a8dd7 0x15a200cc019005d 0x37c0bc46ed89b2 0x15da378c1890ddf)))) (q (q (q (w 0x54400446f388ee 0x2237ac661029a 0x1bd437bc14b029e 0x1be60e682308deb) (w 0x196237dc1cd0569 0x15ca37ec64f08ba 0x7a40d846ff88ee 0x16e42fb85a28e03)) (q (w 0x17041ac45b98352 0x6a42cb85a88e07 0x15dc2a987008b2f 0x102c22845a98ae6) (w 0x1c161b983da8e03 0x1a32263c52b098d 0x35a295c69109d2 0x596147843502ca))) (q (q (w 0xf6c1ea80470115 0x10d626c84c48117 0x8d206bc28501ad 0x1c1e043868d83fa) (w 0x8da384c40508a1 0x4e431c470b8386 0x9a4157470d8cc6 0xe4c291470f81ea)) (q (w 0xe6627583988e23 0x148a389c37707b5 0x1c5e2b4871589ae 0x1c660d581af05e5) (w 0x148238dc23f0691 0x140428f471d8a02 0x1c860f585228e3f 0x1822391c37507b5))))) (q (q (q (q (w 0xfac348472587d6 0x1ca601283da8e4f 0x1684395c5f50b15 0x159a396c1a90002) (w 0xb0433a472f88d6 0x162c00047318d5a 0xeac1ec458b8b1a 0x1cce01383da8b1b)) (q (w 0x18aa39ac5450a5d 0xd3a39bc2bf0582 0x1ce60d581ad0676 0x1cba39dc5450b0d) (w 0x128c2c1472f858a 0x1cfe1f586848e7b 0x181a3a0c3eb0c4d 0xfac30347278e4e))) (q (q (w 0x1d161b483d48e87 0xc023a3c2130469 0xb5c1a7474984b2 0x17042fa85d68e97) (w 0x17462fa85d08baf 0x191e323823f0c1d 0x191a3a6c21d0482 0xb1433d46478bfa)) (q (w 0xf761b983dc8e9f 0x11523a8c3210c61 0x11523a9c023004e 0x109c1b0475586ea) (w 0x15dc14685588eaf 0x11842b347598ade 0x7ac27d475b8a8a 0x7523aec56f0ae6)))) (q (q (q (w 0xad4157875f83ca 0xd5414483528ec3 0x439585c08ec7 0x95c39645c186b2) (w 0xe341bd425184a2 0x12ac1af84ac8e57 0x12b607081748957 0x159a3b2c263055d)) (q (w 0x126424247678a8a 0xe741cf85c08ed3 0xe7e1e08510873b 0x6e00d8391005d) (w 0xd421e0c4e90a45 0x142c1b0476b8336 0x5d23b6c7110a3e 0xdcc22a476f8272))) (q (q (w 0x1dce24c84888ee3 0x1dd61ed801f0115 0x1752025c04b0da9 0x41d085950b7e) (w 0x72427684d08bab 0x17241f083588dab 0x1de625184b68eef 0x1daa3bdc499096d)) (q (w 0x17241ac477d8662 0x1dfe07784428b93 0x11423c0c07f07b1 0xf523c1c44f004a) (w 0x15ca3c2c3d90042 0xdf4227478785c2 0x1e141bf47898f06 0x8c0ea478b87aa)))))) (q (q (q (q (q (w 0x5d23c6c2ad055e 0xb5c156478f81de 0x1e4e0e484d08f23 0x133c268802706f5) (w 0x1e5e1bb84d48f2b 0x1b2e26786cb09a9 0xd623ccc1e909f5 0x175c1ac45c78b8e)) (q (w 0x1e6e26b85628baf 0x14723cec373089d 0xb6c2b9479f89d2 0x660f380188f43) (w 0x191a06bc0b101ad 0xdac1cc41e7867a 0x164e2c980008733 0x22cac5950001))) (q (q (w 0x1644000458f8b1e 0x16462d081a88003 0x6a22d0c5a30351 0x169c0d445a38b4a) (w 0x16962e183588353 0x172a1acc5c506b1 0x17d42d545a78bea 0x16b62fa85ac8b57)) (q (w 0x16822c7c5f70b1d 0x17dc2d245a18bee 0x62f980008b4b 0xd622d1c5f30b45) (w 0x177c2e643598bda 0x17162ef85d88b87 0x171a2c9c5df0b25 0x16fc2cf45c78bbe)))) (q (q (q (w 0x16ce2df85b28b3f 0x16522dec5bf0b79 0x5cc1e845958b7e 0x148a2dfc48b088a) (w 0x14440d585cb89fa 0x1b0a2ecc5210b9b 0x137c36145df870a 0x2e43b044df89ba)) (q (w 0x112415745ed800a 0x17d61d2878a8be7 0xf542fbc047075d 0x39c2ca464787b6) (w 0x1e960bc87a381da 0xd4a3d3c3250b2d 0x2e420847a98672 0x176e2ca85da8f57))) (q (q (w 0x1152363c24f0d8d 0xfe41ce47ad86f2 0x1ec638e85888f5f 0xf6a09ec13d090d) (w 0x11c00187b386fe 0x14a42c347b5875e 0x1ee600f80088f6f 0x17aa372c24f0dc9)) (q (w 0x13923ddc5090b8e 0x222d0c5a10bc6 0x151435f4047808e 0x1b8e37184428bc7) (w 0x1ef628285030d85 0x5e23dfc32f06a5 0x173c1b347c181c2 0xfb422845cf8b2a))))) (q (q (q (q (w 0xadc2a185728f87 0x4ec24e84868f8b 0x17b605f85ec8f8f 0x11523e4c36308a9) (w 0x175c1fe47cb8042 0x158c0f184e487fb 0x2e420a47cd8ace 0x14223e7c453089e)) (q (w 0x1f462c185870422 0x133a284c5e90a11 0x1c7a2f4c36f09d6 0x3f422947d389ae) (w 0x110c05483fe8fab 0xef41d647d7887e 0x175e2eb87d68fb3 0x6c23edc19d06a5))) (q (q (w 0x6741aa47dd866e 0x1eb608087ac8fbf 0x160a3f0c5970bcd 0x1f962a287e38e3a) (w 0x17ae2e385eb0fa1 0x13423e8c0d70261 0x114a3f3c4d5071e 0xa0c137437986f2)) (q (w 0x1fae18c83468fd3 0x161a3f6c365087d 0x9241a147ef8abe 0x15342a587bd0596) (w 0x1f3a1a1c5890b0e 0x148a3f8c35d06de 0x3643e144eb89d6 0x93c1f6852e8fe7)))) (q (q (q (w 0x129c25283608feb 0x168c2d781f2894f 0x1fde12d852e8b5f 0x74a3fcc2db069d) (w 0x1fee26884cf004e 0xad4159828104e1 0x1ffe15b83488ffb 0x20061fb80e70889)) (q (w 0xd82401c4f306c1 0xde2402c47308e2 0xe343ca48078202 0x11e41b04809899e) (w 0xbb41aa447988f6 0x202e22b84b688f7 0x20361ae84f30eb1 0xd12407c5590ae5))) (q (q (w 0x9a415a48118632 0x205626b84c49027 0x4ca40bc2d50ae5 0x6b42ac48198056) (w 0xfc43d7481b89f6 0x20761f987ec8f5f 0x5d240bc553102d 0xcbc1a7481f81be)) (q (w 0x208e1b984ce9043 0x1af61ba86bd08a5 0xe8638185d10741 0x174627a84e903a9) (w 0xf6a412c3ab07a9 0xdcc36486bd008e 0x10fc00a8366808f 0x2e422946bd8882))))))) (q (q (q (q (q (q (w 0x11e3ce8373008e 0x17ae2c183b70bd5 0x209e1ae83690f9d 0x1212414c36b07a9) (w 0x9242cb482b87da 0x3bc0bc482d848e 0x20c613a825e905f 0x153a419c2db06a1)) (q (w 0xf6a2f7c5c70bde 0x107c2f7483580d2 0xf5213fc27f083f 0x3fc22845ef871e) (w 0x9fc2c14837881a 0x13cc291427f8b12 0x634374483986c2 0x1b242fb83da9077))) (q (q (w 0xc4c3d845f786e6 0xd6c1b48646907b 0x17361de85cc907f 0xd4a420c50b0a41) (w 0x211629088438432 0x1482423c147090d 0xe3c29145cd8b9a 0x21261ad85790c8e)) (q (w 0x12421ddc3bb0ead 0x1e5a1e9c45507a6 0xddc269475783a2 0x109420a479783a2) (w 0x114c05c879c9097 0xe4c365484d86e6 0x14641a4484f899e 0xfcc22045198ad2)))) (q (q (q (w 0x214e1f9843e90a3 0x135242ac0d902f1 0x133a42bc3730eea 0xbac2bb485989d2) (w 0x2176217855890b7 0xa442b8485f8ae2 0x218e1f385c890c3 0x22432c3070559)) (q (w 0x114a433c0230172 0xfac2ff486986ea 0x21b61f1864c90d7 0x6a2437c2cd0cb1) (w 0x21c610882cb04f2 0x1ef2436c86d0cad 0x195a439c4e109c6 0x21c1ec486b90d6))) (q (q (w 0x21de166834490eb 0x21e609f81430b29 0x21ee16483230689 0xd1413dc27b0b0d) (w 0x8f42c8487d8646 0xb1c1a2487f8476 0x8f40d44881862a 0x20411b48838476)) (q (w 0x22160be83528103 0xd523d5c4250f55 0xb8c1a8488785d2 0x52c0b54889866e) (w 0x223619b83509117 0x222a447c3390fb9 0x7a40eb488b8196 0x224e0e282309123))))) (q (q (q (q (w 0x5a40b5821700c9 0x225617481b082d7 0x4ec0bb489785c6 0xdae1b583609133) (w 0x8a244dc3750dad 0xe941ea489d8366 0x1d6440d875c913f 0x15d62a185748ebb)) (q (w 0x206e227886708a5 0x22450c84b08a5 0xe341be48a3816e 0x229e22a8451114b) (w 0x82439648a98816 0x22b60e682b29157 0x133c26a81e903a5 0x1d542128452915f))) (q (q (w 0xdcc26a48b186ea 0x22d61b988ae9167 0x6b40f28271055d 0x1cb245bc7fd03aa) (w 0xa720dbc1bb036e 0xe3c22941bb84b2 0x1f142c348b98726 0x114401088a48f8b)) (q (w 0xe0426248a588aa 0x7c01084d49177 0x22fe2a28564917b 0xf6a460c23f0fd5) (w 0xdfa461c523071e 0xe341bf48c5871e 0x23261f1866c918f 0x232e03c806d0c09)))) (q (q (q (w 0x8a2466c07902f1 0xf8c33b48cf8372 0x234e3bd867091a3 0x110246ac7790c79) (w 0x232433b48d781de 0x23660c686029193 0x236e32e81390c65 0x19f246cc18f11b1)) (q (w 0xbfa46ec69107c6 0x1e433648df8632 0x238e109820291c3 0x8d411880430f71) (w 0xc442bd826e8f73 0x239e10a852091cb 0x8c2474c7e706f5 0x114c20848eb83ca))) (q (q (w 0x1cfe1f2873e91db 0x23be31e83eb0bf5 0x23c633f83e30d35 0x23ce320846b0c29) (w 0x23d634f846b0c41 0x15fa45cc8b909f9 0x18ba1d6c3ad0922 0xf8c30748f78936)) (q (w 0x23ee0e582b491f3 0x182247ec3e50c19 0x184a47fc67f07ca 0x128c31b490187ca) (w 0xf9433f49038932 0x1a1e2a28686920b 0x1842483c5450d55 0x2dc47249098a8a)))))) (q (q (q (q (q (w 0xcb41a8490b8622 0x1961e18064921b 0xf0e39f88f90c09 0x8da39fc2eb06a9) (w 0x243e45e88f9839e 0x24462bd84bd09a1 0x244e00e8023046d 0x15cc48ac3930f31)) (q (w 0x1e642bb49178ae2 0x245c2ac842f06ba 0x9e41da85de9233 0x16142c1820d03ba) (w 0x11410145df8a36 0x7940d588eb046e 0x90426c851a83cb 0x246e27a852291d7))) (q (q (w 0x10543e7800506f9 0x7ac1c984fe923b 0x13c4268456d8ada 0xdec0028410923f) (w 0x104616d882086f7 0x1862490c2db0559 0x206a230c66b08c2 0x8642904923804e)) (q (w 0x249e16d8576924b 0x24a622e845f0c55 0xd52495c46b0c3d 0x2fc138492d85ae) (w 0x1a5229bc2870a6e 0x19f2494c9291256 0x1892495c61d08be 0x8640d8492f88be)))) (q (q (q (w 0x11411849318a42 0xab405b82709267 0x24cc11b49358566 0x219643289349267) (w 0xf6a49bc1e9046d 0xebc1ec4939918a 0x1d042fc493b86b6 0xbb419883508e83)) (q (w 0x9c1c8802c927b 0x19a49fc4530266 0x1c42ca40418082 0xd7c23e40678b92) (w 0x11243d5494186b6 0x22260cd88888f57 0x24f24a1c19f110d 0xccc445493d8336))) (q (q (w 0x23ee08088fa9117 0x17d24a2c4730fe1 0x1408445f586b6 0x65c43b4107820e) (w 0x42cc807a8213 0x1f2e00e87ca832f 0x8ba43bc1cb0ff9 0x132c44848e391c6)) (q (w 0xf943194947804e 0x85410149498bf6 0xd3a4a5c2311266 0xd6c288494d85a2) (w 0x25460d98236929f 0x254e138800503a9 0xaca4aac94b0a41 0x253c27e4957803a))))) (q (q (q (q (w 0x25660e68916929f 0xf624adc93b06fd 0x2564159495d809a 0x258602487b892bf) (w 0x13fe26887e709fd 0x139a3f3c08507b5 0xa1c15747e18fc2 0x136435949638ae2)) (q (w 0x136435649658d4a 0x23a426a49678d42 0x25a60e182ac91d3 0xba4b5c313069d) (w 0xcb40d8496d872e 0x3f4157496f865e 0x25ce0e684fe92e3 0x1aba4bac2610361))) (q (q (w 0x151432c49778a8a 0x17be2f784fa92f3 0xc424bdc4d90ac9 0xaca4bec3310296) (w 0x7c4ab497f804a 0x9ac130855892af 0x260e43287f89303 0xaba4a7c94f0a45)) (q (w 0x734156498581fe 0x2576022895c930f 0xabc15981c912e9 0x217e42f89269313) (w 0x13b4291498b89ea 0x15c442e8576931b 0x1a040dc864c931f 0x264e13182ac9323)))) (q (q (q (w 0x1ba44cac1390c6d 0x13a43fd499782ee 0x26560a389949333 0x187a4cdc1d71265) (w 0x17e230fc0ef01be 0x248a0c9c1930322 0x38432f49238006 0x384327499d8c32)) (q (w 0x20ea30fc61f0c2e 0x3bc150464f80da 0x89401a88aa9077 0x10bc2ad499f8452) (w 0x268e12083469343 0x2212bc2570545 0x269607b80fb81f6 0x19da4d3c4f110b5))) (q (q (w 0x1a822fec74d0bfa 0x8a43a6c6550372 0x26ae16083489353 0x51c4d6c06d02ed) (w 0x26c624f85c6935f 0x16123d3c3230f4d 0x127c2e449b38a2e 0x12844d849b58942)) (q (w 0x26de07c82b29363 0x158a4dcc5251269 0x3c0e049bb870e 0x6fa007c225044e) (w 0x24dc27f41bf8026 0xaec2cb49bd89a2 0x16ac00742bb8586 0xeac3c0400f8b22)))))))) (q (q (q (q (q (q (q (w 0x218e41688628f03 0x8d2346c07d0d19 0x16544da49bf810e 0x270e0e582369383) (w 0x1fbc25b49c58112 0xeac43347ef868a 0x271e0a1858a90cf 0x247a4e4c4e90ae1)) (q (w 0x168c284491f838a 0x272e09c86348a13 0x16124e6c18f0689 0x224429147d38fa6) (w 0x27461f18690939f 0xa66180829902e9 0x22524e9c3390361 0x22241a983550672))) (q (q (w 0x1a411b48958336 0x275e0d9822e93ab 0x27662a982e50ae5 0x8ca4edc0eb0b15) (w 0x4e4180423383de 0xa041a749dd8642 0x22424f0c28313bf 0x24a42b349e3803e)) (q (w 0x279e2d5859093cb 0x1faa4f4c0690469 0x6d414e49eb8482 0x4fc4e341b58586) (w 0x276a4f6c591138f 0x12642c349db81ca 0x12e42a4852c93df 0x164a25cc5e10352)))) (q (q (q (w 0x8922f0c07500e2 0xe1c27341f183e2 0x139e10682110a36 0x220a4f8c4990e75) (w 0x177423749f39362 0x142c401446f8b4a 0x20c22d2c5210a46 0x177618182ff0156)) (q (w 0xc64401c2b70689 0x24cc48988a29063 0x244e0e688ad055a 0x24624fac06d0c0d) (w 0xc024fbc917050e 0x80c11846e58dca 0x7ac3c949f99266 0x272e4e5865e8f27))) (q (q (w 0xab24fdc19902d9 0x1ba24fec2830512 0x70c49a49ff80f2 0x280e2a2863e9403) (w 0x1a7a502c4990d3d 0xcd40d84a078ef6 0xec1d04a098666 0x283604482369417)) (q (w 0x23e2507c2370c89 0xfc0b748f98112 0x284e1f186a89423 0xae42c84a158d06) (w 0x1e7e10c879e942f 0x5e250cc06d02f1 0x170250dc64511c2 0x28761f083df08b2))))) (q (q (q (q (w 0xb250fc0890471 0x4ec0ba4397872e 0x288e27884d29443 0x2602512c8cd0d11) (w 0x12644824a278866 0x7dc11a4905896e 0x1cdc43786169453 0x1cdc3a7861a90df)) (q (w 0x15dc21789808e6f 0x23323a7c4e91392 0x10f42434a2b81c2 0xecc03a8066945b) (w 0x122444c83f90836 0x126c25b8385090e 0x1aac31d80678276 0x12dc516817487f3))) (q (q (w 0x1102517c13b145b 0x120e25b81750906 0x1a6a026c04d0fb1 0x126430447d98932) (w 0x1dce1e587729463 0x28ce31e813b0d35 0x1cea44ec89d0565 0x51c5164a35864e)) (q (w 0x233446d8174945b 0x5e406c889c91b7 0x28be517862e913b 0x1f5a51bc1c91269) (w 0x88437447d78702 0x51c18c87eb0606 0xbf617e82268443 0xd240d982b70565)))) (q (q (q (w 0x13a42bb4a398452 0x1a2c07786509477 0xd9e1c18366947b 0x28fe24b83b30911) (w 0x1a4c34580670c69 0x29064ba878c80cf 0x26d2521c3c90785 0x48404f4a458f4e)) (q (w 0xc00281568243 0x1294069816882af 0x12960f4893481a7 0x282a523c4991459) (w 0xb7440c4a0b8766 0x3ce2ce80f285bb 0x26aa2cec3e11369 0x26042b948198482))) (q (q (w 0x292e1f186669493 0x122624487af090d 0x15ca38ac7150989 0x1a223d7c2e70aa6) (w 0x1972526c64d0582 0x126434c4a4b9496 0x11e402a8094949f 0x154c4e4411d823a)) (q (w 0x16e62dc82ce94a3 0x1702529c5530ae1 0x6143184a5587de 0x296610c851e94af) (w 0x1a0a52dc13902ed 0x6144cb48fd91fa 0x198433f863700f2 0x1aa44bd86ac94bb)))))) (q (q (q (q (q (w 0x6342fd4a5f8d42 0x67c1a94a61830a 0x299644c8a5c94c7 0x1f4607e87d112e1) (w 0x1972533c19f06a9 0x6143b74a6980f2 0x2996532862e94d7 0x28b45174a6d932e)) (q (w 0x126c4d785fa945f 0x186a47bca2f11ee 0x120a4d7c18f0312 0x1852241c45f01c2) (w 0x1a22537c189030a 0xf8c538c61d08d6 0xf0a53ac6b914e7 0x11ac3354a77833a))) (q (q (w 0x184c23585f894f3 0x29ee25b8a7107ca 0x64c30a81950bf5 0x29965348a648327) (w 0x1862534c903096d 0x232c0bc4a7994f2 0x29fe251864094fb 0x18f2540c4a30c65)) (q (w 0x2a041f18a838946 0xfac3ec4a85896e 0x126453d47d99462 0x2a264d68606950f) (w 0x2a2e4958a81096d 0x12da546c19d0e7d 0x6242fc4a7594ea 0x6443194a8f831a)))) (q (q (q (w 0x64431e4a918c3a 0x2a4654883e30c4e 0x2702549c9fd1269 0xfa40388075027e) (w 0x2a56342817902ea 0x10ec545888f069d 0x29f254bca2b021a 0x38419c8353033a)) (q (w 0x43421d8a8b0362 0x28ae54b82d11456 0x384371c6e302f1 0x28ae0c48a2b1517) (w 0x199a54bc809124d 0x19fa516c69b145a 0x286254cc65d0d76 0xa441a74a9b8312))) (q (q (w 0x28ae22f8a2a953b 0x6243bd88cd0cfd 0x2a6254fc0e108be 0x2a8e0c48aa1919a) (w 0x6242bc86e301c2 0x2a52552c0e108be 0x19740f484b70a46 0x117c0c488cd126a)) (q (w 0x1b8c16b81ad01c2 0x2a94070845f0312 0x15f454f4a2b9456 0x38422f81890dc6) (w 0xce431a46e39456 0x6c432f89dd069e 0x115401388a69457 0x27fc33e4a958566))))) (q (q (q (q (w 0x13ea4ffc68b0cbe 0xb6c3d0857108e6 0x2a9619c834e953f 0x85e04c8217069d) (w 0x29d2553caa50341 0x29dc0b84aa99206 0x28c447a890482e3 0x2972482ca7b150e)) (q (w 0x6244818a65108e 0x2996447834c94bb 0x1e8253dc905033a 0x14ce299853d0be6) (w 0x17ce2b884c90a81 0x133a553caa706a9 0x249a555c44f0ad6 0x14c4555844b0996))) (q (q (w 0x14cc15789210be6 0xaac22584d48a63 0xacc26584548be7 0x14d43d085710be6) (w 0x14c629985310a76 0x36454c807914d9 0x62408682af14f6 0x62406c8aa08a67)) (q (w 0x296652c834e8be7 0x5c619c805702e1 0x10b40d88a591552 0xdbc265847f0862) (w 0xacc22a84510012 0x9b429e87ad0be6 0x434298853304ca 0x624371857913fe)))) (q (q (q (w 0xaa422684d48a67 0x1eb626585228be7 0x29b62f4847f08a6 0x641e1819d013d) (w 0x29b40b884a906b6 0xad40e8800900ae 0x29740d880d50be6 0xfb420684030a72)) (q (w 0x1b8c2bc89ff021a 0x14cc16d82d10312 0x11fc21785408033 0x1154228836f099a) (w 0x27fc0868019056a 0x2a8c06c81890dc6 0x662bc853305b6 0xd4c0b8c19d1209))) (q (q (w 0x12a60d88a690672 0x6429e845108ae 0xb4416d8aa301b2 0x15e44ff810d0a66) (w 0x29a200cc1890dc6 0x1e8422b834f0672 0x1e3413285350362 0x6242bc821d05b6)) (q (w 0x36454a44cd8032 0x8743c6853d1546 0x624371857913fe 0x29dc1a945338032) (w 0x6c423f83390e22 0x1d4c1f6840314ba 0x87415a87611246 0x62437189ff021a))))))) (q (q (q (q (q (q (w 0xb4455180d90032 0x14ce2bc84cd0a66 0xf0c04e819d1551 0xdc423f835f0bb2) (w 0x114445388a50036 0x364299853d08aa 0x43400c84cd1546 0x624371857913fe)) (q (w 0xdc63ef89048033 0x246c1e144cd8e72 0x14ce16b8739151a 0x13322ecc7df0e71) (w 0x43400c82d70a66 0x1aea00cc5790312 0x99451544cd8312 0x133406c82af049e))) (q (q (w 0x12da299c68b0cbe 0x24943fc45f38fb2 0x6c429a8a9f0fb3 0x874298878d04ca) (w 0x11ac36d86b8914b 0x229e08685f30db7 0x29ac47949ff8312 0x297648184b714f2)) (q (w 0xdcc3ba4a778fbe 0x14cc10e878d055a 0x29ee00c86e30af2 0x27fc42484fd14b1) (w 0xaac29d81b11166 0x14cc4528a7b04ca 0x29ee2bc80190dc6 0x1b24546c3bd0a41)))) (q (q (q (w 0x20d40bc45f78bee 0x229453b8a7a906b 0x15e42998189021a 0x28c2452c0d90dc6) (w 0xdcc0454a3180da 0x1b6e08686da94ef 0x1d5253dc53d0ee1 0xacc53d81d50a7a)) (q (w 0x213c2294a7b855e 0x14cc4528a7a952b 0x642bc86e3043a 0x1a2c266865e8a67) (w 0x1e742fb856c899b 0xdcc45984d30a72 0x36426685330552 0x229637185790032))) (q (q (w 0x297253dc21d0115 0x5ba52ec189021a 0x24025833900ae 0x156c21b84330362) (w 0x133453d844d0a82 0x6743d4443381b2 0x297421981b114f7 0x40407f88a50976)) (q (w 0x1b8c06c82a7099a 0x14cc16d82d10af2 0x24a43bd44338032 0x62408688a58d16) (w 0x2a6645c852294bb 0x297421980190bee 0x1b8c2bc853305b6 0x20fc29c86ca953f))))) (q (q (q (q (w 0x27fa29cc77106e6 0x24ec23f483f8af2 0xc45880831246 0x29a24ffc2b50ec2) (w 0x115c550c1b114f6 0x20fc4ff853d08a2 0x10cc52e8a9f0a72 0x1b8c0c4810d043a)) (q (w 0xb6c16880190af2 0x246c2f944338a66 0x6ac3c885a908ae 0x14d43d0453385ae) (w 0x14cc48d85f308ae 0x14e603481788a67 0x56c27685cd009e 0xd541a7852302c2))) (q (q (w 0x7fc16b87391092 0x24453821d0356 0x133408080ff0a66 0x15e4371818901b2) (w 0x10cc16b85d90032 0x246c29a89168033 0x56c291883e82b7 0xabc15981c903d2)) (q (w 0x10cc16b85d90032 0x56e028809a8033 0x58607f81010011 0x253200cc57b0031) (w 0x10ce1aa81a1066e 0x133646e84e9152d 0x13a442c844b124d 0x10cc55381b08a67)))) (q (q (q (w 0x13342998a148b53 0x12f416d821d0f1a 0x22e011808a899b 0x241d5807f07b9) (w 0x1a3c4c283730116 0x1e34011857f099a 0x64371821d1242 0xa0c3fc408b85b6)) (q (w 0x22c05b83dd84e2 0x1aec47a408b8032 0x223c0d044cd94f2 0x236a2e6c34f06aa) (w 0x4342e687918fbe 0x181a2e6c0d90312 0x87453b883f9536 0x8e01180d90dc6))) (q (q (w 0x132c10c889f0a21 0x17342918521069e 0xf0a2e6c0190afe 0x1e4606c81890f22) (w 0x213c227848f0d91 0x1e442bf868f06e6 0x874156878d0b9a 0x6425e808b0dc6)) (q (w 0x12f4459883e8b9b 0x18443b386128f23 0x62441fc17900da 0x11ac50c86129093) (w 0x22c06c81891092 0x21262e682b70032 0x6240d88a7b11b5 0x113a453c0d9113f)))))) (q (q (q (q (q (w 0x1d141b48711091e 0x15fc34788b309fa 0x1b8c42488a70a46 0xb4400c84bd0116) (w 0x20fa388c5cd0552 0x20fe06c81890db6 0x14c1eb801b0131 0x2a8400483ab00fe)) (q (w 0x11ac35643d78362 0x40444f83d71093 0x1c4441f868f01fe 0x4342e682b705a2) (w 0x36400c86e30312 0x544248408b8116 0x9c44fe894c87af 0x6404580b70556))) (q (q (w 0x16a616d85a88117 0x173616d896310bd 0x8742e8800507b9 0x6bc28783c687bb) (w 0x2014138800900aa 0x114c05f848f091a 0x15fc16d82af08aa 0x16a40e884cb0d1e)) (q (w 0xacc2e683dd13ee 0x241202ac2db055e 0x25321eec189021a 0x173615785a98506) (w 0x11542658a590361 0x28ac002840b03aa 0x8741ee85cd04e2 0x93c08686e300aa)))) (q (q (q (w 0x6404582b3055e 0x102c3b881d487bb 0x16a41388a2b000a 0x93c159821d0afe) (w 0x132c28f4711855e 0x2fc10c81d508aa 0x9c4515833b000a 0xf743ef834f0506)) (q (w 0xabc159824f0e22 0x1b8c00c808b043a 0x24a43b3869287bb 0x22cc1d646938d2a) (w 0x10b41af8a99097a 0x1154228838d08fe 0xad400380bb017e 0x1eb422a43ad8ffa))) (q (q (w 0x12f40868a6d0802 0x10b608683ad0afe 0x1d4c22984250ed9 0x75445c81b1004e) (w 0xb4434983ad085a 0x15410e83dd056e 0x43437180190116 0xf763bd868a875b)) (q (w 0x115400d82170361 0x9c400380bf011e 0x1d9c357408f855e 0x12dc1f18a80842f) (w 0x1c46141834e885b 0x29fa2e6c2d10b99 0x10b625b842d042e 0xacc0e885cd011d))))) (q (q (q (q (w 0x22c1d6821d11ba 0x23e08686e30032 0x29d4216846b14fd 0xadc16881b114f6) (w 0x1b8c0458055011e 0xeb400c810d0312 0x2a52047c3ad0786 0x12f404785cd86e6)) (q (w 0x22c02a83ad0d1e 0x23e08686e30032 0xabc159843312a5 0x159c1f589088867) (w 0x10cc15b86dd042e 0x1b8c04580550db6 0x8741d68019021a 0x128c50143ad811e))) (q (q (w 0x1afc31c44338ace 0x1c4413846db9406 0xabc15981d5000a 0x10cc53f4711843a) (w 0x29ec4248433896e 0x1c4415b82d10362 0x22c02a808f075a 0x643718189021a)) (q (w 0x1fc443386c880ab 0xdcc42786cb0f3a 0x6b451b408b89fe 0x24d40f48522811f) (w 0x6402a81ad05ae 0x18341f586a8875b 0x15416b83ad0bb2 0xe34299847c80ab)))) (q (q (q (w 0x21641578927085e 0xb6c3a784e91392 0x10be3ef8a68875b 0x15f4482847d8afa) (w 0x2262299c4bd075a 0xb4425446c980f2 0xeb42be81890a66 0x43402a8019097a)) (q (w 0x1b8c01187908953 0x1a4a011c0d90032 0x15f42fb847d056e 0x1b2e183834e8a67) (w 0x215c3494711855e 0x14cc0118711056e 0x1b8c0c4821d0952 0x15400c84bd075a))) (q (q (w 0x10445204023821a 0x20844ba44a985b6 0x5e2388c78d0a67 0x36455084b71462) (w 0xb443498a990312 0x12a42be8711056e 0x1b8c086821d0046 0x29a2011c0550032)) (q (w 0x11f41e146938afa 0x10bc3ba474f85b6 0x15f41ee83731166 0x87416d84bd0e9e) (w 0x11f415484fe87bb 0x62437183dd0786 0x6402a84bd0046 0x11f629982ae885f))))))))) (q (q (q (q (q (q (q (q (w 0x6c41e18a7b0859 0x10bc23e82b705a2 0x1b8c00c805507ba 0x1ac2216c0230312) (w 0x22c452442f842e 0x229223ec4bd0afa 0x11f425e857d0b9a 0x62408683dd085a)) (q (w 0x8c02a80190dc6 0xd741c9880e87bb 0x1e34130885f09f6 0x242435f442d85b6) (w 0x14ce30986c10c1e 0xb440d88a7b0865 0x183e2168711056e 0x874307857d0be5))) (q (q (w 0x640c4802307ba 0x6b44c5402380aa 0xcc434943dd85ae 0x18fa307c2d7069e) (w 0x24644c146938ef2 0x8a388c2d7035a 0x8e0c480550c1e 0xdc2307c4bd1165)) (q (w 0x29ec48043718afa 0x23cc1b882d10362 0x62453880791132 0x11ac086857d11ea) (w 0x12f41d689290bee 0x8c02a810d0afa 0xec2e043718032 0x114c1b183d10766)))) (q (q (q (w 0x36406d80dd02ee 0x6245388a2500f2 0x24a4234846508ae 0x172a1d6c46b021a) (w 0x24a41d6857d104e 0x43410e83710952 0x8c22b80550032 0xeb64e8892a86e3)) (q (w 0x24842aa84cb0f9d 0x15cc49389750362 0x15f41d6841105b6 0x29cc35843ad88ae) (w 0x15400c810d075a 0xdc4371802308d6 0x1e7421487ce875b 0x15cc2be868f06e6))) (q (q (w 0xdcc229441185b6 0x1044494847d0853 0x640c4810d075a 0x1b8c011845700aa) (w 0x10b435643ad86e2 0x6410e8371075a 0xdc6011846b00aa 0xc4c1988a7f0f61)) (q (w 0x15400c83dd069e 0xdc416b802308d6 0xf8c307868880ab 0x7244d389290d62) (w 0x1c4435643ad88ae 0x11ac1b88055075a 0x6608680190046 0x114422a838d08fd))))) (q (q (q (q (w 0x1561ee84a88047 0x18ea1b8c88913a5 0xdc61b8838d8ef2 0xeb6012844b0e55) (w 0x18821eec17d06a9 0x104600c877b0af2 0x10b63b5857914d1 0x1044216888f14d1)) (q (w 0x28642fc44118af2 0x72415980d90bb2 0x11fe0cd835488fb 0x6ac23e842d0676) (w 0x104600c8411035a 0x10b653088890361 0x2992208c3dd0821 0x277431e447d8336))) (q (q (w 0x272c54444a98cce 0x17664ee85fa8b97 0x1fe2371ca7f096d 0x23c00c862506e2) (w 0xd3a388c3dd0822 0x23c00c862506e2 0x12cc39d43718822 0xd44320863f0626)) (q (w 0x11fc1b8817d030a 0x104400c86250e22 0x104607a876486e3 0x29c2259c4e9124d) (w 0x1f7c2fb88f30d92 0x24a432783dd0bf2 0x11422fbc6190c42 0x14f607e89710a7a)))) (q (q (q (w 0x1b2622e88f70d3d 0x181c345864f0cbd 0x11f4530853d0d92 0x15e44c685f714ce) (w 0xdc422b84b30032 0x193e07e893e8bef 0x1f42345c0190c49 0x17a4228802d0802)) (q (w 0x172a364c0fd100e 0x298436486ad08ba 0x15fc3458a6708fe 0x12cc2fb808f097a) (w 0x1fe2259c37108ae 0x1dd41e145cb8522 0x8742e589350996 0x17de0cf847a8b97))) (q (q (w 0x9c401682850261 0x4bc21580d68d93 0x35e07e897108a2 0x240c51787251459) (w 0x269c312847d0af2 0xf74259837108ae 0x1d0c29547118032 0x14c449384bf0e22)) (q (w 0x18942fb837108ae 0x172c2b9452b8032 0x12cc1b88457124e 0x6431285f70a56) (w 0x66c01687d08a57 0x100c0e4864f06de 0x201c22882b308a6 0x11743a0872701fa)))))) (q (q (q (q (q (w 0x1a3a016c4570dba 0x35c35681c988ba 0xb4533868a81af 0x14ac25983710032) (w 0xdbc05f86c8805b 0x25c4403845308a2 0x1d0422e872701fa 0x14c604784570dba)) (q (w 0x18940cf847f01ad 0x12cc295802d0a62 0xb600c837108ae 0x75206bc9191269) (w 0x254c49a4371804e 0x11fc34544b38f1a 0x14ae492834e88ff 0x8743c682650362))) (q (q (w 0x17643004531805a 0x93c29884a907d6 0xb423f821d0f1a 0x1a2c533847f0e72) (w 0x1e342d484b28953 0x12a4016821d0e72 0xb64312402d88fe 0x1a62016c02d0032)) (q (w 0xb449e857d07f2 0xb4345857b0d5a 0x18ac198883288ff 0x1902254c17d14de) (w 0x12a416c847b0efa 0x6423f817d030a 0x1b444e4019805a 0x11fe365897088f7)))) (q (q (q (w 0x15ec25b845d00ce 0x1df42be89030032 0x66016868b05b2 0x12dc29983eb1505) (w 0xb422e8726805b 0xf7400c402d8aba 0x1a3a00cc68b05b2 0x117c32f4067925e)) (q (w 0x1de4477445f8c32 0x12ce54884b68953 0x17f2298c1ed12d9 0xb544b145a9843a) (w 0x69e0d384e68b97 0x1afa08ec1190239 0x139e34286810d0e 0x2282299c3eb0a65))) (q (q (w 0x6c22ecc7cb0042 0xd942eb45fd842a 0x181c305860507c2 0x12922ebc4b7076a) (w 0x129645c81ad05ae 0x1832302c0e10edd 0x197a327c6a90486 0x9a44be446188c2)) (q (w 0x1b2616b81b08d17 0x21920bfc17f0edd 0x6b432286dd8386 0x1c4616b8019069e) (w 0x85a392c2690011 0x85e49482b70a66 0x5f410b819d0865 0x85e16c8929056e))))) (q (q (q (q (w 0x12dc53f819d0a65 0xb6449482170d62 0x12f44b9817d069e 0x85e00c86450e22) (w 0x5e2219c45d0cbd 0x1d9c4b2465f82fa 0x151434947278ad2 0x1a8449488d50d7e)) (q (w 0x1a4c0cf802c8d27 0xb6356888f02fa 0x1a4e0e689fd10c9 0x1c4400c8645005a) (w 0xd3a016c2170696 0x1f04315421785b2 0x8d403487170d2a 0xb4429081b1042a))) (q (q (w 0x5f4322834f056e 0xb410b89290e96 0x1b744b742178032 0xcb41a580190c8a) (w 0x253c29046dd842e 0x1de450185848e23 0x1484371817d0a02 0x85c494831302fa)) (q (w 0x70c4fc46e3805a 0xcdc19c872b8362 0x6436e86450dc6 0x86438846e3842e) (w 0x66c10cc7390a42 0x1b7432286930dc6 0xb400c82170696 0xd5419786c8805b)))) (q (q (q (w 0xd5210bc76306a6 0xb410b469385b2 0x10bc39386ac8dbb 0xb6410986f91252) (w 0xd4c1aa833b056e 0xce436446e38ec6 0x1b263b1835306aa 0x6432286dd0dc6)) (q (w 0x1c9c21746dd805a 0x1be63b181b08dc7 0xb436e8845125a 0x1b040ce8638805b) (w 0x67430946398ef2 0x1b0625b83eb14fe 0x18ac33586050c81 0x1de431746058d2a))) (q (q (w 0x18545458a848dbb 0x1de431a47278ef2 0x17e2393c17d0e4e 0xfac2eb86071516) (w 0x152c393819d0ef6 0x175e494817d0d7e 0x181e3bd85790d35 0x5f431c472782fa)) (q (w 0x18e42eb86c08c73 0x5f429289290e4e 0x5f425445d7805a 0x18e422e87428c73) (w 0x12a231cc19b033e 0x5f431c869108ba 0x175c356819b033e 0x14ec42a82b48953))))))) (q (q (q (q (q (q (w 0x1a448982d712e6 0x5f425481cd046e 0x12a601680190c8a 0x26c40d882050351) (w 0x153427184e1096e 0xb4416b89e50ad2 0x175e4948355056e 0x175c3bd85790d3d)) (q (w 0x181c49484a9005a 0x29ba2ebc929005a 0x1a4c2eb84a90d92 0x8641a744a98952) (w 0x1c5c4cb84608433 0x210c034817d0c0a 0x6c42908215046a 0x86415b82d105ae))) (q (q (w 0x175e0f489f888c3 0x1c5a302c5230e22 0x24a415b8a071252 0x1ea419c817d069e) (w 0x19142bc860508c2 0xb425480190af6 0x19140e6895488c3 0x12a400c84610af6)) (q (w 0xce43024461805a 0x15ec322834f0432 0x1a4e48986448c73 0x12a423082d90c72) (w 0x1912016c019005a 0x22400444618032 0x70c0d844a98e0e 0x20841a7832d10ca)))) (q (q (q (w 0x2f43dc46c188c2 0xaa415284510622 0x1b8c22b802d0462 0xb5c0d881f7065e) (w 0x118436082b705a2 0x11fa360c57b0d5a 0x1f24262447f85b2 0x9c40d982ab017e)) (q (w 0x18ea141c283126a 0x19940d8876f0672 0x1dbc19b863a8d93 0x3640e186650d92) (w 0x136414182af055a 0x5f435686a10d52 0x1b042308355069e 0x11ac3144283805a))) (q (q (w 0x13642b286e30a8a 0x1ae414182b705b2 0xb6415b86e30d6e 0x1b92141c6ad0506) (w 0x27720bfc17f0272 0x5fc3128971049e 0x18ec0ce86cc82ff 0xd541a7831302fe)) (q (w 0x5fe360802d0cca 0x1de422b853d0d71 0x14f631e817d005a 0x14f40cd86b90c0d) (w 0xa0c0bf835502fa 0x189423586ec82ff 0x1a840bf82d9056e 0x28020bfc6ad0d52))))) (q (q (q (q (w 0x1ef42ef4283835a 0x17340f4808a85b3 0x244a045c8231166 0x12f44b9453d85ae) (w 0x1736230817f0a7a 0x14ec15a893302c1 0x73429e89730b9a 0x5fe0bf802d08c2)) (q (w 0x226229dc4570f85 0x1984317860100da 0x190450187e28b9b 0x1f9434e45df8276) (w 0x240c2ef86c18d3e 0x22e403489368bbf 0x23cc06c85231132 0x177c23f877b02ea))) (q (q (w 0x11842be89030d82 0x11fe0be817f005a 0xd2c4b7830712d1 0x2340a783108697) (w 0x1a2c0e582a50952 0x17f40ce8231046a 0xd3c4a6852108fe 0x5fc230834b0e96)) (q (w 0x12942914217842e 0x864152c94b0552 0xb40bf84610a42 0xa945524219842e) (w 0x85c10c86050a42 0x85e0bf8461005a 0x14844a582a91531 0x85c2bd863905ae)))) (q (q (q (w 0x5fc230821d005a 0xb442fe8520805b 0x734118853d1226 0xb60bf8461005a) (w 0x19aa02dc05b078d 0x152426f417f8866 0x198c2f18668842f 0x70c49942198cce)) (q (w 0xaa61368984854b 0x1ae431484d9117d 0xb46371846b0d6e 0x1b8216bc0ff0e01) (w 0x1440d1434b859a 0x19e20d1c09d0132 0xf1e33986770bc6 0x189c31185e30c51))) (q (q (w 0x1982219c3c7059a 0xc64084447f8af2 0x12a64ad83da894b 0x19dc33384a50c4d) (w 0xb4621982d0894b 0x10ce13480ff0ec1 0xb4168846b0c49 0x1bb226cc57b05a3)) (q (w 0x1a5c3388621059a 0x12dc25285790932 0x1364168802d135e 0x1fac43d882c85a3) (w 0xf9c1a185c90962 0x29e435c861b0632 0xb44235846308ce 0x204a168c02d09b2)))))) (q (q (q (q (q (w 0x27ea1a1c70f0ebe 0x1b6c37a84a580a2 0x12dc24987790ef6 0xbdc4d185330626) (w 0x3d41a144b18c8a 0x240c784b08687 0xb441a1802d078e 0x1dec2be869a8687)) (q (w 0xf1c1a184b1831e 0x220c1a34343805a 0x12dc4da89b10f4e 0xf8c38384e689b3) (w 0x1c3c15b86e289cf 0xb441a184e70012 0xd0e01683c70962 0x3f422887f50ec1))) (q (q (w 0x115c33c866f0a8a 0xadc52f44b188ba 0x1aac297824f12e2 0x1a3c07e845107da) (w 0x139e22e8457120e 0xd0e2bd82d10686 0xc643f585451365 0xc5c1a345338d4a)) (q (w 0x171c2e481a9105a 0xfa429986bf0842 0x12dc16582c907ce 0xf1c10c818f0dc6) (w 0xd1a299c02d0686 0x161426f820f031e 0xb24250849f0ac6 0x25dc35186e30e76)))) (q (q (q (w 0xb41e383190d5e 0x8661a182190a66 0x15141a283190cd1 0x139c16843c78abe) (w 0x1dec23f42198432 0x91c43d86c288ff 0x128424f83e90492 0x63c23f84b70fd6)) (q (w 0xb41a182190cea 0x11fe0c786068687 0x56e0cc807d02b5 0xb41a1847f0ced) (w 0x20b43ff42198432 0xf9c0d985c90566 0x1a8425a887b086a 0x114c1b1846708c6))) (q (q (w 0x117434780fd08ae 0xb416882190cea 0x66409542198d52 0x114434742d1818a) (w 0x221a1c45708ba 0x3f42664435816a 0x6640b3447f81b2 0x13360c78a56896b)) (q (w 0x19ca273c18f0cd9 0x8643564533831e 0x14f603e82348433 0xff22a4c0870b19) (w 0x14ec24343fd8152 0x49417a453b896e 0xad406081c30516 0x9b420682a9106e))))) (q (q (q (q (w 0x36429d412581fe 0x36436342a982ea 0xbd60ba89cd0602 0x5ba206c9a10a81) (w 0x7243bd45df886e 0x1912303c6990bc7 0x4ec31d43f987f2 0x181c48182a90c73)) (q (w 0x1c6c15b847a8ce7 0x12c430d447b847e 0x15142f544b188d6 0x119c2318513149e) (w 0xcd4213816e8c37 0xb744ba84150856 0x3f40cc876108a2 0x1c308862900a2))) (q (q (w 0x11ac258847b0c36 0xb4322877b08ae 0xb7633986070432 0x109e06c89e902f1) (w 0x10541ae870706f9 0x115c213845108a6 0x7f430380070ef6 0xb7634c857b05ba)) (q (w 0x109e31b89031469 0x72648181c9096d 0x178c215c4330011 0x70c54c443385ba) (w 0x178c00480ff1026 0xb7616e82190866 0x158c16584dd09b1 0x10ce2a2876710f6)))) (q (q (q (w 0x1dea16ec2dd0d31 0x51c29d447b88ba 0x1a3c3bd849908fe 0x11ee16e866508f6) (w 0x12c63238a8d07a9 0x137a092c1250011 0x21ec2b18585041e 0x127c2a283190fd6)) (q (w 0x27ca26ec4b7076a 0x1fac43d873b08ce 0x1b0a303c3190866 0x118c23384a10596) (w 0x1cec1a28585041e 0xc643f584dd10f6 0x1a5c01686710a8a 0xb7423d86610d3a))) (q (q (w 0x13642e287d689bb 0x127c43d823d1106 0x136622e84b70fd6 0x1b0a30dc5250cc2) (w 0x182226fc4df1176 0x6cc26f824502b6 0x1b44004415b9266 0xadc165862102b6)) (q (w 0x127c43d83450212 0x12dc3f589030942 0x186c322815b8632 0x1a5c338868f08ba) (w 0x87c26f42458cc2 0xd1411d823d0bba 0xc643f5887b093e 0x19c414b84b7076a)))))))) (q (q (q (q (q (q (q (w 0x137e34b8525005a 0x220c2af89b10b0d 0xc643f5887b068a 0x191426f85dd88ce) (w 0x137e01686610ce2 0x11fc2c288b90e3d 0xc640ad89cd0abe 0x91426f8125054a)) (q (w 0x19c434b866109ba 0x86401682dd08f6 0x56e3e98562824b 0x27ca16ec57d0249) (w 0x11ee33187eb10f6 0xf1c2c383190cc9 0x13763038664878f 0x11ea2c3c5dd0cd1))) (q (q (w 0x119c1e3858709ba 0x135c483856288f7 0xf1a26ec2190a46 0xb7433a84dd095e) (w 0x17b445b42dd805a 0x4942bc82dc878f 0x240a58a68824b 0x10ac37b81c885bb)) (q (w 0x109c34e41c9824a 0x53c1fc86710857 0x726092802d0392 0x11741a1847f0d1d) (w 0x1a5c219869c87f3 0xf1a219c77b0ce2 0x11741fc868f08fe 0xb40e486450866)))) (q (q (q (w 0x4940a78a688393 0x1a7437a8426878f 0xfe617b85e30ce2 0xb7609283c705b9) (w 0x4941e3c00712c1 0x10d422841c98392 0x49401681c907f2 0x19c20e4c2dd08ae)) (q (w 0xaa421542dd8552 0x53c48182dd1206 0x72405e84170012 0x15fc0928137005a) (w 0xb76251873a8393 0xfe60a981550011 0xe3220bc4a30c61 0x15140ad442782a2))) (q (q (w 0x9d40ee820704be 0xc041a38303068a 0x1b7425b84170632 0x109c00480a1029a) (w 0x56e1fc8137052e 0x191212fc47b0ce9 0x12412f82758f72 0x117434782d7005a)) (q (w 0x1a3c16b800908ae 0xfe40ad845708ba 0x49410c802d0392 0x9120e4c57b02b7) (w 0xb4347845d0ef6 0x137a10cc1c902b6 0x9160ad81c90ef6 0x4dc23f84990a75))))) (q (q (q (q (w 0x56c26f8219024a 0x220e4c2450392 0x7260e48125078e 0x2f441b840d1309) (w 0x49410c81c90176 0x56c2bc84bb02b6 0x2f64f886708177 0x2ec092c18f0ce9)) (q (w 0xfdc52a40bb805a 0x72605d86ac82b7 0x1d5210cc4bd09a9 0x91600288b1082a) (w 0xac212fc0050bb1 0x22cc29f84d30ada 0xf1e07f88a88563 0x2662047c793011d))) (q (q (w 0x2cc06a43f99236 0x105e39b864a881b 0x109e0c581830bf5 0x19c2173c2e70361) (w 0x16940d8442b831e 0x10d624984b68867 0xac04f447b88ae 0x6e4115447f8362)) (q (w 0x1376170897089a7 0x18ca26fc3270c81 0x6e42ff453b8f8e 0x20ac228453f8c16) (w 0x17660c7865a8b0f 0x23322eec1c51445 0x7f400445e381be 0x1a8c0dc86568bdb)))) (q (q (q (w 0x44e08981668bf7 0x1a22303c7ab055d 0x3fc004461b8d0e 0x22b215ac2b511f6) (w 0xef43da46699006 0x1502339c5210f16 0xf6c46546078c0e 0x9c4bf468b80d2)) (q (w 0x255c352c3db0d3b 0x1ae600f81d68d6f 0xbae17582e50361 0x1afe11889e30469) (w 0x19f433f83f30a75 0x97e00e825e8a77 0x19f623284690b91 0x1a4a146c28d05e1))) (q (q (w 0x268c1a282f1856e 0x7441bb82188d83 0x98e13189848433 0x21a21bbc0ff0e11) (w 0x142c02d46c38202 0x107405685c080b7 0x1b260ed82248d8f 0x108e21180a30b81)) (q (w 0xe400981db1155 0x5dc1148227014a 0x1dc2009c27902f2 0x78c3f042278816) (w 0x3e364800e8b83 0x4e1a48013068d 0x36c08780a302e9 0x36e0f581b08147)))))) (q (q (q (q (q (w 0x11f20afc15f0129 0x10c04a802b0236 0x1844314867900a2 0x17444b834c812b) (w 0x7400b815f012e 0x19e405a80950012 0x5e31f86110c52 0x1f7a04ac89706a9)) (q (w 0x25402e83390226 0x18a4308863f002e 0x5f40c4818d030a 0x59a00bc18f0cf2) (w 0x17419c87df0242 0x25c068847e812f 0x59c01587dc816b 0x25c44b80b50256))) (q (q (w 0x225c0b1834c816b 0xac44681b08227 0x2d4089811b8256 0x184431f8097112e) (w 0x19e40be818d030a 0x46a04bc017031e 0x5741a640b5912e 0x18fc53d8897016a)) (q (w 0x5f40c681850c22 0x25c00b818f0cf2 0x5c0c48628802f 0x5a4091809e802f) (w 0x2d61ca802e812f 0xf6a089c2430d69 0xfcc245411b845a 0x48e17782e68243)))) (q (q (q (w 0x105a0afc2590ccd 0x2474207424390de 0xbbe274879485cf 0x19b21cac3f30889) (w 0x61c2564417949a 0x70c499808c830f 0xf3c222447f8e16 0x1f6a0bdc48b02f6)) (q (w 0xa404e43cf8662 0x122e443896e813b 0x15a2256c4570ef5 0xa24430463f89ae) (w 0x1ad61728a528cf3 0xa362b7828d0aed 0x8c22b7c2e5069d 0xdaa35cc2350d72))) (q (q (w 0xdae1ec83db074a 0x287a364c0bf04dd 0x7842d046d1839e 0x272442e8a3a83c3) (w 0x52605581488b43 0x8a236dc2e3069d 0x116c2e4464f8c9e 0xd9422146dd88b2)) (q (w 0x83413e872c8dc7 0x28c08781df001a 0x28e0bc81110692 0x160a0efc3190b11) (w 0x1ba4333427d8a8a 0x62c1a446e58af6 0x1bd60fe82308ddb 0x2532051c0a30689))))) (q (q (q (q (w 0x18ea196c1b1065a 0x28f4221449d893a 0xb0432d470190a6 0x51c33347098cd6) (w 0xee4284470f8d36 0xc1612c83048773 0x153a112c2410449 0xc640ef85850842)) (q (w 0xc5c4f681768a9f 0xd1c07582b9057a 0x164238bc1790692 0x5cc4ed8301062a) (w 0xa7c4e38a168e37 0x1dc128871b02ea 0x1c5c18b82bd00e6 0x4ba128c3470692))) (q (q (w 0x262049c1310126 0xa9c365412f8a62 0x1b2e03488548a63 0x1c5e298807d11b2) (w 0x13ec1ae83931491 0xe4e130826b131e 0x26ba11cc30b0471 0x1a0a38dc17d06aa)) (q (w 0x255c06c88cd07b6 0x1c9407c871b004a 0x8e43224025854e 0xa9c4ab82ab004a) (w 0xd941ca40258e4a 0x1061df804081f3 0x8e640284790209 0xe560ba86390d31)))) (q (q (q (w 0x168402a80d9099a 0xa9c37a826b04c2 0x1562be82ab004a 0x15cc11c835f0b49) (w 0x177c4c042398006 0x15c11c85a1944e 0x6c4186886500aa 0x9a4135898f09ea)) (q (w 0xaac01282a704c2 0xaac38b822e80ab 0x191402bc02503fa 0x14bc1f9842a8473) (w 0x59c08a85730a86 0x1a3c02880170afa 0x133446c80fd029e 0x93c0be83510e36))) (q (q (w 0x5e153802504d6 0x86a08ac07902ed 0x202c2b941fb83f6 0xa9c00b8493144e) (w 0x47c21880d48437 0x16840b7816d0ae6 0x29f208fc26104d2 0x3640a7811f00a2)) (q (w 0x9410d80170472 0x15f41ca4051854e 0x14600b80d900a2 0x14208fc3e31465) (w 0xc1c00b4051860e 0x53e225837e802f 0x68a10dc0170d95 0x6641ca423981fa))))))) (q (q (q (q (q (q (w 0x15cc3ae8437026a 0x36411c8105023a 0x1b430641058006 0x7b42be810502f2) (w 0x364134839309ee 0xa9c4c78017004a 0x9ac298864504c2 0x41610d805500ae)) (q (w 0x1b430883f30c11 0x4760bc89f5088a 0x13c1d3850d03f5 0x21941b1811d00a6) (w 0x13540d8830b061a 0x414278860f0afa 0xaac06c84bd0436 0x5c0288055004a))) (q (q (w 0x984153826b131e 0x263a00bc0570c8a 0x27da012c2df09ea 0xb7c01282b31312) (w 0x5c130826b0362 0x13e1c385c0804b 0x205a028c2d514a1 0xb5413285530c0e)) (q (w 0x7dc175834e80ab 0x4162bd868680af 0x257c456853513ed 0xb416d82b3055e) (w 0x15e4372869a823b 0x1cac29c8746826b 0x3642bc84bb00aa 0xd3c1aa817d1226)))) (q (q (q (w 0x35a0fdc02d05b6 0x7ec54989590522 0xb416d8913069e 0x132c1ed411d823a) (w 0x47608e846083f7 0x1e642f7835b075d 0x1ad448a89208437 0x1b7a11cc26513b2)) (q (w 0xb2130c1d506e2 0x1f9c0d0426585b6 0x13cc3d08119029e 0xa4419b81cb055e) (w 0xd3c4fe89e10cf2 0xb4132891306aa 0x53e132834f1262 0x53c0d681ab0e55))) (q (q (w 0x47608e84610d06 0x9415681c30659 0xb416d84611042 0xaca08ec11d004b) (w 0xb6c4908017802e 0x99622e84b6829f 0xb7c00bc0170559 0xba41a64269838e)) (q (w 0x18c40c0860284d7 0x67c1354181884e 0xaae169841084d7 0x1142186c005078d) (w 0x624241432d817e 0xe4e21d870086a3 0x2ea158c2b10ee1 0x2dc19640bb8aba))))) (q (q (q (q (w 0xac61b982b0865b 0x1ee1f183eb00f5 0x159a1cac3bd075d 0x8ec0f043a788ba) (w 0x22d445e8704878f 0x168c2da824c8823 0x109e0e18644849b 0x22b44518957046d)) (q (w 0xb416d81cd130e 0x255c47187f88863 0xb4230814f05b6 0x248415980b70012) (w 0x4d20a7c02d05b6 0xa440be891907c6 0x47403487f906aa 0x10c416d814f122e))) (q (q (w 0x1fe209ac02d08c2 0xb411c81b10e8e 0x1184218814f0386 0x2a7448c4135826a) (w 0x10c416d8917026a 0x4d6230814f005a 0x2620a7ca430239 0x14c0978927016a)) (q (w 0x245c0e182910362 0x1fe409a807d0006 0xb416d8355033e 0x7e419d4053829e) (w 0x67402989fd045e 0xb6c03e87f906aa 0x940a78135005a 0x244c230405388c2)))) (q (q (q (w 0x14e029802d05b6 0x14e02987d90059 0x364034865f06a9 0x278401682db055e) (w 0xb6c012834f0676 0x6c203ec053005a 0x1f43ef833708fe 0xd3c08e83c912ae)) (q (w 0xb416d80190c8a 0xfc04c407d80a6 0x46405a81a10406 0xcdc14882af0f42) (w 0x1c2c0e581b113c2 0x14c03e8237046a 0x643228355069e 0x6601682db004a))) (q (q (w 0x9630c82cd0cd5 0x74a016c19b0f51 0x51c32e4053931a 0x1cfc4d7407d8cfe) (w 0x1c04640b582fa 0x5b42664119800a 0x63c33d411d82fa 0x4d63848648825f)) (q (w 0x195c33b82c10d61 0x6761608810829f 0xb420e9c0dd02f1 0x1a4378423981ee) (w 0x18ac0c4890485a3 0xc64193862e85b7 0xcee24c867e864f 0x26c04c81990035)))))) (q (q (q (q (q (w 0x10c62ce84b68137 0x162443e820f0b21 0x10de1a3834503ba 0xbfc01c82070b5d) (w 0x1b3c3a2444b8602 0x20bc316436986d2 0x6431844619132 0x11fe16282cd0c5a)) (q (w 0x12dc4a4849b11fd 0x11fe23f86148907 0x2432278c5251019 0x7c42c842e585ca) (w 0x7c615c82bd10fe 0x108a074c0e904ad 0x16c40fa42578712 0x7b60f683968713))) (q (q (w 0x19d21cbc2e1136d 0x644d744238032 0x13de4e2864489e7 0x8fc036c06d0025) (w 0x8662bd8218847f 0x191a286c01911b1 0x13ec1b6c35b06da 0x148428583ae89f7)) (q (w 0x6c4285c0030f0a 0x15f41b684fd05aa 0x15f427d821903d6 0x5a27dc21903d6) (w 0x86e00182690436 0x86e10d836d09f1 0x19ca1b6c45d087d 0xc10c821b1276)))) (q (q (q (w 0x12c221fc57d09f6 0x86410d843f0042 0xd22010c57d09f6 0x108c00c85a90a1a) (w 0x1a9210cc4f7056e 0x183210cc2190112 0x1b4306421b8316 0x108c0f386450436)) (q (w 0x74394406d8432 0x1e141ca851c8433 0x1b4010857d0006 0xadc0f383488043) (w 0x834210821680db 0x4241a485670d5e 0xed416685690696 0xd4434f4109896e))) (q (q (w 0x15f421181090d2a 0xfa42e388708213 0x12544d188eb0a32 0x424310862b0c4e) (w 0x15f421184b7076a 0x1462084c92909e6 0x1a9c3518623059a 0x108c27989290212)) (q (w 0x1482084c57b0c8a 0x15f40018785072a 0x126413e41098212 0x276041809c841b) (w 0x1e12020c0410f09 0x2640208061075e 0x15f4001809d0332 0xa601080830052))))) (q (q (q (q (w 0x8404187130212 0x18604189c28083 0x82020c0410042 0x1aa2041c69d0dae) (w 0x142c1a4809d8482 0x20c15b82d50362 0x1914134857d0846 0xa6020802909e6)) (q (w 0xa2020c57b0979 0x982010c02100c2 0xe5c0e381d1138a 0x21fc4e381868053) (w 0x90431386671102 0xadc322800b0692 0x1c3c0c3862680c3 0x108c03086b68107))) (q (q (w 0x844e280290d1e 0x426274879680c3 0x26740bc80710145 0x28e408861908be) (w 0x19140148423056e 0x108a0c3c021138a 0x271432280210146 0x1a435240a38052)) (q (w 0xa4010899d02f2 0x12f2051c0a3056e 0x9120e3c7570af2 0xc0b083790562) (w 0x1fac051416183a2 0x26bc4e286450482 0x71c0b084230052 0xa404180190212)))) (q (q (q (w 0x584010868f0846 0x21da041c109038e 0x86415940a3800a 0x20c29184f504c2) (w 0xa42798187138a 0x5a44cb85cc8213 0x15ec02a815701aa 0x13cc322884b0976)) (q (w 0x2240d283a5077e 0x11dc23983bb00d2 0x1c8c44d8785100a 0x1b0c08087551162) (w 0x20c00c80050212 0x6cc51882288107 0x79c20484b70566 0x1b0c22b81010eaa))) (q (q (w 0x356041821d00c2 0x35412283a506c1 0x11cc08088b10f0a 0x1b404180610d86) (w 0x182036c083043a 0x1914036889b0106 0x13ca030c423138a 0x114a014c0610052)) (q (w 0x145c0ef406186e2 0x157c4f7406d8fd6 0x26f2041c345096e 0x13fa06ac8bd039e) (w 0xb62084c4d103d6 0x55e16482cb0ac2 0x18c20b0c51504f9 0x14542c287a714ce)))))))))) (q (q (q (q (w 0x78c15b851311de 0x15142b184e1136a 0xaec316418788fe 0x12bc0c341c78032) (w 0xc7c0e38630830f 0x19020e3c62f064e 0x19040c384af0ece 0x21cc13b84b8830f)) (q (w 0x15142b2897b09c6 0xbdc19541d18a0a 0x7440ab8279038e 0x140c2e485c70b7a) (w 0x151439d827d0a0a 0x61c320846308ce 0x55c0b0856282af 0x55e3208545030e))) (q (q (w 0xd7423884030f11 0x61e1d6828c82c3 0x71e109879f0d7d 0x23408c804311c9) (w 0xcbc1188235003e 0x7e00c81af03ee 0x7464b786db0361 0x7ac35f8309069d)) (q (w 0x640e8c1d1131a 0xd4a00fc01f0a46 0x118434741e38916 0x45c09480690852) (w 0x7dc41082350d7e 0x66c0be85230032 0x6400f81d103c6 0xc3c3dc401f8a46)))) (q (w 0x11ac3bd41178296 0x2447c82da83a3 0xf9447c861c83cf 0x79c0e885f90012) (w 0x1e78902 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218254266155014),(7,252556997199629658077849288746),(9,292760367212527630),(11,1121499123901980838),(12,1581239),(13,109412682498185),(15,72844901917263207517519963),(16,963884132261617799),(17,9150553451042148909206),(18,9150422813657874776121),(20,136903090692231),(22,106114483200153),(32,1859771),(35,127008090284239),(37,13892804747),(38,130305953980587),(39,4427691511730084937772),(40,9187573055923462529205),(41,8892371075109162901638),(42,9187573047676252905653),(43,9187347846802083012779),(45,8892321548159524642955),(48,69521204589650608743833750),(50,995390085313699978),(51,14362542169),(54,508957339790303264),(61,9961750731850824892422),(62,981897980947316763),(64,96218408689799),(65,4464526447035571208224),(69,74962330121229603585056975),(71,8929264587446643253417),(73,65288783350142316842197135),(74,106114416115865),(75,544759207414946667989560336524),(77,7342560832395194515596),(78,131945757810735),(81,8929061901823173116039),(90,136900540301345),(93,126456119214201),(94,8043645173793991163964),(105,66196547657538609962229900),(106,9150666051479267565703),(107,616567288431679147526644490420),(109,128105521250476),(116,391845606865551379),(121,118477903405421912725274630),(124,4243215057748434214934),(125,968358042658816138),(130,927844335696650318),(131,117659959230615),(132,9150666051479267647654),(137,62125561430033),(138,43433863675930),(139,102816082534555),(140,113259563843727),(141,932353986262294695),(142,8117432186925086769185),(143,1080983767805976603),(144,517963990765748250),(145,136901614207129),(146,1572897),(151,136352327729185),(154,9150449853955188408377),(158,414381199000559645),(164,85232590958001442349342730),(167,9150666030035837517881),(171,1116978477213294620),(173,34759827421229969580310534),(175,8855274888140710928435),(176,9187573049875075080398),(178,121508719665298),(181,544755278406032920444406988938),(184,614084153543645455257628246048),(189,3357699279667998179350),(191,1117010367815032890),(192,105563586428961),(195,5050894457754516731096352951566487),(201,85772108693537),(203,23575750664013640577925126),(206,544971292999606304),(209,7084234351171951747208),(211,13282196227155414196269),(212,222104838832168),(218,544965794837422121),(219,31131758528153741401669642),(221,517946396499173414),(223,10847144907794660253719),(227,75264524651096823370735789),(228,136354878382214),(232,66526560649241),(233,17593863880711),(239,59379802447931),(240,33853797224871843798065196),(241,106115422748825),(242,102266997956777),(243,5030609562899877186769075506470944),(246,128102769434758),(248,117268202845092329975832614),(253,1049465720663236750),(262,66528171884635),(268,13892771975),(272,409863304178425888),(274,508942495175229478),(275,8523382168583599734931),(281,96218408665131),(284,64986551913254707258335368),(287,35737282281489),(289,1116998272919207993),(290,8929206034605582499975),(294,33852284366665173325643792),(296,2914878330061172637728),(299,28110329332748067646021638),(303,1089990971020664967),(305,968375087236817043),(306,66526628208672),(309,869298093518168209),(314,93468891430958),(317,50581561876533),(318,66528171884636),(319,36271980932527024283156552),(321,8929061902373466005673),(326,75264192533143952200892568),(332,2213875032562933694490),(338,100617059377291),(340,968324503526703130),(341,100617461899411),(346,7932924208295196278922),(360,9597018137),(363,986407080079843475),(366,66528171491357),(370,1121502422638174368),(371,599232500292505204447992463560),(373,136902151184556),(375,75264524642109967228846280),(376,127005874397230),(378,6751801097942783492122),(382,2250768515762013560846),(386,517946396431958042),(390,8486488680436113793171),(403,102265050898493),(406,118761685672083),(413,119860592615502),(417,115458788237401),(428,220457719136328),(435,12027736552154121953286),(436,118211393167499),(437,1040451924674601102),(438,66526292623430),(443,972895731307700371),(445,65894353330339971014918343),(452,1819486138248028170),(454,10469703712),(457,8043600134497370824774),(460,8892371093803075444872),(462,27506161805062804009533446),(463,15906611372),(464,3099404326940615180298),(467,66528238821432),(470,119310837670039),(476,4132561616001103659048),(480,16712081639),(481,16107815056),(483,277330306866150151540777033775),(487,106115422724241),(489,544759813907237043329574289551),(491,8117553796212875042955),(494,12953518113),(508,9187564043226314096814),(510,34457559077345613054541847),(518,954879131560116373),(520,8523413693780991590574),(523,9150512907648506642489),(527,36272091640011414164799540),(529,1499200),(531,100616656707630),(533,119859653066785),(534,7121217923957040218145),(535,9150675063618673508408),(536,224306278293536),(537,1121528812594954408),(538,14831779872),(539,1747447237317197856),(549,18136064244234807050354728),(560,6715317454405764382734),(567,36271058496239748084465688),(572,136903761952921),(573,14832836640),(574,869295894427836569),(577,8043708243432174190624),(580,34760011924701152962363398),(590,10469744731),(594,66497856761726133561598091),(595,121510733349021),(596,69521278372141444151459974),(597,14832844956),(598,14563368992),(600,132505782575302),(601,8855364982675931365464),(602,56825306493165181198278796),(611,4243215053349246623782),(614,12886179873),(617,463901001343385614),(620,299615947213726825630455423008),(622,1121514516997619865),(623,1116978477548445757),(627,113262583201825),(629,16175128777),(632,1121528812863561843),(635,113811735502894),(639,9150666051479267508390),(644,4132561606655254822952),(652,4464621020978478514208),(661,132504104665261),(665,126456722931745),(667,134704335896755),(669,8043744299717789376590),(670,96218677125259),(671,8486322008206566809616),(676,120410416210059),(679,112434528956207939050758196),(685,136355885252793),(694,131957033476281),(695,136902151209141),(698,1121523865061097589),(707,7969961796231957798986),(709,213856219643910),(710,120410415939723),(711,216055242899462),(712,213308745809960),(713,222652312666118),(714,224851335921670),(715,224853617901608),(719,3350811),(722,136905372631213),(723,3187015),(724,1080969473349263407),(725,3186983),(726,3186987),(729,3350827),(731,3186995),(732,36270136028414079079350296),(735,3357699279667998572614),(737,3318087),(738,3318099),(739,222656742391880),(740,224306009833544),(741,1121523862846480534),(743,30830486416546749686562822),(744,9187564044322335940742),(746,2878034390303264292870),(747,1049440979504169129),(748,105565598990369),(749,186368428949510),(750,1121523314097250473),(752,222654258888719),(753,355814610286411801),(756,1085494518957662409),(757,522479135600836680),(758,842269349062525062),(761,1080983767000743968),(762,1035948325181448397),(763,136902150922385),(765,8855473083357954695207),(766,130304208887976),(770,9150670554526454767788),(781,1117025762320228430),(783,117659959230487),(799,128101225529400),(801,136355549659256),(803,119860660633798),(807,1080943078560546830),(820,69822218379288215059660832),(828,136904768463029),(830,224306345377817),(837,108861315211279),(838,102816082436235),(841,127005942538286),(860,1035927981598785704),(861,50031738748950),(862,98531217830747915955060808),(863,1049465169229766826),(864,8523219982912391184416),(866,968389932254576791),(867,28110587807869520008265734),(868,1089987120515678387),(870,1179761),(872,1040445325121503367),(873,954876934080757899),(874,1085494518957400233),(876,463901001410535466),(878,224306345467980),(880,508942495779250208),(881,463919145969901590),(883,105562780868672),(884,50031738748942),(885,35738087784496),(886,35737886392337),(887,30238717452302),(888,3691192334),(889,1121523864993988761),(891,102814874558598),(892,106114416181408),(893,1040432131183337622),(894,1117010367546597430),(895,1121530462063755417),(897,213310893555784),(898,127008023109774),(899,113812004266123),(902,1035930179346415643),(903,1080983769819512859),(904,1117025214175477928),(906,132498063933478),(908,1116994424628682904),(910,1974381),(912,16174751913),(914,842273747645841542),(917,837770148085883052),(918,1918659564040838266886),(919,66528238559257),(920,136352327213111),(921,113810661818503),(922,66528171671602),(925,66528171753532),(926,7785512989),(927,136902151053472),(931,103915594293390),(932,517946946456313882),(934,126456051392551),(936,864776894657568827),(937,118211594215559),(939,1040455772629557383),(940,1121529363693240532),(941,544998782669357081),(944,8486326530506415587462),(945,12953493664),(947,66528171720760),(948,6107578442),(949,869298094524833945),(951,32437740740630),(952,1040449725517127830),(953,50033080877071),(955,224306009858124),(956,5905842205),(957,6107627552),(958,869297544769020057),(959,48384350666807),(960,120410415964299),(961,118761685926023),(962,13893189767),(963,1121530462130856089),(964,8486475169637500305608),(966,8486331036855090659496),(967,47832447057946),(970,8560329705974331457736),(973,128101225758808),(977,224855966539786),(978,1842020078497939466),(979,224854490456104),(980,106114483224733),(983,1121529912375025817),(985,8486466158039527440518),(987,517964540253012019),(989,4132561611054912176172),(990,4169455099202062680104),(991,106115422855328),(994,1121515060645560377),(995,6107578397),(998,108807788399861599707005000),(999,8929206035155875692742),(1002,972895730301067417),(1012,1089975025887764626),(1013,35738087718944),(1014,463919145969926223),(1015,544986136809275424),(1017,118761684885527),(1019,522480784196984851),(1021,8560329705972183711912),(1022,8929061901822569136274),(1024,63227757641747),(1026,136903762043084),(1027,1040450275608289415),(1028,8560329705974532849870),(1029,14563377184),(1032,35738087784480),(1034,128100017422374),(1036,4464621008333423632416),(1037,972895730300936330),(1038,4243215057748501389391),(1039,30238717460505),(1040,106115422945453),(1041,1044962122311327951),(1042,120410416398475),(1044,127007486197961),(1046,1842034374364004401),(1047,47832447057934),(1048,101709188128800),(1050,113812741292054),(1052,136905372631244),(1053,47832514355238),(1054,16174784604),(1056,16174915757),(1058,132504104575136),(1059,50583642456123),(1061,1089990971155439762),(1062,1040450275608486035),(1064,517963990832963606),(1065,517963990832963654),(1066,10133700622),(1068,1121528813870399686),(1069,1121523865061171369),(1073,4169342502613838889009),(1077,131953610326070),(1078,131955221250102),(1081,4464621032526035189812),(1082,113813010899083),(1084,224854087524358),(1085,66524815990816),(1086,50581897388064),(1087,1747432393037717551),(1088,292766414929133593),(1089,1819489987075645487),(1090,12953550881),(1091,106114214789273),(1093,8117409665079062012051),(1095,106115557032093),(1096,1049465169229701254),(1097,127005338452137),(1098,12953297049),(1099,106115288629401),(1100,50029926785038),(1101,118211392708743),(1111,8523413684433464967302),(1113,1040455773166624934),(1114,69823804979453883109982342),(1115,599232499111764944048062873734),(1118,127008760782983),(1119,66528171851832),(1120,292766414526480401),(1121,132505044328590),(1122,1049465171377447046),(1123,1035947225669755014),(1124,131955221332032),(1125,113259361722383),(1126,43433863675926),(1127,463901001410535438),(1128,131954280882240),(1129,981890277789138976),(1131,48384350765111),(1132,12886081569),(1135,35738087735338),(1136,927847080649941007),(1138,56826413423925238221193362),(1139,16174653611),(1140,8523413693231168536710),(1142,65894427117316265315844242),(1144,131956026753114),(1150,1687696),(1153,14631010397),(1154,9150566958538603757600),(1157,56826413423925238221193367),(1159,127008761045127),(1160,127558852501670),(1161,127005942538415),(1164,75264561576132708304060583),(1165,16712081577),(1167,1121523315976298665),(1169,118761685573767),(1172,136353804386393),(1177,11745411211),(1180,8597218683924583137414),(1182,1121502422637977753),(1184,119311374590104),(1185,106114214731921),(1186,9187568546825404866761),(1187,128106460790951),(1189,130304611573926),(1192,11745214503),(1194,132503634829478),(1198,13892935819),(1203,136354877808745),(1205,12953518141),(1207,106115557187752),(1208,968375087236792473),(1209,74962256293718160435437736),(1210,842273747646120104),(1212,1116992770998689846),(1220,8523238036351483216022),(1222,16175128745),(1223,1121529363692978356),(1224,8486430115490425069607),(1225,828762948898177171),(1226,119857236893723),(1229,8486322025257118032006),(1230,963872585039691799),(1231,151044402599570505968350543878),(1233,508942496047685664),(1234,118207768879242),(1236,1035927973074952206),(1237,544971292731113504),(1238,25840670949393),(1239,12886147105),(1240,27179851848),(1242,27381178440),(1244,6863017558368784269427),(1245,66528238829641),(1247,113811198918795),(1248,418874348972097542),(1251,213858971246598),(1254,4362567736),(1255,1085493966248665222),(1258,11745411087),(1259,96218677100583),(1260,1121529912375124149),(1261,213858702778378),(1263,106115490029747),(1264,12953493683),(1267,162181455118376),(1269,508942495980576800),(1270,2176950012070290743302),(1271,7785373756),(1273,3431418692620765241391),(1282,136354072559709),(1283,1117012562409095200),(1284,103916399558813),(1285,378345254686359579),(1286,113811198886023),(1287,11141234734),(1288,66497856824778177679360139),(1289,1966159),(1290,1966286),(1293,7600923345158597246998),(1294,3283912301719798759430),(1296,50029926785046),(1300,102816082665614),(1305,1080983767806246939),(1308,55313890563351764820819982),(1309,1121528813870317752),(1310,981902378725490711),(1311,6107537434),(1314,418874352126631976),(1315,50033618018336),(1317,131955221282874),(1319,1785949),(1325,32437740740622),(1328,10470162465),(1329,106115489800337),(1331,106115221364881),(1333,3959660566),(1335,10470228001),(1338,9150666037730405482528),(1341,106114483200145),(1344,113260167405646),(1347,9150512885655724056608),(1351,10201727009)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2526713,get4 s2526713 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2526713 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x159c34784571099 0x7443148545074e 0x22cc1b9811a842f 0x1a3c49488508237) (w 0x196435980df0236 0x79c54382170c56 0x45c18881fd097a 0xbcc38889e10af6)) (q (w 0xd3c15b81eb0e32 0x148c00c81a10662 0x1ae200fc17d003e 0x246c274896f00ae) (w 0x7e2918019003e 0xd543b187bf01b5 0x74445f862880af 0x190406f8a2081b7))) (q (q (w 0x15ec06d862b0cb2 0x5f426b801905d6 0xadc00f819f079e 0x1afa06dc52300ae) (w 0x36c0fb871909d2 0x15c00f819f0032 0x20f41a740db8a46 0x7c1e7890301b6)) (q (w 0x7e240852300ae 0x80c38881e91265 0x20f206dc6bf0426 0x14ac0d883371206) (w 0x7c29180db131a 0x36e240834f0032 0x1ae410180031335 0x36c48d84e9038e)))) (q (q (q (w 0x7c00c834f0a46 0xbac47386be81b7 0x36e06d801909d2 0x45e41685f10a9d) (w 0x5e40ba806b138d 0x67e118864480d7 0x1de20d0c88113d9 0x5c13841c788ba)) (q (w 0x15cc0ea832d050e 0x220e8ca3b0f1a 0x66404b41e780fe 0x6660348176812f) (w 0xaba0f4c1ab0bad 0x39c0bd421385c2 0x66c443417b87ea 0x72c0e680ba842f))) (q (q (w 0xd1417d829e8397 0x7344ea421b82ea 0x9862bc86aa8463 0x1faa134c57b0d55) (w 0x2042138c24b0316 0x1c0a13bc3190f8a 0xbfa157c495092e 0xac612c81bb043e)) (q (w 0x184a15dc25911bd 0x14dc22842d9831a 0x13f41c784b085b7 0xc6c12a830085d7) (w 0x15e02b852284ab 0x32c0b380651115 0x1960d7814b0666 0x1940c081e30325))))) (q (q (q (q (w 0x1edc243406582fa 0x259c35441678602 0x5ee0a0817a8303 0x77412c82b90895) (w 0xeac25383d68327 0xbee40a857683c7 0x156218dc5410d55 0x149425e432b8a4a)) (q (w 0x9be292826e865b 0x1aaa197c5250829 0x101c355434b8806 0xdc6292840e86a3) (w 0x15fa1bcc5250825 0x14942ab438f8a4a 0xe5e2a886aa872b 0x1d62136c26d0d55))) (q (q (w 0x14943e743a78a4a 0xeee2928944875f 0x1ff21dfc525116d 0x149448c43d78a4a) (w 0x100e292842e87eb 0x22a06bc52501ad 0x1494141408b8a4a 0x97e292825e8507)) (q (w 0x23a122c5250489 0x14943f4408f8a4a 0x1026292861a880f 0x1aaa173c52505cd) (w 0x144355440f93b2 0x104e292898e80a3 0x1aaa20ac5251095 0x1494051405580aa)))) (q (q (q (w 0x74629281d08147 0x1aaa210c5250d91 0x1ebc355416182c2 0x3f423b82da8853) (w 0xb6e17086ff09ba 0x15a2217c2bf0689 0x124508443f88ae 0x117e22e869e8897)) (q (w 0xc00c89cf1265 0x122e173878888ff 0x8362be820d0d31 0x5f41a98477135d) (w 0x1ab424584570ef6 0x1a641848501041a 0x14441af835b0afa 0x48c2b9420d842a))) (q (q (w 0x11742c186ad0a86 0x207422b8067149e 0x15f434c820d0d1e 0x1a842808683042a) (w 0x12441af8378841b 0x1c10a839f0a22 0x854101838f0092 0x125618c85848917)) (q (w 0x143c23f85450cea 0x8540ff82030a02 0x74a24bc20d0cca 0x165431289af00ee) (w 0x127c32a877709ba 0x77c127825904b6 0xec423f867511be 0xc40ff85110a1e)))))) (q (q (q (q (q (w 0x122c33282150406 0x14040f78683041a 0x74e24b86ad009a 0x7fc02281cd046d) (w 0x32c0b741df842a 0x83615b896a8197 0x96e33582bb0cb1 0x159419e84950269)) (q (w 0x19ea12dc25b0a8a 0x1cd417f82b712d6 0x161215dc2590376 0x192c106c565041a) (w 0xaee15d89790cb2 0x19ac32d85450419 0x24cc0d9825b0576 0xfb41e0852309ae))) (q (q (w 0xe7c287849103be 0x1340f78501071e 0x8540ff804903a6 0x77e07782a2809b) (w 0x47425b420d84b2 0x137c2c4425b88ae 0x240c08e8a1b04fa 0x1144245c0d90577)) (q (w 0x96e197890304b6 0x34404d817d1209 0x15f412d816d02de 0x6c04c89048137) (w 0xd3c1a982e302fa 0x23a427685fd0136 0xfe402988af09a2 0xc0e9832d0a02)))) (q (q (q (w 0x11401f8049000e 0xe7c0fe83090afa 0x134287851106be 0xbbc15d401b842a) (w 0xb4c4c4897101b2 0x15f401f80490a02 0xe7c0fe830b0612 0x17f400c851106b6)) (q (w 0x74c196801b0daa 0x14e10a804d0a1e 0x24a404c811d0905 0xcb436a802f0032) (w 0x26c24580228137 0x8e00c857d0a02 0xb540e883ad0b95 0x1b54274885905de))) (q (q (w 0x12402980228137 0xe7c1848045007e 0x1c2be835f065e 0x6c36a85fd0136) (w 0x854287851106b6 0x74c001804d03fa 0x132c3454023865a 0x6cc29180990456)) (q (w 0xa2c01782ad0c8a 0x17f4011816f01a2 0x143c1ad801b0daa 0xc2c0fe839f0a22) (w 0xfc022804d0612 0x8540f780030092 0x1ab200dc1d3065a 0x15f4280890304fa))))) (q (q (q (q (w 0x243c00480cb0782 0x80429184ed0bfa 0xf1428781d3065a 0xc3c184839f0a22) (w 0x6e10a801b0406 0x19d4193849d0b11 0xa241cf828b0896 0x80c0ff81e50bfa)) (q (w 0x140400d8269042a 0xfe09e863a8047 0x24cc264831b07da 0x8c23f8523093a) (w 0xd7c2ad850f0cca 0xa2c22582810a22 0x17f41448203073e 0x9a410a81ff03ca))) (q (q (w 0x265418140238036 0x198431b8321008b 0xa24145844b0046 0x7fc0f781e50bfa) (w 0x98410a8203073e 0x1c42011c01b04d2 0x7fc10182a51226 0x12610a850f04d2)) (q (w 0x93c06c88ed0635 0x115c32a829d0542 0x9842b285690a86 0x6cc4a384c9000e) (w 0x80c0ff84d71266 0x854288835f04d2 0x148c00d80230092 0x7fc30282150a1e)))) (q (q (q (w 0x6c13482150a1e 0x199424e803e8047 0xa4419b831b07da 0x22442fe84c913c2) (w 0x7fc499852303d2 0x85410180030a1e 0x19d41a7801b04d2 0xadc02486550582)) (q (w 0x11201fc01b0046 0x26341a7847d0626 0xb14338862108fe 0xfc33086510582) (w 0x7bc01182b70092 0x9a40ff820304c2 0x1ab410a801b0a1e 0x14425d80548047))) (q (q (w 0x143c1e08022807f 0x75c4a54045842a 0xfc1018003008a 0x9a40ff891b0bfa) (w 0x98410a850f0046 0x226431d401b8036 0x17f406580650047 0x1a41e2839f1236)) (q (w 0xc241878009010a 0x8041ec87850d32 0xef44ae82030afa 0x11600d82150a22) (w 0x3142288243087d 0x8c0b780b3015e 0x1ab40f5834f11b2 0xad434c804505d6))))))) (q (q (q (q (q (q (w 0xf141ad839f06fe 0x8b4042806907aa 0x15f418787850012 0x135c101830b0612) (w 0x8041de83d90a46 0x85400d851112ba 0x36437d84608047 0x11644c81790c6a)) (q (w 0x5e406c86fb1479 0x17f40658065008a 0xcb4011811b131a 0x15f413483090616) (w 0x1a40428009061e 0xf643c282030402 0x14441de83c512ba 0x143c00d8215073e))) (q (q (w 0xd4c2d4401b842a 0x116027851a8047 0x18ea024c3e910c5 0x6443bc404d830a) (w 0x1460c28778809f 0x185a029c5450ac5 0x61431640558312 0x2660c685fe80cb)) (q (w 0x27a04dc18f0c95 0x250c447409f82fa 0x1940c7864b069a 0x17404f40c582fa) (w 0x314032809b112e 0xd3453d889680bb 0x5f40c7864b111e 0x26402e802b00ca)))) (q (q (q (w 0x7e44df405580aa 0x6ac0fb86b880bb 0x266283858880cb 0x26e14f81bf0539) (w 0x1af204fc5e50f99 0x25e404f40c587e6 0xdc204fc6591362 0xf041e140cb884a)) (q (w 0x46e06c8a3881a3 0x1d4208ec2c10689 0x82c0fa413d864e 0x28e08080a2831b) (w 0x2362080c1010489 0x1b4c1ea419183ce 0x36441a41ab86d2 0x11120dfc423031e))) (q (q (w 0x364347836307da 0x42a0dfc1bf089a 0x6fe0df80b90432 0x4f609e83270cb5) (w 0x74624786c5037d 0x11341d7835f0c8d 0x7460e881bf0892 0x11340e8834b0355)) (q (w 0x11341ed41ab837e 0x7400441bf837e 0x760d580b9037e 0x25205cc4bb0635) (w 0x225408140958672 0x44a081c0190006 0x1bca089c5fb043e 0xb40d841ab89ea))))) (q (q (q (q (w 0x3ee08180fa805b 0x1c420dfc7a9112d 0x176c1ff41d18e42 0x1b8c222841b015a) (w 0x5d4019807706ca 0x95c08841d382f2 0xd220f2c3b5021e 0x64c3f541e78536)) (q (w 0x1fba0c9c3191022 0x115c13b41e98932 0x7e64ea817883d7 0x5da0ffc44706f5) (w 0x1bb2100c073028a 0x1b1c220420b8496 0x3fe07f8226842b 0x195c358819d0ccd))) (q (q (w 0x105c37042198cee 0x442e7421f8d0a 0x111422d80330282 0xfcc428817902ea) (w 0x90e4c989b8844f 0x1392122c21d0ec1 0x17c25a42578bce 0x96e1e6844280bf)) (q (w 0x96a13bc14f0805 0x5e40a18077143a 0xf7c0ad425b82ea 0xab611f86448537) (w 0x22066c0cd02d5 0x1c081416b810e 0xb610b802c8207 0x5dc10bc2fd068d)))) (q (q (q (w 0x640c5865a856b 0x64156865a8577 0x21d43c086010576 0x62c46042ad8756) (w 0x21d432280190cea 0x1e0430682ad0756 0x10c2c6418b8afa 0x1a403f864e8087)) (q (w 0x19940ce86ac855b 0xb6215dc6550cea 0x2a3c09982ed06da 0x42c347817d0322) (w 0xe4446383630316 0xc1bf800707da 0x26a2169c58d00fe 0x12440b285230046))) (q (q (w 0xe4454782d3025a 0xeac1bf88c5118e 0x1fc03485490c8a 0xc003810b02fa) (w 0x8e412858d0316 0x1c0f1837904c1 0x2a3c53080d31052 0xf403f83ab0046)) (q (w 0x5b2011c17d0b1a 0xda425340d3812a 0x6445478a6101a6 0xf403f80070006) (w 0x1e011817d0b1a 0x1d34011c4c50d41 0xab4089853e807b 0x135c01e407f80fe)))))) (q (q (q (q (q (w 0x1fc1ea852306c6 0xc19688b51352 0x1a42a486450316 0xf61d582610b1a) (w 0x1634034882f0ca9 0x62c01e868f000e 0x4fc12d40078086 0xed4363403d82ea)) (q (w 0x12dc01980110702 0x11040c486f10f1e 0x14a414f404381c6 0x164203fc2c10ace) (w 0xd1c1a483250596 0xe418040d390f6 0x5140f240e385fe 0x5d437884b7001a))) (q (q (w 0x11ac06f81890222 0x1ea4443842c801b 0x302085ca8f02fa 0x11641ce40cb8196) (w 0xfcc0bd85bf08b6 0xf42088c365103a 0x57c32b411386ca 0x5dc03b8488825b)) (q (w 0x62e441869282bf 0x64633881470cb5 0x12ca079c58f01e5 0x2d437c41e39206) (w 0x29bc5478a7b02fa 0x6260c48624816b 0x220abc1570c79 0x58c04b41e58206)))) (q (q (q (w 0x4ac0ae813302ca 0xac174823901f6 0xae0be818904d6 0xac4478a630311) (w 0x25e194873a8057 0x2982015c02b0099 0x1242015c02b0216 0x49207dc40b029a)) (q (w 0xc6439d402b8056 0x4ae11786448217 0xd2c05cc3970171 0x57604286448267) (w 0x20c43e83e1083d 0x12643bd89ef02ce 0x4a041ca3f0632 0x5f404a41638482))) (q (q (w 0x6240928a63024a 0x6543b5862482cb 0x25409281650c1a 0x5f409281950c4a) (w 0x18940df81650c1a 0x5f40b2860d032a 0x1360268125012b 0x211c31d877d0cc9)) (q (w 0xedc237841b0f8e 0x1343bd8583070a 0x98434c8a4f021a 0x1bfc2a1855d0876) (w 0x1fcc297416585da 0x195433282590d76 0x62634c85430032 0x6560ba87f3090d))))) (q (q (q (q (w 0x18ec0dfc13b0936 0x13434c8189127a 0x59423b82ed0dfe 0x40c31d41898afa) (w 0x36407b876f0012 0x14bc1f684510f06 0x5940c4866504b2 0x11dc17686ff0a86)) (q (w 0x40e00c8655009a 0x11443c180f703c9 0x3dc1f6873481ef 0x6432a866504b2) (w 0x16c40da81f282cb 0xc744ed85930b22 0xc143a48255006a 0x296c09c80eb01ca))) (q (q (w 0x18ea01ac25914d6 0x134332803502ca 0x40c35680190caa 0xec1f183a0806b) (w 0x118c1db82110f76 0x160c3b4819508ce 0x293c2a2877b13de 0x3dc1f6857d0d32)) (q (w 0xd408186ad009a 0x21cc1618564806b 0x119c23185eb0f7a 0x15143bc873d0946) (w 0x18ec2518097009a 0x1ab400c8655006a 0x7c34c40358206 0x22541c6401f8afa)))) (q (q (q (w 0xd601a8457009a 0x25e00085d30745 0x13425b8261149d 0x6e00d852081ef) (w 0x9a207bc03501ed 0x51c0ca4103806a 0x19941308699149e 0x13407b84570206)) (q (w 0x1aec3324035806a 0x3bc026826901ef 0x6432a80350d1e 0x24f431d41038d32) (w 0x5d422e813b0d5a 0x1954077804d10a2 0x1a3c34c81030032 0x13434c80f7006a))) (q (q (w 0x195401a868f01de 0x2641ac40f78032 0xb3c2dc85bb063e 0x26413c827a8133) (w 0xfbc22c84408133 0x13422d84b68207 0xa8a09cc0350d1e 0x43409c809903b6)) (q (w 0x199412c8103067a 0x195401a868f01de 0xd434782650032 0x199412c829f009a) (w 0x1a3c00c865501de 0x17dc3064099806a 0x13422d870300d6 0x195401a868f01de)))))))) (q (q (q (q (q (q (q (w 0x44363406b8032 0x1ac356410d8702 0x40c01a868f08ba 0x6432a80ef0cca) (w 0x26425080350d1e 0x235c086844280d7 0x134035878f0286 0x199401a868f01de)) (q (w 0x26425080190caa 0xd4347804d105e 0x3dc2be80190caa 0x21e201ac0f704c2) (w 0x2544151406b80ee 0x13406f817900d2 0x1954130866504b2 0xd4312857d0032))) (q (q (w 0x10e021877e8133 0x26434c804d0ef5 0x64168865481ef 0x1ae2081c0350c4a) (w 0xf04207851f0bfa 0x246c00f838f01b6 0x285435686990032 0x115c01a862508d6)) (q (w 0x75a00fc09901ee 0x64491889110b6 0x7c0238103046e 0x115c033846b0d5a) (w 0x7e01a862501ee 0xdcc1ed80690ddd 0x189400c8655009a 0xd8c17d4099806a)))) (q (q (q (w 0x74150844f056e 0x282c3b4401d81b2 0x7422883ed090e 0x1dec22b846508d2) (w 0x18940268699149e 0x1a840dc83c9006a 0x195400f86450132 0xdd400440db8032)) (q (w 0x1c22884530816 0x3ec004401d803a 0x12dc31d84930f0a 0x115c40283a5009e) (w 0xd4312804d003a 0x191404c86a10372 0x1c00c8655003e 0x10c32a401d81b6))) (q (q (w 0x19c00c868f0c4a 0x178a00ec035003a 0x189400c8655009a 0x191400e8683006a) (w 0xb14006401d803e 0x7435680190caa 0x1ab2006c0350c4a 0x6432a801d0e5e)) (q (w 0x43a021c0350c4a 0x1d44e3859b0186 0xb1400f8645009a 0x37c00e86ad08d6) (w 0xd431280190caa 0x10c2a6854b027e 0x74356881f02f2 0x189400c865501be))))) (q (q (q (q (w 0x199200fc04d006a 0x3434c801f0afa 0x1ab42358050801b 0xd4312800d003a) (w 0x171c2f284e4801b 0x7e0a08174803b 0x191201ac1f70c89 0x74c34b40438bba)) (q (w 0x14618c842e809f 0x110204cc0d50c89 0xed410a407f80fe 0x12dc1c080110066) (w 0x46221817502f2 0xe0406285a7055d 0x1912061c4b710a6 0xec08940c5846a))) (q (q (w 0x1fb40ad807302ee 0x12dc07683b507c2 0x23c4b940d58dc6 0x36e0bf877a811f) (w 0xfac0cb40df8cc2 0x3ee076859481ef 0x89c51f87a30db9 0x35432641038186)) (q (w 0x56a086c01101de 0x9c4330410f87ce 0x164c44141138c12 0x4ee3c786548273) (w 0x56e1f182650d11 0x21fa0b2c9e70135 0x8c40bb418990f6 0x6d63b98176832f)))) (q (q (q (w 0x4940da81470cc9 0x19444d8818a836b 0x1fbc1f0887b056e 0x1fac18c89cd023a) (w 0x10ac33086710d3e 0x11b40f0418b836a 0xd243b38565064a 0x151430c8025068a)) (q (w 0x36433440258cd6 0x19320dac3190d76 0x19b432e8689033a 0x8840da8644833b) (w 0x105c1a241b58cda 0x19b432e8319036a 0x291c347418b8316 0x62c2568046836b))) (q (q (w 0x62c0da80da8317 0x1484280858481b7 0x1a620c5c5450632 0x115c31f40db81b6) (w 0x22fa0e9c0471046 0x49406d41d789ae 0x4540cb864481b7 0x1a1419d806c832f)) (q (w 0x115c023817e83b7 0x8fc178820a83c3 0x1b020f2c6670c02 0x4d428c41f38632) (w 0x4d633381e10cd6 0x5aa0fbc6fd0a31 0x19f4218416b8112 0xf7c16385970417)))))) (q (q (q (q (q (w 0x18bc09e82dc8423 0x271c0c487ea842b 0xee42c2418980ea 0xc642a2887b0e76) (w 0x62410b823d0476 0x115c16b817e8313 0x6260c48114842f 0x5d405485470fed)) (q (w 0x165c4e3858b0b92 0x1d403883170b22 0xb2416583e707d2 0x88637081631346) (w 0xc5c18a824902c9 0x70401c822a82cb 0x1fe077807e8383 0x1ab210ac2150cd5))) (q (q (w 0x124c09e822f8e76 0x8d6132866a8463 0x17a434782650d59 0x3bc01e4237865a) (w 0x29d423a87d48473 0x56c358423f86de 0x8fc347815b84ca 0x6741f18218847f)) (q (w 0x8c42538237047e 0x4ba0cec49301b6 0x124c0ce85d90216 0x1ab40c48a808217) (w 0xd1415b89130c8a 0x144c10a813d045e 0x201c2528008825f 0x115c10b86010626)))) (q (q (q (w 0x4dc25b83e50e76 0x1cd209ec66b032e 0x241f680310292 0x115c10b8343100e) (w 0x26c42cf85e50f9a 0x12fc07e813d136a 0x65c2a281590902 0x1e6c3ca413d8cd6)) (q (w 0xf84012813d02fe 0x1974335854510f6 0x961968513097e 0x1a0a09ec1cb12a9) (w 0x4f432241498312 0x4f628986ad0292 0x5cc3d286dd0861 0x4f401241498286))) (q (q (w 0x13ac06d810b025e 0x27415a40258576 0x884342409d80f2 0x19143218a4b013a) (w 0x276012832d011e 0x16ac4e381150135 0xc5407581d90b22 0x47410d81bb062e)) (q (w 0x195c0a7812d1356 0x12fc1f1809b8d0a 0xd2412c81648217 0x105c326821f139a) (w 0x292c25f809b0216 0x96012809d0c86 0x9204dc20f0f75 0x118c2184025831e))))) (q (q (q (q (w 0x2761ef83e10b92 0x72012c0250ce9 0x127c2b182cb070e 0x12dc1da85450ece) (w 0x7628984bf03c2 0x1d5c00380ff0011 0x16141c3809a81ff 0x15143f5849f0ac6)) (q (w 0x117413283b50632 0x1a3c356801d0a26 0x36c196802501fe 0x195416081d2803b) (w 0x15144dd809e8137 0x12fc132845d00fe 0xcb404d868f0a26 0x7601286ad003a))) (q (q (w 0x1a3c11a83e91489 0x1b844d186ad0596 0x1914012808b0d52 0x27ac196801d011e) (w 0x7404786a90c8a 0x1243f5408f865a 0x191204dc36b0832 0x26c034808502c6)) (q (w 0x7dc1f582c90bfe 0x1ab422e807f0cae 0x22c347808f026a 0x9419680db003a) (w 0x7341218008803b 0x19d40c7801c804b 0x7413080da803b 0x1fe0758178803b)))) (q (q (q (w 0x1ae0bc806b02e9 0x1ac07580e50b29 0x216119864480d7 0x5da047c9d70c89) (w 0x51c041409b80e6 0x19940c586ac8107 0x36e1f489b4813f 0x15142c285170d51)) (q (w 0x27c18c87eb0d5a 0x17aa04fc6750cca 0xaca085c4b7070a 0x27c130412d8396) (w 0x2740058594825f 0x136427b41358176 0x4e4322413d8176 0x3f405d812d0016))) (q (q (w 0xadc16482cd0c42 0x4fc34f87eb068a 0xbd418c81470286 0x3f600e86650632) (w 0x4b609f81430269 0x1a7c096813d00f9 0x37c18c82f5028e 0x27c00e80fd0d1e)) (q (w 0x1f624c82a8803b 0x34a00ec01d0575 0x1c42f0858b1106 0x4bc00e40d390f6) (w 0xecc01d8096803b 0xff4243403b87a2 0x1264523846708c6 0x19c451f86bb11a6))))))) (q (q (q (q (q (q (w 0x196c0c8867b013e 0x19d40c7812f003a 0xd2204bc3c1003b 0x20c0ed409f8492) (w 0x27a041c8f11496 0x1dc03f409f857a 0x20e04b808280ff 0xf2c3c483ed0ed1)) (q (w 0x115c07c81790d1e 0x2c1ce40df8ef6 0x161c173837d0832 0x44207ec78908a6) (w 0x36407e868f01da 0x57c278814101be 0x12643bd83e108ae 0x98a06fc6630cba))) (q (q (w 0x12640b340fd85aa 0x7406f81470632 0x4b648d84328223 0xf7c1f0871d04fd) (w 0x157432e84990ef6 0x58401f812c825f 0x4440978a470d1e 0x44634c801d0106)) (q (w 0x292c097c14700f9 0x4460888a14826b 0x13a06fc0df0cc1 0x37c00e404f947a) (w 0x4ec03e868e81bf 0x1a6406f8139828e 0x292c09c88f081bf 0x37e088808301be)))) (q (q (q (w 0x19940da812f0cc9 0x27b410281b0825f 0xae423b84290356 0x188415b8299057a) (w 0x1fc18c80511022 0x13c34740518cfe 0x198433f865100a2 0x6d409a804f825e)) (q (w 0x13c478804f1496 0x444041801d01be 0x14604b8a4a809f 0x20e1f180970d51) (w 0x25c04181f30d09 0x1c340bb405180a2 0x2400d853c8107 0x13c43c440df8c16))) (q (q (w 0x124c24684b708ae 0x100423887888223 0x5a4147840c825f 0x54402c849102da) (w 0xd8404881a50752 0x4d6004812f01be 0x20a09cc47309e1 0x7409a80df00de)) (q (w 0x131400a89c080df 0x16c0d885cb09ae 0xea422b84b707c2 0x2422981b30386) (w 0x3640a1813f07ae 0x56051817902ee 0xa9401781a30c19 0xf9400a80690012))))) (q (q (q (q (w 0xb6c088837d00de 0xd8418686650146 0x13c0288139025e 0x6840794015803a) (w 0x8f411d83bf0016 0xad40a1813f01b2 0x191403c8115119a 0xa5c21d830d002a)) (q (w 0x5602780510cca 0xf7c0bc814902ed 0xf40b982f4805f 0x1b7406a40518632) (w 0x1a3c028802e80b7 0xa0a00ac665002a 0x54509402f85be 0x14606d806c802b))) (q (q (w 0x13c13080150d05 0x1114039829a802b 0x3bc417807f08b6 0x1974324810d06ca) (w 0x64c32a406f8cc6 0x127c21b4073843a 0x1ac4ed87770632 0x45446681430caa)) (q (w 0xec433280730c8a 0x1a0c09c812f06c2 0x21e404d859480d7 0xf436e880101da) (w 0x194c086836507be 0x2644042403d8472 0x83446f80690366 0xf43268259105e)))) (q (q (q (w 0x25c035868f00de 0xf600a804f003a 0xf4436406b9496 0x4fc3964015802a) (w 0x38c15e82b9040e 0xc6440888df0e92 0x1ac12c807f04a2 0xae4024406b802a)) (q (w 0x1b43f58811093e 0x54035865d0d0a 0x9840274015807a 0x1dec4784015802a) (w 0x13e2ca809c807b 0x2d2035ca670785 0x1a3a037c3dd05da 0x291c24c8457032a))) (q (q (w 0x1f434b40738ef6 0x42cc807a8107 0x1ee1b187148003 0xe410385930711) (w 0x3ac0b984d3119e 0x117401e408581ca 0x191201ec15b140a 0x73c32240898112)) (q (w 0x26e0fe8644812f 0x191204ec1cd0c89 0x21c32240a3845a 0x2d60e28644810f) (w 0x75206ac7070c89 0x1d1c32240db843a 0x39610e87fa81bf 0x1742079c8930c89)))))) (q (q (q (q (q (w 0x28a4322410d843a 0x4be10e83f88223 0x191209ac91f0c89 0x1ae4322413b8df6) (w 0x4fe3688644827b 0x10420a3c72b0c89 0x1a343224149843a 0x5464878644829f)) (q (w 0x1912030c21d00c1 0x72c3224159941a 0x57e2f6864482b7 0x1912032c0650c89) (w 0x7e4322405d80ba 0x206040864482c3 0x19120b2c16b0c89 0x94322402f805e))) (q (q (w 0x59e015868e804b 0x267a00ec00d0039 0x6e415180e901e2 0x135c2ba416985f2) (w 0xd8c1f684c50a5e 0xa8c06c845308a2 0x145c08b416b88ee 0x19c40c8807c822f)) (q (w 0x12640f5877a82db 0x9e415e816882ff 0x5a61a383490db2 0x19ec338845d0185) (w 0xc6415886ea8187 0x19940c986748313 0x3433a418b801a 0x34092818a8327)))) (q (q (q (w 0x65612583468317 0x64c0c589eb0d51 0x3400a418b8cca 0x62e026818a802b) (w 0x5b6006826102d9 0x45a0cbc2610e1d 0xa6208bc7eb0aba 0xc641a2818b032e)) (q (w 0xae408b81930cca 0x62c00e8319068a 0x45e02686650326 0x38a0c5c2610ce1) (w 0x3a40b4858b067e 0x7c40b5868f01e2 0x9640dc82a30c4a 0x4f2071c2bf056e))) (q (q (w 0x19d446f81ef1236 0x743328259052e 0x622074c00d022e 0x199433a86a101c6) (w 0x134006801d01d2 0x246c00d813c81c7 0x1ee03d83da81d3 0x5b43478a470315)) (q (w 0x3c633280e3001a 0x1a62071c0e304c1 0x74071813d82fe 0x20e2071c0f10cca) (w 0x13407140f18bea 0x5a63d3825681c7 0x38c0b5c3c10039 0xe941ec40e3822e))))) (q (q (q (q (w 0x19c40c88072822f 0x1a6a039c00d0cb6 0x1a40ae86e90226 0x38e07186548227) (w 0x2416b81171009 0x38c00e8029000e 0x1aa4527806c82db 0x5b60b6838e80db)) (q (w 0x102c16b847b07a5 0x5fc089867082ff 0x5dc06c81370012 0x1a404381790dd2) (w 0x1994014800d02da 0x35a089c01d01c6 0xadc0628203035e 0x3400386751022))) (q (q (w 0x740718665071e 0x1e9402886e681af 0x57435481770286 0x44c34780d700d2) (w 0x51a028c665001a 0x1b4039405d80ba 0x14602882610cca 0x92036c09d141d)) (q (w 0x57404381e51062 0x38c014842300da 0x38a012c01d00a2 0x582036c05100da) (w 0x594136813b01b2 0x38c04e802500da 0x19d2012c04d00a2 0xddc1b04051868e)))) (q (q (q (w 0x4c2036c139100a 0x104c19581ed0192 0x11e43c382ab01ea 0x1b43d940c985c2) (w 0xe3c00380091186 0x38c27b8025003a 0x2206bc38f022e 0x38c1c7800709ee)) (q (w 0x53425380cc81eb 0x26740bc40cd86ba 0x38452d86148227 0x1a3c066811302f2) (w 0x20e4064806d034a 0x6c2036c007001a 0xd7c07885a501fa 0x1a40ae80f500da))) (q (q (w 0xe3c01784f701ae 0xbe0718025003a 0x9b409683510171 0x1740048261007e) (w 0x740148261007e 0x5ac0718025005e 0x1992012c04d004a 0x1aa40c9802513d6)) (q (w 0x40c0b98226805f 0x34092802e80bb 0x246c06d8242805f 0x19d40048811056e) (w 0xbc0718029001a 0x199400e8025000e 0x1cc09e8664800f 0xbc0b5801d000e))))))))) (q (q (q (q (q (q (q (w 0xd2c1538450800f 0xe5c46285730266 0x115c0d885a50962 0xa4291877b09ea) (w 0xbc1308661007e 0x96003801d01c6 0x1c130813d0325 0xbc1e08025003a)) (q (w 0x202003c04d003a 0x5200ec0bb02b6 0x1841594007800e 0x5617084770356) (w 0x1e02680070325 0x9607e83770865 0x105a017c2f7000d 0x1cc445f403f87c6))) (q (q (w 0x18632a86ad0302 0x1a036c1b3033d 0x99c00340738afa 0x2e619980068103) (w 0x1a05dc155000d 0xc3c00340c982a6 0x35e1988006819b 0x1a070c14b000d)) (q (w 0xbc0fa40e38622 0x3d6017825c81e3 0x1a07ec269000d 0xd400341038612) (w 0x26e04d8006806b 0x1a089c307000d 0x3540034117866a 0x4b6410800681ab)))) (q (q (q (w 0x1a098c90b000d 0x2444003413391ca 0x4ee4ba80068273 0x1a09ec96f000d) (w 0x44400340418082 0x50e3df80068223 0x1a0a3c6f7000d 0xf3c003414b9412)) (q (w 0x5e00b8006829b 0x1a082c105000d 0x84003414f829e 0x54e17280068043) (w 0x6320aac15f000d 0x194003415b805e 0x15e02b800680cb 0x212003c725000d))) (q (q (w 0x6542ff402f805e 0x23a042c64b0cae 0x3bc41782a300d2 0xb7c2138016811f) (w 0x5860cc80c482bf 0x5620b2c06f11b1 0x1d4a044c0890e66 0x283c013881b082a)) (q (w 0x182002c00504be 0x66c0b84027801a 0x9c07e406186a6 0x5e40778084804f) (w 0x5d40908a3c810b 0x43c34d41218d1e 0x2c1b1844507e6 0xcc22d84a907b6))))) (q (q (q (q (w 0x3bc417801100d2 0x3b407b86568017 0x1e3c0bb803701ce 0xde347812102ea) (w 0x11441f685d50ed1 0x3ac3bd83e708ae 0x5041e4817901b2 0x131c15140eb828a)) (q (w 0x41cd81bd0ed2 0x5cc1ed836307b2 0x5140a080eb00d2 0x1aa435086550d32) (w 0x1952000c69900fa 0x434780370016 0x3f403980d50792 0x2242544001942a))) (q (q (w 0x234427380d502ba 0xac037818f11b2 0x601380730002 0x35c35689030e75) (w 0x2e0e8834f0626 0x19d416081d70a45 0x4032800b0d5a 0x3a407e865500e6)) (q (w 0x13dc0e440018002 0xc002400b8002 0x1ab400e88fc8007 0xd1a002c00b0002) (w 0x172402484db0f4e 0x1da40d983f1098a 0xb541cd8363002e 0xfa40d883d907b6)))) (q (q (q (w 0x21f40ae811107ce 0x1a8433a8a4f0d9a 0x64354869902be 0x38c49c86788017) (w 0x12a409d809b0096 0x57c0ae81110362 0x574088401d8052 0xac00e88d8804f)) (q (w 0x149c085401d8032 0xd8c24284c307e2 0xf641ed84d70736 0x9201bc5130a46) (w 0x84c033402582be 0x2400380d9004a 0xdc034808702f2 0xde01484b708ae))) (q (q (w 0x28c0d882d5002d 0xda025c15f006a 0x2c3508699149e 0x1cc0008005003a) (w 0x2200eca150017 0x12dc22b814f004a 0x1a0c1f28a4f0c1a 0x3ec02d40038006)) (q (w 0x1a8434780f902f6 0x1a0c1ef80258402 0x1cc00e80030d32 0x1340058001000a) (w 0x277c137400181fa 0x1cfc0d84003880e 0x22002c03502a6 0x1112005c0c90176)))))) (q (q (q (q (q (w 0x117c37e83f301de 0x135200ec68f0726 0x741b183db0146 0x4039832d0116) (w 0x5f40818352806f 0xde01b80fc80b7 0xcb4000809902a9 0x29d444b806a80cb)) (q (w 0x40c03980611206 0x16e02d8037006a 0x135c2b28a130209 0x122030c0010272) (w 0x18405a81b104e6 0xb04000851908c6 0x1fc02740499356 0x12434d86850402))) (q (q (w 0x2324436864300e6 0x1940508037006a 0xde07e804d00b6 0x1261a282c10d59) (w 0x1240a5818302ad 0x3cc32a813d0cea 0xdc07180fd0626 0x11742f940498002)) (q (w 0x16e0018048809f 0x2040d88027009d 0x22c347805b009f 0x4079832d0d5a) (w 0x16e024803700e6 0x4b438c8a630785 0x16c00180810362 0x407980490226)))) (q (q (q (w 0x1240898885006e 0x18606a800880b7 0x1a3c03980f3009e 0x409f86ad0116) (w 0x13e19680370092 0x264004814f0785 0xa72032c32d0002 0x115c32a8277007e)) (q (w 0x19405f80b708a2 0x427f81b3049e 0xf4347403f865a 0x1cc02d8049007e) (w 0xdc00080f3009e 0x13fc0d981de807b 0x1241278001065a 0x3cc01e805502ce))) (q (q (w 0xde07e80370002 0x28c1ed403d8036 0x283a01fc3731166 0x47405e404983f6) (w 0x13c0f48650809f 0x4f43568313017a 0x38c039800101e6 0x21041b0404f807a)) (q (w 0x12ac08c84390732 0x49c0168a630252 0x2c40d8839505e6 0x3141a78073017e) (w 0x15c001813d13c2 0xf4000803701e6 0xb04036829c8007 0x93c33a86550d5a))))) (q (q (q (q (w 0x13401e804f0006 0xb6066800381fa 0xc01bc13702c1 0x6140ab403d805a) (w 0x404c8146809f 0xc01e832d009e 0x13340708274809f 0xf40be804f00ae)) (q (w 0xe07e802d0006 0x10404e81090d25 0x67c00d80010006 0xe0008003013a) (w 0x1a3c2bb84570725 0x41c065828c8037 0xd8c00d81230516 0x15bc040804907b6))) (q (q (w 0xd409a81b10206 0x40018073007e 0x15541b8401b865a 0xb604082950182) (w 0x36430f8123018e 0xfc00d806902f2 0x4d40d8810300e6 0xc01a8001065a)) (q (w 0x15ac05982948037 0xf6040845308aa 0xa4c1b089410ae5 0xf401680cf018e) (w 0x4d40d884cf09de 0x40c0398035065a 0x302016c0010006 0x15dc1498809088e)))) (q (q (q (w 0x20401684cb0ae2 0xc19681350362 0x342016c0350002 0x91c028403d80be) (w 0x164c2f381a9034e 0x28cc29d80770b2a 0xcc15082bd007a 0x19d432a817502f2)) (q (w 0x15ac1b083af020e 0x157425f84cf09de 0x15bc03980a104e6 0x2bc06c801b0206) (w 0xcb409a81b10aaa 0xce00180350002 0xcc26583ad0aed 0x20401680af052a))) (q (q (w 0xcb409a81b10206 0x6c00180350002 0x20ec32a402d8366 0x133c2b684528067) (w 0x132c0ff83a6807b 0xeec0608405007a 0x133c2b6881a807b 0xfc2658186807f)) (q (w 0xa2c019868f007a 0x6cc01682b70246 0x15bc03980810136 0xcb409a81b10206) (w 0x6c00180350002 0x1bc4509861c805b 0xa4c049803390da 0xcb409a81b10ae6))))))) (q (q (q (q (q (q (w 0x1a40008003006a 0xfe23b8032807b 0x26c01e89a50065 0x48c019403d80d2) (w 0x1a4046803f007a 0x6c0168a0f11d2 0xc19681550136 0x200dc0350002)) (q (w 0x492016c32d02a2 0xb400d817d000a 0x1dc2002c0cd0006 0x45c07181310842) (w 0x6e1b980430362 0x9c016c08f10d5 0x3cc0a580e3049e 0x6c07981b10d1e))) (q (q (w 0x6e00280010006 0x11c019c9031015 0x4f404240358002 0x93c016403d8626) (w 0x314034803d01c6 0x6c401a868f004e 0x6c000800501e6 0xcc2b9401b80e6)) (q (w 0x2e41448291004f 0x18400d808101c6 0x6e03980050006 0x5ba016c14b0265) (w 0x115c0318033886a 0x45c0018451100a 0xf60ef8654806b 0xfe34788e90366)))) (q (q (q (w 0x93c21080b1006a 0x6c408b80e30262 0x419680f3005a 0x5da016c01b000a) (w 0x6c406f8069023e 0x202c22840358d06 0xd407181310842 0x4079802d1206)) (q (w 0x10e039801b000a 0x1cc016803501c5 0x1400080f30036 0xd6127803c805b) (w 0x1a3c47481b3005a 0x6c000832d0086 0x201402c8032805b 0xc2b984570012))) (q (q (w 0xa141438281007e 0x2e4071824f0102 0x1401680410002 0x1bfc0f140098036) (w 0x20bc347403388ae 0x3140348033007b 0x195414482910ae6 0xa1c14080268067)) (q (w 0xb4004803301c6 0x1400180730036 0x22f2004c005006e 0x6e04b812b0082) (w 0xc0b2815d0189 0x52c01a80e2804f 0x1332016c1670366 0x23a4016803380de))))) (q (q (q (q (w 0xac19680f3004e 0xc002801b0012 0x51c01940278002 0x1400d8009004e) (w 0x1607e80010006 0xc00283c10001 0x283c025819e800b 0x40018005013a)) (q (w 0x5e401781768003 0x162d680f08007 0x267c0f780a10265 0x1d435081b90db2) (w 0x27c00983130572 0x19d412089a30dc2 0xae414e40098caa 0x24354401b84a6))) (q (q (w 0x34092800d0002 0x21fc4ed82a08013 0x238420b801b1356 0x5a2013c07100f2) (w 0x4742b285670716 0x1ec341402b8582 0x6e4001806900f2 0xbe350802d8002)) (q (w 0x1ea019c0090caa 0xd600080690372 0xd040ee82070499 0x236404888cf09a6) (w 0xadc0be851306aa 0xd5401a84e6806f 0xadc129803700f2 0x5f40dc82a10546)))) (q (q (q (w 0x40b3805501de 0x1a9c15b875a806b 0x221c39f83550c46 0xd429988450362) (w 0xcc0b3817d0012 0x1c400285908013 0xaf411280030412 0x6e433a89a30dc2)) (q (w 0x1a8413986a90007 0x240008655001a 0x160268655005e 0xaa004c1430361) (w 0x2c041402b8a8a 0x454340860b1136 0x2e09b8001135a 0x4dc3c7868f005a))) (q (q (w 0x6c001402d800a 0x6e401686a90cea 0x1e3c347800d0016 0x19540008005026e) (w 0x17940d381a88007 0x9c11189aa800b 0x2e03c866d0d12 0x8a200dc1490001)) (q (w 0xd9c46b402783ce 0x170c2f083f71002 0x268c15e82b9000a 0x1640c80750dc2) (w 0x9c11e802b0d59 0x64c0008179097e 0xcb4000812f0a26 0x19fc22b81be804f)))))) (q (q (q (q (q (w 0x39426b80730ac6 0xac0e3868e8057 0x1024344898d0c66 0x232c03c800b029a) (w 0xc50a812f004e 0xf2005c001065a 0x19d2013c32d0036 0x1aa400083c9000a)) (q (w 0x9c196801b0d1e 0x16001800b097e 0x117c1c1801f0b9d 0x463478011003a) (w 0x42002c00d0009 0x1c434780ef0792 0x12fc0bc807300ea 0x1a3c0778005025e))) (q (q (w 0xc005832d0292 0x2332001c6550002 0x2322002c0790236 0x1e9c105400b8032) (w 0x2c1208004801b 0x1aa400080030d06 0x4642a8a388017 0xea00dc3c10015)) (q (w 0xf7c1b280ed004a 0x76052868f0d42 0xf7c108800d0689 0x1411e823b0c4a) (w 0x3400a801c801b 0x1e4466811501b2 0x400d84230d06 0x702006c00b0006)))) (q (q (q (w 0x220c43f85930b56 0x27cc39d4015847a 0xf841e38565067e 0x14356854510f6) (w 0x12fc00685130846 0x1600080030016 0x1cd200dc0f10455 0x1d406980ad0156)) (q (w 0x14ba00ec17502f2 0x34a00fc0a70152 0x14341402580ea 0x9e2118002800b) (w 0xd5c20e850904f9 0x16dc07a873507f6 0x8f4441887f0b8a 0xae43d80130476))) (q (q (w 0x21fc0db85ad0035 0x158a00dc0130476 0x1cd4296843d0982 0x16dc015822b01ea) (w 0x6c43f81450072 0x7c43d81770026 0x1a8400dc545003a 0x92015c0790d5a)) (q (w 0x102400d801d003e 0x9c01586810d12 0xa5c000800d000a 0x1600585130006) (w 0x1aa2005c05d0d35 0x1b72006c00102c6 0x16040ad84b70b66 0x1a3c022800f0a06))))) (q (q (q (q (w 0x268c1208279064a 0x3e000855d0dc2 0x1cc007800b0d21 0x3403480710e0a) (w 0x12fc1e482970002 0x9c00180050782 0x36c0d683f48017 0x437082b7002e)) (q (w 0x1892006c0290d52 0xc8c441859301ba 0x5c15b82e1068a 0x246c00380db0062) (w 0x4406c80a5048a 0x1e000817902ee 0xadc1a482230045 0x135c0868363002e))) (q (q (w 0x1c034852307b6 0x4013800b001a 0x1e00180050052 0x34c0bb80150025) (w 0x21ec00e80e701da 0x11c22b80528017 0x208c22b84d7140e 0x36196804701fe)) (q (w 0x6433780730185 0x3e00684bf0792 0x3c356800b0d1d 0x12fc14b8001001a) (w 0x600280070006 0x403981010391 0x2e0018005000e 0x400580210391)))) (q (w 0x600380050006 0x250c3b1817d0011 0x2540be8a6114de 0x40c780010cea) (w 0x1fa 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  intro h15 h31 h40 h48 h53 h55 h59 h61 h62 h79 h88 h95 h112 h117 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u64 := (R u63 (R u62 (R u48 Z3267 48) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have u47 := (R u63 (R u48 (R u15 Z2392 15) 48) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2526713 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1072 u81 81) u117 117),Z2091,Z3902⟩,⟨Z332,(R u82 Z1316 82),Z2276,Z4108⟩,⟨Z558,(R (R (R Z1470 u31 31) u61 61) u157 157),Z2753,Z558⟩,⟨(R u15 Z779 15),(R u40 (R u34 Z1800 34) 40),(R u62 Z3197 62),(R u15 Z779 15)⟩⟩,⟨⟨(R u65 Z127 65),Z1132,(R u34 Z2134 34),Z3930⟩,⟨Z406,(R (R (R Z1366 u31 31) u59 59) u155 155),(R u62 (R u48 Z2343 48) 62),(R (R Z4153 u53 53) u117 117)⟩,⟨Z605,(R u62 Z1510 62),(R (R (R (R Z2909 u88 88) u104 104) u119 119) u128 128),Z605⟩,⟨(R (R Z825 u79 79) u112 112),(R (R Z1875 u33 33) u53 53),Z3488,(R (R Z825 u79 79) u112 112)⟩⟩,⟨⟨(R u65 Z227 65),Z1191,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3959⟩,⟨Z455,Z1401,Z2598,Z455⟩,⟨(R u15 Z631 15),Z1623,(R Z2962 u123 123),(R u15 Z631 15)⟩,⟨(R Z941 u17 17),(R u98 Z1948 98),Z3632,(R Z941 u17 17)⟩⟩,⟨⟨Z289,Z1262,Z2233,Z4055⟩,⟨(R u15 Z519 15),Z1430,Z2664,(R u15 Z519 15)⟩,⟨Z711,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3091,Z711⟩,⟨(R u18 Z983 18),(R u48 (R u40 Z2016 40) 48),Z3773,(R u18 Z983 18)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u18 Z1081 18),Z2102,Z3908⟩,⟨Z345,(R u82 Z1325 82),(R (R (R Z2300 u47 47) u61 61) u173 173),Z4112⟩,⟨(R Z563 u79 79),(R u125 Z1482 125),(R (R Z2776 u50 50) u53 53),(R Z563 u79 79)⟩,⟨(R u48 (R u15 Z784 15) 48),(R u40 (R u34 Z1812 34) 40),(R (R (R u62 (R Z3201 u61 61) 62) u64 64) u190 190),(R u48 (R u15 Z784 15) 48)⟩⟩,⟨⟨Z172,(R (R (R Z1154 u31 31) u55 55) u151 151),(R u98 Z2151 98),Z3937⟩,⟨(R u1 Z421 1),Z1375,(R (R Z2376 u112 112) u126 126),(R (R Z4158 u53 53) u117 117)⟩,⟨Z610,(R u62 Z1519 62),Z2922,Z610⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1887,Z3496,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨(R u65 Z237 65),Z1200,Z2200,Z4034⟩,⟨Z489,Z1407,Z2624,Z489⟩,⟨Z643,(R (R (R Z1631 u31 31) u64 64) u160 160),Z2969,Z643⟩,⟨Z952,Z1958,Z3641,Z952⟩⟩,⟨⟨Z300,Z1273,(R u48 Z2241 48),Z4062⟩,⟨Z528,Z1437,Z2678,Z528⟩,⟨Z719,Z1777,(R (R (R Z3096 u59 59) u64 64) u188 188),Z719⟩,⟨(R u82 Z1000 82),(R u48 (R u40 Z2028 40) 48),Z3813,(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1094 18),(R Z2112 u97 97),Z3915⟩,⟨Z353,(R u82 Z1332 82),(R Z2324 u111 111),Z4120⟩,⟨(R Z590 u140 140),(R Z1494 u95 95),(R (R (R Z2804 u114 114) u117 117) u126 126),(R Z590 u140 140)⟩,⟨(R u48 Z790 48),(R u98 Z1829 98),Z3321,(R u48 Z790 48)⟩⟩,⟨⟨Z194,(R (R (R Z1177 u88 88) u95 95) u119 119),(R u98 Z2158 98),Z3946⟩,⟨(R u65 Z440 65),(R Z1391 u123 123),(R u48 Z2448 48),Z4163⟩,⟨Z615,Z1529,(R u125 Z2943 125),Z615⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1905,Z3524,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨Z275,Z1236,(R (R Z2219 u111 111) u123 123),Z4040⟩,⟨Z497,Z1421,(R (R Z2642 u119 119) u123 123),Z497⟩,⟨Z653,(R (R Z1655 u95 95) u128 128),Z2994,Z653⟩,⟨Z963,(R (R (R Z1984 u47 47) u55 55) u167 167),Z3661,Z963⟩⟩,⟨⟨(R u15 Z314 15),(R Z1286 u81 81),Z2252,Z4069⟩,⟨Z532,Z1441,Z2682,Z532⟩,⟨Z723,Z1781,(R (R Z3119 u123 123) u128 128),Z723⟩,⟨Z1025,Z2070,Z3849,Z1025⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1120 82),Z2117,Z3924⟩,⟨(R (R Z402 u88 88) u104 104),Z1344,(R u62 (R u48 Z2332 48) 62),(R (R Z4128 u53 53) u117 117)⟩,⟨Z598,(R u62 Z1504 62),(R u40 Z2878 40),Z598⟩,⟨Z814,(R Z1850 u104 104),Z3385,Z814⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1181 u95 95) u119 119),Z2166,Z3955⟩,⟨(R u65 Z447 65),Z1395,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),(R u65 Z447 65)⟩,⟨(R u15 Z621 15),Z1540,(R u125 Z2955 125),(R u15 Z621 15)⟩,⟨Z935,(R u34 Z1922 34),Z3582,Z935⟩⟩,⟨⟨Z282,Z1248,(R u48 Z2224 48),Z4048⟩,⟨Z512,Z1426,Z2652,Z512⟩,⟨Z671,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z3016 u114 114) u126 126),Z671⟩,⟨(R u18 Z971 18),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3704,(R u18 Z971 18)⟩⟩,⟨⟨(R u15 Z320 15),(R u18 Z1299 18),Z2265,Z4076⟩,⟨Z546,Z1452,(R Z2694 u114 114),Z546⟩,⟨(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),Z1792,(R u127 (R u125 Z3162 125) 127),(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143)⟩,⟨Z1052,Z2083,Z3895,Z1052⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1074 u81 81) u117 117),Z2093,Z3903⟩,⟨Z333,(R u82 Z1319 82),Z2283,(R (R Z4109 u53 53) u117 117)⟩,⟨(R Z559 u79 79),(R (R (R Z1471 u31 31) u61 61) u157 157),(R u62 Z2767 62),(R Z559 u79 79)⟩,⟨(R u15 Z780 15),(R u34 Z1801 34),(R (R (R u62 (R Z3198 u61 61) 62) u64 64) u190 190),(R u15 Z780 15)⟩⟩,⟨⟨(R u65 Z128 65),Z1135,(R u34 Z2135 34),Z3934⟩,⟨(R u1 Z411 1),(R (R (R Z1367 u31 31) u59 59) u155 155),(R u62 (R u48 Z2345 48) 62),Z4154⟩,⟨Z606,(R u62 Z1513 62),(R (R (R (R Z2910 u88 88) u104 104) u119 119) u128 128),Z606⟩,⟨(R (R Z826 u79 79) u112 112),(R (R Z1877 u33 33) u53 53),Z3489,(R (R Z826 u79 79) u112 112)⟩⟩,⟨⟨(R u65 Z231 65),Z1192,(R (R (R Z2195 u47 47) u59 59) u171 171),Z4019⟩,⟨(R Z484 u2 2),Z1403,(R (R (R Z2615 u55 55) u59 59) u179 179),(R Z484 u2 2)⟩,⟨(R u15 Z632 15),(R (R (R Z1628 u31 31) u64 64) u160 160),Z2965,(R u15 Z632 15)⟩,⟨Z948,(R u98 Z1949 98),Z3633,Z948⟩⟩,⟨⟨Z293,Z1264,(R u48 Z2235 48),Z4059⟩,⟨Z522,Z1432,Z2665,Z522⟩,⟨Z714,Z1746,(R (R (R Z3092 u59 59) u64 64) u188 188),Z714⟩,⟨(R u18 Z985 18),(R u48 (R u40 Z2019 40) 48),Z3794,(R u18 Z985 18)⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1083 18),Z2103,Z3912⟩,⟨(R Z347 u79 79),(R u82 Z1328 82),(R (R (R Z2302 u47 47) u61 61) u173 173),Z4114⟩,⟨(R Z564 u79 79),(R u125 Z1491 125),Z2795,(R Z564 u79 79)⟩,⟨(R u15 Z785 15),(R u34 Z1813 34),Z3317,(R u15 Z785 15)⟩⟩,⟨⟨Z184,(R (R (R Z1155 u31 31) u55 55) u151 151),(R u98 Z2152 98),Z3938⟩,⟨(R u1 Z423 1),Z1381,(R (R Z2378 u112 112) u126 126),(R (R Z4159 u53 53) u117 117)⟩,⟨Z612,Z1521,Z2932,Z612⟩,⟨(R u82 Z906 82),Z1893,Z3498,(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1202,Z2205,Z4035⟩,⟨Z491,Z1412,Z2630,Z491⟩,⟨Z650,Z1644,(R u62 Z2977 62),Z650⟩,⟨Z960,(R u40 Z1962 40),Z3642,Z960⟩⟩,⟨⟨(R u15 Z305 15),Z1274,(R u48 Z2242 48),Z4063⟩,⟨(R u15 Z529 15),Z1438,Z2679,(R u15 Z529 15)⟩,⟨Z720,Z1778,Z3111,Z720⟩,⟨(R u82 Z1011 82),(R u48 (R u40 Z2031 40) 48),Z3816,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1107 82),(R Z2114 u97 97),Z3916⟩,⟨Z384,(R u82 Z1334 82),Z2329,Z4121⟩,⟨Z594,Z1500,Z2859,Z594⟩,⟨(R u48 Z792 48),(R u98 Z1839 98),Z3325,(R u48 Z792 48)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1178 u88 88) u119 119),(R u98 Z2160 98),Z3949⟩,⟨(R u65 Z441 65),(R (R Z1392 u95 95) u123 123),(R u48 (R u40 Z2450 40) 48),Z4165⟩,⟨Z616,Z1532,(R u125 Z2944 125),Z616⟩,⟨Z917,(R u40 (R u34 Z1906 34) 40),Z3525,Z917⟩⟩,⟨⟨Z276,Z1239,(R (R Z2221 u111 111) u123 123),Z4044⟩,⟨Z498,Z1423,(R (R Z2645 u119 119) u123 123),Z498⟩,⟨Z663,(R (R (R Z1656 u88 88) u95 95) u128 128),Z2995,Z663⟩,⟨(R Z964 u81 81),Z1997,Z3665,(R Z964 u81 81)⟩⟩,⟨⟨(R u15 Z315 15),Z1288,Z2257,Z4073⟩,⟨Z536,Z1444,Z2690,Z536⟩,⟨(R u15 Z735 15),Z1789,(R (R Z3120 u123 123) u128 128),(R u15 Z735 15)⟩,⟨(R (R Z1046 u17 17) u53 53),Z2076,Z3854,(R (R Z1046 u17 17) u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1126 u88 88),(R u34 Z2119 34),Z3925⟩,⟨(R (R Z403 u88 88) u104 104),Z1349,(R u48 Z2333 48),Z4129⟩,⟨Z599,Z1506,(R (R (R Z2881 u55 55) u64 64) u184 184),Z599⟩,⟨Z815,Z1852,Z3412,Z815⟩⟩,⟨⟨(R u1 Z212 1),Z1184,Z2170,(R (R Z3956 u53 53) u117 117)⟩,⟨(R u65 Z449 65),Z1398,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),(R u65 Z449 65)⟩,⟨(R u15 Z622 15),(R Z1551 u126 126),(R u125 Z2956 125),(R u15 Z622 15)⟩,⟨Z936,(R u98 Z1936 98),Z3585,Z936⟩⟩,⟨⟨Z283,Z1254,(R u48 Z2228 48),Z4050⟩,⟨(R u15 Z513 15),Z1427,Z2654,(R u15 Z513 15)⟩,⟨Z700,(R u98 Z1735 98),(R (R Z3017 u114 114) u126 126),Z700⟩,⟨(R u18 Z972 18),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3706,(R u18 Z972 18)⟩⟩,⟨⟨Z323,(R u18 Z1303 18),Z2269,Z4077⟩,⟨Z547,Z1453,(R Z2696 u114 114),Z547⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R Z1794 u97 97),(R u127 (R u125 Z3163 125) 127),(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨Z1057,(R Z2086 u33 33),Z3896,Z1057⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1076,Z2094,Z3906⟩,⟨Z336,(R u82 Z1322 82),(R (R (R Z2297 u47 47) u61 61) u173 173),Z4110⟩,⟨(R Z560 u79 79),(R (R (R Z1473 u31 31) u61 61) u157 157),(R u62 Z2768 62),(R Z560 u79 79)⟩,⟨(R u48 (R u15 Z781 15) 48),(R u40 (R u34 Z1810 34) 40),(R (R (R u62 (R Z3199 u61 61) 62) u64 64) u190 190),(R u48 (R u15 Z781 15) 48)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1151 u31 31) u55 55) u151 151),(R u98 Z2145 98),(R (R Z3935 u53 53) u117 117)⟩,⟨(R u1 Z417 1),Z1369,Z2362,Z4155⟩,⟨Z607,(R u62 Z1515 62),Z2912,Z607⟩,⟨(R (R Z828 u79 79) u112 112),Z1880,Z3491,(R (R Z828 u79 79) u112 112)⟩⟩,⟨⟨(R u65 Z232 65),Z1196,(R (R (R Z2196 u47 47) u59 59) u171 171),(R (R Z4029 u53 53) u117 117)⟩,⟨Z486,Z1404,(R (R (R Z2619 u55 55) u59 59) u179 179),Z486⟩,⟨(R u15 Z633 15),(R (R (R Z1629 u31 31) u64 64) u160 160),(R u62 Z2966 62),(R u15 Z633 15)⟩,⟨Z950,(R u98 Z1950 98),Z3637,Z950⟩⟩,⟨⟨(R Z296 u66 66),Z1265,(R u48 Z2236 48),(R (R Z4060 u53 53) u117 117)⟩,⟨(R u15 Z524 15),Z1433,(R Z2670 u50 50),(R u15 Z524 15)⟩,⟨Z716,Z1763,(R (R (R Z3093 u59 59) u64 64) u188 188),Z716⟩,⟨(R u82 Z998 82),(R u48 (R u40 Z2020 40) 48),Z3799,(R u82 Z998 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u18 Z1087 18),Z2106,(R (R Z3913 u53 53) u117 117)⟩,⟨(R Z348 u79 79),(R u82 Z1329 82),(R u125 Z2308 125),Z4118⟩,⟨Z565,(R u125 Z1492 125),(R (R (R Z2800 u114 114) u117 117) u126 126),Z565⟩,⟨(R u48 (R u15 Z786 15) 48),(R u98 Z1827 98),Z3318,(R u48 (R u15 Z786 15) 48)⟩⟩,⟨⟨(R Z190 u66 66),Z1167,(R u98 Z2154 98),Z3944⟩,⟨(R u1 Z424 1),(R (R Z1389 u95 95) u123 123),(R (R Z2379 u112 112) u126 126),(R (R Z4160 u53 53) u117 117)⟩,⟨Z613,Z1527,(R (R (R Z2934 u59 59) u61 61) u185 185),Z613⟩,⟨(R u82 Z907 82),(R (R Z1901 u97 97) u117 117),Z3517,(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1208,Z2211,Z4038⟩,⟨Z492,Z1413,Z2636,Z492⟩,⟨Z651,(R (R Z1653 u88 88) u95 95),(R u62 Z2978 62),Z651⟩,⟨Z961,(R u40 Z1965 40),Z3649,Z961⟩⟩,⟨⟨(R u15 Z308 15),Z1277,Z2243,Z4067⟩,⟨(R u15 Z530 15),Z1439,Z2680,(R u15 Z530 15)⟩,⟨Z721,Z1779,Z3117,Z721⟩,⟨(R u82 Z1012 82),Z2064,Z3823,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1109 82),(R Z2115 u97 97),Z3918⟩,⟨(R Z400 u88 88),Z1337,(R u48 Z2330 48),Z4122⟩,⟨Z595,Z1501,(R u40 Z2871 40),Z595⟩,⟨(R u48 Z795 48),(R u98 Z1840 98),Z3327,(R u48 Z795 48)⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R Z1179 u88 88) u95 95) u119 119),(R u98 Z2161 98),Z3950⟩,⟨(R u65 Z443 65),(R (R Z1393 u95 95) u123 123),(R u48 (R u40 Z2453 40) 48),(R u65 Z443 65)⟩,⟨Z617,Z1534,(R u125 Z2945 125),Z617⟩,⟨Z922,(R u40 (R u34 Z1916 34) 40),Z3547,Z922⟩⟩,⟨⟨Z277,Z1242,(R (R Z2222 u111 111) u123 123),(R (R Z4045 u53 53) u117 117)⟩,⟨(R Z509 u66 66),Z1424,(R (R Z2646 u119 119) u123 123),(R Z509 u66 66)⟩,⟨Z664,(R (R (R Z1657 u88 88) u95 95) u128 128),Z3007,Z664⟩,⟨(R Z966 u81 81),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3670,(R Z966 u81 81)⟩⟩,⟨⟨(R u15 Z317 15),(R u18 Z1290 18),Z2258,(R (R Z4074 u53 53) u117 117)⟩,⟨Z541,Z1446,Z2691,Z541⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),Z1790,(R Z3121 u123 123),(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143)⟩,⟨(R (R Z1048 u17 17) u53 53),Z2077,Z3866,(R (R Z1048 u17 17) u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1129,(R u34 Z2122 34),Z3928⟩,⟨(R (R Z404 u88 88) u104 104),(R (R (R Z1363 u31 31) u59 59) u155 155),(R u62 Z2339 62),Z4130⟩,⟨Z600,Z1508,(R (R (R Z2906 u104 104) u119 119) u128 128),Z600⟩,⟨Z817,Z1854,Z3424,Z817⟩⟩,⟨⟨(R u65 Z221 65),Z1187,Z2174,Z3957⟩,⟨(R u65 Z450 65),Z1399,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),(R u65 Z450 65)⟩,⟨Z628,Z1606,(R u125 Z2957 125),Z628⟩,⟨Z937,(R u98 Z1937 98),Z3604,Z937⟩⟩,⟨⟨Z287,(R Z1256 u17 17),(R u48 Z2229 48),Z4053⟩,⟨(R u15 Z517 15),Z1428,Z2655,(R u15 Z517 15)⟩,⟨Z703,(R u98 Z1736 98),Z3071,Z703⟩,⟨(R u18 Z981 18),(R (R Z2010 u111 111) u119 119),Z3726,(R u18 Z981 18)⟩⟩,⟨⟨Z329,(R u18 Z1305 18),(R Z2271 u112 112),Z4103⟩,⟨Z548,Z1455,(R Z2697 u114 114),Z548⟩,⟨Z777,(R Z1795 u97 97),(R u127 (R u125 Z3166 125) 127),Z777⟩,⟨Z1063,(R Z2088 u33 33),Z3900,Z1063⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u18 Z1077 18),Z2100,Z3907⟩,⟨Z342,(R u82 Z1323 82),(R (R (R Z2299 u47 47) u61 61) u173 173),Z4111⟩,⟨(R Z561 u79 79),(R u125 Z1480 125),(R u62 Z2773 62),(R Z561 u79 79)⟩,⟨(R u15 Z783 15),(R u40 (R u34 Z1811 34) 40),(R (R (R u62 (R Z3200 u61 61) 62) u64 64) u190 190),(R u15 Z783 15)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1153 u31 31) u55 55) u151 151),(R u98 Z2148 98),Z3936⟩,⟨(R u1 Z420 1),Z1370,Z2364,Z4156⟩,⟨Z608,(R u62 Z1516 62),Z2920,Z608⟩,⟨(R u18 Z890 18),Z1882,Z3495,(R u18 Z890 18)⟩⟩,⟨⟨(R u65 Z233 65),Z1197,Z2198,Z4030⟩,⟨Z488,Z1406,(R (R (R Z2620 u55 55) u59 59) u179 179),Z488⟩,⟨(R u15 Z634 15),(R (R (R Z1630 u31 31) u64 64) u160 160),Z2968,(R u15 Z634 15)⟩,⟨Z951,(R Z1955 u104 104),Z3639,Z951⟩⟩,⟨⟨(R Z298 u66 66),Z1267,(R u48 Z2240 48),Z4061⟩,⟨(R u15 Z525 15),Z1436,(R Z2671 u50 50),(R u15 Z525 15)⟩,⟨Z718,(R Z1769 u33 33),(R (R (R Z3094 u59 59) u64 64) u188 188),Z718⟩,⟨(R u82 Z999 82),(R u48 (R u40 Z2025 40) 48),Z3800,(R u82 Z999 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1089 18),(R Z2111 u97 97),Z3914⟩,⟨(R Z352 u79 79),(R u82 Z1331 82),(R u125 Z2319 125),(R (R Z4119 u53 53) u117 117)⟩,⟨(R Z588 u140 140),(R u125 Z1493 125),(R (R (R Z2801 u114 114) u117 117) u126 126),(R Z588 u140 140)⟩,⟨(R u48 (R u15 Z787 15) 48),(R u98 Z1828 98),Z3319,(R u48 (R u15 Z787 15) 48)⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1176 u88 88) u95 95),(R u98 Z2157 98),Z3945⟩,⟨(R u65 Z434 65),(R (R Z1390 u95 95) u123 123),(R u48 (R u40 Z2446 40) 48),Z4162⟩,⟨Z614,Z1528,(R (R (R Z2935 u59 59) u61 61) u185 185),Z614⟩,⟨(R u82 Z910 82),(R (R Z1903 u97 97) u117 117),Z3521,(R u82 Z910 82)⟩⟩,⟨⟨Z244,Z1235,(R (R Z2217 u111 111) u123 123),Z4039⟩,⟨Z495,Z1420,(R (R Z2641 u119 119) u123 123),Z495⟩,⟨Z652,(R (R (R Z1654 u88 88) u95 95) u128 128),(R Z2989 u50 50),Z652⟩,⟨Z962,Z1971,Z3651,Z962⟩⟩,⟨⟨(R u15 Z309 15),(R Z1285 u81 81),Z2247,Z4068⟩,⟨(R u15 Z531 15),Z1440,Z2681,(R u15 Z531 15)⟩,⟨Z722,Z1780,(R (R Z3118 u123 123) u128 128),Z722⟩,⟨Z1023,Z2067,Z3848,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1119 82),(R Z2116 u97 97),Z3923⟩,⟨(R Z401 u104 104),Z1341,(R u48 Z2331 48),Z4127⟩,⟨Z597,Z1502,(R u40 Z2875 40),Z597⟩,⟨(R u48 Z796 48),(R u98 Z1841 98),Z3328,(R u48 Z796 48)⟩⟩,⟨⟨(R u1 Z207 1),(R (R (R Z1180 u88 88) u95 95) u119 119),(R u98 Z2163 98),Z3951⟩,⟨(R u65 Z446 65),Z1394,(R (R (R u48 (R Z2458 u47 47) 48) u64 64) u176 176),(R u65 Z446 65)⟩,⟨Z618,Z1538,Z2948,Z618⟩,⟨Z924,(R u40 (R u34 Z1917 34) 40),Z3553,Z924⟩⟩,⟨⟨Z281,Z1247,Z2223,Z4046⟩,⟨(R Z510 u66 66),Z1425,Z2647,(R Z510 u66 66)⟩,⟨(R Z670 u79 79),(R u34 Z1723 34),(R (R Z3013 u114 114) u126 126),(R Z670 u79 79)⟩,⟨(R Z967 u81 81),(R (R Z2006 u104 104) u111 111),Z3697,(R Z967 u81 81)⟩⟩,⟨⟨(R u15 Z318 15),(R u18 Z1293 18),Z2259,Z4075⟩,⟨Z542,Z1447,Z2693,Z542⟩,⟨(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),Z1791,(R (R Z3122 u123 123) u128 128),(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143)⟩,⟨Z1051,Z2080,Z3868,Z1051⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1130,(R u34 Z2131 34),Z3929⟩,⟨(R (R Z405 u88 88) u104 104),(R (R (R Z1364 u31 31) u59 59) u155 155),(R u62 (R u48 Z2341 48) 62),Z4131⟩,⟨Z604,(R u62 Z1509 62),(R (R (R Z2907 u88 88) u119 119) u128 128),Z604⟩,⟨Z820,Z1867,Z3449,Z820⟩⟩,⟨⟨(R u65 Z226 65),Z1190,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3958⟩,⟨(R u65 Z452 65),Z1400,Z2594,(R u65 Z452 65)⟩,⟨(R u15 Z630 15),Z1617,Z2958,(R u15 Z630 15)⟩,⟨(R Z940 u17 17),(R u98 Z1938 98),Z3613,(R Z940 u17 17)⟩⟩,⟨⟨Z288,(R Z1259 u17 17),(R u48 Z2230 48),Z4054⟩,⟨(R u15 Z518 15),Z1429,Z2656,(R u15 Z518 15)⟩,⟨Z705,(R u98 Z1739 98),Z3087,Z705⟩,⟨(R u18 Z982 18),(R u48 (R u40 Z2013 40) 48),Z3756,(R u18 Z982 18)⟩⟩,⟨⟨Z330,(R u18 Z1306 18),(R Z2275 u112 112),Z4104⟩,⟨Z554,(R (R (R Z1469 u31 31) u61 61) u157 157),(R Z2699 u114 114),Z554⟩,⟨(R u15 Z778 15),(R Z1796 u97 97),(R (R u125 (R Z3175 u117 117) 125) u126 126),(R u15 Z778 15)⟩,⟨(R (R Z1071 u81 81) u117 117),(R Z2089 u33 33),Z3901,(R (R Z1071 u81 81) u117 117)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
