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
private def s2577496 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 32438747488267) (lf 63228026200147) (lf 3195205)) (node (lf 3154239495) (lf 8929061900174174208146) (lf 136903762043033) (lf 10940022812)) (node (lf 963870386017198214) (lf 32989308600346) (lf 127558852591782) (lf 12214681654)) (node (lf 270353) (lf 7896134315035445444742) (lf 7852679221) (lf 16242221170))) (node (node (lf 2617434119) (lf 1548461) (lf 6241820755) (lf 3309923)) (node (lf 1812111379) (lf 16443187381) (lf 14698569931) (lf 11677319203)) (node (lf 7969822190145161560200) (lf 12685107381) (lf 136904835915945) (lf 13825065027)) (node (lf 1859747) (lf 15638012041) (lf 136905641238745) (lf 1859747))) (node (node (lf 110511187435657) (lf 1433769) (lf 1761367) (lf 100065222246416)) (node (lf 7748434236364146507923) (lf 100617327796375) (lf 121510666338460) (lf 15436374118)) (node (lf 120409073868947) (lf 811075) (lf 7584194637) (lf 16644595832)) (node (lf 56628540153895) (lf 893005) (lf 3187075) (lf 56628540153895))) (node (node (lf 13624500363) (lf 63225878454323) (lf 1777753) (lf 95667712540696)) (node (lf 3691175955) (lf 16711622839) (lf 958565) (lf 11677769774)) (node (lf 8117414155484147122316) (lf 56630687899719) (lf 63779392733234) (lf 133055269191766)) (node (lf 8486322021408760414342) (lf 13893157006) (lf 3309863) (lf 8486322021408760414342)))) (node (node (node (lf 1597575) (lf 90067113590792198824411146) (lf 102157552558725185994768402) (lf 3342661)) (node (lf 113809185431691) (lf 4094074931) (lf 977398781112287384) (lf 10469531676)) (node (lf 3246879176145877778452) (lf 12550824107) (lf 62129454243913) (lf 12482797626)) (node (lf 10805813401) (lf 598087) (lf 136905641320661) (lf 131956831289446))) (node (node (lf 13355786375) (lf 25841409253391) (lf 6241820693) (lf 3309929)) (node (lf 5570256915) (lf 9002857885867424759956) (lf 6241869901) (lf 12482723875)) (node (lf 3959660571) (lf 103916399599773) (lf 9150634525732254580904) (lf 14631329882)) (node (lf 1417379) (lf 58829979607051) (lf 136905573990584) (lf 1417379))) (node (node (lf 2885804043) (lf 16174669969) (lf 48384350765078) (lf 117657408552976)) (node (lf 117108257235091) (lf 100617260679318) (lf 761889) (lf 16107462768)) (node (lf 1286173) (lf 1859779) (lf 132507057627309) (lf 15369617486)) (node (lf 56628540137479) (lf 13758980237) (lf 3293443) (lf 56628540137479))) (node (node (lf 112710479093899) (lf 92484965266054652776169490) (lf 5973401625) (lf 13087473688)) (node (lf 5838921751) (lf 16711622837) (lf 2007269) (lf 131953073193006)) (node (lf 2214780943) (lf 56630687883271) (lf 16443662547) (lf 126458467762266)) (node (lf 1384615) (lf 925775) (lf 3309867) (lf 1384615)))) (node (node (node (lf 1335443) (lf 837765199746654370) (lf 120410819158163) (lf 3162443)) (node (lf 113811198697607) (lf 7852236853) (lf 1794139) (lf 119857237147676)) (node (lf 119307817394327) (lf 1548349) (lf 66528037642313) (lf 119859250413626)) (node (lf 1335331) (lf 860233) (lf 1103514964915290292) (lf 16241279082))) (node (node (lf 11208417415) (lf 25841342136334) (lf 14295916693) (lf 3309941)) (node (lf 12013707411) (lf 30239992635415) (lf 6241869901) (lf 13825064995)) (node (lf 3959644171) (lf 1548473) (lf 59380809351210) (lf 15436636262)) (node (lf 1876137) (lf 120410416455883) (lf 1794235) (lf 1876137))) (node (node (lf 5033517067) (lf 1384593) (lf 119311441748119) (lf 126453501706256)) (node (lf 954862087250813074) (lf 66524279136281) (lf 63229100089443) (lf 16644333688)) (node (lf 3394471143134332141588) (lf 1679561) (lf 7584194665) (lf 133054732320846)) (node (lf 127005875314855) (lf 5302214727) (lf 3178773) (lf 127005875314855))) (node (node (lf 1171471) (lf 100617462112403) (lf 8120901705) (lf 10201374744)) (node (lf 100615582834823) (lf 16711622809) (lf 57181517430822) (lf 12214362166)) (node (lf 2147663886) (lf 118211393167559) (lf 16309313715) (lf 136354072559706)) (node (lf 1384585) (lf 630801) (lf 3178809) (lf 1384585)))) (node (node (node (lf 1006706695) (lf 4094009387) (lf 8043744303020015894674) (lf 3277139)) (node (lf 9731956873) (lf 12148170901) (lf 50583642390554) (lf 10469851164)) (node (lf 7969714099905612644488) (lf 4094124077) (lf 136905372803303) (lf 12483117114)) (node (lf 811043) (lf 15638012103) (lf 66528238960728) (lf 136355683172466))) (node (node (lf 84122371432583) (lf 96218744414351) (lf 16443482325) (lf 83572547584016)) (node (lf 14161207443) (lf 30239925518358) (lf 761885) (lf 14630469667)) (node (lf 120407060603027) (lf 12617973920) (lf 7584194667) (lf 16107724912)) (node (lf 1026919682631073954) (lf 1679437) (lf 7785513020) (lf 1026919682631073954))) (node (node (lf 10403045515) (lf 1080959579624636560) (lf 972895731106496662) (lf 136349106503696)) (node (lf 1677910023) (lf 101717107974297) (lf 1089996469384528034) (lf 13087653934)) (node (lf 6936696433977169445004) (lf 1876181) (lf 64329148555347) (lf 15369683030)) (node (lf 127005875298439) (lf 113813078204559) (lf 3227941) (lf 127005875298439))) (node (node (lf 5301739535) (lf 133603213631667) (lf 136903762043093) (lf 131951596797976)) (node (lf 118209782145159) (lf 33539064422427) (lf 127008828350631) (lf 119858981978166)) (node (lf 2214830097) (lf 127008023109831) (lf 8121131123) (lf 1876074)) (node (lf 1400875) (lf 925713) (lf 3244349) (lf 1400875))))) (node (node (node (node (lf 1138823) (lf 58827831894059) (lf 63228026216531) (lf 3227973)) (node (lf 5301723143) (lf 8929061901273685835922) (lf 136903762026649) (lf 95667980976156)) (node (lf 963870385950048390) (lf 32438948806682) (lf 127008761233574) (lf 131953610063926)) (node (lf 2214830105) (lf 8486430125394151096454) (lf 8121131093) (lf 16643981413))) (node (node (lf 4764917767) (lf 1417357) (lf 7852433491) (lf 3342691)) (node (lf 3422740499) (lf 12685058197) (lf 990912328639266970) (lf 11678277678)) (node (lf 1269787) (lf 12685107373) (lf 136905372803273) (lf 13826023502)) (node (lf 434221) (lf 1663051) (lf 136904835801273) (lf 434221))) (node (node (lf 900812294115631238) (lf 16174669993) (lf 48934106587207) (lf 102264245534736)) (node (lf 1220629) (lf 101167352135846) (lf 121510666272924) (lf 868387)) (node (lf 120409073868939) (lf 1630403) (lf 7584194605) (lf 117661569302606)) (node (lf 30239724199943) (lf 7315628109) (lf 3195139) (lf 30239724199943))) (node (node (lf 86321394720907) (lf 32439284424723) (lf 5973401685) (lf 100065759117336)) (node (lf 5838659603) (lf 136901614297257) (lf 1876195) (lf 15369355310)) (node (lf 8117414157133615890572) (lf 56630687948871) (lf 63779392602162) (lf 136353804124246)) (node (lf 3825541159) (lf 113813011087502) (lf 3326247) (lf 3825541159)))) (node (node (node (lf 1204363) (lf 90068884478223274941366282) (lf 102158438002440724053245970) (lf 3162439)) (node (lf 113809185431687) (lf 7852171315) (lf 1117012018962530456) (lf 13087506460)) (node (lf 3246879176145877778440) (lf 12550824091) (lf 62129454243881) (lf 13087752250)) (node (lf 10805813393) (lf 5973286983) (lf 136905641320629) (lf 133056342933606))) (node (node (lf 10134610055) (lf 3154460710) (lf 14564368595) (lf 3342697)) (node (lf 5570453523) (lf 1499191) (lf 761947) (lf 12483584058)) (node (lf 6107144219) (lf 12685058205) (lf 9150666052578913616040) (lf 1597541)) (node (lf 1482915) (lf 99739700883462732043010058) (lf 136904768684216) (lf 1482915))) (node (node (lf 5033287691) (lf 1417361) (lf 48384350666774) (lf 119856431841296)) (node (lf 99516339626131) (lf 1515577) (lf 729121) (lf 16241279011)) (node (lf 33537319477275) (lf 696397) (lf 131957302001836) (lf 126457662455886)) (node (lf 88859811084653856798556166) (lf 15906611405) (lf 3326211) (lf 88859811084653856798556166))) (node (node (lf 95118293082253) (lf 92487031301390908245950482) (lf 66526426882073) (lf 113259898847256)) (node (lf 84023517546404981246148614) (lf 136901614280857) (lf 1892455) (lf 133052584837166)) (node (lf 1812127759) (lf 98530627489893313900199942) (lf 16443662515) (lf 14630600794)) (node (lf 12416524455) (lf 647185) (lf 3162419) (lf 12416524455)))) (node (node (node (lf 1597587) (lf 783720904639398026) (lf 120410953375891) (lf 3244363)) (node (lf 783705509597364358) (lf 4279914871868140961812) (lf 50033349713947) (lf 10469810204)) (node (lf 119307280507017) (lf 33539064504349) (lf 66528037642281) (lf 12483076154)) (node (lf 319523) (lf 598025) (lf 1117027413064843444) (lf 16643981418))) (node (node (lf 13355901063) (lf 11745452199) (lf 14832836821) (lf 3252619)) (node (lf 14161191059) (lf 30790016974886) (lf 6241869853) (lf 13825761358)) (node (lf 6107127819) (lf 12685090977) (lf 59380809154602) (lf 868419)) (node (lf 1482925) (lf 113813212455051) (lf 16242131130) (lf 1482925))) (node (node (lf 9597722763) (lf 1974441) (lf 119311441649815) (lf 9664544784)) (node (lf 954862087519248530) (lf 11511025036863824265240) (lf 106993846205060452603936802) (lf 100067235512366)) (node (lf 86322065875085) (lf 1745097) (lf 7584186472) (lf 136353267253326)) (node (lf 100617059360903) (lf 5302214671) (lf 3211543) (lf 100617059360903))) (node (node (lf 1140973579) (lf 133602945179827) (lf 5973286937) (lf 15369175064)) (node (lf 118207768879239) (lf 136901614182553) (lf 56631426072614) (lf 13087719478)) (node (lf 1745010702) (lf 127007486189767) (lf 16309182643) (lf 15435874405)) (node (lf 1908905) (lf 7583932433) (lf 3211577) (lf 1908905)))) (node (node (node (lf 1543626759) (lf 7315234859) (lf 8929188018558074372242) (lf 3342675)) (node (lf 10805715087) (lf 16443154611) (lf 50033282596890) (lf 131951865233436)) (node (lf 7969822190145161576596) (lf 4094124061) (lf 132506789404873) (lf 131953878499386)) (node (lf 1368227) (lf 13490512009) (lf 66528238960696) (lf 1368227))) (node (node (lf 92919001325703) (lf 96218677297294) (lf 14832803989) (lf 85771570872336)) (node (lf 12013756563) (lf 101717107957927) (lf 121510733455517) (lf 14631067738)) (node (lf 102814874558603) (lf 581699) (lf 62129722712109) (lf 16241279043)) (node (lf 1368103) (lf 630859) (lf 7785381948) (lf 1368103))) (node (node (lf 11476787339) (lf 1466419) (lf 118761685926038) (lf 85772107743256)) (node (lf 3691192343) (lf 136901614297269) (lf 827491) (lf 113261375242286)) (node (lf 8117288054694580748428) (lf 1026937276964864194) (lf 64329148424243) (lf 126458199326806)) (node (lf 6715398561535624495238) (lf 13893189830) (lf 3309861) (lf 6715398561535624495238))) (node (node (lf 43433863553039) (lf 133602945163411) (lf 119311441764505) (lf 133051108442136)) (node (lf 819738705199775878) (lf 32439015923739) (lf 127558852821190) (lf 12214640694)) (node (lf 270365) (lf 118211393151111) (lf 66528306159701) (lf 16107044965)) (node (lf 32438747504683) (lf 1728595) (lf 3326269) (lf 32438747504683))))) (node (node (node (node (lf 1204359) (lf 58827026554891) (lf 63227757748243) (lf 3260741)) (node (lf 5301985295) (lf 1482805) (lf 136903761928345) (lf 100066027552796)) (node (lf 1253401) (lf 12685107379) (lf 1908841) (lf 133053121708086)) (node (lf 2214797329) (lf 8486466154191170060422) (lf 8121131061) (lf 16644874360))) (node (node (lf 4765048839) (lf 1941677) (lf 7852466261) (lf 3178857)) (node (lf 5570224147) (lf 16443220149) (lf 1810525) (lf 12214255651)) (node (lf 1946378259) (lf 12685107357) (lf 136905372803241) (lf 14362001475)) (node (lf 10773348927599370633250) (lf 58829979623499) (lf 136905574121688) (lf 10773348927599370633250))) (node (node (lf 1138699) (lf 1433745) (lf 48934106587159) (lf 13087408144)) (node (lf 10182981059645553156114) (lf 101167352135830) (lf 761945) (lf 1335402)) (node (lf 981870491076804746) (lf 1663171) (lf 7315497005) (lf 119860592590926)) (node (lf 56628540203047) (lf 14832738507) (lf 3227907) (lf 56628540203047))) (node (node (lf 112709673787531) (lf 63225878470707) (lf 5973401673) (lf 102264782405656)) (node (lf 3691175943) (lf 136901614297241) (lf 1908965) (lf 126455514972206)) (node (lf 2214813719) (lf 47834057990151) (lf 63228495937586) (lf 14630559834)) (node (lf 7046766631) (lf 647245) (lf 3162411) (lf 7046766631)))) (node (node (node (lf 1335435) (lf 102816082665643) (lf 120410953392339) (lf 3211591)) (node (lf 113811198713999) (lf 4094107701) (lf 1117012018962432152) (lf 113260167282716)) (node (lf 88520954929301) (lf 12550758555) (lf 66527500755017) (lf 113262180548666)) (node (lf 10805780625) (lf 7047028807) (lf 136905641074869) (lf 136354877866086))) (node (node (lf 11208351879) (lf 3154460686) (lf 14832804051) (lf 3309933)) (node (lf 10134659219) (lf 31339772796951) (lf 6241869853) (lf 1597475)) (node (lf 3959644179) (lf 12684992669) (lf 59930565173323) (lf 1876163)) (node (lf 1417385) (lf 99740291179273090748661770) (lf 1990875) (lf 1417385))) (node (node (lf 2885902347) (lf 1974445) (lf 47834259308566) (lf 9664503824)) (node (lf 99516339658901) (lf 66524279136309) (lf 6174736416) (lf 16241680498)) (node (lf 51129505521691) (lf 11953940565911115726914) (lf 130307430383788) (lf 13825294414)) (node (lf 100617059377319) (lf 1062970472097464460) (lf 3350935) (lf 100617059377319))) (node (node (lf 112710479126669) (lf 92487031319405306755432466) (lf 8120901717) (lf 117657945423896)) (node (lf 100615582834835) (lf 12416524441) (lf 57181517660230) (lf 136351119769646)) (node (lf 2147696662) (lf 98531217785703672605851654) (lf 134706483716307) (lf 131956025983066)) (node (lf 15637749927) (lf 7583948817) (lf 3277107) (lf 15637749927)))) (node (node (node (lf 873787397950750854) (lf 837764100167843978) (lf 133605092909203) (lf 3342667)) (node (lf 927820697673220230) (lf 12416622771) (lf 50583642456138) (lf 15369207836)) (node (lf 119309428007061) (lf 4094124085) (lf 108807456308923179341512744) (lf 15369453626)) (node (lf 352291) (lf 7047159881) (lf 2039929) (lf 133057014022256))) (node (node (lf 13356032135) (lf 11745452175) (lf 16443449557) (lf 3187075)) (node (lf 10403111059) (lf 30790016974870) (lf 761941) (lf 14362001443)) (node (lf 6107389979) (lf 1548449) (lf 58830449360938) (lf 1597546)) (node (lf 1876141) (lf 120410416439435) (lf 7852630109) (lf 1876141))) (node (node (lf 10403029131) (lf 16174620817) (lf 118211661586583) (lf 131951059927056)) (node (lf 1237015) (lf 11511308765289616048152) (lf 106994141352965631956762658) (lf 102266258800686)) (node (lf 121506840682645) (lf 1745101) (lf 16175169768) (lf 119861129461846)) (node (lf 127005875364007) (lf 5302181903) (lf 3178789) (lf 127005875364007))) (node (node (lf 1140973575) (lf 102816485367955) (lf 8120901657) (lf 126454038577176)) (node (lf 118209782161559) (lf 9150418326558640242840) (lf 128108608643239) (lf 113261912113206)) (node (lf 1318945) (lf 127008023060679) (lf 1099011914909499570) (lf 15436914790)) (node (lf 15637881001) (lf 925769) (lf 3277113) (lf 15637881001)))) (node (node (node (lf 2617368583) (lf 7315365933) (lf 8929206032956583854226) (lf 3211609)) (node (lf 9731940489) (lf 12685090997) (lf 14832853203) (lf 133051376877596)) (node (lf 7969822186296669536392) (lf 4094074909) (lf 132506789404841) (lf 133053390143546)) (node (lf 1400995) (lf 15638143177) (lf 66528238829624) (lf 1400995))) (node (node (lf 110511187370119) (lf 1433773) (lf 16443416725) (lf 10939924496)) (node (lf 14161240211) (lf 101717107957911) (lf 121510733389981) (lf 1335397)) (node (lf 120407060603019) (lf 614467) (lf 7315742797) (lf 16241942642)) (node (lf 30239724216359) (lf 7315497035) (lf 7248511036) (lf 30239724216359))) (node (node (lf 13624270987) (lf 32439284441139) (lf 118761685827734) (lf 10200834072)) (node (lf 5838675991) (lf 12416639145) (lf 860261) (lf 117659421818926)) (node (lf 8117414157133615939732) (lf 1630279) (lf 63228563054643) (lf 14362165334)) (node (lf 8486322024707362447522) (lf 113813011087502) (lf 3326245) (lf 8486322024707362447522))) (node (node (lf 3154239499) (lf 6863008549520194945170) (lf 136903762043081) (lf 136349643374616)) (node (lf 963853893275631750) (lf 32989308665898) (lf 127558852821158) (lf 15369420854)) (node (lf 2214797329) (lf 127007486173319) (lf 66528306159669) (lf 16108003440)) (node (lf 58827026571307) (lf 50033618231379) (lf 3350935) (lf 58827026571307))))) (node (node (node (node (lf 1335431) (lf 58827831861259) (lf 63228026183699) (lf 3293509)) (node (lf 81605370723237347941498886) (lf 3825639475) (lf 1117012018962530504) (lf 102265050841116)) (node (lf 48932092911641) (lf 12685107371) (lf 66528037642343) (lf 136351656640566)) (node (lf 88521223381137) (lf 1646665) (lf 112434528969722038816768052) (lf 15435907174))) (node (node (lf 10134560903) (lf 1433647) (lf 7852499029) (lf 3211625)) (node (lf 3422773267) (lf 16443154581) (lf 6241869909) (lf 12215148598)) (node (lf 1946378251) (lf 103916399665309) (lf 8855486620552901755048) (lf 14362894422)) (node (lf 1384611) (lf 58829979639883) (lf 136905574121656) (lf 1384611))) (node (node (lf 1812062219) (lf 1974447) (lf 48384350765126) (lf 113259361976336)) (node (lf 86321931657363) (lf 101167352037526) (lf 6241853473) (lf 16107044899)) (node (lf 981886983751221386) (lf 1728707) (lf 110016382146554406048989228) (lf 13825253454)) (node (lf 56628003266567) (lf 15906480331) (lf 3260675) (lf 56628003266567))) (node (node (lf 95118293049483) (lf 63225610002451) (lf 8120901719) (lf 10201096216)) (node (lf 5838659591) (lf 12416622745) (lf 1941733) (lf 11677810734)) (node (lf 2214813711) (lf 56630151012359) (lf 16443662563) (lf 15369715802)) (node (lf 7046897705) (lf 647241) (lf 3244331) (lf 7046897705)))) (node (node (node (lf 1597579) (lf 102816082649227) (lf 133605092925651) (lf 3342663)) (node (lf 113811198697611) (lf 7852204085) (lf 1117012018828214424) (lf 117658213859356)) (node (lf 101715094462613) (lf 846779546229620890) (lf 66527500754985) (lf 117660227125306)) (node (lf 88521156264080) (lf 729161) (lf 1117027414004498644) (lf 16107044970))) (node (node (lf 13355835527) (lf 3154427918) (lf 16443416787) (lf 3285391)) (node (lf 10403094675) (lf 31339772698647) (lf 6241869909) (lf 1597603)) (node (lf 6107127827) (lf 851282596235411612) (lf 59380809351242) (lf 15435874371)) (node (lf 1482921) (lf 99740291233316286277107722) (lf 1990843) (lf 1482921))) (node (node (lf 5033385995) (lf 16174653585) (lf 119311441748167) (lf 15369109520)) (node (lf 117108525703317) (lf 66524279136297) (lf 1859683) (lf 16643981347)) (node (lf 51131384569883) (lf 1679555) (lf 1974385) (lf 131955220676686)) (node (lf 127005338443943) (lf 1695823) (lf 3244303) (lf 127005338443943))) (node (node (lf 112711552966797) (lf 102816619602099) (lf 5973385241) (lf 119856968712216)) (node (lf 118207768879251) (lf 16711622825) (lf 57181517660198) (lf 102266795671606)) (node (lf 2147696654) (lf 98531217821732469624815622) (lf 16309313747) (lf 133055537627226)) (node (lf 1515689) (lf 925773) (lf 3309875) (lf 1515689)))) (node (node (node (lf 1105927) (lf 1417261) (lf 8929206034056162730178) (lf 3162451)) (node (lf 1187857) (lf 12685058227) (lf 50583642456090) (lf 126454307012636)) (node (lf 6789122479188201341064) (lf 33539064438813) (lf 108807751488355205353373736) (lf 126456320278586)) (node (lf 417827) (lf 14564270279) (lf 66528306077785) (lf 136355548954736))) (node (node (lf 7305658333200028598407) (lf 11745419407) (lf 14564368533) (lf 3219847)) (node (lf 12013723795) (lf 30790016876566) (lf 761933) (lf 14362632278)) (node (lf 102814874558611) (lf 1515681) (lf 1941613) (lf 16107044931)) (node (lf 1876149) (lf 981896882577490058) (lf 7785513052) (lf 1876149))) (node (node (lf 13624254603) (lf 1974417) (lf 118761685926086) (lf 133050571571216)) (node (lf 1677910035) (lf 12416639157) (lf 1035953273856082082) (lf 11677491246)) (node (lf 121508719730837) (lf 1876173) (lf 1990771) (lf 14362124374)) (node (lf 127005338427527) (lf 43435675926542) (lf 3195173) (lf 127005338427527))) (node (node (lf 3154255887) (lf 102816619585683) (lf 103972048106303450790821912) (lf 10201415704)) (node (lf 118209782145171) (lf 1531963) (lf 128108608413863) (lf 117659958689846)) (node (lf 2214830105) (lf 118210990497927) (lf 2007157) (lf 868453)) (node (lf 15637749897) (lf 598033) (lf 3309881) (lf 15637749897)))) (node (node (node (lf 4764852231) (lf 1417387) (lf 5973385299) (lf 3318163)) (node (lf 720655664502898824) (lf 12416622741) (lf 121510733373595) (lf 136349911810076)) (node (lf 7969822190145161576584) (lf 11658617006051033448476) (lf 136904835915977) (lf 136351925076026)) (node (lf 1466531) (lf 14564270217) (lf 66527433523256) (lf 1466531))) (node (node (lf 92919001391241) (lf 16174669997) (lf 9003002018649834406036) (lf 95667175669776)) (node (lf 14161436819) (lf 101717107859607) (lf 121510666338508) (lf 15435874339)) (node (lf 120409073885339) (lf 680003) (lf 7315742765) (lf 16643981379)) (node (lf 56628003282983) (lf 761933) (lf 3162371) (lf 56628003282983))) (node (node (lf 13624369291) (lf 63225610018867) (lf 118211594469526) (lf 10939990040)) (node (lf 47832447000599) (lf 12416639129) (lf 893029) (lf 119858445107246)) (node (lf 8117414157133615939724) (lf 47834058006599) (lf 63779392733266) (lf 131955757547606)) (node (lf 8486285992611741450374) (lf 13893189774) (lf 3211559) (lf 8486285992611741450374))) (node (node (lf 5301723147) (lf 8929043885775664726162) (lf 119311441666201) (lf 10469269532)) (node (lf 963870386017198226) (lf 32989308665882) (lf 1044962122311188646) (lf 126456051843126)) (node (lf 270361) (lf 127008023044231) (lf 7852679253) (lf 16241279077)) (node (lf 58827831877675) (lf 63227757764691) (lf 3178821) (lf 58827831877675))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e6e276835d08ad 0x141c3cec4750ce9 0x1e5c23a86788f3f 0x1e8e09a816c8f43) (w 0xf7a3d2c05b0125 0x1e743c647a7811a 0x1ea601583e08f3b 0x16623d5c47f06b5)) (q (w 0x1c41ef47ad8a0e 0x1e241fc86508f5f 0x181c30f85da8f63 0xf6a3d9c34d034a) (w 0xde41ed47b588aa 0x1ee60f6852a8f6f 0xf823ddc3f90ca5 0xecc1ad47bd80ba))) (q (q (w 0x1f0602c83de8f7f 0x19623e1c1c50455 0x1f1e3cb87c587f2 0xf823e4c02d07c1) (w 0x1f3603887cb86ba 0x5ba3e7c0d50589 0x80c11647d1826a 0x19241bc86508fa7)) (q (w 0x17ae31a85ea8fab 0x164a3ebc3b307b5 0xc542dc47d98542 0x144c2a947db8b0a) (w 0xd41ba81de8fbb 0x1f86283859e8fbf 0x5fc3f1c0db02e1 0x1f9e14a827c8fcb)))) (q (q (q (w 0x523f4c4810b55 0x523f5c7270d6e 0x1aac3888139027a 0x1aec00a47ed8e16) (w 0x4dc09d86bb8e52 0x523f6c7ed027e 0x1eaa355c70b0d56 0x2d408147ab88f6)) (q (w 0x1bcc35380148fdf 0x1fc60ea82c88d4f 0x1fce37b84670e0d 0x175a3fac4810b51) (w 0x1fde0d285f30c6e 0x6e23fcc23d0371 0xd3235bc7590d6e 0x17342ee47fb8bfe))) (q (q (w 0x9043fc45cd834a 0x66c0cf82c88bbb 0xd0c1a3845e8ff3 0x1ffe1bc83e08ffb) (w 0x1d6a400c55d09e5 0xb0a401c75f0a32 0x34a402c19b033e 0x55e151843b02ae)) (q (w 0xf841ed805d0125 0x201e1a183848877 0x55a404c2970585 0x20242ee40ad815a) (w 0x1da20abc80503aa 0x140a2eec78b0806 0x13c2402c3430692 0x1b6400a48098a0e))))) (q (q (q (q (w 0x1fe400a480b8d46 0x1acc00a47f98ffa 0xa6406946b38e46 0x77e0cd81de81a7) (w 0x203638b81290d2d 0x203e27284e90b4d 0x204636e84670dd9 0xc02409c37d07c1)) (q (w 0x205e18d88158406 0xbd60d681b305e9 0xf8240cc37b07c1 0xdec01b481b8122) (w 0x20761fc864a806f 0x153240fc3f90ebd 0xcc1f0482189ce 0x209631a85be9047))) (q (q (w 0x209e0d280010baa 0x166a414c1fd040a 0x11d42ce482b8a0a 0x20be1018230905b) (w 0x2418c5370aa9 0xf7a2dfc5c10b7e 0x15e42b145c1876a 0x85610f82149067)) (q (w 0x1bb20eec19b03b9 0x16ea41ac71f0406 0xb4441648378af2 0x20e60e284f2905b) (w 0x191a41dc4b90b6d 0xfe43a7483d87f2 0x21061fc8678907f 0x192240fc81f0c91)))) (q (q (q (w 0x20f43a7484387f2 0x21161b883da907b 0x4c3d580ef08b1 0x212613282fe908f) (w 0x1e52425c4d10a69 0x18d430b484d87f2 0x1842427c5ff0c2f 0xeac2ff86118c6a)) (q (w 0x14e42de4851869a 0x21561bc83e290a7 0x215e018803508bd 0x14a242cc43306b5) (w 0x117a42dc55503e6 0xa842c8485d86f6 0x167242fc5a50b56 0xec41ee486188d6))) (q (q (w 0x16a40fa852690c7 0x7cc2d548658b4a 0xb140f581de90cf 0x197c00a48698592) (w 0x20942ff465f8cd2 0xce22ffc34d0002 0x1f9c13e8825852e 0x974131882690d7)) (q (w 0x69e0d3801490db 0x13bc16585050b4d 0x88419c486f856e 0x135e27184d690e3) (w 0x130626083550985 0x130e36980770c81 0xb12439c0dd02d9 0x15e42ce487584e2)))))) (q (q (q (q (q (w 0x21e6255849490ef 0x14ba1e5c3cb0a99 0x62419c454d8a72 0x21f609a849890f7) (w 0x21fe1d3812b0931 0xf2e2aa82250795 0x117a440c12902d9 0x12ac24c488386f2)) (q (w 0x221e0f4823a910b 0x22261f0802d0875 0x1852445c05f0f81 0x41d685cb0bfa) (w 0x223e03c8170911b 0x224630483e70699 0x1982449c1e903bd 0x12e4266489582fe))) (q (q (w 0x226625584cc912f 0xd3244dc32510f5 0xe408b46098c12 0x227e074844a913b) (w 0x2286374850709d9 0x228e22b803308b5 0x22961ef802f07b5 0x77a1c2c3db070a)) (q (w 0x229e16182c50062 0x18fa454c0e902d9 0x22b60c088ab84ae 0x16aa457c2dd0585) (w 0x22c629084fd03d6 0xe02301c6030699 0x22ce27d84fd006a 0x140a45ac37d0a05)))) (q (q (q (w 0x16923dcc4fb0f72 0x3bc44a48b78a32 0x1a8e36c86a3002a 0x123a45cc1ed0a4d) (w 0x22ee22b845f01ea 0x145a303c6070699 0x22f627684f303ca 0x11d422d80ef0cc1)) (q (w 0x213c1a648bf88c2 0x230607482b4909f 0x1b92461c7ad0dd1 0x230c37248a19142) (w 0x231628285989187 0x1552463c37908ad 0xb842d448c98a32 0x34e05880d29197))) (q (q (w 0xa0226bc1a109ad 0x66c0ed4281833e 0x163e274858e83b7 0x164220cc3470831) (w 0x68426c459189d2 0xe061a1838089b3 0x107213fc19f04fd 0x674108441d868e)) (q (w 0x84e0ce82128423 0x106a20bc347082d 0x66c0f0441b868e 0xa0e0cf828283c3) (w 0x9f21c1c3430705 0x13a43ec427d833e 0x164e27485928fb3 0x149a1dbc345076d))))) (q (q (q (q (w 0x1394295452789ca 0x152e273854a8a57 0x1f9a294c4e50a51 0x67410a47e7833e) (w 0x82e0ca820a842b 0x14523efc19b0fbd 0xcec1b7451589ba 0xebe19e83ae86df)) (q (w 0xeaa1d6c33d0759 0x137428b43ab867a 0x161e27085868a2f 0x9aa136c19704d9) (w 0x65c134426b832e 0x151e26f854684d3 0x102a204c33f0811 0x654104440b867e))) (q (q (w 0x72e0c981ca8413 0xdaa1b6c33b06d9 0x66426a436b8676 0x134e0cc84d289ab) (w 0x55a435c19f10d5 0xcf444641578662 0x20a60ca88288663 0x2446c17d0f45)) (q (w 0x172c00045c98b92 0x170e2e180008b97 0x22e2c5c50001 0x17540d240018b8e) (w 0x17562eb81a48b8f 0x6922ebc5d90349 0x18041a641a58bb6 0xd36302834c8bb3)))) (q (q (q (w 0x17922edc6350c15 0x18dc2e145e58c6a 0x175631b85d48b87 0x17122ecc6370bb1) (w 0x18cc2eb45c58c66 0x180631986028baf 0xd32000c62f0001 0x187c2e4434d8c5e)) (q (w 0x180e30f86068b93 0x17ea2f1c5fd0bc5 0x17f42e545fb8bfa 0x66e0cd80148b97) (w 0x520d5c1ab0029 0x64400a41a18342 0x6760ce80148323 0x520cfc19f0029))) (q (q (w 0x1af400a41a98352 0x181636080148bfb 0x52303c6cd0029 0x1a0400a460b8d92) (w 0x18be36880148c3f 0x52319c6c50029 0x1c0dc40158c7a 0x3600681b8800f)) (q (w 0x6e2008c0110371 0xd0426a41b98d5e 0x134e1a084d289ab 0x134a26ac4db09a9) (w 0xd2426b44d389b6 0x136627184d88c6b 0x6420d0c3490341 0x1cac2fe41918d5a))))))) (q (q (q (q (q (q (w 0x6e639681b88bfb 0x181a302c7310c09 0x1ce430546078e7a 0x187e345861e8c17) (w 0x18ca317c7410c5d 0x191400a46338e6a 0x11340b583d6802b 0x89441046378936)) (q (w 0x67a322c85b0c7b 0x1252340c00d000e 0x143c3d9468b874e 0xbe429946ad8a1a) (w 0x1af622882c48d5f 0xe12360c5c90bdd 0x4ac45446c58762 0xf6c02e83b68d93))) (q (q (w 0x18f42aa46cd87c2 0x1b9c2a686e88da3 0x39c07185ca8e57 0xf7a398c1710e5b) (w 0x214c37447398746 0x2086259887e8e83 0x84a43fc3110b79 0x1edc36d48cd80b6)) (q (w 0x186a467c3a3074e 0x1c40548d18b96 0x934469c00d0022 0x1b8c19c82ed05ce) (w 0x1d063a086e691ab 0x1ba246bc5190795 0x1441d548d98a72 0x23761bf845e91b7)))) (q (q (q (w 0x234a46fc2cb0671 0x238637182e905de 0xf82471c5390b6d 0x239602e8003100e) (w 0x18b23e7c25b0f9d 0x202a473c5470c06 0x15e43d648e980ba 0x1f363e6844a91d7)) (q (w 0x23b62a185410f65 0x23be19c822104b1 0xdb2478c3110671 0x116a479c5cb0c1e) (w 0x12cc24b48f587f6 0xb7c43d48f78256 0xdba47dc32511f3 0x1b8c469436f8c1a))) (q (q (w 0x213e427840a91a7 0x16742cc81e70a29 0x23fe0fb811e91fb 0x1072480c3a710f9) (w 0x240e22e84570172 0x16dc2dd821d0a8d 0xdd428d84fa8a8f 0x20c62828830920b)) (q (w 0x13ea483c0f503b5 0x22b4266490986ea 0x176431388fc9217 0x157c05584088c4f) (w 0xcac006490d8ac2 0x1ba41f588aa921f 0x3cc44a48ab87d2 0x3e446e46a38d46))))) (q (q (q (q (w 0x2446209880a91bb 0x1172489c0d502d9 0x18b42a3491586ba 0x5d446a45478c06) (w 0x243405588d08c5b 0x165c0e4855f0ac2 0x1b4c27684f3008a 0x228c07a835d1016)) (q (w 0x1b5c45f845b08ae 0x11b423384610d42 0x238a45fc4750cc2 0x34c08e48d18af2) (w 0x140c1cc84fc922f 0x246e1bf845c9233 0x202a48ec29704fd 0x126248fc0f301de))) (q (q (w 0xd8c22346af8d5e 0x47c05681209243 0xdd448140ad8672 0x146c368492386a6) (w 0x35447a451b86a2 0x249e1fd8562924b 0xd6a494c2790585 0x14ba495c4bd0976)) (q (w 0x113c251492d8b6a 0x13ec01a81da925f 0xa54140493189fa 0x1172499c2c9058e) (w 0x16a249ac37508fa 0x11e41ad493788c2 0x147c27d447988fa 0x147e28f89089273)))) (q (q (q (w 0x22ca484c0f91235 0xd6a459c4fb072e 0x1642242c4850906 0xb942d382c50536) (w 0x37407486610da6 0x1184266493b81aa 0xd4c291885e927b 0x25062c885a8927f)) (q (w 0x115a4a1c2f10b55 0x24b448649119222 0xf4645e836307a2 0x17962e385e50411) (w 0x13c2496c2770591 0xb6c2d449458a0a 0x25261528590928f 0x1b524a5c12302d9))) (q (q (w 0x6bc2c8494d826a 0x162c4a3494f8a4e 0x22c64588930928f 0x5b22a4c54911a5) (w 0x5fc44c495181b6 0x120433086df12a7 0x59424b495588c2 0x256644c844912af)) (q (w 0x255436e895b8806 0x255636f86eb08c2 0x2576330817f0999 0x1d024afc4610902) (w 0xd6c362851911e2 0x1b8c36c88950906 0xe742d188ab0db6 0x257c23084cd02ea)))))) (q (q (q (q (q (w 0xde427d489592aa 0x169c4a4833892ab 0x5fc330848305e2 0x120e23084cd02ea) (w 0x120a428c05110a1 0xe5c1c24483912a 0xec43db489587b6 0x257e09a88849293)) (q (w 0xd7437284d109d9 0x258e1ed87b712c3 0xfec463896108ad 0x258c1d1887912c3) (w 0x259e03887d092cb 0x22ac36d896987be 0x1b6c4b286e692d7 0x259637585051156))) (q (q (w 0x234c4b6c58d0b51 0x1172469c24d11c2 0x1b9a3d4c37b0f52 0x14dc2aa86e90a72) (w 0x25942d285770b6e 0xe8c4b0849491c3 0x120c470496192c6 0x1fec30883ac91c3)) (q (w 0xd740b2844c875b 0x14640ef416587b6 0x1c439849658a4a 0x1a8436b83df02ca) (w 0xe9430488ab0db6 0x119436b86e10dce 0x13c1d1895b08c6 0x1bac2018495092e)))) (q (q (q (w 0xf6a0b2c8e10dba 0xec44b148e1876a 0x147c4aa835b0a0a 0x231c20686e709b2) (w 0x1bac37186d90dba 0x22c228fc8ab0db6 0x154a172c5ab05ca 0x146437488b18a72)) (q (w 0xb9633082e50a0a 0xb924b7c6e708d2 0x1b9c4b784cd02fe 0x120c36c851f09b2) (w 0x2362172c1650dbe 0x15dc1aa85b70da2 0x1b9c37185a510be 0xed41ae89108a3f))) (q (q (w 0x1ea4268896309da 0x1494469835a91b3 0xe8c1d8872b127e 0x1414276835d07b6) (w 0x1b6c37186d90a3e 0x1bac37384d11156 0x59417286df0dca 0x23a41f041658906)) (q (w 0xb961bc87b70f52 0x120e2c0825f0ac1 0xdb228fc7ab12b9 0x160622484470046) (w 0xde417280b908b9 0xf042a342e5918e 0xdc448145478b6e 0xdcc1ed48d386a6))))) (q (q (q (q (w 0x117448f866091d3 0x202a488c46108ea 0xfec24a493f8f52 0x76c1aa88bb12bb) (w 0xe7402e802d076e 0xb943db83e1119e 0x140c0f686e702ca 0x1b6426c895506f2)) (q (w 0x22ee36f88ab0db6 0x11743308003120d 0x233e23084751222 0x76c20680f71105) (w 0xed4016835b1016 0x1edc1f0839d0762 0xde437186d905ca 0x140c45d890783da))) (q (q (w 0x1b6426c837912aa 0x1ba245dc8ab0db6 0x16ea488c6e711a2 0x5fc33088d50622) (w 0x24442bc84cd02ea 0x15e446248d58dd6 0x204446a48c58da2 0x22ee0b286ed1176)) (q (w 0x1764012860d06d5 0xfd41f7857b09de 0x1ba445088c30a0e 0x1b9445586d70dc2) (w 0x1a8c1fd845e9143 0xf841d1805d092a 0x22b445046a387b6 0x1bb437284d1099a)))) (q (q (q (w 0x141c4b048a18882 0x1b9445586db0dd2 0x235623086df0dd6 0xfec249891308b5) (w 0x165c29b855f0a5e 0x2354456896110b6 0x1b7c450846111a6 0x134445586db0dc6)) (q (w 0x235637586ed0dca 0xfec2af859711b1 0x12444508461117e 0x134445586db11aa) (w 0x165e37586ed0dca 0x78c0d2853b0aa5 0x15f42cf84ef0c06 0x141c1fa83ef0af6))) (q (q (w 0x1b5c37086e91186 0x15ee37284d10d42 0x22861ed83b11189 0x14c41dd80510bfd) (w 0x14342aa85370a5e 0xffc20280210a0a 0x13cc223844b09da 0x1b7c2bd88a106ba)) (q (w 0x165c36e881112b6 0x1b6c35086d70dc2 0x1bb437284d11156 0x1832028c6eb0dce) (w 0x22ec028457b8bb2 0x704277405182ca 0x3a40b841658a1e 0x165e1ae84ec8a1f)))))))) (q (q (q (q (q (q (q (w 0x22862d385050aa5 0x161a45dc2e10671 0x21ea2c3c6030c62 0xc440bd868305e2) (w 0x13340bf86610e82 0x1c41f046318dda 0x22fe00f836c8d07 0x1332461c3c510b1)) (q (w 0x22ac36d83790d46 0x167c28985cc8d47 0xfbc1fa82cb0c12 0xc5418c81750672) (w 0x1d0444c83fd0622 0x1b5c37086dd12b2 0x154a1fec6e90d42 0x1a8c37287418a0e))) (q (q (w 0x1b7c373853907fa 0x1ba42d785ad0daa 0x161a1fec0510c62 0xfbc212c291084a) (w 0x161e1fa85bd0b6e 0x116a318c39907b5 0x16da351c41501ee 0x161a212c5bd084a)) (q (w 0x1b5c37086e70a72 0xff437480510aae 0x165417288108b0f 0x231645586db08c2) (w 0x1b9428388b10dcd 0x161c37483fd118a 0x161e1e3855487fb 0x25a2462c5190f6e)))) (q (q (q (w 0xd5436848d58766 0x22541d1887c91b3 0x16bc2d686d50dbe 0x21f645586db0db2) (w 0x22dc463856d12a9 0xaf42ba456d8a32 0x103c2c4845b0b52 0x235646a893e9223)) (q (w 0x148e1ad85230da1 0x152249fc90b07f9 0x1554368858b03de 0x152628c88b70b56) (w 0xe1447285ad076d 0x1f42472c52306a6 0x22431f89598302 0x16b41ef86df00e2))) (q (q (w 0x202c36a85230766 0x1b8c35185af1222 0x1bb42b686d909ae 0x22ac36d84610f52) (w 0x1054296879a8c7f 0x1b5436f88d512be 0x155428285af0b5a 0x1b841c784250a6e)) (q (w 0x15b437285570dae 0x1b6c37684610dce 0x14b645683b91156 0x15d42d780b70fcd) (w 0x103c2c4845b0b52 0x1b8c31f852d0a46 0x11842b686d909ae 0x135e45586db0dda))))) (q (q (q (q (w 0xe8c24c85af1299 0xd4436283850dbe 0x1b642a488e50db2 0x1bb423084d70dc6) (w 0x14449f88ab0db6 0xb428144d787fa 0x220c20a856f1016 0xde41f087d7123e)) (q (w 0x133443f862c8a5b 0x123c296885b0a6e 0xff4371835106aa 0x135c2ca88ab0db6) (w 0x1b6428f805108c2 0x121a28fc4610dc6 0x112a296c35106aa 0x10a2a4c35d01aa))) (q (q (w 0xb2c2a4811704ae 0xdf426681750b3e 0x1b44282851d0d9a 0x10dc2d688ab0db6) (w 0x21f428d8487091a 0x1b7423083fd00a2 0x135c2ca851f0a5a 0x1abc1d1896a8a37)) (q (w 0x1b8c42d85370b7a 0xdc4366451f8b2a 0x22b428f854986a2 0x16b436a86df0dce) (w 0x22ac36d82e50b5e 0xf1e1e3863c85cb 0x147e2ca88111215 0x1b422b6c135092d)))) (q (q (q (w 0xf1c42d45878b0e 0x16261d183e2878f 0x16b436683990da1 0xb9428f462d86a2) (w 0x135c1fe80510a36 0xb962f6826880a3 0xde44aa89070a05 0x14c41fa885087fb)) (q (w 0x1b5c37084d10e56 0x1b9c37485391156 0x22ac1fe86da89af 0x112c45f817087fb) (w 0x14cc025816e8a37 0x146a28fc2070262 0x18243fd85db0e5a 0x12dc25a84c507ea))) (q (q (w 0x1b941fe86dd0a3e 0x1b84374853909ae 0x12d445586a10dae 0x1b9c2d886d5096e) (w 0xff602884ab0dbe 0x1b4226bc51912a9 0xec4276851b8a0a 0x17b61f083df06ba)) (q (w 0xf6622f83d90945 0x15942da82fb0a61 0x48c1ec83fb0abe 0x1c40b8816f01aa) (w 0x135c37284d10bda 0x1b9c2d886d5094a 0x12ac36f84d907fa 0x1b6c37586d900a2)))))) (q (q (q (q (q (w 0xeac297463d9156 0x14dc30884d10a3e 0xe442aa87fb0c4e 0x15e42a785990a0a) (w 0x1b8431e851f8dda 0x1b5425b84b50dae 0x13641fe86e70b62 0x1b6402884ab0dbe)) (q (w 0x17b229bc8ab0dd6 0x258a31ec17100e2 0x1034250885f0a0a 0x134431e80d508b6) (w 0x1b9c37184d70dca 0x1b6c37586d909b2 0x1474467463d9156 0x14761bc89550a06))) (q (q (w 0x147437284d11219 0x15e423887fb0c2e 0x14dc230863d0dda 0x12d436b86e10dba) (w 0x1b9c45586db096e 0x12ac36f84d907fa 0x147637586d900a2 0xd541ae893b0895)) (q (w 0x136428c86d109f6 0xe4427645378db2 0x172c30483890c7b 0x5bc07380e30262) (w 0x13442f6807102e2 0x1b5c37085370dca 0x1b9c45586db0d42 0x1b5c370851f0dd6)))) (q (q (q (w 0x1b5445584b7096a 0x13641fe86e70b62 0x1b6402884ab0dbe 0x14426286eb0a3a) (w 0x14425586df0b5a 0x1476215841c87fb 0xde422e80b9118d 0x2f405a88828a3f)) (q (w 0x13ec1ce87b88a6f 0x18fe1b989388bdb 0xff2350c1e903b5 0x1122028c0510992) (w 0x100c22343fd8806 0x13b4418852e8d47 0x1b5612d82c28d5f 0x1b5e1bc88890a05))) (q (q (w 0x16aa36cc51909f5 0x10d42c846db85de 0x169a370c5a70dbf 0x160c47646e3854a) (w 0xfbc30446e58b0a 0x1ba618282c28dcf 0x1bb601880b90335 0x1bd2395c3f90c81)) (q (w 0xc6c2de472d87d2 0x1f9e39687028f37 0x2046288851311d9 0x172a395c72b0e05) (w 0x16ea418c12d0262 0x4cc2e44851851e 0x34353485b825e 0x157a43ec6fd0022))))) (q (q (q (q (w 0x8dc350487f8af2 0x1c43e46a1805a 0x22ae04783e290fb 0x8ea456c42b0831) (w 0x8ea0f0c88703c2 0x85411d48bf806a 0x233e0e784fc842b 0x122e24583530919)) (q (w 0xce2246c6fd10f9 0xce243ec32b05ce 0xcac24648d58656 0x2bc0b148e5865a) (w 0x4ac0b740af82be 0x241e1b9835a82bf 0x2192485c1bb045d 0x9fa42fc85f129e))) (q (q (w 0x1bb422e49118536 0x147422e491f88ae 0x24ee29f85b89273 0x117c22d83970705) (w 0x24fe0ea82c68707 0x25360ce819b0475 0x13ec28181ed03b5 0x2174215845c83b7)) (q (w 0x133c29a494f86f6 0x257e1bc850292b7 0xb124b0c37903b5 0x77c0d781eb0502) (w 0x24e422f49639266 0x71c0df88269273 0x209e4078784837f 0x15ee19d857b06d5)))) (q (q (q (w 0x1dd24b4c2650565 0x25ae27184e512aa 0x14024b7c44f07c1 0x114c1f0497186f2) (w 0xe741cc845c92e7 0x25de1c484f092eb 0x24ce4b1802d1265 0x140a48ac4611229)) (q (w 0x1b52017c02d005e 0x1b5611582fd0376 0x25e6368839907c1 0x8aa4bdc51909f9) (w 0xc5417e497d8376 0x1344298425d84ba 0x201a4c0c20312ff 0x14e42dc43998732))) (q (q (w 0x26161cb88069307 0x191a4c3c4d10ac1 0x5c24c4c08500ee 0x714117498b810a) (w 0x263e44b869a931b 0x1a324c8c0e90891 0x1a6a4c9c70d0252 0x1d0a4cac71b0252)) (q (w 0x17a24cbc75f07d2 0x195a4ccc2090b92 0x1c303499b848a 0x1a4cec781001a) (w 0x1a024cfc241047a 0x1aaa4d0c241047a 0x268e38a800d000e 0x269635983e90c15))))))) (q (q (q (q (q (q (w 0x269e3a483e90ef9 0x268a4d4c3eb0c85 0x16bc13f49a38022 0x3c416449ab861e) (w 0x24641c049ad83a6 0x26be1ae85028703 0x20fa01ec03d0231 0xfe431d483f87d6)) (q (w 0xfa43b649b18d36 0x196a4dac7451367 0x19ba4dbc69f08ea 0x14a24dcc77108ea) (w 0x12b4343452992ea 0x26f631184d49377 0xfa432a49bf8b9a 0x270e1fc878e9383))) (q (q (w 0x192a4e2c1d30591 0x27263a289c787d6 0x272e25584b90d21 0x1d424e6c3eb0e89) (w 0x15e432b49cf8af2 0x24e62d7893893a3 0x26aa4e9c3630de9 0x1bfa4eac30f016e)) (q (w 0xfe431c49d789a2 0x276e190833893b3 0xc3a4eec3eb0cd5 0x904008832104ea) (w 0x191a4efc235047a 0x1be24e0c83f1382 0x136427e49e18b62 0xe7445c49e38b5e)))) (q (q (q (w 0x16aa4f2c5a70b52 0x164421a83531172 0xe7429548b993ca 0x14c24f3c5a303ea) (w 0x148427e49e98406 0x27b617082c293d7 0x247a4f7c4d109e5 0x11ac31749f1806a)) (q (w 0xb842d5446b8cbe 0x119c234867c93e7 0x1d8c23a866c93eb 0x11a43a149f593ea) (w 0xa6c16149f78cd6 0x1fae3fc87ea93f3 0xa024fdc4690ced 0x27f616382c3016e))) (q (q (w 0x27fe01d80f3023d 0xf82374c6e913f9 0xd444bc43998732 0xd441db83de92f3) (w 0x5de0bb89509403 0x18e2501c9c30ca5 0xc9419c48419082 0x10a503c2f1140b)) (q (w 0x47c01a8a098736 0x9342464a0b88ba 0x9442464a0d84a6 0x334090448d8496) (w 0x284604286f4941f 0x30c12d85770551 0xc6c0a882ff0b76 0x182403e85ca82a3))))) (q (q (q (q (w 0x12141758a0e9427 0x13661a484d8942b 0x21f2376c3470dd9 0xd14461487d8312) (w 0x281e0c48a069187 0x2712340c0110d01 0xcfc42749c581f2 0xeb619e83ac909f)) (q (w 0x27924ccc1951331 0x6dc50a49e5901e 0x1b161a886c4942b 0x2042476c4df11d9) (w 0x137c372481189ba 0x6fe0c981be8dcb 0x402356c4dd0d59 0x1a0207fc0ff000a))) (q (q (w 0x11f446941018372 0x24e62d889388d03 0x285e2e285cf010d 0x127e02f849f076d) (w 0x13ba4d1c7151345 0xfac3464a1989a2 0x140ef4a1b8c76 0xac1634a1d8502)) (q (w 0x28860ea89e4943f 0xf7a511ca01100d 0x6e40cd406180c2 0x28841634a25801a) (w 0x13f448c852a944f 0x17542f982d28a57 0x17ce04683e08bab 0xb1248cc1e913f9)))) (q (q (q (w 0x2532514c5a70536 0x6e44cf800d0022 0x1812515c23d0482 0x8f44cf800d0022) (w 0x1dd416b899f8482 0x34008862e945b 0xb84517c785000e 0x28c60f7823d05ae)) (q (w 0x126a1c0c3810a05 0x15e43b04a33874e 0x28de1d38534946b 0x157a51cc0f50589) (w 0x15e43c04a3b8806 0x15e44ce4a3d8f0a 0x1c00680110c5e 0xfb43a84a3d947a))) (q (q (w 0x29063ca8a3f8cae 0x1c00680110341 0x7542954a4389c6 0x291e1378100948b) (w 0x34524c0110335 0x10bc2c84a4b8372 0x293e2bc8794949b 0x294634f84b30ee1)) (q (w 0x17e62eb85f9063d 0x149a529c5790e0d 0xd0c1ed46318c62 0x141c2cd4895912a) (w 0x49c09285ca94ab 0xc9c137830e824f 0x92c1288a4694af 0x296e22980fc94b3)))))) (q (q (q (q (q (w 0x1642016c02d143d 0x295a50fc27904de 0x3dc1624a5d8276 0x16e02d806094bf) (w 0xb1416381d1148d 0x1b8637089f294c3 0x1b7c2d54a638a4a 0xbbc29086df8b4e)) (q (w 0x299e13282b494cb 0x19cc00680110cbd 0x18ca32fc673000e 0x1de4008800d000e) (w 0x44003819c94d3 0x3400386b294d7 0x1a42536c7490022 0x5bc3e88a6f8252))) (q (q (w 0x29ce28c893094e3 0x139e27284e70aa9 0x29ba2aac4d10ed1 0x36c3364a6f826a) (w 0x80c3804a7581d2 0x244f84a778dde 0x37437b49f18006 0x19d253aca750cc6)) (q (w 0x5253cc1c501b6 0x1c3024a7b801a 0x29f63ba800d0022 0x22ca4cec0111339) (w 0x1dc3e94a7f88a6 0x256603b89589503 0x692541c0e9056d 0x2a1627081e3051e)))) (q (q (q (w 0x8ba36dc5210db5 0x5d419c4a87810a 0x2a2e21a858e9513 0x169249bc577126d) (w 0x1e1a274c4e909ca 0x8bc3e98701038a 0x2a3629c89e88b4b 0x4d4547c07702dd)) (q (w 0x2a4e25a86029523 0x2a5625b84b50c11 0x1352549c4b71525 0x75c45a4a978c42) (w 0x2a661c88598916b 0x14aa010c0210395 0x173254dc4fd03e6 0x16da54ec2cf059a))) (q (q (w 0x22c4094a9f9526 0x2a8e12288429543 0x1bb2552c5cb1529 0x4c42df46ed876a) (w 0x2aa628c85a6954f 0x1a3a0e7c1cf13d5 0x14e429849eb8252 0x2ab61f4875e9557)) (q (w 0x207a557c32d0d6d 0x1ada558c247048a 0xa941974ab385da 0x90411e86b6956b) (w 0xcac5574ab790fa 0x162c17485a8955f 0x2aee07285be9573 0x2af618d812905fd))))) (q (q (q (q (w 0x167255fc22302b1 0x15dc4934ac193ea 0x13cc1c68516924f 0x13544f4451789de) (w 0x6f415944d58a7e 0x16b43aa49e9859e 0x1d741018301026a 0x2b16101822a9587)) (q (w 0x2b1e09682630605 0x16fc2e381bd1589 0x2b1c3e9807d0102 0x80c12e8ac30632) (w 0x1ad43ab87250eba 0x1c3c55886dd0dee 0x8c40b582b89587 0x2b26101875c958f))) (q (q (w 0x171c553c12d154d 0x2b1c18c81c3037a 0x2b2e18182fd04ba 0x1d5c35a82651592) (w 0x1bdc56187610e4a 0x2ac63878ab10dba 0x21b255dc0e11575 0x7ec10081c3037a)) (q (w 0x2b0e174833890db 0xbf22ddc4ab0b75 0x188c26a4ac98406 0x2b3612d8ac889ab) (w 0x694269857d0ac1 0x1f42e4457d8c42 0x187423b46218102 0x134455544778bb2)))) (q (q (q (w 0x187603b86488bb3 0x27964f2829b1171 0x5b2567c4d10ac9 0x27ac38747cf8f9e) (w 0xa5c14e82c293d7 0x2b4e04287d095a3 0x5c40dd80d5058d 0x44c04f4ad58462)) (q (w 0xb7412586b68227 0x2aba56bcab105ae 0x2b5e56b833904a2 0x9b256cc5790d39) (w 0x12ac3b8426d8d82 0x2b6e02783ac8d83 0x9b60cb80a704d9 0x1e3a56ec08f110d))) (q (q (w 0x2b863a68adf87d2 0x8ea571c07702e1 0x5d44a54ae58122 0x1bfc28c870295cf) (w 0xe861d0804295d3 0x216a575c12b02d9 0x262c3a94aed8102 0x2bc621c8a1e95df)) (q (w 0x273626684ab1399 0x169c219839d0911 0x10d450f4af38b52 0x2bd628c8aa90b56) (w 0x29aa57bc0dd1315 0x125a535c1b9001a 0x340a24445888a 0x20450941458022))))))))) (q (q (q (q (q (q (q (q (w 0x57c203841f0776 0x13341c784970932 0x1e64509c12b095a 0x1cfc3c186cf0d3e) (w 0x1ccc3618a1295f3 0x2bee3c886990eee 0x1116266844502d9 0x1e044ce4afd8256)) (q (w 0x2bfe157822e933b 0x1db2580c19b0585 0x12ac3254b038956 0x2c1e1e98884960b) (w 0x2c2634d812b0ed9 0x1112485c90b058d 0x264c0b64445826a 0x2bf43434b0b9316))) (q (q (w 0x2c360e889fc95fb 0x1662587c2f90459 0x16aa588c4e109ba 0x3a437c4b138a32) (w 0x4bc2ff4b158eaa 0xd241a184fa962f 0x12a41dd84989633 0x1d54509868e9637)) (q (w 0x1d8439287570d6a 0x2c7652388a68d6b 0x46a58fc3cf1381 0x4453d4b218206) (w 0x140a34a7b800e 0x4d43774b238006 0x2c9e0158102964b 0x56a594c0430241)))) (q (q (q (w 0x2c0225dc4bb019e 0x12ac2224b01833e 0x2cb641a87929657 0x3aa56dc3bb15b5) (w 0x9cc51c40eb8ba6 0xf9c54a42d985b2 0x2cbe1f4871a8ba7 0x2cc63a685390e9d)) (q (w 0x3400380110c3d 0x2cd6597870c9667 0x3400380110c15 0x1dec39b87b2966f) (w 0x12ac3b547b38d8e 0x1fde3fb82d49673 0xff259dc3ff0bfd 0x126a4abc40312ae))) (q (q (w 0x29aa1d4c1330752 0x5ec343421f843e 0x2cfe0e28a18967b 0x1fa25a0c12902dd) (w 0x5ec53847e985e2 0x1c443a28691010a 0x5ec0c0863a94e3 0x2d1609488169687)) (q (w 0x29c25a3c71f0d3e 0x80c3c74b4982be 0x80c36a4b4b8e36 0x3d448b8a38969b) (w 0x2d3e0d98258922f 0x2a1c3a64b51835e 0x2d56042870c96a7 0x1a1a5abc17b1101))))) (q (q (q (q (w 0x1ec3244b499692 0x2d6e55e868c96b3 0x18ea57ec44515f9 0x2bf44dd84ad1522) (w 0x244e09189129377 0x1dc0afc17902bd 0x2a46571864882f3 0x92c12882d7145d)) (q (w 0x1c35d4b5d8672 0x197a5afc011001a 0x5fc31c8b618496 0x5ec32d4b638302) (w 0x95c0c74b6582fe 0x1df459b4b678672 0x19ac23a8752966f 0x1e845b5c3e916d3))) (q (q (w 0x2dbe0c589c096db 0x2dc63b881350e3d 0x1c7a5afc76716bd 0x11d431c4b7388ea) (w 0x13345b483eb0cb2 0x2dde3278a7a96eb 0x2d225bcc0770c85 0x272c2664b4996aa)) (q (w 0x2dce5b9866496f7 0x1a7a5bec98902e1 0x12e43464b7f8972 0x2e0e25c869a9703) (w 0x2c0e58283f91605 0x2cda5c2c4ab16e9 0x19225c3c24b04ae 0x2e042664b89951e)))) (q (q (q (w 0x7cc49486e09703 0x24a616e81af03d2 0x18e25c5cb6d0999 0x29b25c6c18102fe) (w 0x2d7a5c7cb3707d2 0xfa45984b919132 0x21dc4ce4b938aa6 0x19e40c1869a972b)) (q (w 0x2e6659885bc972f 0x27020a8c12902a1 0x2df25cdc24b049a 0x4b45524b9d84ae) (w 0x5b41fa807d0102 0x1ac43a3874f02e2 0x1c3406e8b9d0e42 0x209c0804aa595ee))) (q (q (w 0x1f363e6817095ef 0x13245528b9d81ba 0x62c4384aa5899a 0x2a960bf8aa4973f) (w 0x2d7a459c8b313e5 0x1c6a5d0c32d0656 0x1d125d1c76d088a 0x22225d2c70d0f46)) (q (w 0x1634161848906e6 0x95c37089f30536 0x2e9e1708aa90a32 0x2a925d4c17f15c5) (w 0x262c3a24aa588d2 0x374234817f1132 0x2a962d88aa49757 0x5fc55287cd1755)))))) (q (q (q (q (q (w 0x2e92552c0dd08d2 0x2eb60bf8bab9316 0x1ada48cc1af1231 0xd41c14baf849a) (w 0x2b5a5d8c2c708be 0x2b4c3a14ad78316 0x149a569c7550e1e 0xb8446585a708fa)) (q (w 0xcb4111816088fb 0x2e2a5dac18f1767 0x2dbc0b14b8b9396 0x2c144dc89cc96df) (w 0x29c24e6cb75170a 0x5fc4e58b490ada 0x2d26255856c94e3 0x2afa5c2cb5f1346))) (q (q (w 0x2e9255fc32d066e 0xb0c06a81bb150e 0x1af44654bb7858a 0x15d22b4c5690ae6) (w 0x8ba27ac5a709ea 0x168427d46bd9312 0x13dc4f94bb988ae 0x13d42b38bb908a6)) (q (w 0x159e2b482c513da 0x2ee616084530a05 0x2ee416384f708bd 0x15c42b588cb0b4e) (w 0x2eda2b3c5690ace 0x3545d5456982fe 0x19c5b74bb782fe 0x4041268b8b065a)))) (q (q (q (w 0x123c1ac84370866 0x117c22d87f906ea 0x9ec2b988dd176e 0x4142b3856904e6) (w 0x5fc55285ad15a6 0x10de12589c084f7 0x16b41fd8b9b1709 0x15d22b4c27b05ae)) (q (w 0xdd427c848f086a 0x15a4164845f08b6 0x5fc5528ad3020a 0x9ec1708bad01aa) (w 0x93408044f98b5a 0xaec29584fd09ca 0xb5c17084f90ae2 0x93423e427b84f6))) (q (q (w 0x9cc2b58af70577 0x89c2ca82e1114e 0x5fc55285ad15a6 0x3545d844f984f6) (w 0x89c4538573175a 0x5fc55285ad15a6 0x34455f456984f6 0xfec2078a71170a)) (q (w 0x21a40028b2310ae 0x2b4c08282270592 0x35413d817f154a 0x16b42b482d7175a) (w 0x404322843681a3 0xddc247835906aa 0x15cc22f845b0706 0xb5c5d680d501a2))))) (q (q (q (q (w 0x41413d84f90ad2 0x5fc55285ad15a6 0x94412989c081a3 0x5fc3d140d181a2) (w 0x1d7c5cf884284f7 0x40455e8baf0d1e 0x354162825b04e6 0x1d543ac870f04f6)) (q (w 0xe0e58184cc86ef 0x9cc080856b0575 0x89c4078567114e 0x11d43e287a08577) (w 0x15a6082838309f3 0x9ec4d1464582fe 0x2d5c4db475996be 0x1fe64e584cd16e6))) (q (q (w 0x222242bc759173e 0x229c16188dd86f2 0x2a942d68377044e 0x93432249b781a2) (w 0xaec4db82730eb2 0x3542d68aa506ee 0xce41958a24936f 0x5c2512cb9f0316)) (q (w 0x29c61bc86838d06 0x3540bf8227114e 0x2b4c139885695a7 0x5fc08282bb136e) (w 0x2a942d680d106ee 0xde421d42bb81aa 0x13e608284f890af 0x21724dbc5731105)))) (q (q (q (w 0xb1c4db81df0ae6 0x17b422e485d858a 0xddc15d885c95a7 0x3442d68aa5044e) (w 0x1d5413d870e8577 0x279c12b843a84f7 0x257c280856f118e 0xaec15f822706f2)) (q (w 0x34406a827b01f2 0x10ea1bbcaa50b5a 0x4143fc4501844e 0x19c0b047f982fe) (w 0x1d640d4888b065a 0x15d43ec843d0872 0x9ec280834308aa 0x92c3ac406781aa))) (q (q (w 0xddc31a87f900ce 0xaf413d80f901ee 0xb5c2d68aa501aa 0x19e06882bb05c2) (w 0x9ee3aa89f51131 0xb221bbc17f020a 0x26dc1bc82571112 0x21a41bd88888a03)) (q (w 0x236424747598592 0x95c3ac857308b6 0x89c31685010a52 0xddc03380d1020a) (w 0x2a942d682bb05c2 0x15242b787b88a03 0x13ac441837912d6 0x15be2d686448a53))))))) (q (q (q (q (q (q (w 0x22c4f88a01091d 0xb244348003129e 0xd6412581008117 0x15cc22d82c9891e) (w 0x14a42b7808b0a92 0x89c03383770a02 0x3442d68aa5020a 0x19e15d82e105ae)) (q (w 0x232a045c1e9115d 0x94c1c184610ad6 0x1c40b8408b8116 0x192c09a864281a3) (w 0xaee0b8816d00ee 0x5fc04582530ad1 0x19e03382510b5a 0x123a045c1e9058d))) (q (q (w 0x16bc033435986aa 0xdde0bf8b0a80cf 0x23144f9834908f1 0x22ca1a4c51909ae) (w 0x135e39389970a32 0x146436c845313e5 0x264c40b868c8a03 0x2d4c54385298e1a)) (q (w 0x2b844c585288ad3 0x297c28086bd144a 0x89c453880f09ae 0xc426c81bb05c2) (w 0x205a294c0d513da 0x192456b868f13d6 0x1d745d3875f07f2 0x10ea2b7c2270e1e)))) (q (q (q (w 0x2d1430f46458062 0x215230fc6ab0c66 0x289430f83b50112 0x15bc52f83790c8a) (w 0x229c01885b30a52 0x5fc082822713da 0xb844078067154a 0x95c21d8b7c8a53)) (q (w 0x62c548447d88fa 0x19163878abd0d1e 0x3e4229850308f9 0x22ec46584d90c8a) (w 0xb0414082970536 0x89c294825b016e 0x3540338aa502fe 0x14a65ca8a2e88fb))) (q (q (w 0xcb448746458496 0x1f665a387928eb3 0x192242ec2570d79 0x89c42b88af9752) (w 0x22ce01880d5154a 0x21760dd885d04ae 0x2c2a3a4c98b0e91 0x3dc4e08749144a)) (q (w 0x354552817f132e 0x215c54848c58062 0x27ac0b64857844e 0x12843db48d995ae) (w 0xde44b585ed08ae 0x23142d9885711b2 0x229c01884eb10ba 0x2a940bf82270586))))) (q (q (q (q (w 0x19c26c847d01aa 0x3540bf8b7c90af 0x13644af88ae90bb 0x195c43b8658915f) (w 0x5fc462c17100ee 0x11d45718658921f 0x3540bf890f129f 0x215c165806708fa)) (q (w 0x13e4462490f84ae 0x1912462c0d502fe 0x17624dbc10516da 0x1e743cc8793106a) (w 0x257c32284750f42 0x243c46288d9136e 0x215c16582d7057e 0x5fc082822709b2))) (q (q (w 0x11f406a8067154a 0x20d609e84a28c8b 0xdc422a819f078e 0x1334252843b0686) (w 0x2a4407c894f016e 0x95c42e88af0b66 0x5fc082822716ce 0x6dc15e80d5154a)) (q (w 0x2dc14082c115a2 0x17043fc443b80ce 0x62c07c861f06ee 0x10ec5a788d90136) (w 0xb041408ad10672 0x11f432280b7057a 0x2a940bf822701aa 0x10e42c8437780ce)))) (q (q (q (w 0x2fc5d9845f15e6 0xa0427b80bb0162 0x2d3c0c786e115ee 0x203c4f2859511de) (w 0x10ee17082c7058a 0x11f61708a290dc1 0xd412b88890d79 0x19160dd822712ca)) (q (w 0x1940d9854b0799 0x127423c82810fd6 0x117c22e80bf0942 0x16cc17082c50ffa) (w 0x1942b784d680cb 0x279421d81d909ee 0xb1c26c847d0c8a 0x89c170880f058a))) (q (q (w 0xddc4c4890a80cb 0x1c3c562875c879b 0x12761da87b68877 0x206226bc1d90fd6) (w 0x10ec26b81df1266 0x9c60dd822704e2 0x14209888303bd 0x16cc1388281175e)) (q (w 0x9c616282c7044e 0xddc13882570799 0x1d82138caa500ce 0xf363b189f510ee) (w 0x135e51784750a51 0x14a616b82cb049a 0x19c1bb806504e2 0x1a7a138c105154a)))))) (q (q (q (q (q (w 0x1d522a5c71f157a 0x1f7c164456f9132 0xa0405f845f08b6 0x21dc3ca42c9858a) (w 0x2145ad8b548fbf 0xa5c19c818b045e 0xb5c5a782c504b6 0xb1c0dd82c9044e)) (q (w 0x1941388227132e 0x414552806706ee 0xb5c12584d68593 0x19416487eb8596) (w 0x19c0828aa506ee 0x1a3a164c2711382 0x133432484b915ae 0x1fe64fa875f07f2))) (q (q (w 0x215e1bc896b15a5 0x1fe426c84eb0592 0x19c1bb806504e2 0xb26082817f154a) (w 0xb141638b4f1439 0x16741fc89d090bb 0x217416587c70fbe 0x2a941bb806509f2)) (q (w 0x89c1388067020a 0x12e456c44f98592 0x1eb434b485d8b3a 0x8ac5a584b915b2) (w 0xce40c5854b099a 0xa0422e829708c2 0x6ec0ef8005006a 0x5fc16282c704b6)))) (q (q (q (w 0x21745bf41df844e 0x1fac0ef485d899a 0x9c43fc82c909f2 0x5fc082837700ca) (w 0x1eda032c067154a 0x1ee446389230dda 0x13ac1bc896b0bda 0x17643cb41df8a56)) (q (w 0x1e643c68793165a 0xb26275885684e3 0x1921bbc1af1619 0x14e44c044f984a6) (w 0x194c32a86570c86 0xfe45a582308bdb 0x9443d885ed00ee 0x27f40dd837709f2))) (q (q (w 0x19416e8067035e 0xe5c280848880cb 0x1b6416289f3086a 0xb8457a85191552) (w 0x16c412b89cc89f3 0x5fc26c84f90a03 0x17b6082806500ce 0x19c55288b3115d)) (q (w 0x23745d746ed81aa 0x1fe616282c704de 0x1fe416586d70799 0x89c2f682570dda) (w 0x19c26c84f9154a 0x2c721e6c10500ca 0x17b6170880f049a 0x229c126826f1721))))) (q (q (q (q (w 0xf342f685b10a52 0x194033817f044e 0x28942d88b7a879b 0x3dc52c89ed0a53) (w 0x203c4e0899701f2 0x24e440f46d785c2 0xb1c27b827714b2 0xb84407847d058a)) (q (w 0x22245128b7a8ff3 0xde44af80f901ee 0x1fe436b85b10ade 0x89c170880f09b2) (w 0x296429482c28adf 0xafc29545298e92 0x265c07c80f70a52 0x2a942b780d51382))) (q (q (w 0x19426c83cd02fe 0x269c52c42bf80ce 0x135a294c2c51382 0x14a416582d7086e) (w 0x19c032856f057e 0xafe1e6817f154a 0x13642d881df04f5 0x16c4164827a886f)) (q (w 0x15bc15f843709b2 0x19c552817f020a 0x250215fc3cd00ca 0x1b842938353073a) (w 0x135e17088a704de 0x291c51e87ad0ee9 0x14a61378b37145e 0x1ec432a89d10f59)))) (q (q (q (w 0x6d452c456f8cb2 0x1fac26b88a70a52 0x16c41c1452989ae 0xf3415f82270a52) (w 0xafe032806702fe 0xf3616e81af14c5 0x9ea294c2511381 0x1364294895f0b62)) (q (w 0x9ee0d781d114ca 0x15ba36bc8970d39 0x3540b8807704a2 0x2a9413d89290116) (w 0x19415f825305ba 0x22e082817f00ce 0x140213dc4d912bd 0x117215fc10502fe))) (q (q (w 0xafc1bc82570dda 0x41426c84f913ea 0x19c045846100ca 0xeec02785fe857f) (w 0x5bc22e835d07ae 0x21406a80d701b2 0x11840bf8b6915de 0x4144fa847308de)) (q (w 0x11d43c186cf0e7e 0x1e9452e8a2e89f3 0xf7c3d4824d0126 0x234c57c8257078e) (w 0x1e1427c85b11372 0x89c15f85ed13ea 0x194033817f020a 0xafe045847508c2)))))))) (q (q (q (q (q (q (q (w 0x240a280caad13ed 0x344f6858d09ee 0x16a44f9880f148e 0x4ec0b046ed85c2) (w 0x88c21c843d031e 0xc8c2c888bb0496 0x3dc4d286ed0366 0x16a42d885011212)) (q (w 0x2ed2280c2e108c2 0x2bc450f88ef087a 0xb145308a590616 0xb8440785a90a02) (w 0x1e5a21ec461044e 0x19c082843d16d6 0x2a94045847500ca 0x12ac2db443d857e))) (q (q (w 0x1d743aa875f0a72 0x231c21789028a03 0x15dc2d8850106f2 0x1172280c2e10b52) (w 0x27d421b86ed86f2 0x5fc082843d0a02 0x22c230806500ce 0x15ea21bc2bf154a)) (q (w 0x14c411484f307de 0x2043c984d10a72 0x1e5c3c180d502e2 0x13443c9443d879e) (w 0xdec434825b0aca 0x10f422d845d07f6 0x27d43ce879909f2 0x89c15f843709ae)))) (q (q (q (w 0x194033817f020a 0x11d4239846f08c2 0x94c15fcaa50116 0xfa413d8752886f) (w 0x74436d89f50f2e 0x27bc3c9427b88c2 0xb1c1ae81bb0a03 0x1e6427c843d08ba)) (q (w 0x9ec49489f50f3a 0x11d415f82dd086e 0x22c230846f08e6 0x5fc082806700ca) (w 0x1c5244065954a 0x572033c00d0372 0x18b45d3408b8316 0xd244f984350912))) (q (q (w 0x9ee17085191552 0x195215fc3cd0bd9 0xd2638d878f1502 0xfe43218b450c75) (w 0x6341a487bb079b 0x2cda1a4c87b1176 0x1a6a21ac87d065a 0x1e3c21a8995102e)) (q (w 0xcb453444378e36 0x225c34c443d90fa 0x66c4f644f9887a 0x40400385ed8022) (w 0x21f4196800d0372 0x3b42d688ac8c5b 0x162c56882c509ea 0x13d616c894704e6))))) (q (q (q (q (w 0x14844f6856b0b4d 0xcac5b2452183a2 0x13d419747498cbe 0x22ec11087490c5a) (w 0x13d6290880f02ea 0x16b431c89590cdd 0x22642d6866e8a43 0x16b45bd47a580ca)) (q (w 0x2e823f5c87b0f77 0x1e943f58b7b1132 0x1fae56489a28f4b 0xe0a3d2c5ad0f49) (w 0x1e9412982510b5a 0x18e412887488f4b 0x1d260ba83390442 0x2d0c327887d14f5))) (q (q (w 0x2d344d147f98302 0xc4443e843d102f 0x215e0ba83390442 0x2b44434c20312f9) (w 0x22be19786990d0e 0xb0c3298acd0c85 0x22bc42b81d104a2 0xce418882210e92)) (q (w 0x1e940ba817b0302 0xfe4327474980ca 0x215e3e689c08f4b 0x22be38d8abd0d35) (w 0x2e22459c7cd1615 0x2af431d48c593d6 0x1a1c095871091a7 0x27cc53f847c91b3)))) (q (q (q (w 0x9ee36c851904f6 0x1664282897d09f9 0x80c13d867d0af2 0x19cc332867b0cee) (w 0x1b6626c82270cd2 0x11f415281111175 0x146455489f30dc2 0x268c4348a6888fb)) (q (w 0x21f443d832d13fa 0x1a64540868690d3 0x18ee26684b90c76 0x21a45a1886904ae) (w 0xddc03286d904ae 0x235432f46d98e92 0x196c5cf818b11ab 0x19dc1fc8b450c72))) (q (q (w 0x21ea46ec6650cf2 0x16ca316c80f0c5a 0x3b42b4861f11c2 0x7642d382c509ee) (w 0x2b4415282970376 0x10dc1e6824b065e 0x2374316834909f2 0x1d241bb80650db2)) (q (w 0x1a1c1888b4c83b3 0x5d40bd83390d32 0x1b6446e862d03b2 0x766032874906ee) (w 0x19446e88690c75 0x10ec06a88b28693 0xa5c0dd82c51472 0xce4125832f15a2)))))) (q (q (q (q (q (w 0x23744348349031a 0x1d241bb80650db2 0xc4426488368693 0x5ec19c869f0d3a) (w 0x764434834902ea 0xddc03286d911ba 0x3b443a41d98e92 0xd26130857c81db)) (q (w 0x18e21e6c51913e5 0x19bc4ac843784ae 0x40451c443b8cca 0x11144ac8aaf0c9e) (w 0x2e843fc89a30956 0x111643e887b065a 0x3d451c857308b5 0x119c4dd877089f3))) (q (q (w 0x1d544ac870e8ad3 0x2d0c27c85690c92 0x94c21d8257088a 0x11841e680650b5a) (w 0x3d4505443b83b2 0x60403b8ad4888b 0x19dc1018437886e 0x245a27cc0650cca)) (q (w 0x241422d8043081a 0x2312206c0f51212 0x10342b4c7d908ce 0x13e412b88691686) (w 0x10ec1bb84d90b66 0xf360ec8461079a 0x196c09487cf1579 0x22244e0440d96ca)))) (q (q (q (w 0x89c5a889fd09ee 0x22ec1108ab48877 0xa6408e44f9831a 0x34a140c2810086) (w 0x28e422d811b0862 0x20745d140d381ea 0x18b42d689cb15fa 0x76423086db11ba)) (q (w 0x10c603284f5079a 0x13ac21888431005 0x764230856713e6 0x22ec125832e8863) (w 0x18b44a38431031a 0x76423086db11ba 0x27ca218c065079a 0xf340ec84610876))) (q (q (w 0x237431684f90862 0x118403286db0b52 0x245a218c3cd03b2 0x11141ba81890086) (w 0xb1c22e840f03a2 0x207c07a890908b6 0x11843e384671082 0x10ee12888dc83a3)) (q (w 0x7641e6843103a2 0x205c534444580ca 0x21f443d831104a2 0x2d1438744f5973e) (w 0x1f64233875d0d1e 0x63427a84f981a6 0x118403281d1088a 0x74621883cd03b2))))) (q (q (q (q (w 0x116c1ba80bf0501 0x3d451c890908ba 0x1f1c4208467103e 0x21a2140c37708c2) (w 0x10ec0c684f906ee 0xf3421881d10502 0x74603281d908c2 0x76640788b913f9)) (q (w 0xb1c01a80bf12c5 0x3d451c845d08b6 0xdd65a185688503 0x62c5cf825111a9) (w 0x229c50e89fc86ef 0x9444538825079b 0x19429086648863 0x19e21bbc06506ee))) (q (q (w 0x19ec2688aab086e 0x19d4101840d06ee 0x74403286650cee 0x10f419687ea86ef) (w 0x103612d887b0622 0x195421bc5390e81 0x9cc206443b8ca6 0x194a21ec227114e)) (q (w 0x2b8a222c6431592 0x35412d84450302 0xc440f482c70586 0x229a21ec43d10f6) (w 0x89c43e8251081a 0x29a421b8774881b 0x9cc57b8101166e 0x10f2222c227114e)))) (q (q (q (w 0x10361bb81d1081a 0x4044d18abd0d29 0x229c139824d04b6 0x10f60e8840d044e) (w 0x22bc1fc88d30c85 0x89c453825b087a 0x10ea21ec1d1081a 0x27cc2a5817100ee)) (q (w 0xb0c06a811104b6 0x7cc0f487b1058e 0x6b4197833904a6 0x2d0c21e81ad835e) (w 0x1036206837703a2 0x95c19c82210889 0x7442068251031a 0x293c4c3440d86ee))) (q (q (w 0x260a21ec7950f1e 0x1e2c3c384458af2 0x246443444f58f12 0xb1a27cc40d06ee) (w 0xce408882590c8a 0x6cc14b88cb0b4e 0x6b445383cd0536 0x10341bb81d1044e)) (q (w 0xdd20d6c4f91686 0x6b431d84610502 0xddc0e882271686 0x10c20d6c4f9081a) (w 0xddc20681ad031a 0x14820d6c1d1044e 0xb5c32f86650496 0x1940d682df05ba))))))) (q (q (q (q (q (q (w 0xb5c126865e83a3 0x6b403282df05ba 0x2a4c1a488ec84b3 0xa062bc88370b72) (w 0xd260d288ed153d 0xc543ed85390501 0x166c28385130692 0x19e443b846d08e2)) (q (w 0x74433d857904b2 0x199c32e86710596 0x197c10b82e10cfa 0xb7c33282dd05ae) (w 0x1d2a0d6c065035a 0xfa43a641d187d2 0xa061288b3284b3 0x27621a4cafb0ed5))) (q (q (w 0xb8419283390316 0x19cc26c827b0cf2 0x6b411385af0cd2 0x24dc2db437580ca) (w 0xdd432d84b9099a 0x136413d86790a72 0x6b411386770b5e 0xb8403286730cd2)) (q (w 0xafc49484d684f7 0x19f413d85af057f 0x9ee0d68065044e 0x298432c80d515c5) (w 0x209c126847d04ae 0x1db21bac2df0b5e 0x1dec3ca869b1426 0x15dc47187370d8e)))) (q (q (q (w 0xd2426684610b52 0xb7c50385b11396 0x6344784349835a 0x226c5bf87c710a6) (w 0xdd41a487970f26 0x6b413d82df0b5e 0xdd62d781ac8693 0xafe0d68227057d)) (q (w 0x1a7c50985b10ee1 0x1cfc36787830f32 0x6b444d8375057e 0x9ee1a4827b05be) (w 0x2d9433e83251175 0x24a459942bf82ea 0x203c45d83210646 0x1a7a1a4c2df140e))) (q (q (w 0xafc16f83491136 0x19413d817502f6 0x295c32f427b835a 0x48c0fc824d04a6) (w 0xfe40b7822d0cf2 0xce40c5863900ee 0xafe03281ad064a 0x2d9c33c88e30ced)) (q (w 0x19ec2bc88370622 0xafc32d84b90b5e 0xafe13d8065035a 0x35422e837913b9) (w 0x21dc560817108c2 0x1dc2d7867b0af2 0xb2c13d85950c72 0x92c03281ad057e))))) (q (q (q (q (w 0xafc16b82dd0cbe 0x93433c434980ca 0x15e443b859b0f3e 0x6b41a485af0cf6) (w 0xb7432f82cb04f6 0xafe03282bf05ae 0xd2616b82dd16c1 0x18e41a48a050359)) (q (w 0xafc0ba818116ca 0x634438406580ca 0xde40dd86bc857f 0x34c22e82c7031a) (w 0x118423386b501ea 0x272c13d85af099a 0x19416f889b0b62 0x10ec32840d3835a))) (q (q (w 0xb1c01a88928693 0x119c35a80f508ba 0x16c44e584cd08c2 0x19416f889b044e) (w 0x9ec0698375035a 0x9ee34a8b3281a7 0x13342b783f91705 0xdd4233881e86eb)) (q (w 0x226c5a143758b2a 0x6b403280d305be 0xc84191828086ef 0x23ec140c6950672) (w 0x34c0ba837702f6 0x1960d6806505be 0x2c02069c89b0501 0x1db20d6c345076a)))) (q (q (q (w 0xf844e0428190a6 0xf364fd875c86ef 0x1c3a1bbc4f706ed 0x26c2206c66508d2) (w 0x11a43474431912e 0x1f84305447d8cb6 0x127a27cc6050c5e 0x64c54243c5878a)) (q (w 0x14861288b86893f 0x1b122b3c775133d 0x6bc532434f869e 0x15ce0ca85e48ad3) (w 0x21b226fc4df11cd 0x63406945e5832e 0x182e17086e081a7 0x1e2230fc80f13c9))) (q (q (w 0x15ba21ec797087a 0x14e4329456f87f2 0x22c2316c3f90aa6 0x16c43aa463b8a0a) (w 0x28bc43086b68c8b 0x13e2327c65f147a 0x5e434e446b88d6 0x28ba0bcc6570ede)) (q (w 0x28ba27cc32b065a 0x2672334c3230642 0x28ba34ac3230642 0x1af612586b58656) (w 0x2bdc003800d0bd9 0x165419089290372 0x17b611082e1101e 0x182e0d781f30c15)))))) (q (q (q (q (q (w 0x112c1fe83630ed1 0x1f6c26d89be8d8b 0x1b6629c8a8d0fba 0x1c006801108d5) (w 0x904028446b8d6e 0x19e23a4c0650dc3 0x27042b7875f173a 0x1d56122817513ea)) (q (w 0x5d43aa887b06e9 0x1f1c0328051048a 0x1d560328051048a 0x27d4165856f0fbd) (w 0x1e7c0c5885c8f3f 0xb7c4fa82cb02ea 0x2dfc0c5856e8f3f 0x27d43cf8797099a))) (q (q (w 0x29140ba875505be 0x194028874909b2 0x1c3e233870e8adf 0x13d2172c00105c9) (w 0x15e436b47558636 0x13d44fa898f0f5a 0x1b5c0c683748daf 0x2e745c746d782ea)) (q (w 0xcac19689f50cbe 0x5d436b8189155e 0x2dfc2de46d78622 0x1e5c3c9853909f2) (w 0x1ba227cc3110dae 0x14427c81d515a2 0x15bc199874900ca 0x13e612380508667)))) (q (q (q (w 0x193a199c0650666 0x8f412082cb05ae 0x55c16b83388adf 0x90452284e31486) (w 0xdd43e34157847a 0xdd612281571686 0x28bc51e87ad0acd 0x15bc19c832b166e)) (q (w 0x8f4120837513ea 0x119c3d6456f82ae 0x10d45178a3d0ace 0x15bc47c8ab710fa) (w 0xdd4120823d02ae 0x13e4199806500a2 0x914218433380ca 0x27d43dd437580a2))) (q (q (w 0x37442b44318666 0x8f412086b70cbe 0x3760ba89f5048a 0x1c6c33c888d0ed9) (w 0x1d6a21ac5070876 0x15dc2cc843510ae 0x3f42d680cb0552 0xb0c16281d301aa)) (q (w 0x5d421880dd04e6 0x16bc0288245066e 0x1f1c4fa80650666 0x3760328051048a) (w 0x90435b846706e9 0x1a6a1bac051047a 0x10ea21ac71b02a2 0x238c3c3456f87f2))))) (q (q (q (q (w 0x272c2bb84350ade 0xb1408685ad0552 0xcdc0ba837504e6 0xccc2d78051048a) (w 0x43606e818900ca 0x28bc5bf81510d3d 0x3740c4810d0e3e 0x8f4120833702ea)) (q (w 0x19419985af00a2 0x7542b882c281bb 0xcdc12080dd148a 0xcd4032833300a2) (w 0x1ec40c5869681bb 0x16b43b6410d912e 0x5d408641519132 0xcd6283862c821b))) (q (q (w 0xce4122832b0ace 0x11ac10b81a486eb 0x1cbc3ba84cd1526 0x161428985110d7e) (w 0xb74560859f0fc2 0x2c441ba82cb05ae 0x16b43b8421793ea 0x14421882171132)) (q (w 0x27d406e833300ca 0x5464fa833302a2 0xdd416587e11459 0x94435e421793ea) (w 0x85c1fc865916ba 0x374032805116ca 0x91432a421782a2 0x54410b8679030a)))) (q (q (w 0x1ad20a8c06500a2 0x85e19c8241047a 0x106445683531651 0x3b44d685750b5a) (w 0xce415282730546 0xa8e16f82450482 0x2cdc5178375065d 0xce4120823d0546)) (w 0x55c31a815105be 0x1942d7805101ba 0xdd8666 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(16,10847144907794660253719),(22,101167351849095),(23,127008760782983),(27,64987400504012844940984455),(30,65289410570967669760229511),(40,1425454),(45,13892935819),(48,113810930253963),(50,1499183),(51,1026919682631073959),(69,8117414155484147122321),(86,8154433759264942268552),(87,8117414157133615882380),(104,9596829718),(105,842274295656882204),(110,136355549724855),(117,118477903405421912725274630),(118,828762948898070675),(127,117659959230615),(128,1026919683100868776),(134,1080990365211476056),(137,65590129361330985631858828),(147,15089733908563463725062),(162,68916815309192502525001883),(171,9150666051476381884576),(175,50029725360142),(178,544992186337779753),(187,30238516133913),(188,8929206002165761327151),(200,80273610948643),(205,873790146729820294),(206,873792345753075846),(207,873796743799586950),(208,124804368777350),(210,14905419600110310195234),(211,873791246241448070),(212,873793445264703622),(213,873797843311214726),(214,66196326490279354777616518),(220,107214464712872),(223,2089335797133173826439968242941962),(229,10847144907794660253702),(231,1121523315976298665),(232,126457662546022),(236,616567288431679147526644490420),(237,8523413684433464967302),(238,1035927981531660455),(239,5030636817228700979763500968902807),(240,8486322025257252274310),(260,10994520702001000833034),(261,10994736874783114616842),(264,102266259734699),(265,95669055742090),(266,837765749099577482),(267,9150413819109379907704),(271,125356406562984),(300,13825351786),(302,32439284441130),(308,11289668611578937106450),(309,11289920813158069854226),(310,282270278373146871828672757766),(312,74962330121229051144552568),(317,810742502202245148),(318,837769598330101906),(319,1089971177462849682),(320,8855418998929398382652),(321,1089973376620322962),(349,8043618164836046995478),(351,101166680842385),(356,74962256293718162583183510),(364,1094492919233421465),(370,1338782651207984607975840436797446),(378,1116994424628682904),(408,262466865186225991416331452422),(410,79172958298215),(420,1080990364070780944),(422,14794739153262386675778),(423,1035948325181448397),(428,1117012018358452376),(437,12027664488512367419398),(438,12027736546106405347334),(439,14462706768234112671750),(443,8855486621098563469454),(448,8523413693231168536710),(449,1080983767000743968),(450,8486466158039662133442),(460,8597218683924583137414),(464,1049431081818857606),(468,58829979664395),(469,12175256455500821782538),(470,262473514573395310948597170186),(471,12175328519691929477130),(475,119860459298954),(482,14832722075),(483,9150670554529273569480),(485,132506722271453),(486,117657945587801),(488,269414857353121901619433675255980469988178276110688328),(492,544759813907237043329574289551),(510,517963990832963606),(516,12470404365078758055954),(517,12470512451469814947858),(518,963872585039945786),(523,1089990970954121427),(525,1089988771796639890),(526,1089990970819895442),(530,2434171435411844410366175868420162),(539,66528037658727),(541,1080943083527135248),(542,9150675063626592550962),(546,544998784414605372),(571,2434136767347830231678982132613144),(572,9187505488733838868674),(574,963856092365529116),(577,63228495716405),(578,9187505488733100589209),(581,136354006220952),(582,100067638911030),(590,1040451924875927691),(591,1819518574713471015),(605,66196547657538609962229900),(608,14832844956),(609,819750799357165583),(617,194620672491619),(618,123314639940282220779266093),(619,616567288431679148076333121704),(620,1982691),(623,277331515939597768003812868140),(627,1974501),(628,16711983320),(634,8929305122037950103612),(636,1974318),(640,9150125555744053444646),(647,47832447057934),(650,13282160193960348811304),(651,108807751488354105707266086),(653,16174907497),(654,1089990971155439762),(655,1040450275608486035),(656,12080783472),(657,9187564041576107311298),(659,1080992019110232232),(660,16107815081),(661,9150666051479267508390),(662,136354006221005),(667,1040449725315375251),(675,287235942948317587565823197250),(676,119861197529289),(677,1116994972639232050),(678,62129588420682),(682,8486484121854260568154),(691,126455918223462),(692,136905439895721),(694,50583642456123),(697,247605539200129040543652315146),(701,247614002861602096447494873094),(702,67128468243458542767206983551720685602),(704,98531217830747915955060808),(707,16175136971),(708,113812742193227),(711,136355885498580),(712,134706416484532),(713,136355885252788),(715,109408387129442),(722,1035927973813149710),(733,7785373756),(735,14351864145614343323654),(736,120410415939723),(737,14499438098204019736582),(738,14647012050793696149510),(739,14315123789751604543522),(740,14942159955973048975366),(741,15089733908562725388294),(742,15089887040847405711394),(745,1837523629790322754),(746,247605237042488134778759692312),(747,14647165183078376472610),(748,517976086736068650),(749,3187015),(750,8929260079443331440723),(753,3350823),(754,247607957310063223079140941863),(757,3186995),(758,136901882765495),(761,113812742463633),(764,247606446115881701997610811420),(765,3350845),(766,80273610948709),(767,2028448957264014187361744988487686),(768,14647165200672710262850),(769,14942313105852063088706),(770,1035908187906162790),(771,1089951383434608754),(772,15052993570294320398402),(773,136905439502505),(776,3187019),(779,3187027),(782,963849490866233359),(783,75264561576132708304052391),(784,14942159963120948363279),(787,20106926473090276269509791982956380226),(791,1116972981198831736),(792,8855486620551492485288),(793,80273610948714),(794,1884387),(795,3357699279667998572614),(797,15637291115),(798,56631426097222),(799,1121523315976560841),(802,117660294266966),(815,810742502202212376),(820,1116996623987441784),(832,9187568539678377894089),(833,113812741292054),(837,481935743771099215),(842,1089975026223218802),(848,12215181455),(849,517963990832963654),(851,819735405792378934),(853,837749804301860922),(854,2454431560583041301546289728946210),(855,8891812585319558627398),(857,927821796849270862),(859,963869287847886934),(861,981864992377716826),(864,136354072559709),(866,69521277926219656408457238),(868,409875398537773085),(870,119860660633798),(872,16175136972),(874,6789226010846232436778),(876,2454453846526911654744943174713378),(877,136904701575337),(879,1121529363692978356),(880,1384494),(881,1121523863249158325),(882,299616854756740847033538379810),(883,15053052125886106107970),(886,1040450275608486038),(903,963872582959571002),(917,131953610326070),(918,113261912399926),(920,123615875086320927827410954),(924,13892698187),(928,66528037666919),(938,73148867559734887248781341),(940,1026924630164873355),(973,59379802398749),(974,1117019161626460249),(976,1117024659184681049),(977,50031738748950),(978,15369109617),(979,113813010899089),(980,118761685901447),(981,8412692696941886718105),(982,544999334170386520),(983,13893189647),(984,131956831551590),(985,594245071879327059109264850984),(986,968389932254576791),(987,127008023109834),(988,74962256293719262832951494),(990,113813078196363),(991,68916594069877852527411339),(992,113813010735243),(993,56628540203050),(994,136349106503793),(995,136355549151352),(996,113812742398087),(997,13892698183),(998,932293507216048150),(1000,50031738748942),(1001,58827831894030),(1002,7637848342013284106256),(1003,113813212414091),(1006,66528037666857),(1008,544997684231733304),(1009,30238717452302),(1010,3691192334),(1011,131955221250102),(1012,136904768675993),(1014,707150362641645626),(1015,963870386218524806),(1016,1040432131183337622),(1017,1117010367546597430),(1018,1121530462063755417),(1019,297135834677144667480610062360),(1020,774711505153294369),(1021,14315123807345938333762),(1022,14430003350),(1023,127008023109774),(1024,4243215053349246623782),(1026,15503745190),(1027,1035945575462789254),(1028,544997684231585830),(1029,783706608773414958),(1030,1035930179346415643),(1031,16711983288),(1032,299615645683329272013247643682),(1033,127007485706375),(1034,481918149437284378),(1036,118211392684167),(1037,113812742463623),(1038,119856432029786),(1040,58829979639837),(1041,113809588076679),(1044,2170465435547780508135207559380998),(1045,128101225758776),(1046,66528238559257),(1047,481917598876090382),(1048,15089733922307694616582),(1049,66528171671602),(1050,8117553796212875042955),(1051,66528171753532),(1052,463924642386993199),(1053,7785512989),(1054,131955220938830),(1055,16107814929),(1057,117657408774230),(1058,118211393175753),(1059,68916704763853643288092819),(1060,517946946456313882),(1061,517972787932512298),(1062,133057014022161),(1063,282280555275775397087943393298),(1064,50581561876533),(1065,62129588371516),(1066,1040449725315760270),(1068,8412710712439907877058),(1069,14942272563556993163270),(1071,616567288431679170618536394952),(1073,986402131606552718),(1074,75264635363109006095352008),(1075,136903694680233),(1077,837769598262837394),(1079,75264634746043277766869014),(1080,12349448352),(1081,47830903504921),(1083,66528171720760),(1084,6107578442),(1085,103366442328217),(1086,12147990681),(1087,66528171802706),(1088,32437740740630),(1089,1040449725517127830),(1090,6107512858),(1091,96218677321870),(1093,13892804747),(1094,409860003361636369),(1095,43432856961041),(1096,15052993570294521757762),(1098,1035947225669820618),(1099,5905842205),(1100,6107627552),(1101,102816686514329),(1102,55616491349509745386070151),(1103,48384350666807),(1104,1121530459982798956),(1105,118761685926023),(1106,13893189767),(1108,47832447057946),(1109,932356186829086859),(1112,7584178280),(1114,1040455772629491847),(1115,1121530463808970968),(1117,136901815623840),(1118,891353100192596835057327996998),(1119,896312544523829383),(1120,47832514355250),(1121,1026942225639629000),(1123,1040450275608510671),(1124,136905372827879),(1126,95669055742095),(1127,1044962122311000233),(1128,544998784414605404),(1131,1121528813870416093),(1132,981886983817609243),(1133,12175256455500821782571),(1135,12617777209),(1137,63779258589276),(1138,851280396406726710),(1140,127007486197961),(1141,544998784414572632),(1142,279807395206457740615961870370),(1143,8855265913380808163472),(1145,2068998919981883390543564107759622),(1146,118761685434451),(1147,6107578397),(1150,108807788399861599707005000),(1151,70427898814747242860322966),(1152,481935743771074619),(1153,8929206035155875692742),(1155,69823878752919380542677186),(1158,102158511920029105136517204),(1160,1103514961828012178),(1161,10403110944),(1162,118207567044679),(1165,1040450275608019079),(1166,1089975025887764626),(1167,7969961822627082592394),(1168,463919145969926223),(1170,118761684885527),(1171,134704335314994),(1173,8412710713539151020189),(1174,842273746773524627),(1175,66499000730108219589451930),(1176,8560329705972183711912),(1178,1121523315238314134),(1180,968382784086392978),(1181,63778855551021),(1182,14563377184),(1183,1040432681274695830),(1185,136904768684185),(1186,128100017422374),(1188,1040451924875927757),(1189,10402136086),(1190,7158124910807975280774),(1192,30238717460505),(1193,6107627545),(1194,1044962122311327951),(1195,4243165518152600313889),(1197,124801751007274),(1198,116004651491402),(1199,1040455773166624934),(1200,69823804979453883109982342),(1203,78621188775968),(1204,517946396499173414),(1206,1121515068766748853),(1207,977399330801049742),(1208,1044962121573064870),(1209,977399330532155534),(1210,128107534688406),(1211,57181517455398),(1212,132505044328590),(1213,1121528813870399654),(1215,517973337956999210),(1217,63779258589244),(1218,1035947225669755014),(1219,522480785875066930),(1220,113259361722383),(1221,43433863675926),(1222,56628540203022),(1224,48384350765111),(1225,927843788289327131),(1228,163425616307353245215308726278),(1229,133052651946000),(1230,1089970077414260850),(1232,8412589094907325833362),(1233,837768498281513018),(1234,1080977170065604742),(1236,102264245706810),(1237,56826413423925238221193362),(1239,127008760971335),(1240,131951865495580),(1241,131956025802831),(1242,131956026753114),(1246,224308023312483),(1248,16107815056),(1249,16106995729),(1250,968374537145409671),(1251,119856431841359),(1252,119860593033306),(1253,14631010397),(1254,9150566958538603757600),(1255,1089984367642452046),(1257,7600878270131204579382),(1258,56826413423925238221193367),(1259,8486321992267675230262),(1261,102816686710944),(1263,8412557566959477219471),(1264,102816551747638),(1265,1044962120163614886),(1268,544965794837422121),(1270,136901480038566),(1271,517972787932479526),(1273,136904768684215),(1274,136353804386393),(1276,1103483076057931942),(1278,8929061902373466046630),(1279,65289927187896921448718471),(1280,981898531710288010),(1281,16107307114),(1283,136901748301977),(1284,896308694488260742),(1286,132503366434870),(1287,65288783476248604570755208),(1288,927841582420713487),(1290,616555801939071663091001532552),(1291,1582191371073917348503010435743750),(1292,517972787999858726),(1293,113260167823388),(1296,75264635363083714307678375),(1297,569518312424582741825109966982),(1299,75264635363083714307678358),(1301,125356406595726),(1303,1116991675178483832),(1304,101717107925112),(1305,481935193411280922),(1306,1089988765688963158),(1307,481939042305957930),(1308,968375087236792473),(1309,522480785270988887),(1310,9150675030637351862389),(1311,1089984369185931377),(1312,1090003065044598898),(1313,124806650757288),(1314,74962256293718160435437736),(1315,8412557571359201657000),(1317,8412526040113757872262),(1318,134706416476340),(1319,1090003059340124272),(1320,1117012564825276509),(1321,1116992770998689846),(1322,544999334170386488),(1324,1026923531660058769),(1325,8006783227888810475654),(1327,968375087236792467),(1328,69823878640316744065187990),(1331,517946396499173398),(1332,98967590600810),(1333,1026919682631098536),(1334,927840490828922958),(1335,119857236893723),(1336,1040449725314367510),(1337,75264524642109965081100456),(1338,117659959230487),(1339,837769589873303595),(1340,8486186851289478258711),(1342,1035926881885814886),(1344,58827831894033),(1345,47832514355238),(1348,12617973793),(1349,136355885498585),(1350,508965588342104111),(1351,25840670949393),(1353,1824012830908153922),(1354,1837523629790265410),(1355,222109000056931),(1356,66528238829641),(1357,1117024664487215270),(1358,123617129618052973334986786),(1360,127007485730951),(1361,117659489149014),(1363,14351864159359312551942),(1364,1121530463808970936),(1365,62129588420650),(1368,117660227911766),(1369,7896039728446342111318),(1372,136905506881717),(1373,14351864157160289263626),(1374,3959832605),(1375,833261049356697748),(1377,136901815607456),(1378,58827831894054),(1379,2029367053930761338907),(1380,481918149437308975),(1381,247607957310063222529385119778),(1383,517972787932577842),(1384,103916131229862),(1387,963872585375948886),(1389,32040223946947669726396443),(1390,932341341543014539),(1391,16106995791),(1394,932341341542989959),(1395,10805796886),(1396,9187527987483609186358),(1397,50029926785046),(1398,122407096840666035289022479),(1403,6789212565475876470904),(1407,256735418484187150),(1410,119856431865872),(1411,50033080877071),(1412,1080983767806246939),(1415,274752016016957454),(1416,8121000024),(1417,1121528813870317752),(1418,981902378725490711),(1419,16617195854582279560451134473835200518),(1420,15571148995),(1421,6107537434),(1423,16107307087),(1424,4381530368342877992106098368331910),(1425,119859250946183),(1426,837769592356388891),(1427,963870385950048399),(1429,50033618018336),(1431,131953878229050),(1432,131955220652110),(1434,131955221282874),(1435,1080962878159519856),(1436,14630600797),(1437,156546505898354161178027518096747805097990),(1438,102265050841121),(1439,4243233079294842822703),(1440,32437740740622),(1441,10470162465),(1444,6107578427),(1446,6789226036684822896687),(1448,131953543463056),(1450,927843781712404495),(1451,3959660566),(1452,7895855029178331422735),(1455,981883686357368922),(1457,98967322034209),(1458,10470228001),(1464,1117012566838542363),(1466,9150512885655724064800),(1467,810742502202146832),(1468,837748699420811279),(1472,927827291051507744),(1476,7895855029176183816218),(1478,10201727009),(1481,131955220684904),(1483,1080949682677350433),(1484,1080977166441234492),(1487,101166680875153),(1488,981888633891168346),(1490,8043708259920418963478),(1493,8043708259918338588694),(1497,990887036314665108)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3740a8c06509f1 0xa8e032805081bb 0x9627780250af5 0x159c5348437166d) (w 0x2b9c19c432f8482 0x3541198321061e 0xcbc13782c50586 0x5f44894333847a)) (q (w 0x19a432c82c5061e 0x1e141208245148e 0x134429c853103f2 0x1e5c3c6867d0f26) (w 0xa8c11e83330f32 0xcbe11e832e82fb 0x28c4151817d05ae 0x5f62d782a302fa))) (q (q (w 0x1dd4199c5071431 0x29a44ce8b37148e 0xa8c11e81cd145e 0x3d416381bb04de) (w 0x5f416f8a3904f2 0x1e74086417d81ba 0x1d5434b410d866a 0x43421e42df8e2e)) (q (w 0x1066122825b06eb 0x13bc1c6860f06d5 0x27bc44780751062 0x1e2432a871b09a2) (w 0x5c43ca87370f1e 0x65c086843182da 0xb0c06a83750376 0x11040ba8419058a)))) (q (q (q (w 0x5f406e82a3048a 0x2cc42e08632821b 0xdd63a083ed0a72 0xdd43638b970861) (w 0x8dc21d85b301aa 0x27141628a5f0376 0xa5c1958ad109ea 0xcbc08683390622)) (q (w 0x5f415182450882 0x12441d5410d81ba 0x142c2eb85b30c26 0x14bc1f981ff040e) (w 0xfb41428aab0aa6 0x28bc32c84d10a72 0x1e5c3c6871f0f26 0x4343cc86cf0f06))) (q (q (w 0xa8c1208245047a 0xdd421d410d82fa 0x3b443e82df087a 0x28e412d8245065e) (w 0xb1c2d9823703a6 0x374151810d01ea 0x21f42a540ed82fa 0x28e412d80ed145e)) (q (w 0xa8c120823d021a 0xa8a076c17d01ba 0x3b407ac2d7065e 0x4345188270821b) (w 0x1f12076c0ed02fa 0x272c429410d8496 0xa5e06a888c84e3 0x10ec162876b0cee))))) (q (q (q (q (w 0x91413985ad05b2 0x14421b8719065e 0x3b40be80dd00ca 0x1b6418c86d485bf) (w 0xa5c33a43758406 0xb6432882c50ed2 0x159c12282730b5a 0x1afc2ab837500a2)) (q (w 0x37416f87170f0e 0x14216fc0ed02fa 0xa5c33c4375969a 0xb6432a82c50eda) (w 0xcbc12282730b5a 0x37416f82a30e36 0x37607a80ed02fa 0x1a7c3cd85ad14a1))) (q (q (w 0xa5e0c587c681eb 0xce410b831106e9 0x28ba10bc71f052e 0x85c16b82dd021a) (w 0x1e4c29c871f01ea 0x5f407680dd0f2e 0xb240f681de81bb 0x14aa076c95512be)) (q (w 0x75416185710482 0x4363e98a6881eb 0x37412084d91489 0xcdc0ab417d8546) (w 0x374151817d01ea 0x3d623088f481bb 0x3720abc5b102f1 0x1c3c38f40dd82a2)))) (q (q (q (w 0x5f60dd821482f3 0xf820efc3f90691 0x1ccc47641ed9446 0x61c08b42178d86) (w 0x3dc4964297818e 0xb260c3815881ef 0x170216bc0a50935 0x3d424b42d9811e)) (q (w 0x3d60b680d5099a 0xb760cb81990ac9 0x255a16fc403159d 0x134451b432f8956) (w 0xd262028b3a866f 0x115a1bac4d90a05 0x161a1f6c3470686 0x257a1e3c3c709ca))) (q (q (w 0xde428f891f0342 0x1a3455e870c87e7 0x85e29c82168833 0x10c60cd81a70a55) (w 0x13f221ac4e70a45 0x10de539851903d2 0x1daa21dc20f03c1 0x1e432542818502)) (q (w 0x11ae5d287a302e2 0x1d1409a84a501e9 0x147e09a80f489eb 0x5d425284f5138e) (w 0x436129810c89eb 0x21f419c82e916e9 0x2624126810d0656 0x2e32291c24700a2)))))) (q (q (q (q (q (w 0x148c129854b8ff2 0x130425284f5049a 0xcac56144f584ae 0x147e28f87448a47) (w 0x2b7c4d984a51201 0x147e252851f0adf 0x2b601f82ed0159 0x191c43e824b14da)) (q (w 0x5d40bf81810cd6 0x16ce48089b28ae3 0x21f412580ad14d1 0x5fc0c086770ca6) (w 0x147c0ba85710b66 0x2b627a84c1094a 0x13d638682571351 0x1c3459785af015a))) (q (q (w 0x1692056c5af015a 0xce40aa82a904e6 0x123c46b85a30b42 0x2624086832b10fa) (w 0xf2c126824700a2 0xd5c1a884c104ae 0x4360568433097e 0x11840aac4a50999)) (q (w 0x21f41288a6c86af 0x5fc323866b0496 0x15bc26083570302 0x13d2056c0ad021a) (w 0x1c3459780ad0b5e 0x12fa056c5af015a 0x8c2086c35106a6 0x95c3204357838a)))) (q (q (q (w 0x123e27488648797 0xce225fc2ef10cd 0x3bc08c44c1852a 0x80c4ad44f5818e) (w 0x15be09581768a3f 0xd5a2b8c8f70d19 0x71432045a1810a 0x11b442745a38ca2)) (q (w 0x18c03582128b67 0x18b64ae845a8baf 0x191e3a68b310a61 0xdfe1bf81d70a05) (w 0x193e09d81370d65 0x67235ac0db1315 0x71438146bd841e 0x168438146d58f12))) (q (q (w 0x10e424745a18f12 0x1b664e787528daf 0x1dba374c2a51339 0x1d06095870f8b62) (w 0x2bda3a4c2e912d9 0x80c3e1427384e6 0x1e6e1b1844c8eab 0x1d0c3a284030ae1)) (q (w 0x1eee1238a728f3f 0x1f1623784730c11 0x1f1e28c81e913c5 0xb6e16d89f90b51) (w 0x172a3e7c9750a4d 0x2a42ff47d981ae 0x78c11544218842 0x10a405085fe8fb7))))) (q (q (q (q (w 0x10a620988828143 0x2672112c2251191 0xcb419585ff84a2 0xd2c56283308fbf) (w 0x98c00086190816 0x21543c581c50572 0x126404280810ea2 0x1fbc24b844102e6)) (q (w 0x1b2c39d80650e0a 0x17fa1a5c12301aa 0x102e08780cd173e 0xd2c19584a502c5) (w 0x102c1258251133a 0x1dbc4cd86eb0cf6 0x4ec09e805f0e3a 0xc022806300b2))) (q (q (w 0xb9c4ce40458cae 0x124406981468697 0xa0c54582a8828f 0x4840a3876f027e) (w 0x9444ce82e7142a 0x1b403587df0e7a 0xd2a09fc69d02a6 0x4fc04f414785da)) (q (w 0x181c01580f1004e 0x195c33d80b5008a 0x34c14140278d3a 0x10cc2c782a9016e) (w 0x285450780650116 0x1bac4ce80cd0656 0x51c1228251013a 0x1a7439e806b00da)))) (q (q (q (w 0x102c3ef8158808b 0x195c013869d008a 0x5fc0c0817b0cf6 0x3342ff402782ea) (w 0xfc43e899c808b 0x92c0228147022e 0x6040bd86570d3a 0x19ea013c02702ea)) (q (w 0x372013c02702fe 0x80c181403f93e6 0x1b6047819e808b 0x126a045c403092d) (w 0x2334030409f8806 0xbac535413f8426 0x146458c415385e6 0x3c00980148427))) (q (q (w 0x8462d8821085d7 0x169438b898d0ddd 0xd2e201844c85e7 0x2c5a205c36109d9) (w 0x12c4257849b0752 0x18dc345836506be 0x136c2af435f874e 0x66429a436589c2)) (q (w 0xcec1af44af832a 0x12bc201863706ca 0x2140b9435f874e 0x2b5c0bd868e86cb) (w 0xb9c0bf866c8963 0x12c40ba83210672 0x12c412886b68963 0x60432444b18496))))))) (q (q (q (q (q (q (w 0x21f44d544b18962 0x169623088988b1f 0x1ada303c29d0dc5 0x2ac231bc3210646) (w 0x29d4575466d8b5e 0xce40c5818d0d1e 0x2ac425882510c6e 0x1a3e09386e68c6f)) (q (w 0x2ac442186370c89 0xf841d889068c6f 0x2fc13f464587be 0x13640f58930817f) (w 0xb9c55941eb93c6 0x92c30e898c8dc7 0x20ac0f546e78dba 0x1b9c3ad866d146a))) (q (q (w 0x2ac416586f70e4e 0x18dc17887630dc6 0x7ac31d875c8dc7 0x19b431b87271562) (w 0x1b7437b81c50eb6 0x7ac53a82b683d7 0x18dc16586f70dc6 0x12ac46841eb9546)) (q (w 0x161c35083de8c6f 0x7ac123875e8c77 0x1b8e165859a8cdb 0x1b9e12b8b590459) (w 0x1d8c41980a91711 0x1d6c4148a7304ce 0x8bc4c681bd0386 0x192435b807b050a)))) (q (q (q (w 0x93412b82530dce 0x1bdc25887250eae 0x13643b081eb0ebe 0x1d0c3ae866d0dba) (w 0xe1435089e280f7 0x1b442c3835107be 0x1d7c03d87271562 0x2bfc0b8407b83d6)) (q (w 0x1d8c258859b0c3a 0x1b7437b8257146a 0x14643b185050cda 0x2a60f5875f00f6) (w 0x1d6c3b08b3f0eb9 0x1bdc03d85050152 0x2ac42d7866d0dba 0x2a61d3853280f7))) (q (q (w 0x5bc0b880e5024d 0x1c042018a3283d7 0xeaa1c2c6f90dea 0x119430443bb8776) (w 0x7bc10f461d88c6 0xd8c225421f8672 0x19b62bc85b68c93 0x1a861f883f70ff5)) (q (w 0xf7c1f083971185 0x1ade2598836872f 0x112a36ec35f0ed9 0x1c6a373c6a3162a) (w 0x16fa37bc76d026a 0x99418147258096 0x17b62f688ba8e7b 0x169c0d7839d0a4d))))) (q (q (q (q (w 0x1ffc3b041af83b2 0x94c4ce439d81d2 0xe743c5475b849a 0x46c1cf8858873b) (w 0x7cc4f9475f822e 0x40411e82a28fbf 0xaf4407826f0fbe 0x114c1ba84d68fbf)) (q (w 0x2964477811101fa 0x9e4080823d049a 0xac160826f04ee 0x182c3ef82bd101e) (w 0x19440540fd84f2 0xc2411d406584ee 0x3f416080650613 0x1d2c16f874280cb))) (q (q (w 0x3f63a287510e9a 0x3f21baca591719 0x1364281898b07c2 0xb416080d504b6) (w 0x9e42d8803301f2 0x194078880f06ea 0xc2402840f1857a 0xaf401682c101e2)) (q (w 0x2684151402d80ca 0x3c61b1834a80cb 0x100c3b789870ed5 0x1b143a240f98ac6) (w 0xc26217841c81fb 0x16a21a5c08502dd 0x192184c51d0612 0xaf4016800f101e)))) (q (q (q (w 0x1b7a016c27704de 0x187a032c2e30a4a 0xb8c03282c714c2 0xb413782790202) (w 0x19612289c0805b 0xf820efc1df0879 0xf82137c03f130a 0xe6213bc11114b6)) (q (w 0x9dc01f885f0d02 0x37401881d5046e 0x8f40e68a4684f3 0x187a15ec2c7058a) (w 0xb14513893f0ad6 0xb1606e82e1058e 0x9ba163c2451079 0x6b4318426f8732))) (q (q (w 0x297c13b803f04f2 0xa942c688bb04de 0x754510823703b2 0xb8440780310582) (w 0x672018c24101ba 0x8ec1f0803300b6 0xcc015806c8067 0xb6c14d81af100a)) (q (w 0xc44f689fd016e 0x28aa018c0dd05c2 0x27b451082370b16 0x90411e803104e6) (w 0x203c2ca82c5058e 0xf8a018c0dd05c2 0xf82019c343068a 0xa8a01fc5a709ee)))))) (q (q (q (q (q (w 0xc3a018c1510062 0x292c19082331296 0x35416181cd03a6 0xa8c11e82bd005a) (w 0xb8440785ed02ea 0x218a016c03101ba 0x1332018c09106f6 0xcfc210405b88ce)) (q (w 0x37622086e680db 0x1f1a0cec33f0691 0x16540ef41ad8426 0xbb41738006835f) (w 0xfa41fc8086839b 0x74e0428050810f 0x87a0eac0e90f35 0x1ffa0ecc87d0312))) (q (q (w 0x24ea0efc961005e 0x91458f42138632 0xb60a882a3005a 0x3e62b180f90bb9) (w 0x54633780db0df1 0x47408d818d0085 0x8de0f988ce823b 0x9be3a281350e19)) (q (w 0xa5a139c1351465 0x1eac27a427781de 0xa5e042874e84f3 0x2062151c4ab0e89) (w 0x21f45a142bd8122 0x1bfa161cb8d0583 0xb403d42c581d2 0xb6e21986d6858f)))) (q (q (q (w 0x111c4c889d30589 0x174c26642e18892 0xdc43de884485c7 0xdd653788d88693) (w 0x1be20dcc2510371 0x1741f94399964a 0xfce3d487b707c2 0x1a12012c02509d9)) (q (w 0x272220ec2d1005a 0x10862668a1b095a 0x276a20ec41d0cb5 0x78c277442f85d2) (w 0x11ec22d443383ce 0x134438b447b881e 0x275c38044d78e32 0x2861c980a089eb))) (q (q (w 0xe821c9c7cb13dd 0x14142cb41f783ee 0x13de1e383de8743 0x1d943bf8a3b0ead) (w 0x1952292c4e109b6 0xac411456b80ee 0x174e255866c8b2f 0x21ca2eec5af09b1)) (q (w 0x23c21d45ed954e 0x75c54d443b8006 0x13f40fa852a8c17 0x187e301857c83eb) (w 0x1a1a318c5510cd9 0xa342e680d30632 0x1a4c4d885510b72 0x79c165854f0cfe))))) (q (q (q (q (w 0x1a4c2cc8511152a 0x107620e85790d12 0x15460168a9d0d09 0x154220ec4c50839) (w 0x19fc34986870632 0x131443b869e8aa3 0x15f220ec69f083a 0x295428988110512)) (q (w 0x13162a185790b36 0xa342a882f7063d 0x182430185fb098a 0x20dc33685430a82) (w 0x238c344867f0d26 0x1a7c23684710af2 0x18c42cc431f883a 0x15e420e831f098b))) (q (q (w 0x188454b431f8d3e 0x2a3410187d30f86 0x20c426a85c6883b 0x9741588173154e) (w 0x8c40e181bd1596 0x19c521897a84bb 0xcac196801089ab 0x5b403a8aa68a83)) (q (w 0x26341ce455182e2 0x1dc016870502e2 0x195c3758a3f073b 0x5d4002800b0126) (w 0x1e5413a875a8afb 0x9c1ce457d8afa 0xb435a8704873b 0x10e0f880428b9b)))) (q (q (q (w 0xe7e08b811b073e 0xe7c0a3824d1481 0x1d4401385cd0cf6 0x195c049857d073a) (w 0x2dc00580050dd6 0x92c2ff40938162 0xe762b7870e816f 0x24e13a80b70125)) (q (w 0x195c0c5839d0d39 0x5d406d817100ee 0x247438286eb0672 0xb4049827f052a) (w 0x6340c48156816f 0x1bac05b867b0672 0x24c13f8295123a 0x94434a4093805a))) (q (q (w 0x63412581470672 0x195c0138a8e816f 0xc3a05bc6eb016e 0x1a720a3c32503b2) (w 0x48c3c081470e82 0x1c1205bc093016e 0x2dc33d802d0fc6 0x9fe561821e82af)) (q (w 0x5620abc02702ad 0x87c19c85d7053e 0xc940b68123061e 0x24c3c0856f0d3a) (w 0x195c016870501b6 0x1bac0ab802700ee 0x16c43b780b70cf6 0x16c4575876e8127)))))))) (q (q (q (q (q (q (q (w 0x9c049818b0d3a 0x55c03b80db0cae 0x19ec01687050dd6 0x1dc3f14093816e) (w 0xad418888de816f 0xb43f2870482af 0x21f43ad439d810a 0x2d0434e83e90f2a)) (q (w 0x2141ce867b004e 0xe7637580930e3a 0xb438280b70dd5 0x4b420e40b7804e) (w 0x1b2c3ca80db02da 0x9c01687050e76 0x2dc32b82570f22 0x9e049871d0dd6))) (q (q (w 0x92c19c86e90b51 0x119c3cc82f1097e 0xd743b0889f08c2 0x136455081db12c2) (w 0x1c14013867b031a 0x9e1ce8751005a 0x80c01387c30f15 0xb438286eb0f22)) (q (w 0xd5a013c0930e3a 0x1e2c3c8820300ee 0x1c7401687050dd6 0x2de01386570126) (w 0x1cec365820304b9 0x1bac03b87910efe 0x24c38e802d0e0a 0x2dc27580270cae)))) (q (q (q (w 0x13342538890804f 0x5b2049c3e50f8a 0x25ea05bc12f05ae 0x21344cd425d8466) (w 0x1f12013c027048e 0x11b426642d78fb2 0xe7e3e88664873b 0x9a2b7c5ad004d)) (q (w 0x12a43fd457d8b5e 0x80c56544a9894e 0x994131841c8b9b 0x94432f441d8b9a) (w 0x17ee26588768baf 0x17342ffc2450cc1 0x9c332867704ca 0x199c32e85ad0b62))) (q (q (w 0x2e3401686630ce2 0x220c4c686748b5b 0xe8c3d7817301aa 0x198c24b83fb0932) (w 0x16b43378135005a 0x19e224cc3e90cd6 0x17fc264849904ae 0x190403c86f48933)) (q (w 0x196403c87528bff 0x195e0c086588c63 0x168e36a83f90b45 0x19043808a810ddd) (w 0xd742c4465f80a2 0x98417f458989e6 0x95c5c643138626 0x18bc02f88aa8cc3))))) (q (q (q (q (w 0x18ba333c53706f2 0x3de07b823b041e 0x117c280c35d0a01 0x1404455445f817a) (w 0x6ec22f862f00be 0x1e342d7802701ee 0xf8450088070cce 0x48c0b7807103c2)) (q (w 0x50405a800b000a 0x5ec34f40f789d6 0x3de09b80f708bf 0x1fc43b188a90e0d) (w 0x117c07b878d0a6e 0x48c05a80bb026e 0x2b9401a881a81ef 0x1e1407b89de806b))) (q (q (w 0x221c56e80910c5e 0x28ba22fc6690123 0x117c1878275047a 0x1962048c0f70122) (w 0xd431740f7848a 0x23c1c9878c806b 0xf7c1d188788727 0xf841bc87630806)) (q (w 0x23c11d81bb0726 0x1dc40138793006a 0xd604885b10b5e 0x14bc34585b50abd) (w 0x18f43004091874e 0x8244cc85e706ce 0x2212104c3a70a6a 0x101c2008209009a)))) (q (q (q (w 0x14bc29e853f0122 0x13443b883a70a6a 0x16bc01387930b62 0xbdc3c1873f0f1a) (w 0x24601a8753044e 0xae2104c6dd0f1d 0x20d21b3c1970326 0xae21c9c3b51256)) (q (w 0x100639e82650452 0x1062203c0850e45 0x2145088b5504ca 0x1066016842f0a46) (w 0x5b423784730d1d 0x1a3433580db112e 0x1c843a386b10e9e 0x62c0c680850102))) (q (q (w 0x95c508841902ea 0x16aa20cc027005a 0x10644c4445f928a 0x14062c580268833) (w 0x164229ec575004d 0x155c26c45758aae 0x103e207802689b3 0x106a20bc557082d)) (q (w 0x1054013441b8aae 0xa0e2ab8282882b 0x1a022c5c5571205 0x155c52745918aae) (w 0x16be2ab8a3c8b57 0x3b22b4c5570ad1 0x155c21e40ed8aae 0x2b60568026887b)))))) (q (q (q (q (q (w 0x9a2dac5570db1 0x155c48846019572 0x18f62ab8a4c8c5f 0x1b7a333c5571515) (w 0x155c184467b8aae 0x14762ab851c8613 0x3e20d7c557035d 0x155c29240f98aae)) (q (w 0x9e23d80268a4b 0x106205fc557017d 0x25fc3a644198aae 0x1554298447b8e96) (w 0x119c3b840a98152 0x155e07482b88aab 0x1fc458a468184ca 0x27bc38b468981aa))) (q (q (w 0x2cfc377468f8e32 0x1a6234ac7190e2e 0x994022469d82f6 0x60e0c188968d3f) (w 0x225a1acc35106b1 0x1b16342846102f6 0x5bc365c04b013d 0xe2425485bf0266)) (q (w 0xff407180e7099a 0x1bec03d80dd065e 0x1be423086f10d4a 0x12ac52984c4865f) (w 0x60432082570e06 0x120444c870708c2 0xcbe37c8461065e 0x1be419789530cc5)))) (q (q (q (w 0x1752197c4610b62 0x16640f38319062a 0x1bec5298877106e 0x5fc38384610d4a) (w 0x187a262c461099a 0x1114288854304c2 0x283438188110f5a 0xce4188832b0b72)) (q (w 0x79c37886a50df6 0x12dc25a85990596 0x11842628a5310ee 0xcbc37787070d8a) (w 0xcbe0bf866284c3 0x1902262c17b0d09 0x21f424645118302 0xcbe1978511098a))) (q (q (w 0x131606a86ed14e9 0x16f2288c0771319 0x8415945458a8a 0x1f4437c4021856a) (w 0x4c13c45bd8dde 0x73401c812084f3 0xb9c176800c8bab 0x560c080148c3f)) (q (w 0xce40f7829f0019 0xa7e200817283df 0x2aec2e381bd045d 0x127c2b046d582d2) (w 0x123447746d789a6 0xbc40c4887d0ad2 0x1bfc3db8489090e 0x1c0453b853912fe))))) (q (q (q (q (w 0x153c369835506a2 0x121e1d886c50b62 0x122621b87b70a59 0xe4c25181390d4d) (w 0x1364244834f089e 0x12f41d883db114a 0x1b1437e86f306a2 0x294c28d8598869f)) (q (w 0x1bf437984790e0e 0x16c453b435188c2 0xd4444a83a31096 0x89c1a787010dfe) (w 0x122631488fc869f 0x12d42cc83910c4d 0x1c1c52984cd077e 0x1bc437d84eb086e))) (q (q (w 0x13643818461065e 0x89c381834f091b 0x21cc17c8982869f 0xe8c2a685330ab2) (w 0x160435381390946 0x1c0429c84eb1542 0x1fec2ed83f90c82 0x1bec1df84b507ea)) (q (w 0x198c23c807b0de2 0x16c43778393090a 0x1bcc37e835b0856 0x118426684a50d8a) (w 0xeaa215c3cf065e 0x13d44bf852f040e 0x16c4377842b0dfe 0x184438085390922)))) (q (q (q (w 0xefc25a83f50ff6 0xf3c230832f099a 0x14ba215c6f10df6 0x1bfc27a897f11b6) (w 0x1c0c30885390e02 0xe1c31f84350ff6 0x1bcc37886fb06a6 0xd4e26c87010dea)) (q (w 0xd841b485ed0ff5 0x146457484f509da 0x16c437786d10a0a 0x1bd41a9842b0e06) (w 0xefc37886a50df6 0x1214331847900f6 0x133425a86f30dfa 0xcbc23088990df2))) (q (q (w 0xfac1e5870286a7 0x157a1a9c35307d2 0x102a1b0c3ff084e 0x84c13443698722) (w 0x166414384050d5a 0x21dc2f7855f0ac2 0xd841b4860314a6 0x1a9437d86ff09ea)) (q (w 0xcbc26683bf0de2 0xd86380870708c2 0x23f4222828d05a5 0x79c30185f70c52) (w 0x294c43b85990722 0x118437886fb096a 0x1602169c707077e 0x294c24443698806))))))) (q (q (q (q (q (q (w 0x1c1c37886fb1526 0xb4c082848a870f 0x141438084d912aa 0x1bd42758a530b32) (w 0x1c1c230832f099a 0xd44381440586a6 0x9840c5864107f2 0x9821a8c3530d8a)) (q (w 0x10141b0440b86a6 0x102c0c3864107d6 0x1b141a8807b0916 0x61c130435186a6) (w 0x61e1a883590d8a 0xd6408284d105a5 0xe441a68619121a 0xee437d87070b32))) (q (q (w 0x294c26684b50de2 0x110419784611132 0xb4e38083510a5a 0x1be41a884870e59) (w 0xd4e230832f1132 0xd861a9848d09e9 0x1c0424683d10dfd 0x18a41b082d30b2a)) (q (w 0xf9c1a686191526 0x1b4c1a9834f0dea 0x12d437d88990df2 0xee41978461099a) (w 0x2782169c6f106a2 0xd3e230832f1132 0xfac38182490c81 0x4f4353435387d2)))) (q (q (q (w 0x39c41843618272 0xfdc225816f0c12 0x19041ae8071096a 0xec43d383db07be) (w 0x1a9437d83530dea 0x1bbc16983b90de2 0x1ec2668351069e 0x27a1e8c461065e)) (q (w 0x8c07187fb0e4a 0x1f4425381350712 0xf4437c80dd07fa 0x1bec230807b099a) (w 0xee419786f10d4a 0xf461a786ef06a2 0x126c2ae85350e01 0x4d4024804b0606))) (q (q (w 0x285a181c32f0fa2 0x172c2df80930d42 0x129c06c80d70606 0x1bec26687d10f46) (w 0x118419786f10d4a 0xd3c37782d3044e 0x24e1e884810cc6 0x1bd403f85cb05c5)) (q (w 0x5b400b803101ae 0x1bec091836102de 0xd4436286f10d4a 0xf44240866305a6) (w 0x118419780930df2 0x1bd41d887a681af 0x366124870307d2 0x1bd41d8892f07b5))))) (q (q (q (q (w 0x35c06c864107d6 0xf4404986f9097a 0x24e16983510d8a 0xf7c1b0844f07b1) (w 0x4441d8803107b6 0x1b141a982610dea 0xd441ac852d05a6 0xcbc04984cd094a)) (q (w 0xf7c2ff403188c2 0x1bbc3e88071030e 0x24c01886f9069e 0x2dc2df40d7865e) (w 0x35c32083a30d42 0xc0c253801b030e 0xc437c87d10f46 0xd3c3778093099a))) (q (q (w 0x1bc435286fb08c2 0x10b420b4031865e 0xee01d81168127 0x2c4c45b82a109a9) (w 0x22a05bc243047e 0x1d5402840d78966 0x1bf41fc8b77048a 0x6c43bc802d0e2a)) (q (w 0x1e9206cc1b7036a 0x3643ba8931048a 0x6c401684e509c6 0x24c43aa8a7c81b3) (w 0x3643be824700a2 0x1c5437e84e509c6 0x6c40db802d036a 0x254c33940d98ef2)))) (q (q (q (w 0x13a440782f108c2 0x139c3be88e30b5e 0x15f43b387790956 0x6d40d880d90b62) (w 0x1efc1ed40d9836e 0x1a0a088c0d90692 0xaec028418781aa 0x2e42cb81028363)) (q (w 0x6240ad41b5805a 0x6d422a818682b7 0x6de0bf8664830f 0x8fe25087b50369) (w 0xd1c22a845107e5 0x162c1aa86cc8487 0x8fc0da845108aa 0x8fc2078110847f))) (q (q (w 0x4461a381b508aa 0x986321856d0c95 0x1a0c00a80f31719 0x44422a80b901aa) (w 0x15f435542a1836a 0x6d422a83e085a7 0xd5c10182d28607 0x1c401586330c0a)) (q (w 0x90c05c80510606 0xcbc0da823f0222 0xa842f9802d030e 0x32015c1b508aa) (w 0x2e606c824b10fa 0x36419281d90b1d 0x231c03081e08223 0xc016808f12e6)))))) (q (q (q (q (q (w 0x11fc22b40618056 0x364007839306e2 0x6d60158456830f 0x1da438b8135053d) (w 0x202438f41d98dfe 0x141413289430e36 0x8fe0e284f10572 0xcbc37c87a30ddd)) (q (w 0x76601681d9047e 0x187c11187c102b1 0x3640c4887b021e 0x8fe31a853c821f) (w 0x766016886b03b2 0x4840678593064a 0x3425f825303e2 0x21f4087832d0c3e))) (q (q (w 0x62406a81b506ba 0x3ec0c3806100a2 0xc081802b118e 0x56a087c0d9005a) (w 0x7641ad8439019e 0x44422b835d06e2 0x3644638189005a 0x17c0c3800f01aa)) (q (w 0x18402880570766 0x40c015810f01f6 0x32030c02d0006 0x564195832d04a6) (w 0x1841a4835b019e 0x43c02f83b300ae 0x40c07d8189001e 0x15e06c802d0006)))) (q (q (q (w 0x15c22987d70f55 0xc07d8103001e 0x1d6202bc0d9005a 0x18643d805f81b2) (w 0x2702081c18910e1 0x15c29480b900ae 0x15e016800301f6 0x94c030824d0c3d)) (q (w 0xb400180fb00ae 0xfb40d4405781b2 0x3641ad406181e6 0x43e06c87aa8173) (w 0x1ee2090c0d9108d 0x364008415b81b2 0x3606c800c8023 0x11e2003c0d9000d))) (q (q (w 0x364495418781b2 0x40606c81008353 0x5120dac0d91185 0x364535414581b2) (w 0x54e06c815283b3 0x87a121c0d9072d 0x3643af421f81b2 0x19e06c80668543)) (q (w 0x19120e6c0d90399 0x3640a342d381b2 0xc0e06c84d4828f 0x9fa1a3c0d90a81) (w 0x3641c9427f81b2 0x9e606c82788693 0x187a1a7c0d90ba9 0x3640f7435181b2))))) (q (q (q (q (w 0x2de06c80b683df 0x42a06cc5771141 0x2861df81090142 0x15f419f834110fd) (w 0x15f426c87ba867f 0xcfc39f82530556 0x14410185348557 0x91c3848341067a)) (q (w 0xac37642ab8556 0x4e40ae433f918e 0xaac39943538352 0xcf419d86ae8557) (w 0x1ccc155872f0682 0xcf42a687328557 0xaae15587370682 0xaae155802d0de1))) (q (q (w 0xcee03f813302dd 0x1c4359894d03a5 0xcf6036844883a7 0xd741bc889f00f5) (w 0xd563ff807a8683 0xaac0b88aed02d9 0x4bc00f88f286b3 0x5b42268465008e)) (q (w 0xaac20183fd02e2 0x39421982b486b7 0x14bc10d89990ae6 0x13442ad84930a6a) (w 0xd86155812f0266 0xdc607281c910dd 0x1434276838b0b31 0xcec55d84a88727)))) (q (q (q (w 0xe5e15584cd07ce 0xf5c2e183e706dd 0xdbe155817101ca 0x3b21d9c1810ca9) (w 0x1a6a1e8c33f0902 0xf5422543d982f6 0x127c0e485c887ab 0xaac07488c10572)) (q (w 0x21ec120834687e7 0x102e268878e880b 0x5ca207c24500a1 0xaac4144427852e) (w 0x10b615585c48857 0x1722000c2ab0001 0xaac2e544358556 0x113e15587308873))) (q (q (w 0x1fea1a6c2ab0699 0xaac30444518556 0x115615585be88a7 0x109223cc2ab0b85) (w 0xaac40844258556 0x121e155885a890b 0x20c2244c2ab0dc9 0xaac4cc448b8556)) (q (w 0x6fe15581be891b 0x137a093c2ab024d 0xaac54a449b8556 0x12d61558aca8943) (w 0x2aea25fc2ab0c41 0xaac55344d58556 0x138e15585e489bf 0x9b2272c2ab0a8d))))))))) (q (q (q (q (q (q (q (q (w 0xaac3e2426d8556 0x7ae15581ea89cf 0x187223bc2ab08ed 0xaac50b44e98556) (w 0xb8e15582e289db 0x1542172c2ab05c9 0xaac20e451b8556 0x12a615584a8883b)) (q (w 0x173216bc2ab05ad 0xaac36a45298556 0x28615580a08a7b 0x2832155c02d11c9) (w 0x2c02b4541805a 0x11ae17b846a80af 0x220a2a3c0810871 0x170228ec33f0a3a))) (q (q (w 0x26141ee405980b2 0x1442d882f287bb 0x1704016807105b2 0xd2420d856e8aa3) (w 0x12ec474800b001e 0xed42a88b8d1686 0x5d42e080530112 0x16c424e82f28017)) (q (w 0x170403882d900a2 0xbca005c02d0016 0xc2d884d912c2 0x1c416c8051005a) (w 0x197a029c56f0b82 0x2c04480710a1e 0xb64029807b0b62 0x2e02c85c1005a)))) (q (q (q (w 0x130c329869f0c85 0x14e028816f151e 0xc0202cc2670571 0x29dc34286ef0636) (w 0x1154228408980a2 0xc06286897685b3 0x2022153c2a70c79 0x123218dc7e1122a)) (q (w 0xe9c51b852f0436 0xe241df806c8437 0x22a42668047003e 0x37c224817f0fca) (w 0xd261ea817081bf 0xbfa1dac4d50b8d 0x28217fc2fd009a 0x1f9426680190266))) (q (q (w 0x36c0bf810b02da 0x11542e3401988ea 0x93412987f88143 0x9045bb410b971a) (w 0x22a1eac87d047a 0x5a40b383fd098e 0x11941f282d88837 0xd8c1eb449d88c6)) (q (w 0x12ee032805086c7 0x1142075c47901d5 0x11b4228439d873a 0x143619d84d5072e) (w 0x55e13281571091 0x1cf418a82010a79 0xb4197829f1092 0x14bc18c88488a5f))))) (q (q (q (q (w 0x4d4297c02d065e 0x2d940ba85228a7b 0x92c0bf8b8d0bae 0xbd45cf4523971a) (w 0x108c24b42f5805a 0x7c2bd81670f5a 0x132c26483e907de 0x141c278898d0602)) (q (w 0x12643324301838a 0x12662be817f171a 0x2d9429182f50bad 0x17e217acb8d02fe) (w 0x20dc2e982cf0a86 0x197433884ab0bf6 0x2d9433086790292 0x14429e802d065e))) (q (q (w 0x2e3432e8671048a 0x19f424c82f5050a 0x5fc2d6866f0a46 0x115427085c685eb) (w 0x9940fd82010ac2 0xa540804499832a 0x20dc259831e8993 0x7bc0ac44f18b2a)) (q (w 0x171a0f7c32b00c6 0x14bc25a84df03f6 0x148e016832f04ca 0x1a6a297c4790c19) (w 0x2d540b9431f863e 0x92c0dc453d853e 0x15c0d341b990fa 0x13540b941a781e6)))) (q (q (q (w 0x29f40fa80d28a87 0x2d7c51785fd0602 0x290c006800700ce 0x95c016832f0a42) (w 0x34e12280510496 0x7ba0fac0f31139 0x3340fa81ab0276 0x16c406941ef85ce)) (q (w 0x6e40a4844103de 0x281c125825102ea 0x9d40a340d385ea 0xbd406981370022) (w 0x2b2069c24b04a2 0x2ec15486670486 0x12041a980af02b2 0x46c0208099013a))) (q (q (w 0x10606680ef04ee 0xaa204ec88b0159 0x4f404e82830cce 0x46c0ac81630902) (w 0x1040d5805700c6 0xb417380cd03ea 0xcbc20e86328083 0x6442fe89a3005a)) (q (w 0x18e0038011001a 0x6442fe841d14d1 0x14840038011001a 0x6e406980411346) (w 0x5d4016832f05ea 0x914028824b04a2 0xcac03185208083 0x92c0288041064a)))))) (q (q (q (q (q (w 0x9ea020c251048a 0xc7441b406382f6 0xc6c06a82b6813b 0x92c03140d3838a) (w 0x526020825100c7 0xb4197841d0d39 0x914028825707b2 0x5ec349867f167a)) (q (w 0x52417389db0082 0x150a020c2f502ea 0x6f40e185c709be 0x8b4117820103f6) (w 0xbd402082c08293 0x3c00980148323 0xec00341b98012 0x5201dc0f3039a))) (q (q (w 0x2d0c17a80ef00ae 0xbb43fc41cd8082 0xea0f7cb43065a 0x7c408b41f58446) (w 0x2824090424385da 0x90c008806f04f2 0x7d40e68015017a 0x5d40ae816300aa)) (q (w 0x6440208b4305ea 0x1540f8834680ab 0x17a05ec0411686 0x2f400a805f83e2) (w 0x2d0c02a832d0076 0x5d417a81910082 0x2f40f78116817b 0x154196803b039a)))) (q (q (q (w 0x1045a182f502ea 0x4e400a40558322 0xf205ecb43027a 0xd4201ec47f01e6) (w 0x11642098015157e 0x2f415081190736 0x12f423f803d039a 0x2d0c17a81750352)) (q (w 0xf602a80410372 0x10c23f839b08b9 0x10e0e6804105ea 0x2f63db87e10f61) (w 0xecc05e88770159 0x11fc0da86570216 0x46416582f108c2 0x5d40e68043022e))) (q (q (w 0xf402a804105ea 0x141bd89388087 0x56459189c101e6 0xcb401e8223049a) (w 0x2d0c0ba81910076 0x1617a80430082 0x1e003800d0029 0x23fa01dc0410215)) (q (w 0x12044a182f1034e 0x117401481f6807b 0x15c0304029823e 0x250c01e80070052) (w 0x6e40ba848105e2 0xbd400280c70322 0x73201ec0411686 0x982021c2f501e6))))) (q (q (q (q (w 0x17c19c4055960a 0x2d0c00280c7002a 0x5d4021811f0082 0x40c003401585ea) (w 0x5d400a89ff00bf 0xbd400280c70322 0xa4a00ac0411686 0x17a030c585062a)) (q (w 0x2d0c0c88005018e 0x190a02fc2f50082 0x5a40b3823f0802 0x26244b8896f0302) (w 0xb3403040ad80e2 0x8bc321814909c6 0x2b41fc822d032a 0x7cc0f48b110766))) (q (q (w 0x31c13e84610cae 0xcbc0c880cf0b26 0x30c01e8015005a 0x1045a1889b000a) (w 0xbd402f824100a2 0x6043ea40158076 0x195c22080d31382 0xb4197845d0766)) (q (w 0x4541658043007a 0x1c11e80510076 0x14063801505da 0x1045a1819105ea) (w 0x104c09c84a2800b 0x560468050800f 0x154a01dc24900a1 0xb3c2cc83f50912)))) (q (q (q (w 0x29a201ec4670b3e 0x106195832d04a2 0x1ac53482e71511 0x44a021c04104a2) (w 0xd041f0405f964e 0x45c01c809907ba 0xf14016870100be 0xb41a78b2080bf)) (q (w 0x17c12c4061973e 0xb240b1806108c2 0x29a412b80cd0f1e 0x9440028175173e) (w 0x29a202fc0430082 0x17c030c2e70496 0x944030405f84a2 0xaa41fe850080c3))) (q (q (w 0x46c53484610a5a 0x3a40308b9f0542 0x4e405d80b50ed6 0x17c06380af0592) (w 0x1cd402082510086 0x1c0400284b102ea 0x5fc33b4041805a 0x21ec33b40418082)) (q (w 0x10e0208653030a 0xcb453482531385 0x10432980430656 0x29a412689c28087) (w 0x19dc02182ed05ce 0x1a740208653030a 0x1a6444d87188083 0x11dc20f88f70ada))))))) (q (q (q (q (q (q (w 0x22642db838f0782 0x2ce408280410eee 0x1654220856f0ed6 0x10e17887f50aee) (w 0x9943d189250ac5 0x15dc01687010e32 0x249424b405f8ed6 0x4ac256806182da)) (q (w 0x1dac02f8a070d32 0x120417887f50082 0x1a6202fc5b10086 0x3bc440863300ae) (w 0xfec22d88a301aa 0x17c38c82650ac6 0xbc43fa85770086 0xb438080410902))) (q (q (w 0x3bc02b86328087 0x20ca02bc45b1146 0x1c64132805707f6 0x82a02fc02d0e02) (w 0x10d42e385e913d2 0xc4c024831709aa 0x394070873d1092 0x9945ab8b410252)) (q (w 0x1ac02f869880d7 0x1043bb86c30e32 0x10c3c9802d0e02 0x13c1f483ac80bf) (w 0x11b41e0821d0936 0x16dc43c806108e2 0x2ce42bc88990b76 0x15c1fd85b10ed6)))) (q (q (q (w 0x10c3c980410eee 0xb3c2cd405780be 0x139410b848500bf 0x20ec25c847108da) (w 0x1ddc3618579112e 0x1a6425c809d0082 0x1e4c016870100ae 0x184c1d740578086)) (q (w 0x4c41b780e5085a 0x2144c58397025a 0x1440ef874d0696 0x1043bb86c3048e) (w 0x1364220802d0e02 0x15c08783b908c2 0x962035c4eb0e6a 0x26626c878f07a2))) (q (q (w 0x1c642d88b390999 0x1184020809900d6 0x95c329406b80ae 0x2763a683eb0133) (w 0x1441ef80711319 0x11fc0218247078e 0x1c04035878700ae 0x1e3a04ec09d005a)) (q (w 0x1ac3c3809d11d6 0x15c23080430f26 0x13342b78b388087 0x15f202bc0430082) (w 0x4d4030406b8086 0x1c642b7876b1672 0x10402b846100d6 0x1e8c38c40438086))))) (q (q (q (q (w 0x3a4020857d00af 0xb438080430eba 0x281c34c406b8ed6 0x5b4233812b0f26) (w 0x1c04074804107fa 0x1d743b5806b005a 0x1043b580570086 0x1c04021875d01d2)) (q (w 0x15141a64057805a 0xb543fb85f50632 0x1ac146885080d7 0x112204ec46500d7) (w 0x1332056c3ff08c6 0x10c3ae804108ca 0x1ac0f182b8815f 0x9940568105015e))) (q (q (w 0x10c3ae80e90e32 0x1b0c3bb802d0e02 0x104021875d00b6 0x3a438c8265056a) (w 0x10c3ae802d0e02 0x204207865280d7 0x13a4228848b0a36 0x1043bb86c308ca)) (q (w 0x1c04021875d01d2 0x7c03640af805a 0x2bc45440b58712 0x1d7401687010082) (w 0x3a438c80ad0086 0x10c3ae802d0e02 0x112a056c06b096e 0x22a40988991016a)))) (q (q (q (w 0x1d740748041015a 0x1c643bb86c30086 0x1ac25b802d0e02 0x10c3ae80410a1e) (w 0x15c2d8802d0e02 0x122a021c0570ade 0x5f415c40578106 0x280a035c17100e2)) (q (w 0x227a056c247048a 0x1c43f140af81be 0x1c04020837907c2 0x2d60218677005a) (w 0x115c165835d08bd 0xae06a802b056e 0xfec24b8adb10f1 0x11bc239802b08b6))) (q (q (w 0x1dac59c889908c2 0x10c33b80410eee 0x2d43c381c5079e 0xb438080ad00a2) (w 0x104c1bd86328177 0xac005845b08ba 0x229400386328057 0x60c2668699094a)) (q (w 0xac23081870762 0x10c33b80410e6a 0x14405a8787038a 0x2c0168701015a) (w 0x1b0c05740078176 0x1d7433b87010eee 0x10c00383cd005a 0x1c0402086b4800f)))))) (q (q (q (q (q (w 0x1d340218677005a 0x1e0568051000e 0xb443bb86c30031 0x1c3c9802d0e02) (w 0x1e4a00cc0430cee 0xb43808007105a 0x422015c0430cee 0x20426f85d1018a)) (q (w 0x2b402880410d86 0x1c3c9847505a2 0x19dc016870101b6 0x16142c1812d0086) (w 0x1e4c4a881710056 0xb438080db000e 0xae02080430cee 0x1dac01585b10e31))) (q (q (w 0x10444b40198032 0x64003879308ea 0x5b200cc0430cee 0x7c4f7402b825e) (w 0x13c29a4043803a 0x834028404d809a 0x2be3058050815b 0x1dc43c9835f0ea5)) (q (w 0x11c1df833c816b 0x5c42668389003e 0x1ae43b2844b02da 0x7c27640bb87fa) (w 0xda42ed84a8817b 0x30e26686a30712 0xd8a062c3fd01f9 0x67403f816f009e)))) (q (q (q (w 0x39c1df83e71242 0x1782027c649099a 0x5ca066c1cb086a 0x177c23c807f0262) (w 0x299c15c82cf0396 0xfe427640cf84ca 0x38c073843881a7 0x30c1ad8b1b09d2)) (q (w 0x1da4162835a8187 0xfbc0ce40df8d7e 0x1c041af86f881df 0x6540c9823081e7) (w 0x30c36587d081fb 0x100c16e86ef0732 0x30c074835a8187 0x1ec201852505ba))) (q (q (w 0x40e45483848187 0x188a01ec5070079 0x2c443c141058872 0x43e20e876a8213) (w 0x1c7c37783e70a19 0x5ba089c3e50e26 0x11b42294115960e 0xf9c2d9868a822f)) (q (w 0x1c4c38f871900b6 0x4bc1f284ab1132 0x12fc2f74119826a 0x66c4af411f84d6) (w 0xa24051811e8243 0x4f62d2833e8273 0x526230833f02f1 0xf9c229846d05c5))))) (q (q (q (q (w 0x794010415987ca 0x178c54e859b12d2 0x15e4109852902b2 0x2a641c3402184ca) (w 0x5a6072817082c7 0x15e0b8805702d9 0x15c07280e10871 0x1c64222871a82fb)) (q (w 0x2a423d417f8e3e 0x61603f816e8153 0x14c208ac1350229 0x13a20c8c1ff0a7e) (w 0x25e427b41a787de 0x3d625580f4836b 0x5a20dccb2b0df1 0x4d407a41698106))) (q (q (w 0x79625284a2839b 0x3ea027c4e9009d 0x4c3fe83ed0902 0x2aac36141e98012) (w 0x3320ccc1950332 0x26d2066c1e30326 0x91432541ef9132 0x92c4d141f18f46)) (q (w 0x169430086db03eb 0x1c4438683eb0c86 0x25c0f8805083ef 0xafa04bc46b1756) (w 0x2d7c1f5805505e2 0x116c1fd827302a2 0x35401686010db6 0x120444c815080ab)))) (q (q (q (w 0x2d243a2420d88c2 0x83422d805507f6 0x7dc04b80d5000e 0xac24e4055805a) (w 0x1aa4388834902d2 0x25c13780470e26 0xb1c074817102da 0x15c0ac405580aa)) (q (w 0x1d143d187650d72 0x15e02a87a30ee2 0x1c44386811902d9 0x61202bc05500ae) (w 0x1d940ac817d0916 0x46608a87710d72 0x9bc07a417d81ca 0x15c02a817d0e8a))) (q (q (w 0x1c44089870c82fb 0xb402b817d0d52 0xd243a2405780aa 0x1c320bec7a30aaa) (w 0x3a40be81790692 0x15602a8057058e 0x1be437a81150ddd 0x156016805500af)) (q (w 0x16a417881cd02a1 0x116c1fd85630aee 0xb1c06a802d041a 0x154132809701d2) (w 0x4561228642812f 0x5f64c5888f00a2 0x246c08e80b30611 0x24d417886db08b6)))))))) (q (q (q (q (q (q (w 0xe5c163866508c2 0x5f406a80e901b6 0x1c4c35487110e1a 0x33a04bc055012e) (w 0x9bc09686b9003a 0x1e8c5d582b916e2 0x2ce132817102da 0xb1c0e681190e89)) (q (w 0x13ac05980e901ca 0xe7202ac09700aa 0x44c01584550952 0xf9c1f281690676) (w 0x1aa438f87110e1a 0xb404b80550e26 0x15e016805680ab 0x1bd43f383eb0795))) (q (q (w 0x15a059c02d012f 0x1934010405580aa 0x179c122820b0c62 0x65410c8049085a) (w 0x38439e884902de 0x1142010c05101ca 0x137c27083e70afe 0x116c1fd82dd0ac6)) (q (w 0x44e12386c680af 0xf9c089848b0941 0x11841f484cd0212 0x14401083e500ae) (w 0x99407280d509d6 0x1f4c1d7402187d6 0x122c098861506de 0x21407e834b07ca)))) (q (q (q (w 0x1244275802100af 0x8607280e101d2 0xfac32182571669 0x15407482c70042) (w 0x64c06780f68043 0x20c09680510572 0x5c40b6898b00f2 0x840be84eb04ca)) (q (w 0x20e12380648043 0x158426982010209 0x1d1c2da8529096a 0x144067c2650d62) (w 0x13ac07080e50106 0x72a041c0210e1a 0x7423c85df019e 0xae4023812d059e))) (q (q (w 0x20c0b8816d056a 0x1d4c38686b104ca 0x1542b784eb0042 0x1fd4493845a8043) (w 0x18e2041c2f10902 0x196a067c24507aa 0xa9c08e40f7957a 0xbc424087f508b6)) (q (w 0x13641bf80cf01ee 0x142067c9350ad2 0x13ac13280cf00ae 0xb1c1f581690922) (w 0x12045898b3480af 0xb1c02b866505e2 0x35407480e101b6 0xae202bc02100aa))))) (q (q (q (q (w 0x994533812d019a 0x1fc0288115019b 0x5c40b6898b111e 0x15e275816900ae) (w 0x36c16380830cd5 0x1c3413280d501d2 0x94420c8a6c80ff 0x740668989173e)) (q (w 0xae402389930596 0x1fc0b8816d14ce 0x13ac02b870d04ca 0x2cc02a856f0042) (w 0x1561e481608043 0x544267824707a1 0xb413287d10aca 0x1ffc038888307f6))) (q (q (w 0xfdc16c405781aa 0x1c443218133094e 0x394070808d00ae 0xefc44183fb05ba) (w 0x1ffc038816f099a 0xb1c19f846101aa 0x21fa02bc02101d2 0x2dc402b81df099e)) (q (w 0x1184016810902de 0x1c419f888307f6 0x35407482c70ffe 0x68409040578042) (w 0x1fc26c802e80ff 0x1ffc02b800b0852 0x35407482c70ffa 0x119c05d40578042)))) (q (q (q (w 0x1c45b887ff058e 0x15c010817102da 0x20e538802080ff 0x524059c3410d05) (w 0xb4005806b04ca 0x1fe02b807f0042 0x12fc14685f705a9 0x80c3678ac90fb6)) (q (w 0x11a41328a67025a 0x2cc163817908ce 0xb40b8816d0032 0x14402b80830042) (w 0xe7c0a8405780fe 0xcfc3ff848100e2 0x1fe07480db058e 0x2c4c24581a70ed9))) (q (q (w 0x299c34082cb003a 0x2ec38886b908c2 0x1ffc16385250186 0x1fc0b8816d00e2) (w 0x841e784eb005a 0x25240c3408380ae 0x3a4163833f03d2 0x20c02b8021005a)) (q (w 0x15dc41d8686819f 0x118420685a9080a 0x1c6c206853905e2 0x1ac4a6824704ca) (w 0x13643ff800b116a 0x1c401980b3000e 0x15c067808302e2 0xb5207bc02d0042)))))) (q (q (q (q (q (w 0x78c14684550be2 0x4b43408ac90326 0x7d2082c26514ce 0x41432182d30e92) (w 0x3dc028808100ee 0x2cc23084690db6 0xcc3ff82c7000e 0x5c40b68071008e)) (q (w 0x15c2ca8083019e 0x1be2019c021005a 0x190202bc02d0186 0x46c0ce818d00e6) (w 0x16742cc82cb0722 0x1044064843f0aee 0xd741b980b9088e 0xf7c1f086a70762))) (q (q (w 0x1bec37980711026 0x2c01680310d4a 0x46c17682aa80e7 0x1a9c1b980c706a6) (w 0xb4379881307c2 0x1caa041c1890016 0x1f4c028808d048e 0x1cc5a086850106)) (q (w 0x16c38084a5077e 0x39c26280570fe6 0x1bbc1e784eb01aa 0x84018833f058e) (w 0x1ce019802d0e0e 0xb1c03987f30f99 0xcc0108031067e 0xaac43d4073805a)))) (q (q (q (w 0x1a1409480888107 0xddc10a40898dde 0xb40058089048a 0x20c3428b4100e2) (w 0xbc44a180571626 0x1bbc1e784eb098a 0x1cc36d8021067e 0x15e01680330062)) (q (w 0x1f32041c2f10105 0x1a14041866308d2 0x1cc36d80571102 0x1bbc018833f058e) (w 0xce010802d0066 0x15bc01681b90ddd 0x1be202bc2c70066 0x15c2b787ff12ce))) (q (q (w 0xb437780330042 0x1ce2b7839880af 0x2ca041c0330add 0x3a4010802d08ce) (w 0x1e8c3b880570113 0x15c16380e90106 0x15c04482c6811b 0x142044c08d0e3e)) (q (w 0x1aec15e802f0a3e 0x10541d1805d0fa2 0x220c00c87b700e2 0xb405980d50ffe) (w 0x118404180570066 0x1760108089067e 0x1c44010813d0111 0x26f202ec05d0106))))) (q (q (q (q (w 0x80c25785350872 0x8f45cf81b08113 0x19bc5af808d85e2 0x103404689a28187) (w 0x180436d80c3026a 0xdd4059846108d2 0xb416380e902da 0x17402b80330042)) (q (w 0x1fc0b840338106 0x20c1bc83e100e2 0x174019802d00ae 0x1f4c02040218042) (w 0x5d40ab803382ce 0xcbc00284b101d2 0x176016802100af 0x6dc59e82cb10f5))) (q (q (w 0x5240bf831110ee 0x144010805d0e3e 0xdd409a8ba080bb 0x13fc19c815703e6) (w 0xb2c34081bb02ea 0x1425880e914ce 0x1fe0168021065e 0x133c2b0828f0a45)) (q (w 0x64c0e181bd00fe 0x3a4132868114ce 0xcbc00284b10a4a 0x41203fc02d0042) (w 0x1a7c1a08131020e 0x165426c80070a06 0x70c0dd80e914ce 0xcbc00284b10d02)))) (q (q (w 0x20e0288021005a 0x31c36d834702b9 0xdf41a086ab08c2 0xb4010832f02ea) (w 0x140c3e481da811b 0xdf43f6808c8167 0xb431f81a90166 0x1364385800b0922)) (q (w 0x8404181b7167a 0x131c04e408380ba 0x6f4226841f020e 0x299c1ae83410326) (w 0x144074807f0d02 0x20c02e85250b2a 0x8419780050962 0x5d805a))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805962143481282566),(2,1761313),(3,2039914),(5,14698537099),(6,98967590600843),(8,98967590600851),(10,113809185431598),(12,106),(16,15503671328),(18,2109625644654627951987072470450248),(19,968391028141899890),(20,576945348234175100076168495248),(21,50029926727699),(22,183),(23,127008760782983),(24,119309226369078),(25,32438747406363),(26,9150517408498885935224),(27,64987400504012844940984455),(29,16174424110),(30,4464621029226292109346),(31,75264635322563962112106638),(32,868385),(33,517972787932028935),(34,481917599077490714),(38,58830448975883),(39,8275507875632446766181751873355808),(40,1425454),(41,56221766010628594618073114),(42,66498484158208914511577236),(43,819718358059835425),(44,517944196267687955),(45,66526628208672),(46,72544072504987193420177467),(47,544999333566013481),(48,7969961764346053001242),(49,810740302373593121),(50,16107815087),(51,98967590600871),(53,56221507594033043469500438),(54,2028471242300489109506482273075206),(57,837769593899892763),(61,14362787926),(65,72544072559041934626504819),(67,9961750731850824892422),(68,2312459644815036283742985773989894),(69,517964540790104090),(72,9150620991290315456632),(73,995415378779332723),(75,13825916982),(76,16174104592),(79,517963990765748250),(80,247603725516224686323537100806),(84,69521278336062067315662890),(86,102815948431406),(87,9150666051479267237934),(90,9150566958536456036439),(91,1121528813870317743),(92,116561924391106),(93,8043298378478862467094),(94,193140106259071069617402273802),(95,950359589014364275),(98,69521278336062065973321750),(102,2332729662021641504674329439322118),(104,9596829718),(105,279798024629232014461329555462),(107,517963990765379610),(108,1121497470137671788),(110,8043600134497370824774),(111,569518311243576736611975151648),(117,212942008510136900825406062598),(118,74962256293718162583183475),(119,2332756909095176192368969701736454),(120,4243215057748434214934),(121,8043600134497303650358),(122,118203607154714),(124,8486484122404553154610),(126,3154403342),(127,117659959230615),(128,98968060395688),(129,65894058047274018295513114),(133,16174415905),(134,14832845001),(135,539776012972584084277861670946),(136,6899902025021552533650),(139,15053088154683460649032),(143,282266651374322593258453221391),(147,1841990941238583302),(156,282268767068293895154347204623),(159,113811131826347),(162,8043591158639566749851),(163,842270997390508185),(169,1121498023584948377),(170,14831779872),(172,1837535175132176416),(173,9150666051479267770566),(175,50029725360142),(177,41209759567496809263121624232876507190),(178,544992186337779753),(180,43434400546823),(187,30238516133913),(193,5905817625),(195,1121515618656944322),(200,58830449238061),(204,925731),(205,873790146729820294),(207,873796743799586950),(208,124804368777350),(210,14905419600110310195234),(213,873797843311214726),(214,1121528813870080169),(215,8855473062467838304306),(218,1117025214175764622),(219,102264782405665),(223,255045873156951779398740230154),(231,1121523315976298665),(232,126457662546022),(233,7600932336969656090639),(234,463918595878543415),(236,98967590625448),(237,8523413684433464967302),(238,1035927981531660455),(239,8523413693780991590574),(240,8486322025257252274310),(242,986403780672307293),(245,15089684368967763992590),(246,69521278372141444151459974),(247,1080983771161493536),(248,8043568578509895024656),(260,8855419003328787046479),(262,75263676028826132343422999),(264,120408201593003),(269,2170460491344405912926764312641542),(271,103366174007456),(274,136905372786861),(283,127008761045161),(302,9187564043226314039467),(308,11289668611578937106450),(310,34456525915544701768908806),(312,981870488257912892),(317,810742502202245148),(319,136901815525536),(320,1080983763511099452),(331,1080977167783157775),(335,4243016879570935824406),(337,119860592615502),(349,8043618164836046995478),(353,12147884065),(355,1753174),(363,247614909260620715815583432710),(365,9187559539076595622088),(366,7718191139),(367,4243233078744281964594),(368,8486430115491096485970),(369,1837523629454778400),(370,143617366974359995321851920390),(373,107212048482320),(377,1035930181090795534),(383,32989308665867),(385,9187564043223227007144),(399,1117024659453141020),(407,12214255649),(408,262466865186225991416331452422),(409,4464630041924447559718),(410,79172958298215),(411,4243233078744281899050),(415,127008090284239),(421,43433863675930),(426,1040445325591035990),(427,463901001343385614),(428,14942272553111632740374),(429,284757040001736913736708653078),(431,517972787127312463),(432,1304750141783338864900972575304476807391461403),(434,43433863626774),(435,3691274262),(437,12027664488512367419398),(438,12027736546106405347334),(440,9187577483647861055495),(442,119859250954267),(447,1040455773166362759),(448,8523413693231168536710),(449,1080983767000743968),(457,544999333499256905),(460,981886985562406939),(464,128106460143714),(468,58829979664395),(469,12175256455500821782538),(473,131951059927073),(474,247604632505755320172889169930),(475,119860459298954),(477,1486237360290619402),(488,72544072590571531473723507),(505,2373296965571504171608923126775818),(510,517963990832963606),(515,113262784274447),(516,12470404365078758055954),(517,1080927140004552803),(519,1187886),(523,981902380739747955),(524,9187406389744115245071),(525,517963990765412367),(526,34156102457737450050936866),(528,8043708243432174190624),(530,297140067799297413374777327688),(531,8855364958479628582934),(533,264949393471234821048244518918),(534,1787947744971800582),(535,136901748498592),(536,614090803558139176332473483398),(537,56631425966121),(538,1823976541990764550),(539,9187564043226314096814),(540,1841990940500246534),(541,8486434621845811880075),(542,9150666050922062151730),(546,544998784414605372),(551,15089828484155839725578),(552,1747451636638908488),(554,1751918947952836614),(572,1769933346462318598),(573,8486430078658799058986),(574,963856092365529116),(577,63228495716405),(579,1824007879146037254),(581,1842004685469474822),(582,17531121683048928624328710),(583,9187577558973267247304),(588,19109640261642872821061423401869131782),(591,1819518574713471015),(592,224307083714632),(600,14362001441),(605,16107814958),(608,103366241181856),(609,819750799357165583),(612,101716839465128),(617,194620672491619),(618,1751930493898776586),(619,1035930176594927674),(620,1859699),(627,1837523629521862681),(628,1837523629521952844),(630,193132550029904561722414415878),(632,5755929149781794578492),(634,1035927977571672118),(636,1974318),(647,47832447057934),(648,56628540203025),(650,13282160193960348811304),(651,108807751488354105707266086),(654,69823509831548701609443443),(656,12080783472),(658,119861129666661),(659,1080992019110232232),(660,32342455289248690274164770),(661,9150666051479267508390),(663,1472695771055865862),(667,1040449725315375251),(670,62266542416893019322269718),(672,16174710838),(675,15089648340169805389834),(676,119861197529289),(677,94569275457569),(678,62129588420682),(682,1117012560395837527),(683,47832447205414),(691,126455918223462),(692,136904701190259),(693,1080943082922696719),(695,1794162),(696,927827291252867150),(697,247605539200129040543652315146),(698,134704402956403),(701,247614002861602096447494873094),(702,1532018),(707,16175136971),(708,7637591614294267093030),(712,9187460451637516640371),(720,72544035498868367010684970),(721,8855473083360102178855),(725,1080930438875078768),(730,1117005965138223182),(733,7785373756),(734,8043618185727237685262),(739,14315123789751604543522),(745,66528171884635),(748,517976086736068650),(750,1859771),(757,3186995),(770,1035908187906162790),(771,136904768463029),(779,3187027),(790,7969961796231957798986),(791,1103481976277581939),(793,80273610948714),(795,544998784414605403),(797,1085495067438137511),(798,134704335847539),(803,1080977166843887658),(807,7600900817820719300686),(820,1116996623987441784),(822,66528171884636),(829,1121523862913581171),(832,517961789863288870),(836,69823509827029160740732951),(839,8486340006663701348390),(842,69520097636354958578630703),(847,4243233054552609906714),(851,819735405792378934),(859,544998782937825309),(862,7158178969948368552070),(864,136354072559709),(868,409875398537773085),(875,8194969976183617383572034726232103),(880,1384494),(881,101712946692200),(891,1080983769819512859),(917,131953610326070),(924,13892698187),(926,517946396431958042),(938,481941788937347119),(974,1117019161626460249),(975,8043744299717789376590),(976,1117024659184681049),(977,50031738748950),(979,113813010899089),(985,594245071879327059109264850984),(993,56628540203050),(997,13892698183),(999,8855486620552029077654),(1001,58827831894030),(1006,66528037666857),(1010,3691192334),(1011,131955221250102),(1012,136904768675993),(1014,707150362641645626),(1017,1117010367546597430),(1023,127008023109774),(1024,4243215053349246623782),(1028,544997684231585830),(1030,1035930179346415643),(1034,481918149437284378),(1038,119856432029786),(1040,58829979639837),(1047,481917598876090382),(1051,66528171753532),(1052,463924642386993199),(1053,7785512989),(1055,16107814929),(1060,517946946456313882),(1065,62129588371516),(1083,66528171720760),(1084,6107578442),(1086,12147990681),(1099,5905842205),(1100,6107627552),(1101,102816686514329),(1108,47832447057946),(1112,7584178280),(1114,1040455772629491847),(1118,891353100192596835057327996998),(1119,896312544523829383),(1128,544998784414605404),(1137,63779258589276),(1138,851280396406726710),(1176,8560329705972183711912),(1180,968382784086392978),(1182,14563377184),(1185,136904768684185),(1186,128100017422374),(1190,7158124910807975280774),(1215,517973337956999210),(1219,522480785875066930),(1220,113259361722383),(1221,43433863675926),(1222,56628540203022),(1233,837768498281513018),(1234,1080977170065604742),(1237,56826413423925238221193362),(1239,127008760971335),(1242,131956026753114),(1253,14631010397),(1254,9150566958538603757600),(1258,56826413423925238221193367),(1265,1044962120163614886),(1271,517972787932479526),(1274,136353804386393),(1280,981898531710288010),(1283,136901748301977),(1288,927841582420713487),(1292,517972787999858726),(1321,1116992770998689846),(1331,517946396499173398),(1332,98967590600810),(1334,927840490828922958),(1339,837769589873303595),(1340,8486186851289478258711),(1342,1035926881885814886),(1345,47832514355238),(1351,25840670949393),(1364,1121530463808970936),(1365,62129588420650),(1378,58827831894054),(1379,2029367053930761338907),(1380,481918149437308975),(1410,119856431865872),(1412,1080983767806246939),(1415,274752016016957454),(1418,981902378725490711),(1421,6107537434),(1429,50033618018336),(1432,131955220652110),(1434,131955221282874),(1435,1080962878159519856),(1438,102265050841121),(1439,4243233079294842822703),(1441,10470162465),(1448,131953543463056),(1455,981883686357368922),(1457,98967322034209),(1467,810742502202146832),(1468,837748699420811279),(1472,927827291051507744),(1478,10201727009),(1481,131955220684904),(1484,1080977166441234492),(1497,990887036314665108)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x17438884cb07f9 0x12c4016832f01d2 0x1760418021000a 0x904122823d0a95) (w 0x174041c02100ff 0x1f4c269849880bb 0xa3c2b0408d845a 0x188c3e9808d09a6)) (q (w 0x1a040e181bd0916 0xad40b3812d06ce 0x3a427582650a7a 0x14258802d065e) (w 0x17459a805d0042 0x174041805080bb 0x10d431186d680bb 0xbf4096848b03f6))) (q (q (w 0x9944248ac905fe 0x2c3a046c1c30326 0x144046829f02ce 0x3a415a868100fe) (w 0xcbc13280050962 0x2362758021005a 0x2340c082570c85 0x15bc02ec02100ba)) (q (w 0xf7c1d18088811b 0x1d94087409d84c6 0x3a409a86f706ce 0xcbc059c0050962) (w 0x1f404e40c3805a 0x5cc02280710102 0x3a427580c3013b 0x23400284b1065e)))) (q (q (q (w 0x104016805d00a2 0x1072061c0830042 0x109c1b281990e8e 0x1425880e90166) (w 0xb41978041011a 0x23602880c30042 0x19604680c300c9 0xcc07484eb0139)) (q (w 0xb419780050962 0x84020805100ba 0x23612b898880bb 0x3a402e803302e6) (w 0x14258802d065e 0x20c02880650042 0x21f412889a28067 0x6dc0c086430496))) (q (q (w 0x84019805d967a 0x1c0c53b8aaa8043 0x14a2019c4f50e02 0x2b1c0c981c50ee6) (w 0xcc032c2650d3e 0xb402b40338406 0x84016803280af 0x1dcc20e40338032)) (q (w 0x144019856e8107 0x20e0418788813b 0x2ce101835706ce 0x1140cb87550105) (w 0xb419780b302ce 0x11409c88148107 0x1be435285bd0f46 0xcc00c802d0732))))) (q (q (q (q (w 0x1072019c09d00a2 0x4d437b86b90eca 0x30e07a876c8167 0x5b402282b11589) (w 0x14400c80330166 0x3a40414033813a 0xcc00284b1065e 0x64010802d00a2)) (q (w 0x214c1fd81e48067 0xbec17c83a30aca 0x1bfc27a85d90a9a 0x1c0c00c856f0246) (w 0x782041c02d0042 0x1f9c04ec3e3117e 0x17642a681f90746 0x1bfc019801909ea))) (q (q (w 0x1c4010802d0e06 0x20e041816f0ade 0x12ac2308061058d 0x1be41cc88991656) (w 0x159a041c02d0106 0x84406867510fa 0x158421184088167 0x2cc26880c98aca)) (q (w 0x39406d848b0c36 0x994096813501d2 0x7fc4bf40b38332 0x13442b0849f0a76) (w 0xae400e8435019a 0x664059817114ce 0x9940968131044e 0x18641b88000803b)))) (q (q (q (w 0xfcc2bb84230812 0x13440c885650ac2 0x743c486c7087a 0x4c409a802104ca) (w 0xcc00c856f025a 0xeec299401d8106 0x128414083e905f2 0x2ce29c87650c2a)) (q (w 0x3940b8807503e1 0x1ae41fa80b30916 0x4d4098801d0dee 0x7604180330032) (w 0x1d63c687cf0fd1 0x1d42bc851300bd 0x19d418a85c70482 0x13443c482c70ee6))) (q (q (w 0x115400086190192 0x1cf410c8195040e 0x12442b7884904ca 0x1d607a876880bf) (w 0x21e21685cf010d 0x21c02580490a65 0x250a059c16f0a72 0x83417882450052)) (q (w 0x2ca014c0d5005a 0x38411380190332 0x17c061816d01ca 0x35407080e501b6) (w 0x74454816d058e 0x8404180330032 0x202200ec03300fe 0x3940e48171003e)))))) (q (q (q (q (q (w 0xce02b8050803f 0xf6002803d0961 0x1ca02bc2470039 0x80c032405f805a) (w 0xd5c3b440658042 0xaea039c16b0ade 0x80c09a80730ade 0x19602880650042)) (q (w 0x1140b682b10455 0x95c028820300ca 0x20bc12b84c280cb 0x3aa039c051005a) (w 0x262c171804f05ae 0x4b424586150756 0x1a9437d81350262 0x80c37f897f077a))) (q (q (w 0x14a027c021005a 0x1cc0e3804f04ae 0x14410184f50a6a 0xb401080650dfe) (w 0x13c032805e809f 0xa2408f816e80a7 0x11440a816d0146 0x194352804f00a6)) (q (w 0xb400c805700a2 0x91c019404f803a 0x8b2019c01d009e 0x1d2a029c20302ce) (w 0x1f43aa80890e72 0xd9413180710102 0x144029804502e6 0x8400e8019048e)))) (q (q (q (w 0xcbc00284b101d2 0x76019804f005a 0x1a3c50c838d06d5 0x14d2019c7190e2e) (w 0xd8424981a3091a 0xac42b085650192 0x183459a83cf0066 0x38400084790c32)) (q (w 0x1aa438980e901ca 0x135c02686ef0e2e 0x7459a40018e32 0x1ac13380d28067) (w 0x13411386a90016 0x1c640b8804309ae 0x34a005c3cf0e2e 0xf3c00587110056))) (q (q (w 0x40b880430066 0x1c5c35484d7009a 0x8401687190dde 0x6113801d0e36) (w 0x226438f83f5022d 0x3a416387130052 0xb437780db0cca 0x2e41dc801d0e22)) (q (w 0x4cc21c8b350a92 0x1c441ba80270312 0x15bc07082c70cca 0x35407480e501b6) (w 0xb437786a90e16 0x2e000801d0e36 0x13b41f7801f0849 0xfe444c84ab07ea))))) (q (q (q (q (w 0x15bc388802b0a72 0x5c40238b35079e 0x1aa438980010016 0x8401686ef0e2e) (w 0x89c00e871b0e32 0x39407080b28003 0x1aa4113800102da 0x1c6c01687190dde)) (q (w 0x14bc1b54001803a 0x2e07480e501c2 0x204133825f0855 0x199200fc1710572) (w 0x3a406d82c70fd2 0x142c38f85d9003e 0x1c4c34a83330a0a 0xb437781c50e32))) (q (q (w 0x263200fc0210e2e 0x1bbc38b802782d6 0x3d400e8021005a 0x3a4163856f0e22) (w 0x14400f802d0dde 0xa600e871b0002 0x20403e828704d9 0x5b40b882b9056e)) (q (w 0x1440e2801f0052 0xb437787170002 0x17400e871b0042 0x2de41794001803a) (w 0x4010802d04ae 0x600084f9003a 0x1d2c3a98579130d 0x7e21e83e9003b)))) (q (q (q (w 0x27d4230833f0f39 0xa611283028043 0x772019c1a10861 0x75c0284045844e) (w 0x14e11d8050809f 0x14202bc20f00a1 0x23c028405d8472 0x19611a805080bf)) (q (w 0x142035c23300a1 0x89c4984073847a 0x2260f080508107 0x76a047c94d00a1) (w 0x1e9c02840b3844e 0x30e1138b508173 0x142064c227086d 0xdfc02840cd839e))) (q (q (w 0x3ae113813e819f 0x77a07bc2270421 0x8dc0284105844e 0x42621d8050820f) (w 0x142048c09100a1 0x1af40284035806a 0x44e3448050821f 0x14205bc0b700a1)) (q (w 0x9740284115916a 0x27604e8050822f 0x12c2028c07f00a1 0x1ac401e407f800a) (w 0x214a08cc74f0ea6 0x136c2b0411b8966 0xfa43a3411d89c2 0x4862058788823f))))))) (q (q (q (q (q (q (w 0xf7c1ae89450b0d 0x146431d412987c2 0x2e605c8640825b 0xf7a098c4d90191) (w 0x14fc3d941358b0e 0x4f617b80008273 0x191a09fc5d90f19 0x5260e884d107d2)) (q (w 0x56429a83d303d5 0x1b1c3bd874f0242 0x1e5a0a4c1490e06 0x5419a413f827e) (w 0x54619981bb00a6 0x2e4a0abc5b10001 0x4e20acc1d10a0e 0x97c41d813988da))) (q (q (w 0xf941f3889702ca 0x1e24090843d0b56 0x5660ac87030e9e 0x20b3c2750001) (w 0xc9c00041798642 0x5fe185800082fb 0x20a1c1430001 0x4ec00041418282)) (q (w 0x60618680008277 0x20c2c3250001 0xc3c0004137826e 0x64e09e82688323) (w 0x20cbc57d0001 0x2b40004199860e 0x15e02b8000815b 0x20cec3230001)))) (q (q (q (w 0xca400041a1860a 0x69e09e87ec8347 0x20d4c13d0919 0x275400041b19272) (w 0x6e64d58000836f 0x20e1c9e30001 0x4f42b941cb940e 0x73e2ee8000839b)) (q (w 0x20e8c6690001 0x193c00041d79136 0x6b60d6800083b7 0x20a3c1470001) (w 0x4f417241098212 0x77e217800083bb 0x2048c0910001 0x43c0004035806a))) (q (q (w 0x60888000821f 0x1592088c13d0435 0x38405180a509ea 0x1e340ea87528147) (w 0x1ec17087f308ce 0x13d4529855e814b 0x862ec8020827b 0x1e820eacb0511a1)) (q (w 0xfe40ea40218042 0xe4c1f8813883c3 0x25fc4f788990382 0x1c0c2d586550242) (w 0xd740f087890eda 0x1940ec83e1050a 0x6409f840f0dc2 0x1da209cc1f9015a))))) (q (q (q (q (w 0x176437f41c18c6e 0x4e60ab813883c3 0x3741ae806507c1 0x1fc020813f08ce) (w 0x1060fc81570272 0x96c0a3840f1399 0x4fc0a4831f003e 0x100c58a80c4803f)) (q (w 0x1403f80a508ce 0x6409f801f014b 0x7e0ab81f90082 0x642020c1510381) (w 0x10f42dd825b0622 0x64020876d0b56 0x96c0d740c58122 0xc7c0c28191081e))) (q (q (w 0x64052809102b2 0x55c00f80c50122 0x2460c0801f832e 0x2264072841f0af5) (w 0xe4c2af82b109e6 0x4840b68b1b1152 0x1db438185ab087a 0x64020877b0f12)) (q (w 0x24401a83cf0246 0x7e0cb8157003e 0x6420780410765 0x24400f8197006a) (w 0xcdc3a7401f82ae 0x12ea020c7890eda 0x27c58a401f803e 0x1db2048c07b02da)))) (q (q (q (w 0x113420186b901de 0x7b41f0801706ba 0x2ec038804708ca 0x5e29280e90a1e) (w 0x39c35280d30e05 0x22a40b7804b01c6 0x24603d809102da 0xe8c04e80151039)) (q (w 0x13442ec854d03f2 0x563b687690ed6 0x176442982190351 0xfec43c82dd0662) (w 0x12ac1f7846108b6 0x5c406a80e51132 0x276099812f079e 0x72443c88010571))) (q (q (w 0x1b0c1ef80870746 0xdec04481f90bb2 0x1c40b583e106ba 0x54099812f013a) (w 0x11842bb848e810f 0x14e444c84ab0b6e 0xe8c05c40898f0e 0x1c0427a854d07f2)) (q (w 0x164400a8089010e 0x22631288bc810f 0x22204ec4d50016 0x10c1f0845506ba) (w 0xe3c04e817100e2 0x1c0c090878f1132 0x21c363877b0f12 0xf3c2ca812f0266)))))) (q (q (q (q (q (w 0x21e00a80f5002a 0x64c1d285eb08a1 0x157c23284630516 0x13d444c82df0a9a) (w 0x5c09787030e02 0x149404880df0806 0xf3c00a808700f6 0x65c00f81570212)) (q (w 0x5e598847a802b 0x5c1f480410f1d 0x7342858024803f 0x134410c82910afe) (w 0x2cc43a68b990b6e 0x47c1f483ef0e96 0x442012c1330956 0x4843a7878f02d2))) (q (q (w 0x3d40978133004a 0xf4c05e40258882 0x4bc0998495089a 0x40c20180e90a1e) (w 0x7c0ca802500f6 0x26d4255883f071e 0x540cb87e703de 0x5627c805102ae)) (q (w 0x7e1f083a10269 0x9609d81370355 0x113a020c4d1003d 0x22c27483a902d6) (w 0x560168014810f 0x1db43b485d90ed5 0x1c040f087028113 0x1c0422287028117)))) (q (q (q (w 0x1b840ec40918e0e 0x1e1a04fc0ad03be 0x22400b80f106be 0x2c244718698814b) (w 0x5bc00d816c8173 0x5040a186048037 0x100c074844c817b 0x1ec06e85550fe6)) (q (w 0xf8402e8502818b 0x136407680c506ba 0x12ec0cb801502ae 0x5e40ce806680bb) (w 0x68c0be806681a7 0x41c069852a80cf 0x5402e8191039e 0x103c233838281a7))) (q (q (w 0x3b403d803502ae 0x12ec02e801509b2 0xce403984c8806b 0x1b840d0803502ea) (w 0x17627c819701a6 0x1a12069c0f30de9 0x1c0437a86f91042 0x3a4068805281bf)) (q (w 0x1a12033c8e500ce 0x5b4074811301ae 0x4ec01940d780f6 0x23a019c015026e) (w 0x13e401a4095812a 0x38e0bd831e806b 0x38c00a80af0065 0x13e402e803509b2))))) (q (q (q (q (w 0x105a019c02d032e 0x59c15480c10b1a 0xd40e580fe806b 0x1541db40358196) (w 0x3fc06083df0126 0x59c065803502a6 0x1daa01ac19902ae 0x15dc05c812b11c6)) (q (w 0x2c2406e84610b52 0x55c4e5807b01ae 0x136406681d905d2 0x59c02b8035015a) (w 0x2b406681d9021e 0x1364035850306ba 0x5403280330ffe 0x22c43b640358976))) (q (q (w 0x3a422684030ed6 0x1ec282835d01a6 0x33c27e850302ae 0x136400a804f022a) (w 0xd40ba809e80ab 0xd60c0803300aa 0x15628e83d101f5 0x29a45af811b04f5)) (q (w 0xc440338221166e 0x15403d81070372 0x540ab8035039e 0x18bc14a803e80af) (w 0x17c02981790322 0x5401980570356 0x272c49e403f806a 0x41c039801080af)))) (q (q (q (w 0x17601f801509b2 0xa9402bc0570b51 0x59c0c8817d053a 0xd4019803f00ba) (w 0x6140dc403f82ae 0x17e0aa816080bb 0x116c0c3846100de 0x34a032c1a30066)) (q (w 0xe040dd80678aae 0x2c4032806b80f6 0x6440db825b017e 0x41c02e80110346) (w 0x55c01a801509b2 0x3404a405d807e 0x42006c40f033a 0x116a006c00d0442))) (q (q (w 0x6440db80bf127a 0x41c02e89cb001a 0xfc01a801509b2 0x340c8401182ae) (w 0x5426c8107007e 0x96c033400d806a 0x1ec1c081bb001a 0x55c00a84d90022)) (q (w 0x1a402f400d807e 0x11840c8819f030e 0xa5403580330b52 0x96c0b382990536) (w 0x55c00a817d0322 0xfc01a800d039e 0xfe287807a8023 0x64414d829500ad)))))))) (q (q (q (q (q (q (q (w 0x55c006801102f2 0x342006c0350066 0x1a9c047807b01d2 0x5409b813b00aa) (w 0x46006815709b2 0x35a02ac53700a9 0x55c008805502fe 0x34091801509b2)) (q (w 0xe9c4d783d68023 0x76c0cd863303a6 0x5409b813b034e 0x154039814480ab) (w 0x4400a84d9020e 0x26d202ac00d02ae 0x22a403d812301ea 0x154012812301be))) (q (q (w 0x36006801102ae 0x13c02981cf005d 0x44028800c8023 0x360cb8015006a) (w 0x4600a81ad0051 0xa614d82951551 0x9409682c30841 0xec23080290322)) (q (w 0x13c0088607016e 0x13640ab81c3022e 0xcc00681970a32 0x3aa006c02d002a) (w 0x842664011833a 0x6340c589cb0032 0x440ab821f02ea 0x7542b5401183f2)))) (q (q (q (w 0x168c09f823100ee 0x3400881570032 0x55c054401183f2 0x2141ab87870a72) (w 0x22c00ac0170b42 0x4600881f9001a 0x123c09585770171 0x11f200bc59100c2)) (q (w 0x118400b807b0d92 0x6340c589cb099a 0x5e0ba80890116 0x9fc00b85a30455) (w 0x340fc81570332 0x7e404580150022 0x9c400c4011801a 0x1114278876a802b))) (q (q (w 0x1e342888658802f 0x9612881d08043 0x9400b86b70ed9 0x55c1888185063e) (w 0x9441258100804b 0x9601280298322 0x195200bc0170041 0x15ac3b6803382be)) (q (w 0x614048831f002e 0x11841c140178622 0x3e403f807b08b6 0x15e40108a52806b) (w 0x6dc12d80bf006a 0x55c01280170322 0x5200bc00d0022 0x148400ac1850622))))) (q (q (q (q (w 0xacc53c82b48043 0x55c0108028804b 0x1db4019869a8043 0x560c280150ad6) (w 0xa617781f30cf5 0xb6c29385750b4d 0x1caa019cbb3021a 0x72c01982cb004a)) (q (w 0x14e406c88e28067 0xd617880071396 0x1cac19c82cb0049 0x26343c44025831e) (w 0x9401a856b0e06 0x2c401481010066 0x540c881b904b6 0x4400b81570042))) (q (q (w 0x9c0b74011801a 0x954328401582e2 0x97c16682b2802f 0x594215822a8043) (w 0x743a384d104ce 0x20404281290e9a 0x714010801500e2 0x95c32c401d801a)) (q (w 0x3400e898d00ee 0x185c2438408803b 0xe5428a86250c52 0x21dc2cd8563083e) (w 0x15e40de82af0562 0x9e117802581ca 0x5c4287816f0146 0x6d43a540298d7e)))) (q (q (q (w 0x1e340148071010a 0x762a7800d003a 0x10c29f804b0141 0xa61ab897f0a6a) (w 0x20dc2dc83c300d9 0xce05581dd0512 0xcc0e3802313dd 0x15840b8816f009a)) (q (w 0x6d450840238726 0x294c380802300e2 0x1bfc09e84f50e0e 0x3400e86a50df6) (w 0x79c54140238022 0x13bc28b838d06d6 0x5a019c1c51072 0x714094401780ee))) (q (q (w 0x10e0068071006b 0x10cc014c42b0051 0xadc15c80a7050e 0x27bc1c6809d02da) (w 0x1d1c35884d1167e 0x21403e80430e9a 0x153c0e280150102 0x16a2021c00d0b2a)) (q (w 0x120422d863d05e2 0x35406d807b0cea 0x12e02181710a1e 0x5c328824f14f9) (w 0x34021804b00ee 0x284200bc0110046 0x1502011c0710082 0x2dda00bc011002e)))))) (q (q (q (q (q (w 0x1dc126825704a6 0x106006832f131a 0x104126825314f9 0x139a008c0170022) (w 0x6200bc3ef024e 0xccc33e40418bb2 0x36c0618019031a 0x96c14a83390572)) (q (w 0x5e402081f90322 0x2040144041838a 0x10f400a816504ce 0x1dec3cb81210f1e) (w 0x5614280410d8e 0x14e40ab85d30111 0x1da2014c7890f0e 0x171c0ab84d506b2))) (q (q (w 0xa40fe8205034a 0x1e1c3c685390fba 0x5435f87730f12 0x1f2c20c4015850a) (w 0xa60e2898d13de 0x11c092854709cd 0x5dc0c183ef0fca 0x1dcc3c486750d2e)) (q (w 0x62c00380290d7e 0x77c061809b031a 0xe340054007802a 0x15842d48a52802b) (w 0x64412d829b052a 0xc40bc808b03f2 0x44006800709ea 0xa60708058800f)))) (q (q (q (w 0x7f410281bd0769 0x106116822f02e2 0x10403b82570ca1 0x1dcc35f8285001a) (w 0x1063c380070022 0x18ac01984d10131 0x21403b84390c1e 0x7142a780290102)) (q (w 0x263402481950b2a 0x7400680410f86 0x28c0df401d800e 0x8bc0b8820503fa) (w 0x8c3804029845a 0x1bfc37d82850052 0x34003801d0e02 0x95c16140078022))) (q (q (w 0x64200ec0070022 0x292011c1790982 0x7e407b80e901d6 0xcbc00e81b30046) (w 0x44003817500fe 0x92c5364007801a 0x11401b401184a2 0x1d200ec03904a2)) (q (w 0x194433a801d017a 0x354547834b0e96 0x5bc038816d01b6 0x48c00688a900f6) (w 0x8e01a800c803b 0x48441c801509dd 0x1972014c1c50d8e 0xd74005845d0902))))) (q (q (q (q (w 0x6459f89ef0a12 0x2e0e280db01aa 0x120c26e850b0855 0x134459f8333027e) (w 0x8c014800b0032 0x5b4051801b0696 0x1ec0b7807d00e2 0x740e281231152)) (q (w 0x27ba005c00d000e 0x1d343588b3f002a 0xd2c00e81c50016 0x48c0b7807d02da) (w 0x1622005c00d000e 0x1c0c045854d0452 0x1c438086ff09ea 0x5bc37a8071003e))) (q (q (w 0x2c27a86ff0696 0x2e00680070246 0x3200ac8a906a9 0x72c33c401b820a) (w 0x5bc0ab83e91612 0x1d1200ec17101b6 0x72c0ab83fb0ae2 0x74335848108b6)) (q (w 0x143c06a80db00f6 0x77c008401d82e2 0x2e0400b81768023 0x6340c5866b0d1a) (w 0xa5c3a386b10022 0x744c48081010a 0x9c3cb4017801a 0x38407e84eb07d2)))) (q (q (q (w 0x340b7850f02e2 0x5740638000803b 0x53c188868d0312 0x19ac33685b9094a) (w 0x7459885b50ea6 0x5c40b780db0246 0x19b40ab82a28003 0x404287531662)) (q (w 0x6006800b002e 0xe9c26684610c59 0x10aa00bc7710d82 0x8416782ad023a) (w 0x15e4012859b0462 0x14140ab8019002e 0x153c27582530106 0x3407e816f0192))) (q (q (w 0x5c407280e101aa 0x5e26c850f00f6 0x38400b80270ea5 0x5c4287816f01fa) (w 0x1364064854f09d6 0x2c000808d001a 0x6c01f4001801a 0xd6c3b6401789b2)) (q (w 0xdb416e852e803b 0x15541c584430056 0x7e03d80bb018a 0x55c45886c70039) (w 0x13ac2b480830a0a 0x55c00f401d879e 0x20403e83cf09d6 0x540b58019003a))))))) (q (q (q (q (q (w 0x136400d807b00e2 0x340058001002e 0x3a41e7801e802b 0x55c040807d00f6) (w 0x5406484eb02e2 0x1364082807b01d2 0x6006800b0002 0xfbc0434015812e)) (q (w 0x2264255840306b6 0x1a9427581570df2 0x1ec38183cf0df6 0x543808031067e) (w 0x16a00bc0010016 0x1c1c03d87f302c6 0x5c2a7813114a6 0x40188015067e))) (q (q (w 0xb4006800b09d6 0x2e0318b428003 0x77c00581cb16c5 0xd7c348400b82ea) (w 0x214c3b540158d32 0x54095814b029a 0x143cf820906ca 0x15a4005401580fe)) (q (w 0x1b8a00cc001002f 0xd7427d83390a0a 0x142bc8175018a 0x6405a8015030a) (w 0x1fc19780e902ae 0x5626c800d0002 0x400cc2570215 0x4643a54015802a)))) (q (q (q (w 0x5cc4c480850022 0x1fc19780e902ea 0x1c091800d0002 0xb40008019002a) (w 0x56128800a8023 0x56c001802f1401 0x3141ae84d90166 0x1400b802d0022)) (q (w 0xe006800102ae 0xbbc5a181d71719 0x1dc2002c00b002a 0x1ae43b4876d007a) (w 0x3a40b980050836 0x48c03f802d065e 0x55c001802d000e 0x65c00080190002))) (q (q (w 0x2001c0090003 0x3c00040058686 0x260098000800f 0x2692005c3450001) (w 0x1e00180070012 0x6c2006c03b05d5 0x1c9c03f817101aa 0x2600080050012)) (q (w 0x1c39180790019 0x22001c0030002 0x65a003c001080e 0x1cd4391800d86be) (w 0x1c0ab87290002 0xc00440078002 0x343944003800e 0x1c8c39a800302ae))))) (w 0x1400583db0002 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H4 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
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
  intro h15 h31 h40 h48 h55 h59 h61 h62 h79 h88 h95 h96 h112 h117 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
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
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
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
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1037,Z2070,Z3633⟩,⟨(R u15 Z317 15),Z1286,Z2259,Z3942⟩,⟨(R Z563 u79 79),(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R Z2645 u119 119) u123 123),(R Z4045 u117 117)⟩,⟨(R u48 (R u15 Z786 15) 48),Z1794,(R u62 Z2972 62),Z4148⟩⟩,⟨⟨(R u1 Z102 1),(R u88 (R u82 Z1113 82) 88),(R u34 Z2122 34),Z3773⟩,⟨(R u1 Z411 1),(R u82 Z1329 82),(R u125 Z2319 125),Z3981⟩,⟨Z617,(R u96 Z1527 96),Z2682,Z4079⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1841 98),Z3111,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨Z185,(R u96 (R u88 Z1213 88) 96),Z2170,Z3901⟩,⟨Z455,Z1381,(R (R Z2378 u112 112) u126 126),Z4006⟩,⟨Z663,(R u34 (R u1 Z1669 1) 34),(R u62 Z2767 62),Z4100⟩,⟨Z926,(R u40 (R u34 Z1917 34) 40),Z3318,Z926⟩⟩,⟨⟨(R u65 Z239 65),Z1242,Z2223,Z3922⟩,⟨(R u15 Z524 15),(R u96 Z1427 96),(R u34 (R u18 Z2561 18) 34),Z4026⟩,⟨Z722,Z1754,(R (R (R Z2934 u59 59) u61 61) u185 185),Z4121⟩,⟨Z967,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3505,Z967⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1044,Z2086,Z3641⟩,⟨Z330,(R u18 Z1293 18),(R Z2271 u112 112),Z3947⟩,⟨(R Z588 u140 140),(R u125 Z1491 125),Z2653,Z4051⟩,⟨(R u96 Z815 96),(R u40 (R u34 Z1800 34) 40),Z2994,Z4154⟩⟩,⟨⟨(R u65 Z118 65),Z1141,(R u34 Z2135 34),Z3799⟩,⟨(R u1 Z424 1),Z1337,(R u48 Z2331 48),Z3985⟩,⟨(R u15 Z621 15),Z1534,Z2697,Z4084⟩,⟨(R u82 Z902 82),Z1872,(R (R Z3120 u123 123) u128 128),(R u82 Z902 82)⟩⟩,⟨⟨(R u1 Z206 1),(R u88 Z1218 88),(R (R (R Z2193 u47 47) u59 59) u171 171),Z3907⟩,⟨Z489,(R (R Z1393 u95 95) u123 123),(R u48 (R u40 Z2450 40) 48),Z4010⟩,⟨Z671,(R u98 (R u65 Z1695 65) 98),Z2795,Z4107⟩,⟨Z937,(R u98 Z1938 98),Z3325,Z937⟩⟩,⟨⟨Z282,Z1256,(R u48 Z2230 48),Z3927⟩,⟨(R u15 Z531 15),(R u96 Z1433 96),(R u98 (R u82 Z2587 82) 98),Z4030⟩,⟨(R u15 Z729 15),Z1766,(R u125 Z2944 125),Z4127⟩,⟨(R u88 (R u82 Z997 82) 88),(R u48 (R u40 Z2019 40) 48),Z3524,(R u88 (R u82 Z997 82) 88)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1071 u117 117),Z2097,Z3661⟩,⟨Z345,(R u18 Z1306 18),Z2276,Z3951⟩,⟨Z598,Z1500,Z2664,Z4055⟩,⟨Z830,(R u40 (R u34 Z1811 34) 40),(R Z3016 u126 126),(R Z4159 u117 117)⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1155 u31 31) u55 55) u151 151),(R u98 Z2152 98),Z3848⟩,⟨(R u65 Z440 65),Z1355,(R u62 Z2337 62),Z3993⟩,⟨(R u15 Z632 15),(R u96 (R u88 Z1643 88) 96),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4092⟩,⟨(R u82 Z909 82),Z1880,(R u127 (R u125 Z3166 125) 127),(R u82 Z909 82)⟩⟩,⟨⟨(R u1 Z213 1),(R u96 (R u88 Z1225 88) 96),Z2200,Z3912⟩,⟨(R Z509 u66 66),Z1404,Z2499,Z4014⟩,⟨(R Z694 u142 142),(R u98 Z1735 98),(R u40 Z2871 40),Z4111⟩,⟨Z952,(R u40 Z1959 40),Z3412,Z952⟩⟩,⟨⟨Z300,Z1264,(R u48 Z2240 48),Z3932⟩,⟨Z546,(R u96 Z1439 96),(R (R (R Z2619 u55 55) u59 59) u179 179),Z4036⟩,⟨(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),Z1777,(R u125 Z2956 125),Z4131⟩,⟨(R u88 (R u82 Z1008 82) 88),(R u48 (R u40 Z2026 40) 48),Z3581,(R u88 (R u82 Z1008 82) 88)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u18 Z1081 18),Z2112,Z3703⟩,⟨(R u88 Z385 88),(R u82 Z1322 82),(R (R (R Z2300 u47 47) u61 61) u173 173),(R Z3956 u117 117)⟩,⟨Z613,(R u62 Z1509 62),Z2678,(R Z4060 u117 117)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1828 98),(R (R (R Z3092 u59 59) u64 64) u188 188),Z4165⟩⟩,⟨⟨Z172,Z1167,(R u98 Z2160 98),Z3895⟩,⟨(R u65 Z447 65),(R (R (R Z1367 u31 31) u59 59) u155 155),(R u62 (R u48 Z2345 48) 62),Z3997⟩,⟨Z651,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R u62 Z2755 62),Z4096⟩,⟨(R u82 (R Z916 u66 66) 82),Z1905,(R (R (R u62 (R Z3199 u61 61) 62) u64 64) u190 190),(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u88 Z1231 88),(R Z2218 u111 111),Z3916⟩,⟨(R u15 Z517 15),Z1423,(R Z2539 u117 117),Z4021⟩,⟨Z718,(R u98 Z1742 98),Z2920,Z4117⟩,⟨Z963,Z1997,Z3491,Z963⟩⟩,⟨⟨(R u15 Z309 15),Z1274,Z2252,Z3936⟩,⟨Z558,Z1455,Z2636,Z4040⟩,⟨(R u15 Z779 15),Z1789,(R u62 Z2966 62),(R Z4144 u117 117)⟩,⟨Z1023,(R u48 (R u40 Z2031 40) 48),Z3601,Z1023⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1038,Z2076,Z3635⟩,⟨(R u15 Z318 15),Z1287,Z2265,Z3943⟩,⟨(R Z564 u79 79),(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R Z2646 u119 119) u123 123),Z4046⟩,⟨(R u48 Z790 48),Z1795,(R u62 Z2977 62),Z4149⟩⟩,⟨⟨(R u1 Z103 1),(R u88 (R u82 Z1114 82) 88),(R u34 Z2125 34),Z3774⟩,⟨(R u1 Z420 1),(R u82 Z1331 82),(R Z2324 u111 111),Z3982⟩,⟨Z618,(R u96 Z1528 96),Z2690,Z4080⟩,⟨(R u18 Z894 18),Z1852,Z3117,(R u18 Z894 18)⟩⟩,⟨⟨(R Z190 u66 66),(R u88 Z1215 88),Z2172,Z3902⟩,⟨Z459,(R (R Z1389 u95 95) u123 123),(R (R Z2379 u112 112) u126 126),(R Z4007 u117 117)⟩,⟨Z664,(R u98 (R u65 Z1689 65) 98),(R u62 Z2768 62),Z4103⟩,⟨Z934,(R u34 Z1922 34),Z3319,Z934⟩⟩,⟨⟨Z275,Z1247,(R u48 Z2224 48),Z3923⟩,⟨(R u15 Z525 15),Z1429,(R u98 (R u82 Z2577 82) 98),Z4027⟩,⟨Z723,Z1763,(R (R (R Z2935 u59 59) u61 61) u185 185),Z4122⟩,⟨(R u18 Z972 18),(R (R Z2010 u111 111) u119 119),Z3506,(R u18 Z972 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1046,Z2088,Z3642⟩,⟨Z333,(R u18 Z1297 18),(R Z2272 u112 112),Z3948⟩,⟨(R Z590 u140 140),(R u125 Z1492 125),Z2654,Z4052⟩,⟨(R u96 Z817 96),(R u34 Z1801 34),Z2995,Z4155⟩⟩,⟨⟨(R u65 Z125 65),(R (R (R (R Z1151 u24 24) u31 31) u55 55) u151 151),(R u98 Z2145 98),Z3800⟩,⟨(R u1 Z426 1),Z1341,(R u62 (R u48 Z2332 48) 62),Z3986⟩,⟨(R u15 Z622 15),(R u96 Z1538 96),Z2699,Z4089⟩,⟨(R u82 Z903 82),Z1874,(R (R Z3122 u123 123) u128 128),(R u82 Z903 82)⟩⟩,⟨⟨(R u1 Z207 1),(R u96 (R u88 Z1222 88) 96),(R (R (R Z2195 u47 47) u59 59) u171 171),Z3908⟩,⟨Z491,Z1394,(R u48 (R u40 Z2453 40) 48),Z4011⟩,⟨Z674,(R u34 Z1723 34),(R (R Z2801 u117 117) u126 126),Z4108⟩,⟨Z940,(R u98 Z1948 98),Z3327,Z940⟩⟩,⟨⟨Z287,Z1259,Z2233,Z3928⟩,⟨Z536,Z1436,Z2594,Z4031⟩,⟨(R u15 Z735 15),Z1768,(R u125 Z2945 125),(R Z4128 u117 117)⟩,⟨(R u82 Z998 82),(R u48 (R u40 Z2020 40) 48),Z3553,(R u82 Z998 82)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1072 u117 117),Z2103,Z3665⟩,⟨(R Z347 u79 79),(R Z1311 u154 154),Z2294,Z3953⟩,⟨Z600,Z1506,Z2665,Z4057⟩,⟨(R u18 (R u1 Z833 1) 18),(R u40 (R u34 Z1812 34) 40),(R Z3017 u126 126),(R Z4160 u117 117)⟩⟩,⟨⟨(R u65 Z129 65),(R u88 Z1156 88),(R u98 Z2154 98),Z3854⟩,⟨(R u65 Z441 65),(R (R (R Z1363 u31 31) u59 59) u155 155),(R u62 Z2339 62),Z3994⟩,⟨(R u15 Z633 15),(R u96 Z1644 96),(R (R (R Z2724 u55 55) u61 61) u181 181),(R Z4093 u117 117)⟩,⟨(R u82 Z910 82),Z1882,(R (R u125 (R Z3175 u117 117) 125) u126 126),(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z221 65),(R u96 (R u88 Z1226 88) 96),Z2205,(R Z3913 u117 117)⟩,⟨(R Z510 u66 66),(R Z1415 u32 32),Z2511,Z4017⟩,⟨Z702,(R u98 Z1736 98),(R (R (R (R Z2881 u24 24) u55 55) u64 64) u184 184),Z4112⟩,⟨Z960,(R u40 Z1962 40),Z3424,Z960⟩⟩,⟨⟨(R u15 Z302 15),Z1265,(R u48 Z2241 48),Z3933⟩,⟨Z547,Z1440,(R (R (R Z2620 u55 55) u59 59) u179 179),Z4037⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),Z1778,(R u125 Z2957 125),Z4141⟩,⟨(R u88 (R u82 Z1009 82) 88),(R u40 Z2027 40),Z3582,(R u88 (R u82 Z1009 82) 88)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1083 18),Z2114,Z3706⟩,⟨(R u88 Z387 88),(R u82 Z1323 82),(R (R (R Z2302 u47 47) u61 61) u173 173),Z3957⟩,⟨Z614,(R u62 Z1510 62),Z2679,Z4061⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1829 98),(R (R (R Z3093 u59 59) u64 64) u188 188),(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨Z175,(R (R Z1181 u95 95) u119 119),(R u98 Z2161 98),Z3896⟩,⟨(R u65 Z449 65),Z1369,Z2362,Z3998⟩,⟨Z652,(R u34 (R u1 Z1663 1) 34),Z2757,Z4097⟩,⟨Z917,(R u40 (R u34 Z1906 34) 40),(R (R (R u62 (R Z3200 u61 61) 62) u64 64) u190 190),Z917⟩⟩,⟨⟨(R u65 Z232 65),Z1235,(R (R Z2219 u111 111) u123 123),Z3918⟩,⟨(R u15 Z518 15),Z1424,(R u34 (R u18 Z2551 18) 34),Z4022⟩,⟨Z719,(R u98 (R Z1745 u66 66) 98),Z2922,Z4118⟩,⟨Z964,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3495,Z964⟩⟩,⟨⟨Z310,Z1277,Z2253,Z3937⟩,⟨(R Z559 u79 79),Z1464,(R (R Z2641 u119 119) u123 123),Z4042⟩,⟨(R u48 (R u15 Z781 15) 48),Z1790,Z2968,Z4145⟩,⟨Z1025,Z2064,Z3604,Z1025⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1039,Z2080,Z3637⟩,⟨(R u15 Z320 15),Z1288,Z2269,Z3944⟩,⟨Z565,(R u125 Z1480 125),Z2647,Z4047⟩,⟨(R u48 Z795 48),Z1796,(R u62 Z2978 62),Z4150⟩⟩,⟨⟨(R u1 Z104 1),(R u88 (R u82 Z1115 82) 88),(R u34 Z2131 34),Z3793⟩,⟨(R u1 Z421 1),(R u82 Z1332 82),Z2329,Z3983⟩,⟨(R u15 Z619 15),(R u96 Z1529 96),Z2691,Z4081⟩,⟨(R u18 (R Z900 u2 2) 18),Z1860,(R (R Z3118 u123 123) u128 128),(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨Z194,(R u96 (R u88 Z1216 88) 96),Z2174,Z3905⟩,⟨(R Z484 u2 2),(R (R Z1390 u95 95) u123 123),(R u48 (R u40 Z2446 40) 48),(R Z4008 u117 117)⟩,⟨(R Z666 u79 79),(R u98 (R u65 Z1692 65) 98),(R u62 Z2773 62),Z4104⟩,⟨Z935,(R u98 Z1936 98),Z3321,Z935⟩⟩,⟨⟨Z277,Z1248,(R u48 Z2228 48),Z3924⟩,⟨(R u15 Z529 15),Z1430,(R u98 (R u82 Z2583 82) 98),Z4028⟩,⟨(R u15 Z725 15),Z1764,(R (R (R Z2938 u59 59) u61 61) u185 185),Z4125⟩,⟨(R u18 Z974 18),(R u48 (R u40 Z2013 40) 48),Z3517,(R u18 Z974 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1051,Z2091,Z3644⟩,⟨Z336,(R u18 Z1299 18),(R Z2274 u112 112),Z3949⟩,⟨Z592,(R u125 Z1493 125),Z2655,Z4053⟩,⟨(R u96 Z820 96),(R u34 Z1802 34),Z3007,Z4156⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R (R Z1153 u24 24) u31 31) u55 55) u151 151),(R u98 Z2148 98),Z3816⟩,⟨(R u65 Z434 65),Z1344,(R u48 Z2333 48),Z3990⟩,⟨(R u15 Z630 15),(R u96 Z1540 96),Z2706,Z4090⟩,⟨(R u82 Z906 82),Z1875,(R u127 (R u125 Z3162 125) 127),(R u82 Z906 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u96 (R u88 Z1223 88) 96),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3910⟩,⟨Z497,Z1398,(R (R (R u48 (R Z2458 u47 47) 48) u64 64) u176 176),Z4012⟩,⟨Z675,(R u34 (R Z1729 u2 2) 34),(R (R Z2804 u117 117) u126 126),(R Z4109 u117 117)⟩,⟨Z948,(R Z1955 u104 104),Z3328,Z948⟩⟩,⟨⟨Z288,Z1260,(R u48 Z2235 48),Z3929⟩,⟨Z541,(R u96 Z1437 96),(R (R (R Z2615 u55 55) u59 59) u179 179),Z4032⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),Z1769,Z2946,Z4129⟩,⟨(R u82 Z1000 82),(R u40 Z2021 40),Z3559,(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z1074 u117 117),Z2106,Z3670⟩,⟨(R Z348 u79 79),(R u82 Z1316 82),(R (R (R Z2297 u47 47) u61 61) u173 173),Z3954⟩,⟨Z607,(R u62 Z1507 62),Z2670,Z4058⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1813 34),Z3071,Z4162⟩⟩,⟨⟨(R u65 Z130 65),(R u88 Z1158 88),(R u98 Z2157 98),Z3866⟩,⟨(R u65 Z443 65),(R (R (R Z1364 u31 31) u59 59) u155 155),(R u62 (R u48 Z2341 48) 62),Z3995⟩,⟨(R u15 Z634 15),(R u96 (R u88 Z1646 88) 96),(R (R (R Z2726 u55 55) u61 61) u181 181),(R Z4094 u117 117)⟩,⟨(R u82 Z912 82),Z1893,(R u62 Z3194 62),(R u82 Z912 82)⟩⟩,⟨⟨(R u65 Z225 65),(R u88 Z1227 88),Z2211,Z3914⟩,⟨Z512,(R Z1420 u32 32),Z2512,Z4018⟩,⟨Z710,(R u98 Z1739 98),(R (R (R Z2906 u104 104) u119 119) u128 128),Z4114⟩,⟨Z961,(R u40 Z1965 40),Z3488,Z961⟩⟩,⟨⟨(R u15 Z305 15),Z1267,(R u48 Z2242 48),Z3934⟩,⟨Z548,Z1444,Z2624,Z4038⟩,⟨Z777,Z1780,(R Z2962 u123 123),Z4142⟩,⟨(R u82 Z1011 82),(R u48 (R u40 Z2028 40) 48),Z3585,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1094 18),Z2115,Z3726⟩,⟨(R u88 Z391 88),(R u82 Z1325 82),(R u125 Z2308 125),Z3958⟩,⟨Z615,(R u62 Z1519 62),Z2680,Z4062⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1839 98),(R (R (R Z3094 u59 59) u64 64) u188 188),(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨Z176,(R u96 (R u88 Z1210 88) 96),(R u98 Z2163 98),Z3899⟩,⟨(R u65 Z450 65),Z1370,Z2364,Z4003⟩,⟨Z653,(R u34 (R u1 Z1666 1) 34),(R u62 Z2761 62),Z4098⟩,⟨Z922,(R u34 Z1911 34),(R (R (R u62 (R Z3201 u61 61) 62) u64 64) u190 190),Z922⟩⟩,⟨⟨(R u65 Z233 65),Z1236,(R (R Z2221 u111 111) u123 123),Z3920⟩,⟨(R u15 Z519 15),(R u96 Z1425 96),(R u34 (R u18 Z2557 18) 34),Z4023⟩,⟨Z720,Z1746,Z2932,(R Z4119 u117 117)⟩,⟨Z965,(R (R Z2006 u104 104) u111 111),Z3496,Z965⟩⟩,⟨⟨(R u15 Z314 15),Z1282,Z2257,Z3938⟩,⟨(R Z560 u79 79),(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R Z2642 u119 119) u123 123),Z4043⟩,⟨(R u15 Z782 15),Z1791,Z2969,Z4146⟩,⟨Z1027,Z2065,Z3613,Z1027⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1043,Z2083,Z3639⟩,⟨Z323,(R u18 Z1290 18),(R Z2270 u112 112),Z3945⟩,⟨Z584,(R u125 Z1482 125),Z2652,Z4048⟩,⟨Z814,Z1799,Z2989,(R Z4153 u117 117)⟩⟩,⟨⟨(R u65 Z116 65),Z1129,(R u34 Z2134 34),Z3794⟩,⟨(R u1 Z423 1),(R u82 Z1334 82),(R u48 Z2330 48),Z3984⟩,⟨(R u15 Z620 15),Z1532,Z2696,Z4082⟩,⟨(R u82 Z901 82),Z1866,(R (R Z3119 u123 123) u128 128),(R u82 Z901 82)⟩⟩,⟨⟨(R u1 Z205 1),(R u96 (R u88 Z1217 88) 96),(R (R (R Z2191 u47 47) u59 59) u171 171),Z3906⟩,⟨Z486,(R (R Z1392 u95 95) u123 123),(R u48 Z2448 48),Z4009⟩,⟨(R Z670 u79 79),(R u98 (R u65 Z1694 65) 98),Z2776,Z4106⟩,⟨Z936,(R u98 Z1937 98),Z3323,Z936⟩⟩,⟨⟨Z281,Z1251,(R u48 Z2229 48),Z3926⟩,⟨(R u15 Z530 15),(R u96 Z1432 96),(R u98 (R u82 Z2586 82) 98),(R Z4029 u117 117)⟩,⟨(R u15 Z726 15),Z1765,(R u125 Z2943 125),Z4126⟩,⟨(R u18 Z985 18),(R u48 (R u40 Z2016 40) 48),Z3521,(R u18 Z985 18)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1063,Z2093,Z3651⟩,⟨Z342,(R u18 Z1303 18),(R Z2275 u112 112),Z3950⟩,⟨Z594,(R Z1494 u95 95),Z2656,Z4054⟩,⟨(R (R Z825 u79 79) u112 112),(R u40 (R u34 Z1810 34) 40),(R Z3012 u126 126),(R Z4158 u117 117)⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R (R Z1154 u24 24) u31 31) u55 55) u151 151),(R u98 Z2151 98),Z3823⟩,⟨(R u65 Z437 65),Z1349,(R u62 Z2335 62),Z3992⟩,⟨(R u15 Z631 15),(R Z1551 u126 126),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4091⟩,⟨(R u82 Z907 82),Z1877,(R u127 (R u125 Z3163 125) 127),(R u82 Z907 82)⟩⟩,⟨⟨(R u1 Z212 1),(R u88 Z1224 88),Z2198,Z3911⟩,⟨Z498,Z1403,Z2488,Z4013⟩,⟨Z681,(R u98 Z1731 98),Z2859,Z4110⟩,⟨Z950,Z1958,Z3385,Z950⟩⟩,⟨⟨Z293,Z1262,(R u48 Z2236 48),Z3930⟩,⟨Z542,(R u96 Z1438 96),(R (R (R Z2616 u55 55) u59 59) u179 179),Z4034⟩,⟨(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),Z1770,(R u125 Z2955 125),Z4130⟩,⟨(R u88 (R u82 Z1007 82) 88),(R u48 (R u40 Z2025 40) 48),Z3560,(R u88 (R u82 Z1007 82) 88)⟩⟩⟩,⟨⟨⟨Z88,Z1076,Z2111,Z3697⟩,⟨Z353,(R u82 Z1319 82),(R (R (R Z2299 u47 47) u61 61) u173 173),Z3955⟩,⟨Z612,Z1508,Z2673,Z4059⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1827 98),Z3085,Z4163⟩⟩,⟨⟨Z139,(R u88 Z1161 88),(R u98 Z2158 98),Z3868⟩,⟨(R u65 Z446 65),(R (R (R Z1366 u31 31) u59 59) u155 155),(R u62 (R u48 Z2343 48) 62),Z3996⟩,⟨Z650,(R u96 (R u88 Z1649 88) 96),Z2753,Z4095⟩,⟨(R u82 Z914 82),(R Z1903 u117 117),(R (R (R u62 (R Z3198 u61 61) 62) u64 64) u190 190),(R u82 Z914 82)⟩⟩,⟨⟨(R u65 Z227 65),(R u96 (R u88 Z1228 88) 96),(R (R Z2217 u111 111) u123 123),Z3915⟩,⟨(R u15 Z513 15),(R u96 Z1421 96),(R Z2537 u117 117),Z4020⟩,⟨Z716,(R u98 Z1740 98),Z2912,Z4116⟩,⟨Z962,(R (R (R Z1984 u47 47) u55 55) u167 167),Z3489,Z962⟩⟩,⟨⟨(R u15 Z308 15),Z1273,Z2247,(R Z3935 u117 117)⟩,⟨Z554,Z1447,Z2630,Z4039⟩,⟨(R u15 Z778 15),Z1781,Z2965,(R Z4143 u117 117)⟩,⟨(R u82 Z1012 82),(R u48 (R u40 Z2029 40) 48),Z3586,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u88 (R u82 Z1103 82) 88),(R u34 Z2119 34),Z3756⟩,⟨(R Z401 u104 104),(R u82 Z1328 82),Z2311,Z3959⟩,⟨Z616,(R Z1521 u32 32),Z2681,Z4063⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1840 98),(R (R (R Z3096 u59 59) u64 64) u188 188),(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨Z184,(R u88 Z1212 88),Z2166,Z3900⟩,⟨(R u65 Z452 65),Z1375,(R (R Z2376 u112 112) u126 126),Z4005⟩,⟨Z654,(R u34 (R u1 Z1668 1) 34),(R u62 Z2762 62),Z4099⟩,⟨Z924,(R u40 (R u34 Z1916 34) 40),Z3317,Z924⟩⟩,⟨⟨(R u65 Z238 65),Z1239,(R (R Z2222 u111 111) u123 123),Z3921⟩,⟨Z522,(R u96 Z1426 96),(R u34 (R u18 Z2560 18) 34),Z4024⟩,⟨Z721,Z1751,(R (R (R Z2933 u59 59) u61 61) u185 185),Z4120⟩,⟨Z966,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3500,Z966⟩⟩,⟨⟨(R u15 Z315 15),Z1285,Z2258,Z3941⟩,⟨(R Z561 u79 79),(R (R (R Z1470 u31 31) u61 61) u157 157),(R Z2643 u119 119),Z4044⟩,⟨(R u48 (R u15 Z784 15) 48),Z1792,(R u62 Z2971 62),Z4147⟩,⟨Z1032,Z2067,Z3632,Z1032⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
