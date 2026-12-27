import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2562666 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 132503030849681) (lf 123709622509769) (lf 3391835)) (node (lf 17044108140551) (lf 11511025036863824265240) (lf 106993846205060452603936802) (lf 117657945423896)) (node (lf 2214846493) (lf 47834057990151) (lf 1990771) (lf 16107651130)) (node (lf 1400875) (lf 6510190609) (lf 3440927) (lf 1400875))) (node (node (lf 1663117) (lf 102816619602099) (lf 121510733439179) (lf 3178857)) (node (lf 14362787991) (lf 1414162721943142426) (lf 1612345848116297766) (lf 16107405340)) (node (lf 88521223381137) (lf 7047159881) (lf 13724904574675183108148) (lf 123159664394326)) (node (lf 15772016811) (lf 119861130461395) (lf 3359023) (lf 15772016811))) (node (node (lf 43432789811215) (lf 12685058227) (lf 6510321749) (lf 3449251)) (node (lf 50029859659795) (lf 499765) (lf 136904835670185) (lf 2031646)) (node (lf 1368103) (lf 14698520779) (lf 208914457788476) (lf 15435874405)) (node (lf 15906250925) (lf 16443482325) (lf 3359035) (lf 15906250925))) (node (node (lf 792721505079378056) (lf 1396146674501828630) (lf 6510338135) (lf 9663922192)) (node (lf 6936696433977169445004) (lf 175925618933792) (lf 129758144315562) (lf 113261912113206)) (node (lf 1384489) (lf 14832738445) (lf 3482023) (lf 1384489)) (node (lf 792729753094504590) (lf 118211661586583) (lf 3162439) (lf 792729753094504590)))) (node (node (node (lf 4764852231) (lf 1080961229026328720) (lf 136903762043033) (lf 3318163)) (node (lf 47832447000599) (lf 136901614297257) (lf 128658297356515) (lf 126454038577176)) (node (lf 53328528793625) (lf 118211393167559) (lf 1666395641519685682) (lf 1966147)) (node (lf 58827831894059) (lf 63227757764691) (lf 3178789) (lf 58827831894059))) (node (node (lf 1400987) (lf 102266796671155) (lf 990912328639266970) (lf 3359083)) (node (lf 84122774184073) (lf 846779546229620890) (lf 128108608413863) (lf 12214255646)) (node (lf 319523) (lf 15638143177) (lf 1103514964915290292) (lf 123159932829786)) (node (lf 3288703019) (lf 5973385299) (lf 3178801) (lf 3288703019))) (node (node (lf 43433863536647) (lf 12416622741) (lf 123709890977997) (lf 3391869)) (node (lf 12550643867) (lf 103916399599773) (lf 1925227) (lf 14630469667)) (node (lf 56628540203047) (lf 15772278987) (lf 1974497) (lf 16241279077)) (node (lf 8707709976289488486540) (lf 1761367) (lf 3522875) (lf 8707709976289488486540))) (node (node (lf 1812127763) (lf 101717107859607) (lf 6376087631) (lf 113259361976336)) (node (lf 8117414155484147122316) (lf 811075) (lf 7315742765) (lf 12214640694)) (node (lf 7046832169) (lf 5302214671) (lf 3244303) (lf 7046832169)) (node (lf 96218677297294) (lf 118761685827734) (lf 3244363) (lf 96218677297294)))) (node (node (node (lf 92919001391241) (lf 63225610018867) (lf 136903761928345) (lf 3514795)) (node (lf 30238650327047) (lf 1116994424494424216) (lf 860261) (lf 10469228572)) (node (lf 18143888220177) (lf 117661570236615) (lf 133605898215603) (lf 123159127523406)) (node (lf 102816082665643) (lf 63227757748243) (lf 3309861) (lf 102816082665643))) (node (node (lf 10537279629) (lf 3825639475) (lf 1810525) (lf 3309933)) (node (lf 7969714099905612644488) (lf 102816283967642) (lf 127558852591782) (lf 14630469662)) (node (lf 10773348927599370633250) (lf 50033081294923) (lf 16712016089) (lf 16644784218)) (node (lf 3288702989) (lf 5973385237) (lf 3309875) (lf 3288702989))) (node (node (lf 13892722831) (lf 16443154581) (lf 123709890928797) (lf 3383707)) (node (lf 119859250954395) (lf 103915929829532) (lf 1630362445917470794) (lf 1966115)) (node (lf 88859811120682653817520134) (lf 630859) (lf 3195139) (lf 16108011622)) (node (lf 26941189316623) (lf 47834326425623) (lf 3473729) (lf 26941189316623))) (node (node (lf 5570256915) (lf 101167352037526) (lf 6375989279) (lf 128652524994576)) (node (lf 17044242358287) (lf 1745101) (lf 130307900154029) (lf 16107618358)) (node (lf 11342766217) (lf 113813078204559) (lf 3244315) (lf 11342766217)) (node (lf 3288719377) (lf 53332287348809) (lf 3539279) (lf 3288719377)))) (node (node (node (lf 109962438312073) (lf 63225610002451) (lf 12765570287955625001034) (lf 3408231)) (node (lf 84023517546404981246148614) (lf 32439015923739) (lf 1908965) (lf 113260167282716)) (node (lf 6509830173) (lf 598087) (lf 133605831098546) (lf 16107814990)) (node (lf 129205167038635) (lf 120410953392339) (lf 3309863) (lf 129205167038635))) (node (node (lf 112710479126669) (lf 7852204085) (lf 53332555816989) (lf 3391859)) (node (lf 1269787) (lf 4094124061) (lf 132506789404873) (lf 15435874334)) (node (lf 1482925) (lf 120410416455883) (lf 7852630077) (lf 128657893703776)) (node (lf 12684992683) (lf 16443416787) (lf 3473719) (lf 12684992683))) (node (node (lf 6493974569610265067656) (lf 31339772796951) (lf 1008927827197264028) (lf 3506559)) (node (lf 121508719730843) (lf 3825606689) (lf 130307900137643) (lf 16107552814)) (node (lf 127005875364007) (lf 7315496973) (lf 3293443) (lf 16644915306)) (node (lf 1360113478899384334) (lf 12617996332616565440534) (lf 3178821) (lf 1360113478899384334))) (node (node (lf 116560313417877) (lf 3825655849) (lf 15101305049) (lf 10200793112)) (node (lf 10551960965571011592206) (lf 47834058006599) (lf 1080994217999302828) (lf 123157785346106)) (node (lf 15637815465) (lf 113813011087502) (lf 3391773) (lf 15637815465)) (node (lf 97318524526737) (lf 12691760790363645214744) (lf 3490135) (lf 97318524526737))))) (node (node (node (node (lf 1006706695) (lf 132503030833297) (lf 123709622509721) (lf 3473755)) (node (lf 30238650343447) (lf 101717107974297) (lf 106994141352965631956762658) (lf 119856968712216)) (node (lf 53328528793629) (lf 56630151012359) (lf 64329148424243) (lf 16644522042)) (node (lf 32438747504683) (lf 6510157841) (lf 3473695) (lf 32438747504683))) (node (node (lf 1269903) (lf 133602945179827) (lf 121510733439131) (lf 3211625)) (node (lf 1253401) (lf 103916399648939) (lf 1612345848116068390) (lf 16644276252)) (node (lf 123705863905425) (lf 14564270279) (lf 136905641320661) (lf 14362124374)) (node (lf 15772115115) (lf 133055269994707) (lf 3440943) (lf 15772115115))) (node (node (lf 43433863553039) (lf 12148170901) (lf 6510321741) (lf 3187075)) (node (lf 50031738740763) (lf 499757) (lf 8855486620552901755048) (lf 12214255651)) (node (lf 30239724216359) (lf 15772262603) (lf 3129438) (lf 15704342629)) (node (lf 12684992653) (lf 14832803989) (lf 3391803) (lf 12684992653))) (node (node (lf 792721505079361672) (lf 1396146674501730326) (lf 6510338127) (lf 9663963152)) (node (lf 8117288054694580748428) (lf 581699) (lf 129207784521898) (lf 117659958689846)) (node (lf 3825541159) (lf 15906480269) (lf 3514795) (lf 3825541159)) (node (lf 96768768688294) (lf 118761685926086) (lf 3211591) (lf 96768768688294)))) (node (node (node (lf 2617434119) (lf 1080961229026295952) (lf 123709622493337) (lf 3375457)) (node (lf 30238650327059) (lf 136901614297241) (lf 133056343867619) (lf 128653061865496)) (node (lf 2214846481) (lf 127007486189767) (lf 1666395090623021106) (lf 2031683)) (node (lf 10994520702001000833058) (lf 63228026200147) (lf 3195173) (lf 10994520702001000833058))) (node (node (lf 1663131) (lf 133053122248883) (lf 120960977617050) (lf 3391851)) (node (lf 119307280507029) (lf 103366643826858) (lf 127008828350631) (lf 12482723870)) (node (lf 352291) (lf 15638012041) (lf 1117027413064843444) (lf 14630559834)) (node (lf 4094009387) (lf 6241820755) (lf 3211569) (lf 4094009387))) (node (node (lf 43433863667727) (lf 16443187381) (lf 123709890977949) (lf 3416479)) (node (lf 14698127515) (lf 103916332548268) (lf 59930565173323) (lf 15033172003)) (node (lf 56628003266567) (lf 15772377291) (lf 16644964576) (lf 2031717)) (node (lf 1433647) (lf 48934106587207) (lf 3350935) (lf 1433647))) (node (node (lf 3422740499) (lf 100617327796375) (lf 6376087583) (lf 123154966773776)) (node (lf 8117414157133615890572) (lf 11953940565911115726914) (lf 13429720636300764741676) (lf 15369420854)) (node (lf 7046897705) (lf 5302181903) (lf 3211543) (lf 7046897705)) (node (lf 1450033) (lf 118211594469526) (lf 3359055) (lf 1450033)))) (node (node (node (lf 110511187435657) (lf 63225878454323) (lf 9150593986187708924056) (lf 3539297)) (node (lf 47830836371463) (lf 1531963) (lf 893029) (lf 10469269532)) (node (lf 2214830105) (lf 126457663258823) (lf 134156727894226) (lf 13825253454)) (node (lf 11745468587) (lf 63228026183699) (lf 3326245) (lf 11745468587))) (node (node (lf 13758505101) (lf 4094074931) (lf 53332555817045) (lf 3285391)) (node (lf 7969822190145161576596) (lf 1548349) (lf 127008761233574) (lf 15033171998)) (node (lf 1417385) (lf 58829979639883) (lf 16712016057) (lf 15033213024)) (node (lf 7315267629) (lf 7852433429) (lf 3359031) (lf 7315267629))) (node (node (lf 113811198713999) (lf 9002857885867424759956) (lf 123709890863261) (lf 3408255)) (node (lf 1286173) (lf 4094107697) (lf 1630362445917470762) (lf 2031651)) (node (lf 100617059377319) (lf 761933) (lf 3227907) (lf 133056342933606)) (node (lf 11142049619144025096206) (lf 12617996333166656897094) (lf 3506497) (lf 11142049619144025096206))) (node (node (lf 99516339658901) (lf 100617260679318) (lf 1843297) (lf 16107307024)) (node (lf 10551960966121102983190) (lf 1876173) (lf 132507057627309) (lf 16644489270)) (node (lf 15637749927) (lf 13893189830) (lf 3277083) (lf 15637749927)) (node (lf 3288702993) (lf 53332287348761) (lf 3342675) (lf 3288702993)))) (node (node (node (lf 1171597) (lf 63225878437907) (lf 12765570287955625000986) (lf 3424615)) (node (lf 118209782161559) (lf 1414163272303001642) (lf 1941733) (lf 119857237147676)) (node (lf 2214797329) (lf 5973286983) (lf 2007157) (lf 133054732320846)) (node (lf 15772000427) (lf 133605092925651) (lf 3162411) (lf 15772000427))) (node (node (lf 1171471) (lf 4094074901) (lf 6241869909) (lf 3424627)) (node (lf 32437673631771) (lf 499771) (lf 132506789404841) (lf 15704342558)) (node (lf 1876141) (lf 129206509478091) (lf 208914994790492) (lf 16107962464)) (node (lf 11611234445) (lf 14295916693) (lf 3506487) (lf 11611234445))) (node (node (lf 720655664502898824) (lf 31339772698647) (lf 995415378645057692) (lf 3539327)) (node (lf 121508719763613) (lf 175925887434800) (lf 129207851638955) (lf 16644423726)) (node (lf 100067236446375) (lf 14832738507) (lf 3326211) (lf 16242311282)) (node (lf 1360112928808026126) (lf 119311441748167) (lf 3195205) (lf 1360112928808026126))) (node (node (lf 1237015) (lf 3825655833) (lf 123709823844512) (lf 10200834072)) (node (lf 1318945) (lf 56630151028807) (lf 16175177961) (lf 12483076154)) (node (lf 15637881001) (lf 6510207053) (lf 3490077) (lf 15637881001)) (node (lf 132503030849709) (lf 123709622509781) (lf 3539287) (lf 132503030849709))))) (node (node (node (node (lf 1543626759) (lf 132503030800529) (lf 136903762043081) (lf 3490139)) (node (lf 47830836387863) (lf 136901614297269) (lf 106994141370980030466244642) (lf 123155503644696)) (node (lf 18144022437905) (lf 98530627489893313900199942) (lf 1666395641519816786) (lf 14630469699)) (node (lf 58827026571307) (lf 1728595) (lf 3490079) (lf 58827026571307))) (node (node (lf 1400975) (lf 133603213615283) (lf 121510733373595) (lf 3309929)) (node (lf 84628054252200188107210772) (lf 103916399648923) (lf 1612345298024710182) (lf 286750)) (node (lf 123156108116120) (lf 15638012103) (lf 136905641320629) (lf 16107880534)) (node (lf 1053944579064430763) (lf 133055538430163) (lf 3457327) (lf 1053944579064430763))) (node (node (lf 25840603750407) (lf 16443154611) (lf 6510321693) (lf 3219847)) (node (lf 10404368998033204142098) (lf 499741) (lf 9150634525732254580904) (lf 12482723875)) (node (lf 56628003282983) (lf 129207314800843) (lf 2040049) (lf 1966181)) (node (lf 15906349229) (lf 16443416725) (lf 3473723) (lf 15906349229))) (node (node (lf 1543675923) (lf 1396146124410372118) (lf 6510338079) (lf 100065222246416)) (node (lf 8117414157133615939732) (lf 614467) (lf 1941613) (lf 119858981978166)) (node (lf 3825606697) (lf 1062970472097464460) (lf 3547567) (lf 3825606697)) (node (lf 96768768688270) (lf 972895731106496662) (lf 3342663) (lf 96768768688270)))) (node (node (node (lf 4764917767) (lf 1466419) (lf 136903762026649) (lf 3408225)) (node (lf 47830836371475) (lf 136901614280857) (lf 133056612303075) (lf 16107372568)) (node (lf 53328528793617) (lf 127008023060679) (lf 134706483716275) (lf 117661569302606)) (node (lf 10994736874783114616866) (lf 63228026216531) (lf 3227941) (lf 10994736874783114616866))) (node (node (lf 1663147) (lf 133053390684339) (lf 120960977551514) (lf 3457387)) (node (lf 101715094462601) (lf 103366643826842) (lf 127558852821190) (lf 13825064990)) (node (lf 417827) (lf 1044953874296258696) (lf 16712114361) (lf 126458467762266)) (node (lf 7315234859) (lf 6241853525) (lf 3162419) (lf 7315234859))) (node (node (lf 9961593105863934074886) (lf 12685058197) (lf 121510733455517) (lf 3539325)) (node (lf 120409073885339) (lf 103916332548252) (lf 59930564976683) (lf 15435874339)) (node (lf 56628540137479) (lf 1053962173398221003) (lf 3162371) (lf 2031845)) (node (lf 26941189349415) (lf 48934106587159) (lf 3375425) (lf 26941189349415))) (node (node (lf 5570224147) (lf 101167352135846) (lf 6376054863) (lf 9664503824)) (node (lf 18144022454295) (lf 1679561) (lf 132507057873101) (lf 126456051843126)) (node (lf 11879653543) (lf 43435743043599) (lf 3277079) (lf 11879653543)) (node (lf 3288719405) (lf 1777753) (lf 3457359) (lf 3288719405)))) (node (node (node (lf 109961364504713) (lf 32439284424723) (lf 1794139) (lf 3309923)) (node (lf 47832447049751) (lf 33539064487963) (lf 958565) (lf 100066027552796)) (node (lf 2214830097) (lf 126458200129735) (lf 134156727894194) (lf 126457662455886)) (node (lf 129204361732267) (lf 102158438002440724053245970) (lf 3162407) (lf 129204361732267))) (node (node (lf 13758603405) (lf 4094107701) (lf 53332555817037) (lf 3482023)) (node (lf 7969822190145161576584) (lf 4094124085) (lf 1908841) (lf 827422)) (node (lf 1482921) (lf 12175328513094859710530) (lf 1121530463204868280) (lf 15369764960)) (node (lf 7315365933) (lf 14564368595) (lf 3408183) (lf 7315365933))) (node (node (lf 13892968591) (lf 1499191) (lf 1008927827197329612) (lf 3441023)) (node (lf 85837127663781805736280084) (lf 4094107681) (lf 1630362445917274154) (lf 100067235512366)) (node (lf 127005338443943) (lf 893005) (lf 3260675) (lf 16644882534)) (node (lf 1360113478899417126) (lf 12617996333166656897046) (lf 3522881) (lf 1360113478899417126))) (node (node (lf 117108525703317) (lf 1515577) (lf 6510288929) (lf 16644177936)) (node (lf 10551960966121102983182) (lf 125358554317000) (lf 1080994218402152620) (lf 113262180548666)) (node (lf 12416589993) (lf 13893189774) (lf 3293467) (lf 12416589993)) (node (lf 3288670225) (lf 53332287332377) (lf 3408215) (lf 3288670225)))) (node (node (node (lf 1269901) (lf 92487031301390908245950482) (lf 12765570287955624935450) (lf 3457383)) (node (lf 12215058583) (lf 1414163272303001626) (lf 2007269) (lf 123155772080156)) (node (lf 6509830169) (lf 7047028807) (lf 7852679253) (lf 16644685902)) (node (lf 12550791339) (lf 133605361361107) (lf 3244331) (lf 12550791339))) (node (node (lf 17043571204103) (lf 7852236853) (lf 6241869901) (lf 3309941)) (node (lf 50029859676187) (lf 4094124077) (lf 136904835915977) (lf 1966110)) (node (lf 1876149) (lf 13893214411) (lf 208914994790460) (lf 133055940280416)) (node (lf 15906218155) (lf 14832836821) (lf 3522871) (lf 15906218155))) (node (node (lf 792713258540826760) (lf 30239992635415) (lf 1008927826794610844) (lf 83572547584016)) (node (lf 121508719730837) (lf 175925887434784) (lf 129758144512202) (lf 102266795671606)) (node (lf 126455515512999) (lf 15906480331) (lf 3350935) (lf 2031856)) (node (lf 97318524477583) (lf 119311441748119) (lf 3293509) (lf 97318524477583))) (node (node (lf 17044108140563) (lf 3825639449) (lf 1859683) (lf 100065759117336)) (node (lf 18144022470681) (lf 56630687899719) (lf 16175177905) (lf 126456320278586)) (node (lf 15637749897) (lf 6510207049) (lf 3359007) (lf 15637749897)) (node (lf 97318524493969) (lf 136903762043093) (lf 3211609) (lf 97318524493969))))) (node (node (node (node (lf 2617368583) (lf 1080961229026328744) (lf 119311441666201) (lf 3539291)) (node (lf 30238247673863) (lf 101717107875993) (lf 133606435250403) (lf 10201374744)) (node (lf 2214846489) (lf 98531217785703672605851654) (lf 1666395641519816754) (lf 15704342595)) (node (lf 58827831877675) (lf 50033618231379) (lf 3522847) (lf 58827831877675))) (node (node (lf 1663119) (lf 133603213631667) (lf 120960977617098) (lf 3342697)) (node (lf 84628054252200188107210760) (lf 102816351084699) (lf 128108608643271) (lf 11677319198)) (node (lf 123156108116112) (lf 13490512009) (lf 134706483601589) (lf 16644751446)) (node (lf 1417261) (lf 1744981) (lf 3522863) (lf 1417261))) (node (node (lf 43432789794823) (lf 12685090997) (lf 123709890978005) (lf 3375485)) (node (lf 10404369013426366930962) (lf 103916399665309) (lf 9150666052578913616040) (lf 13825064995)) (node (lf 30239724199943) (lf 14698537163) (lf 2040033) (lf 1966309)) (node (lf 15906218125) (lf 9003002018649834406036) (lf 3506491) (lf 15906218125))) (node (node (lf 1812111379) (lf 101717107957911) (lf 6376087639) (lf 102264245534736)) (node (lf 8117414157133615939724) (lf 680003) (lf 7315742797) (lf 123157516910646)) (node (lf 3288670217) (lf 1695823) (lf 3383707) (lf 3288670217)) (node (lf 96768768655502) (lf 118761685926038) (lf 3162443) (lf 96768768655502)))) (node (node (node (lf 4765048839) (lf 32439284441139) (lf 123709622395033) (lf 3490145)) (node (lf 47832446984211) (lf 136901614182553) (lf 827491) (lf 16644243480)) (node (lf 6509830175) (lf 127008023109831) (lf 134706483585203) (lf 119860592590926)) (node (lf 10994736881380184383522) (lf 50033618214931) (lf 3260709) (lf 10994736881380184383522))) (node (node (lf 909820593553129612) (lf 1482805) (lf 120410617757850) (lf 3244397)) (node (lf 6789122479188201341064) (lf 103366643761306) (lf 127558852821158) (lf 14362001438)) (node (lf 811043) (lf 1663051) (lf 136905641107641) (lf 16107913306)) (node (lf 4094042157) (lf 7852466261) (lf 3277107) (lf 4094042157))) (node (node (lf 11745239183) (lf 16443220149) (lf 121510733389981) (lf 3359103)) (node (lf 14698373275) (lf 103916332482716) (lf 58830516477995) (lf 15704342563)) (node (lf 88859811084653856798556166) (lf 1679437) (lf 3187075) (lf 128658296356966)) (node (lf 26941189349391) (lf 48934106488855) (lf 3408193) (lf 26941189349391))) (node (node (lf 3422773267) (lf 101167352135830) (lf 6376054815) (lf 126453501706256)) (node (lf 18144022454287) (lf 1745097) (lf 132507057873069) (lf 128655075131446)) (node (lf 12416524455) (lf 12322848423038629232654) (lf 3522841) (lf 12416524455)) (node (lf 3288719401) (lf 53332287348821) (lf 3490127) (lf 3288719401)))) (node (node (node (lf 109962438246537) (lf 63225878470707) (lf 51133398278171) (lf 3342691)) (node (lf 47832446984199) (lf 33539064422427) (lf 1876195) (lf 102265050841116)) (node (lf 53328528777233) (lf 1646665) (lf 134156727763122) (lf 128656685744206)) (node (lf 12550774955) (lf 102158438020455122562727954) (lf 3211559) (lf 12550774955))) (node (node (lf 95118293082253) (lf 3825639445) (lf 6510321755) (lf 3359091)) (node (lf 7969822190145161560200) (lf 4094124077) (lf 1621353596925313064) (lf 1875998)) (node (lf 1876137) (lf 12175328519691929477186) (lf 7852630109) (lf 126458870415456)) (node (lf 11879686315) (lf 14832804051) (lf 3424567) (lf 11879686315))) (node (node (lf 113261375783055) (lf 31339772796967) (lf 1008927827197329564) (lf 3473791)) (node (lf 85837127663781805736280076) (lf 4094042145) (lf 1630361895557480490) (lf 123156980039726)) (node (lf 127005875314855) (lf 630797) (lf 3285391) (lf 16108044394)) (node (lf 1360113478899417102) (lf 12617996333166656798742) (lf 3547567) (lf 1360113478899417102))) (node (node (lf 116560313385109) (lf 3825655861) (lf 12986944728738600517664) (lf 85772107743256)) (node (lf 10551960966121102950414) (lf 1630279) (lf 1067481769849749676) (lf 119859250413626)) (node (lf 11879653513) (lf 13893157006) (lf 3326235) (lf 11879653513)) (node (lf 11215841098488869093392) (lf 53332287234073) (lf 3424599) (lf 11215841098488869093392)))) (node (node (node (lf 1400973) (lf 92487031319405306755432466) (lf 12765570287405265141786) (lf 3539303)) (node (lf 14362542231) (lf 1414163272302936090) (lf 1892455) (lf 10469810204)) (node (lf 6509830161) (lf 729161) (lf 7852679221) (lf 119861129461846)) (node (lf 129205167055019) (lf 133605361377491) (lf 3309867) (lf 129205167055019))) (node (node (lf 25840603766799) (lf 12416622771) (lf 6241869853) (lf 3252619)) (node (lf 32437673615379) (lf 4094124061) (lf 136904835915945) (lf 16241279006)) (node (lf 125356406571176) (lf 129207314784459) (lf 208914994659388) (lf 16644833376)) (node (lf 12685025453) (lf 16443449557) (lf 3211577) (lf 12685025453))) (node (node (lf 792721505079378060) (lf 1396146674501828646) (lf 6510338139) (lf 85771570872336)) (node (lf 121508719730829) (lf 175925887369248) (lf 129758144512170) (lf 12214362166)) (node (lf 126456052383911) (lf 15906611405) (lf 3449251) (lf 16644980850)) (node (lf 96218744414351) (lf 119311441649815) (lf 3342661) (lf 96218744414351))) (node (node (lf 30238247673875) (lf 3825541145) (lf 63229100089443) (lf 113259898847256)) (node (lf 18144022470673) (lf 56630687948871) (lf 132506990739632) (lf 128655343566906)) (node (lf 8560118009301034123400) (lf 6510206993) (lf 3408159) (lf 8560118009301034123400)) (node (lf 132503030849705) (lf 119311441764505) (lf 3359067) (lf 132503030849705))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf9a3b0c39f07c5 0x15f23b1c26f0a1e 0x1d9e2e687658ca2 0xdd22d1c6410b45) (w 0x1dae2708769804a 0xb7a3b6c6510b99 0x30c079476f8ece 0x1c0c22f810f0ee3)) (q (w 0xdd23b9c7310d82 0x15942ea477580a6 0xb842b185d28bab 0x121c25647778b0a) (w 0x1dee20382f48ef3 0x150a3bec6510b41 0x16142b1877f8cb2 0x150a3c1c0f70f03))) (q (q (w 0x193a3c2c5670c9e 0x1e1e2a1860b0ca2 0x16422e0c6510b81 0x1e2609885dd0c12) (w 0x158430e478b85d6 0x16823c6c4a50c3b 0xd1421345a18eda 0x1e4613a826e8f1f)) (q (w 0x131a3c9c30f06e5 0xe7c213479582e6 0x1e6601383768f2f 0xdca3cdc33d05e9) (w 0x1e7618787998f32 0xdd23cfc36505e9 0x1e8e21687a18046 0xd243b547a5868e)))) (q (q (q (w 0x1e9e19d83748ed7 0x7a22c3c5650b0d 0x5240ea47a9833e 0x1eb611382aa8f57) (w 0x1ebe2d286350b05 0x1a6a3d8c2f706ed 0x1ec23d9c2dd0572 0x1ec13747b58076)) (q (w 0x1ee606180f48f6f 0x119435847bb821e 0x11ac35947bd88be 0x75a3dec7bd0e52) (w 0x1a9c35587bf8312 0x43c085866a8f83 0x162432185ac8f87 0xb6a10ec131043a))) (q (q (w 0x92c29545ad8576 0x1f1611f82288497 0x12ba3e3c5c10b99 0x1d9c07b47c982b2) (w 0x192c30647cb85be 0x159c323460d8c92 0x183e308860e8acf 0x18d42f647cd8ba6)) (q (w 0x17be30885ee8bdb 0x15f22afc55f0b6d 0x192c2e745678ace 0x19442ff457d8c92) (w 0x158c2e347cf8c16 0x1f4e32585c28fa3 0x1f4430247d58afe 0x195632a85428fa3))))) (q (q (q (q (w 0x16923bdc3ff0ef5 0x17440ec85618ac2 0x1ab4237870c8ba3 0x11c423686ae8faf) (w 0x19442d947d78fae 0x1f6613185cd0b67 0x16ea3edc20d0539 0x161413185bb8ac6)) (q (w 0x17de32085f68fbb 0x16ec13245818b02 0x18d432b45bb8b0a 0x7642d2c5430b4a) (w 0x169e2b285a68fbf 0x9ca3f0c19303c9 0x192c32447e382b2 0x158e2b185848fcb))) (q (q (w 0x4c42df86450b15 0x87c2ab85ae8b0b 0x176417545578b1e 0x4c42ae85928b1f) (w 0xbac11b87888abb 0x164e01181e8846f 0x1aca2d7c3470859 0x1452230c46f08c2)) (q (w 0xa415545bf893a 0xb7a3f3c2ad0f13 0x121c26f47cd8f9a 0x17462e882de8fd3) (w 0x18022f5c6510bd5 0x17d62fa87eb8c96 0x160a3f6c30f06ed 0x168c2db47ef8bda)))) (q (q (q (w 0xf0c06e80788b47 0xcf41ba45b7849a 0x1fce0ac81e88fe3 0xdd418a87f5805a) (w 0x1cb23fbc05506ee 0x193a3a9c753071a 0x193e2a182df0eda 0x1ddc07b47f9858a)) (q (w 0x1d2c2c282808eef 0x1c8423286ae8503 0x119435c446188c2 0x11fc35d45858e6e) (w 0x11fc39c47218d7e 0x1c8639084650e7a 0x1cd23fdc24300f1 0x144a3fec6b708ca))) (q (q (w 0x7923ffc497093a 0x3da400c055033a 0x13fa401c1d90f5e 0x184432c44f389e6) (w 0x1a7421f87288cb3 0x6e40e284e0900b 0x18a63288628900f 0x202615f8189053d)) (q (w 0x10ba405c1f105c1 0x190431d480d870a 0x18de32886368c77 0xab227bc49b09ed) (w 0xa72328c23f048e 0x76a407c2dd0f8e 0x190c2a645a38b46 0x4c400085891023)))))) (q (q (q (q (q (w 0x18e240ac1851027 0x6240ed46398c96 0x75c2d082de902f 0x153c2a680008b43) (w 0x153e1a383748a9b 0x1a3a40cc3b708b9 0x1f1c14f481b84f6 0x1c0c0c486da8f8f)) (q (w 0xf9617b83e4903b 0x12922b2c5650b91 0x125c24545c98292 0x207e15886f88917) (w 0xa4410c02b09c5 0x20961a283749047 0x209e012802709c5 0x118e23184650d59))) (q (q (w 0x118c38884710d65 0x1b9c23286a888c7 0x20ae18483729053 0x1b5e36b84650d4d) (w 0x20b639c84650d75 0x1714316c6350c59 0x6e40df81e48b8b 0x20be0b681e48c6b)) (q (w 0xa7a418c2170539 0x18aa26ac4d50b8a 0x159414d45c58c96 0x179e32185e68c57) (w 0x19ca419c345085d 0x20de36c883583e2 0x20e6200830907d1 0x186a41dc39f085d)))) (q (q (q (w 0x5bc137461b8c82 0x112417a464182ba 0x20fe1de82f4907b 0x21061fd840105e9) (w 0xbd2421c20d04e5 0x111c41e4845876e 0x82c0998208908f 0x82e32082728413)) (q (w 0xbac00088110bb1 0x83c10a88128bb3 0x1906127852a841f 0x1222408c2270561) (w 0xc8c1884489892e 0x1f363e684769093 0x115e22b82f108b1 0x144a22cc39f07cd))) (q (q (w 0xe74215884b8782 0x155e2ab8130909b 0x10aa427c36100b9 0x1462428c42f06b6) (w 0x12ac2454853844e 0x215e325857e90ab 0x194a3c3c78708ed 0x150c20c88598fd6)) (q (w 0x217622f843710b7 0x109a42fc3310bb1 0xb72430c42b0056 0xa642854863858a) (w 0xf7c1e3486589ae 0xc9c00c43c787c2 0x180642b860090cf 0x215e061841d0ee2))))) (q (q (q (q (w 0x21a61c783870bb1 0x102e207840b05e9 0x103e19980bd0839 0x19da435c0bb01e5) (w 0xfaa436c65d01fe 0x10dc20e486f861e 0x20be41781e890e3 0x11da3d0c02b0f41)) (q (w 0x1452439c41b0f9e 0xc40174875844e 0x21e60d1881090ef 0x21ee0ab84bb095d) (w 0x21f62ef837d05d5 0x16a43fc4370f0d 0x19642fc48818062 0x220e1eb86598a86))) (q (q (w 0x150a3c0c7810ee1 0x11143c348858ca6 0x19243258652910f 0x177c17546498a86) (w 0x194e23e84e28bbf 0x150a2bec57d0a81 0x1441ba46578cae 0x17e630885f89113)) (q (w 0x196a441c0951105 0x222e2a182a10aca 0x16f2446c64b1109 0x98432d85bd8bae) (w 0x4743c3488f8a86 0x224e18983e29123 0x3ca44ac15d04d9 0xc4c1f44897812a)))) (q (q (q (w 0x12fc0ab84ae9133 0x149411185149137 0x12b43ca84b2913b 0x170e44685c28f2b) (w 0x93c156488d853e 0x1da63b484e2913f 0x228e24388a18692 0xa82297c52f04dd)) (q (w 0x5cc26142a18186 0x14941118516914b 0x22a6061841c914f 0x109a2eec5dd05d5) (w 0x91429548ab867e 0x1812456c5130a32 0x33c21746058c22 0x17fe3b685fe915f))) (q (q (w 0x13723b6c09504c1 0x22ce26f88b1805a 0x106a2e1c5c30539 0x22c242cc54310b2) (w 0xf8a458c7e9090e 0x10407a48b5861e 0x14a624e8528916f 0x14aa125c49d0495)) (q (w 0x1264261452b893a 0x131e24c84c68987 0x13d227cc49b09f1 0x126426244f58936) (w 0x19061e08640898b 0xcda0c6c12b0319 0xb9419a433785ca 0x63e095818e866b))))))) (q (q (q (q (q (q (w 0x1482248c491096d 0x4b410f44b7892a 0x13ae24984ea843f 0xe521cbc2e7072d) (w 0x4ac0c5439585ce 0x54609481508317 0xc1a0a7c129029d 0xb8c182430785c6)) (q (w 0x120e0978482860b 0x1212240c12f0901 0x11ac3b84485825e 0x1dc622f88708a43) (w 0x8723ddc4650f75 0x1b4c140421d825a 0x205609588148503 0x21fa42fc2e510bd))) (q (q (w 0xb9c434487188be 0x21ce22f887290d3 0x22acc5590001 0x1544000455b8ab6) (w 0x154e2a980008aa3 0x4c2000c5550001 0x162c09845558b12 0x162e2c681308b13)) (q (w 0xbaa098c5910261 0x196c2a142eb8bb6 0x15e632585788a87 0x15ba2bdc6110af5) (w 0x190c2f0456f8bae 0x164632185948b1b 0x15422cac6430b35 0x19142c445518c8a)))) (q (q (q (w 0xbae32282ea8b13 0x162a2a9c63f0aa5 0x18cc000458b8c7e 0x15d630485748003) (w 0x17722acc6090ab1 0x172c2bb459b8c12 0x156e2e5855a8aef 0x1202241c2e90905)) (q (w 0xba4242448185d2 0x120e2478482890b 0x1212240c48f0901 0x125c2464485891e) (w 0x172e24e8640891b 0x215a2ebc46f112d 0x11bc44145db88d6 0xf64078836e8bbb))) (q (q (w 0x1fac2fb85ed083e 0x178644286550cae 0xb72304c2670f89 0xc7c3c546118572) (w 0x18fe3c285cc8c67 0x212a2d8c5590b61 0xee428c4641876e 0x2342ad46438a2a)) (q (w 0x1572322c0f70126 0xcbc1ba464b8586 0xc0417c85d88cb7 0x212e31f82e08f8b) (w 0x936073824d00ed 0x145a42bc55b0be5 0x8343c8487f870a 0x2e41c2842a8f23))))) (q (q (q (q (w 0x158c079488387aa 0x175416e48978efe 0x22ee31f82dc9173 0xdda45ec5ed06dd) (w 0x14fa45fc027062a 0x6f427c45038a06 0x1374461c4e31183 0x1ede10687b6918b)) (q (w 0x18c2463c2f910bd 0x6d60da84eb0b36 0x141a318c02b0855 0x179418348c9841a) (w 0xe141f348cb8ab6 0x216e199885a919b 0xf8a467c11d05b9 0x18bc27548d1874a))) (q (q (w 0xc3425c84ac89d7 0x4c2469c4870c5f 0x121c45648d58586 0x236624384dc91af) (w 0x12c246dc09b07d1 0xd2c21648dd861a 0x1372470c0cb11bf 0xfa2471c4ed067e)) (q (w 0xc341f148e585ee 0x14fc306847691cf 0x23a6065883a8c1b 0x5fa46fc0cf11bd) (w 0xc9425748eb8022 0x93c29548ed8966 0xabc120822a91df 0x32415748f18562)))) (q (q (q (w 0x23d62e682e091e7 0x193a324c6490a7d 0xbfc1e948f78576 0x23ee201847a91f3) (w 0x23f6177830d11a1 0x233247fc2270fcd 0x89c13648cd80f6 0x1b642a286da9203)) (q (w 0x113c22682f48db3 0x138c1af88c09207 0x16740c648c189ba 0x56c257418d8b16) (w 0x9c411f822c920b 0x10141f4490784e6 0x2341ec4909861a 0xff417a490b8722))) (q (q (w 0x103417a490d880a 0xe8c213490f8822 0x244e15d82dc9223 0x141248ac2bb05bd) (w 0x14a248bc6550c76 0x4405a4919849e 0x2476197841e9237 0x196632c838d11f1)) (q (w 0x109a297c52f0a29 0xab2213c35f06ba 0x89428b48f9844e 0x89c44a491f8a4a) (w 0x248e0bc84c29243 0x16aa492c3390f25 0xde22d5c1f70b12 0x179c19a492780a2)))))) (q (q (q (q (q (w 0xd1c1b943358b1e 0x24a6481842c8bcf 0x24ae28f82110a0d 0xf541e9800d060d) (w 0x24be1858372925b 0xfaa498c3470f25 0x25407b4933870a 0x24de118821c926b)) (q (w 0x12da49cc34906e9 0xdda25bc59b0c7a 0xd6c41f463d8076 0x24f6028854e9277) (w 0x8f611e83af096d 0x144a49fc0511271 0x8f429d45238a46 0xc243cc423d8a82))) (q (q (w 0x250e12082289283 0xe92422c35b1089 0x1441bb4945876a 0x25260b6815a928f) (w 0xf4a4a5c38d07a9 0x17d41ec494d871a 0x1f4414f45f58832 0x253e18487608fa3)) (q (w 0x13e23cac4870f29 0x7924a8c52b0272 0xaba4a9c4e109fa 0xec411b4955833a) (w 0x3540b281b106ae 0x43c35441b181ae 0xec62a486f0846f 0x1bc24abc2b90c9d)))) (q (q (q (w 0x67c15849598a8a 0x257624384e292b7 0x24524afc2bf0a81 0x1541ba457d8afa) (w 0xb24163813e92c3 0x259605f855a92c7 0xb0416e82390a7d 0x7b40f7855492cf)) (q (w 0xaec3e3891492d3 0x25ae06085588f8f 0x25b6229845105e9 0x25be15a827d05b9) (w 0x25c60f681ef0261 0x25ce15782410561 0x144a0eec1dd1291 0xaba1dfc3bf076a))) (q (q (w 0x121c1df4949833e 0x25d60fd81e4877f 0x7a24bbc3b50741 0x21524bcc82f02be) (w 0xef441e48558a02 0x11dc3e78418907b 0x25ee0b9815e8f9f 0x230e46c84871185)) (q (w 0x25f611285250a29 0x3d24bfc15503c5 0x10ba4c0c0bd08d6 0x11843de83e10046) (w 0x1afa4c1c46306e2 0x18dc285873d08ca 0x151441b82db0b9a 0x4cc00b80b10522))))) (q (q (q (q (w 0xabc159812705a2 0x8fc10687fb045a 0x1c84138827304ea 0xf6c0a484e31052) (w 0x122c1db8903070a 0x20ec216842f0dae 0x94028802300aa 0xc240a087bd0ffa)) (q (w 0x118c187858506e2 0x1a4200bc98308c2 0x10bc3de4117822e 0xa460a081d8824f) (w 0xd1c23187a1024d 0x1b02093c4630f7a 0x169c14843718a8a 0x1fee1b886bc8523))) (q (q (w 0xe7c24588a108c5 0x75a414c7bd08c2 0x1e8c23149838b4e 0x1ef423183470f7a) (w 0x624106881e8f47 0x18e40ed850b0302 0x128430f86190b4e 0x1e8c211873d070a)) (q (w 0x11944148721105a 0x1ef4093839f0ff6 0x1cea211c58508c2 0x12d40ec81eb09fe) (w 0xd7c30f84230b4e 0x15417a84a50dae 0xbdc184803b002e 0x20a4390837306ea)))) (q (q (q (w 0x118c3fe87930b0a 0xe641cf87fb08ca 0x49c3d1842108c2 0x90416840178f7a) (w 0xb82211c1bf024f 0x91411444618fb2 0x14f2231c5190a26 0xc8c18944b589d2)) (q (w 0x14622c2c3eb07ce 0x91428c4619873e 0x204a30fc39f0a26 0x8a428c41ab8356) (w 0x23c236bc39f0c3e 0x5641384721833a 0xc3c01689788f47 0x11823dec37706ea))) (q (q (w 0x5cc0ad446184f6 0x1292256c4ad0966 0x45416f46538ca6 0x1fc417a47d98572) (w 0x1ff61af84f88fe3 0xbd240fc30f0965 0xc3c2564829861a 0x5bc116826e905b)) (q (w 0x8b6483815d026a 0x5160a581451025 0x15520a5c4e509c1 0x18e428449858b2a) (w 0x26262d381d4930f 0xdda4c5c21704bd 0xc243f8498d87b6 0xba424788128fe3)))))))) (q (q (q (q (q (q (q (w 0x130e261853485d3 0x13e24c7c8c10859 0xc341f44991838a 0x26560f889149327) (w 0x22bc1d183b70859 0x26661db83a2932f 0x210a4cdc1490e6d 0xc8c18a48438282)) (q (w 0x137c1ae84e2933b 0x10c0258660933f 0x1ab401f86689343 0x12c3c146699342) (w 0x266e4cd86e69343 0x1a824d1c03900c5 0x269638086bd0176 0xaba4d3c4ef09bd))) (q (q (w 0x26464cf84df1322 0xaec315c62b0a85 0x62c2ac859e9353 0x26ae01181e48317) (w 0x26b637a837f0ccd 0x4fa4d7c9ab055d 0x190c12549b18d6e 0x23b4188424b8a2a)) (q (w 0x26d624384b29367 0x78a4dbc487095d 0xe824dcc17502de 0xdfc37a49bb876e) (w 0x1c624dec6670df2 0x18d415749bf86fe 0x22f430149c18322 0x19d2301c41905ee)))) (q (q (q (w 0x1a6a45ec71d06fe 0x1bb24e1c437088a 0x9c41d46ed88fe 0x271e0cf84e2938b) (w 0x19ca43fc51b10fd 0x116a4e4c73b137e 0x201222dc2ed05de 0x2741f348059386)) (q (w 0x67402781e49387 0x10b24e6c1fd1397 0xdfc33049cf8196 0x274e199841c93a3) (w 0x23424eac0cd0855 0xc8c3bc49d78626 0x55c11443298652 0x276e25f84ae93b3))) (q (q (w 0x277634882b301d1 0x26c425d89d9095d 0x138c46181bd0346 0x24124efc48711b2) (w 0x5ec13849e1898e 0x22b41a583a093c7 0x121c35b82ef061a 0x14f421f89dc93cb)) (q (w 0xf143c286470a76 0xc441cd85130a36 0x1ac423480210056 0x279417a86410696) (w 0xb426f899f09ca 0x228c35684870d6e 0x144c29389de93bb 0x121c17886430736))))) (q (q (q (q (w 0x1454125876293bf 0x4d426389050446 0x55c4f184ae8ec7 0x14ac4d885150452) (w 0x22b41f083db0ec6 0xc444ef82f509da 0x228c35b81a10346 0x277427188d9037a)) (q (w 0x7ac02e43db890e 0x16940ed81d50cd2 0x209c0d0801f0d4e 0xc9c4ee84e30302) (w 0x50418688a30fae 0xf6e24383db11da 0x1af2353c2710451 0xf6e1ed87638a8a))) (q (q (w 0x1f5e27684b905e9 0x1f5c26382ed1185 0x88c28a86430a4a 0x66c46c84ad1362) (w 0x5cc35b802d0342 0xf6c3bc84870966 0x27760e584ac9147 0xf6c3bc84fb0d79)) (q (w 0xf6e24388a309be 0xb361668139059d 0xb3e08e827b1095 0x13ee23f878d0cad) (w 0x1cfa2fac38d0be9 0x14623c6c68f07e6 0x1e34393484b870a 0x228e01281e28f1b)))) (q (q (q (w 0x79a3dec0550f79 0xf6c35f48a39146 0x10c4215880493bf 0x198408f86b293c7) (w 0x12c370411f8f86 0x20f6200883c8f87 0x24624bbc3dd12ed 0x126445249198782)) (q (w 0x22a623588a8914b 0x25d24a5c4671295 0x11a42074195832a 0x22de23888b6881f) (w 0x242a3dcc46b0f71 0x11bc49a490b88de 0x25d6232877e926b 0x1f5a174c12f05d1))) (q (q (w 0x1ffc45647d78936 0x12de24a84b6915b 0x1962172c2e50669 0x4ac0c5433588d2) (w 0x51609481448317 0x1782322c46f0c89 0x119c4a645e188e2 0x216e234885a8cb3)) (q (w 0x132233c4670be9 0x1452026c5530ad2 0x10aa295c6430a56 0xc443bc45698862) (w 0x253623f84a08beb 0x94a4bdc4a912f5 0xb41ba42cd859a 0x279e01489aa93cb)))))) (q (q (q (q (q (w 0x27a625788ed098d 0x122a4f5c37f0e39 0x267c27c49ed8a22 0x1d3409f49ef89be) (w 0x26ce4d984b293e3 0x13da4f9c33309ad 0xcac00c44f786ba 0x27d6113824a8657)) (q (w 0x21024fbc38d0a09 0x125c09f49f988a6 0x27f6110813e93f7 0xaba1dcc3b90a51) (w 0xe7c28949ff8056 0x280e040855a9403 0x22ba502c0cd0859 0x8040f24a078696))) (q (q (w 0xabc16489fc9413 0xc8c41f4a0b8562 0x14a241fc3e707d6 0x137a294c2270442) (w 0xaba506c9ef0382 0x56413648219042 0x15a61c28568941f 0x14fa508c02513c9)) (q (w 0x191c43fc41b10fe 0x284e3bf87850c0a 0x1aea284c5690a11 0x9821edc6bf07b6) (w 0xa244fd4261842e 0x227c43a4a15850a 0x285e2a48016913f 0x2866014802d1075)))) (q (q (q (w 0xdca50dc5490d19 0x2104210c3e30842 0x112422382f50612 0x287e05d869a943b) (w 0x1352510c0f50f72 0x30c50f44d58312 0x2540418680943f 0x288e05e86968d03)) (q (w 0x1a0433e80850dc5 0x52404186888d03 0x26264c485428dc7 0x289637981490ea9) (w 0xe7c428883f0855 0xbfc025836e944f 0x28ae04a82629453 0x68c27189ed0561))) (q (q (w 0x21d24f6c8af019e 0x1382296c9f50a5a 0x13f450649f5867e 0xd8c27c44fd89be) (w 0x58c11c813086c7 0x12c3884a0d892a 0x200e0258802945b 0x394070803908a9)) (q (w 0x1bbc0a4874e945f 0x81a3a7c1d90f7e 0x28c602f805b02ee 0x28ce34481070d71) (w 0x17a3e8c7d10839 0x3d251ac1c70382 0x192a51bc0c3007e 0x7144d7464b8582))))) (q (q (q (q (w 0x67c26f89ef09fa 0x110c22085de9473 0x28f61a584e29477 0x228a51fc18f03a9) (w 0x10c423d4a4182b2 0x291601589909487 0x1f82523c1a103c9 0x18b426947e1809e)) (q (w 0x292e02a81e49493 0x16ba4f6c34b13d9 0x151439345af819a 0xd1c4b04a4d8e4a) (w 0x29460ce82b0949f 0x13aa4edc15513b5 0x43c45d44eb8b16 0x13b44fa458b88ca))) (q (q (w 0x146432183a09177 0x1f943f5887e93eb 0x7860a081e090ff 0x1762529c0910a99) (w 0xecc0328005063e 0x3cc23b853f06ae 0x191c06b80d501ea 0x17042bd85630c1e)) (q (w 0x2ec222829d0b8e 0x792032c465057e 0xd143b440d58076 0x129418e849086af) (w 0x2fc2a643b38942 0x294a2e0c55508cb 0x62431545c78116 0x1da602285588c57)))) (q (q (q (w 0x1aba0eac18303a9 0x1ebc0eb46af8d02 0x10dc061887e94a7 0x2956125826e90ff) (w 0x21fa4d9c4871365 0xfe23edc0c30fb6 0x24da175c2eb0bfa 0xfe614f829b00de)) (q (w 0x142a2fec03700bd 0x2c232487f88fe 0x12c0ed80f50f06 0x195c2b0877f0ac6) (w 0x295e31383b2926f 0x91c1364a598aba 0x12c3dc42418482 0x29763b4897094b7))) (q (q (w 0x1cc210fc5b1043d 0x67447945b1886e 0x29860648a0a94bf 0x31a531c2b30c9d) (w 0x15022b8c5530ae2 0x9dc4b8859b06aa 0x7c012805c8b37 0x31c2bb85f294cb)) (q (w 0x1b622bbc071072e 0xec0a081d103ce 0x1bc10f4a6783d6 0x260c2a1421f825a) (w 0x9e40fa82e09307 0x29ae02a882e94d3 0x14fa536c01f01d1 0xfc3e54a6f886e))))))) (q (q (q (q (q (q (w 0x13c627884e094e3 0x1552539c2ff0b91 0x6642784a7584ee 0x29c60f88a7089e3) (w 0x25aa53bc4bf0961 0xf042944a79808a 0x29f6020878294f7 0x1aa2324c4370c91)) (q (w 0x206c37947c38f86 0x2a06364857094ff 0xf2434080890cf1 0x2a0e438870e8113) (w 0x79a542c04b01ed 0x106a543c1fd02a6 0x1f7a544c605079a 0x1142ec47df8292))) (q (q (w 0x26041c983a906a2 0xc7c2c3841b083a 0x22142a187870fd6 0x4fa4c0c0bd0872) (w 0x1d7a545c203040a 0x1d2c36986a31302 0x2a2444b49818e16 0xf52544c7870efe)) (q (w 0x1e1c44b85f9082e 0x10c2d044178efe 0xd2c270404383e2 0x2a3e1b48770951b) (w 0x1cba548c2c50d41 0x1c1a549c6a1017a 0x1c1e173870510b6 0x2a22148c29104e1)))) (q (q (q (w 0x1ec1484a958186 0x170a148c7830a86 0x73c3dc4a97841a 0x1dfc47b888d0ac6) (w 0x25d254cc0c30576 0xa5c4c14a9b8ac6 0x9c24c1ca9b01ea 0x75a54dc14104ea)) (q (w 0x2a6c1704a9d852e 0x2543724a9b83b2 0x3042ec471f8e3e 0x14fc1aa81b4953f) (w 0x80c2fe41b58a76 0x1fac1a8841c8bfb 0x16a550c435110a 0x16a551c03100a2))) (q (q (w 0x5e40314aa58022 0x2aa6012805a954f 0x722555c245027d 0xe40714aad8566) (w 0x2ac60f58062955f 0x38a559c02b06c9 0x2ba55ac44d00ea 0x10dc54a40af80e6)) (q (w 0x20743ac4ab78e62 0x260e0878982903b 0x26248dc2871235 0x1cc059456b8ad6) (w 0x3d414b89369573 0x25d44c1856312d2 0xa5e15a804b021e 0x99249bc37d1475))))) (q (q (q (q (w 0x13bc0e445a38b46 0x12ba0e4c0370332 0x2acc073497582de 0x2ace10b85c29307) (w 0x129255dc47d0949 0x1c243c54abd85fe 0x22023c5c6d10e8a 0x5c40ae4abf8026)) (q (w 0xe261c485d882bb 0x103a150c1890541 0x6dc09f440f8872 0x40c086865e8873) (w 0x56e0ad89e8821b 0x1a8c36080bb1011 0x6243ab48098e06 0x45c3304ac18e02))) (q (q (w 0x3fc34e410d821a 0x43c08e867881ff 0xfcc0428416822f 0x105e3a3813e823b) (w 0x1a8a561c2ff0ea1 0x11143504ac5888a 0x39c1e18076958f 0x17dc4414ac981c2)) (q (w 0x10c40428655112e 0x4261f981090f0e 0x17a1f9c35b005d 0x20243ac48838062) (w 0x2b2e06584289013 0x104a566c1a309c5 0x104e1f383eb0646 0x1bda1efc3df1091)))) (q (q (q (w 0x1a6a567c697017a 0x12ba568c86b0a42 0x10ba569c15702f2 0x13d240cc42d1032) (w 0x5f41954ad5946a 0x71e0e383628657 0x1f821b1c1291419 0x95404447e183f2)) (q (w 0x11b62368a288113 0x227a401c4711005 0x80c0e4489f8442 0x13ae24984ea8393) (w 0x29c2382c7051501 0x40c0324a0d8216 0x83e096820e80cb 0x1f6a4d0c4711341))) (q (q (w 0x121c28947db88be 0x72616481c89453 0x28da234c46913a5 0x117c32449d388d6) (w 0x1926013899688bf 0x197a0dec1bd027d 0x21b433c4105820a 0x21b407e810490db)) (q (w 0x4160e289ee81fb 0x43433580ff0d65 0x43602a893881ff 0x1efa148c03f0521) (w 0x239c17a466b8b4e 0x1f063e086ba91cf 0x21b434881110cc1 0x210c25240fd81fa)))))) (q (q (q (q (q (w 0xfa41c282f70a16 0x54c451411187ce 0x7944d589c49087 0x13c523486d9432) (w 0xde01b80629273 0x18402e80310249 0x122444f852a824b 0x27161138879113f)) (q (w 0xaa24f7c10f0d79 0x32c49442a98566 0x220e0278882946f 0x1682523c4730a95) (w 0xac415681810566 0xe9c051841294e3 0x17cc2b683950132 0x14036855b0002))) (q (q (w 0xe142c385210f72 0x11cc23b88730c26 0x68451e40998186 0xe9e09080e0872b) (w 0x104e08c810f0d21 0x1ae2239c10f0d59 0x7ac451456d821e 0x21ce009805a8be7)) (q (w 0x1dca074c24301d1 0x11dc03d86130b0e 0x1c0c38586d30132 0x1fc204cc6c10e62) (w 0x1dce1f383e90736 0x1dcc03d865b0bb5 0x1b043a6809907da 0x1d6204cc7310e06)))) (q (q (q (w 0x1ec3c845db93da 0x196e44b858b0b86 0x202a3b9ca890e4d 0xed444c463f8c7e) (w 0x1e462c283a505de 0x1fc6096812f0a15 0x135c0e68a63055d 0xdd417b832f09f6)) (q (w 0x11fc44285c506ee 0x18fc13a82909017 0x13c504429183e2 0x22660fd813e8c7f) (w 0x13f641384fd03c9 0x227a43fc38d10fd 0x227e11382b1033e 0x1aea51ec07b0459))) (q (q (w 0x210a531c6ad10b6 0x68427e4a8183fe 0x7fc0a981e289fb 0xabc01689969513) (w 0x7ac47b89ac95af 0xb41a38a0903ca 0xa44a949ad804e 0x1ab24a9c02b0046)) (q (w 0x27ca504c6bb08d2 0x190422a4ad988fe 0x104c07d888295b7 0x43c35b48838402) (w 0x1c0c4ca86da8d6f 0xe261c8838895bb 0xf643dac7b50e39 0x1dfc2fc89a10f06))))) (q (q (q (q (w 0x16c19388be95bf 0x22fe028837506ee 0xdf419883ef0b1d 0x22fc38e846d066a) (w 0x2b7c04680930a9a 0xe3408e868f0242 0x1d2c38586d30e4e 0xc43bf85ef0ebe)) (q (w 0x2a1208ec7551302 0x22fe38e879100f6 0x24fc508880b0eb1 0x19d408e88bf00a2) (w 0x43c398875f0522 0x1d543bf85630d82 0x47454c8702823b 0x1b6c360810f0e62))) (q (q (w 0xd1c236871c823b 0x11b63938997065e 0x834285847f0bb5 0x1ec2c2820b070a) (w 0x11b449e871d150a 0x158c3af82910cea 0x195431d877f0bde 0x2a12148c7550db6)) (q (w 0x19d449e871d147a 0x158c2e6829115ba 0x1b04087877f0f0a 0x212a08ec11d0db6) (w 0xcbc150841f041a 0x24fc1ba84890eb2 0x296c01d86750e3a 0x1c0c06187bb13a6)))) (q (q (q (w 0x158c3028565138a 0x1b04087877f0a86 0xa46398811d0db6 0x7c407a8a9d0c9d) (w 0x24f41ba86750076 0x169c3bf8563068e 0xd2c32942a18a86 0x60440e81cd05fe)) (q (w 0x7b451383f90e4e 0x162c327807b02ca 0xa8438e8297150a 0x150c2b1861b0aca) (w 0x1c2c369877f0caa 0x1b6c087874d0e96 0xa444e287030a02 0x1b043aa8255023a))) (q (q (w 0x193c4fe82a8823b 0x1d3440081eb03f6 0x19d44f5819d1502 0x43c148c19d0c7e) (w 0xdd41c6891c852f 0xbdc27d42a18e4e 0x241c4c6814107d6 0x186c31d82a10222)) (q (w 0x1dfc32a807b0c0a 0x1543ac847f0f02 0x30c3af8755021a 0x2b643ac41118e06) (w 0x80431f89390302 0x158c2e288b70cea 0x44438e877f110a 0x1cc414b87030186))))))))) (q (q (q (q (q (q (q (q (w 0x474360810f0eaa 0x22f2088c75f148e 0x119431042978c7e 0x50427d83b30606) (w 0x196c0f581651146 0x1c7415d88f70b16 0x186c1488703149e 0xe543ac847f0caa)) (q (w 0x1b4c245875f0222 0x1b0408787550e16 0x262088ca47023a 0x1404360810f00aa) (w 0x22dc31f86748133 0x181c3e885870302 0xa4606184690666 0xa443ac81a1052d))) (q (q (w 0x2adc3b980990e3a 0x95439880c3086e 0x1c0c15d86c1021e 0x6cc1404099948e) (w 0x10c4084854112ce 0x26b4436842d0e4e 0x173432381eb02ca 0x43c3c288f70b16)) (q (w 0x26438182bb0d82 0x95408e8111113e 0x41c33f4099948e 0x1af423887188213) (w 0x293423786bc8223 0x1cbc23586bc823b 0xa5e1f087988523 0xbd2150c0cf132d)))) (q (q (q (w 0xd7448842a98e8e 0xa5c1f1446b85e2 0xd04067842c852f 0x5c2a4811c88db) (w 0x5c2a48110823b 0xce619c88408223 0xa82237c7a50221 0x285c14842a1868e)) (q (w 0x1aba237c46f0523 0xc2415440898112 0x11242a484790842 0x11bc0888017088e) (w 0x20e200bc291023a 0x1d72088c309052e 0x20a43b0411d8a92 0xa5e0ce89788523))) (q (q (w 0x2c405a824900f1 0x2c61ad834c80f3 0x5c3f5841b0e5d 0x42c080865e8493) (w 0xd3653186b08553 0x1ce2210c4730e21 0x43c3584447821e 0x11be22386ba8893)) (q (w 0x1a6a238c5450e05 0x19da239c6b10202 0x5c3c3458b820e 0x5c54b8a128bb7) (w 0x194e00b88f68c0f 0x196e17682ef08a9 0x5c0a485a503b5 0x112622487288b4b))))) (q (q (q (q (w 0x22c4243835f15b5 0xdf44b384b68cef 0x17543f283af06f6 0x150c442845f10e2) (w 0x30c30346af802e 0x151421882bb0d82 0x181a36dc5450e62 0x1b6c35e46078576)) (q (w 0x1e063ff88e68ee7 0x10c43b980c30c0d 0x1dce19987568c0f 0x181e36d86070e5d) (w 0x1b6e2bf87d30fb5 0x1a322c5c1010b15 0x1f4600b873b1122 0x1d5a3edc5450e75))) (q (q (w 0x40435947ff90b6 0x79a209c4130d3a 0x152422b469d8402 0x19e408986909003) (w 0x20043ae41138b16 0x1a8408086bc8b17 0x202e0d184e09003 0x20a6346827b0de1)) (q (w 0x115e22b85470b15 0x11c22c5c10f0d55 0x22f439f44718c0e 0x1aba41cc5450a92) (w 0x14043838a5f0566 0x228a357c4310e7e 0xb2416389f102aa 0x20e4100854514be)))) (q (q (q (w 0x1c0a238c45708e2 0xe141f247078c0e 0x5c199885b06de 0xfb42f6807b0eb2) (w 0x12c3c386571342 0xe1430143e5802e 0x180e00b83e707d2 0x1cfc38e83e50d81)) (q (w 0x10c423885490db2 0x180e1f6860288e3 0x1cc2238c54508e1 0x11c623887878a8a) (w 0x1cfa2c5c58b0df1 0x43c36048398a92 0x151423888391097 0x1bd442d86fe88e3))) (q (q (w 0x216c39c46ff8862 0x1bfc357871c9123 0xe14303854908ae 0x11c42448641115a) (w 0xd3442d84468d5f 0x152435786ff8842 0x190445683850862 0x2242357c4710912)) (q (w 0xe141a6871d07ca 0x1bfc36c8489115a 0x22b41c286af0a92 0x11c424486410862) (w 0xf964bb852e869b 0xd363c385450699 0xe1421887ff0e31 0x114423c878108e3)))))) (q (q (q (q (q (w 0x115c1a6854b08a6 0xdfc4e6867288f3 0xa3c00880b68a5f 0x27ec297873a8d5f) (w 0x151c48f8a5f0592 0x297c06c8a508a5f 0x14bc38c46ff8a22 0x29da297c7010dfe)) (q (w 0x276c09f415582aa 0x11541798a5f0592 0x1c04297864112fa 0x11e42a3834d0c0e) (w 0x65c479452f88ae 0x14d414789c28dff 0x247c4fd87e70a1a 0x129c47f88f3032e))) (q (q (w 0xd3422b870107c6 0x1d5a3c0c4790c0e 0x11dc305862913e6 0x2b240c080fb0e76) (w 0xfb423e80c9055e 0x1dcc1b74629802e 0x18a438c4787802e 0x102448f85470862)) (q (w 0x1e0424b890d06c2 0xd3422b84790e02 0x32415644978c0e 0x115c38084970a22) (w 0x168224bc607069a 0x9451888350cd2 0x270c28882b10302 0x45c36c86070e02)))) (q (q (q (w 0x19a453845118e76 0x14340088835023e 0x14441478535016e 0x181c38084bf0db2) (w 0x28540ab826c8a23 0x1c042888629844e 0x146c30645118c0e 0x1e1a3c0c0170a2e)) (q (w 0xbc1f5803b05ee 0xacc3c082a3013a 0x5c23b860b0bd6 0xe143b987ce8f03) (w 0x1cec00b81170f02 0x14441f684090e32 0x37c06c82b30162 0x27ec31480db01ba))) (q (q (w 0x1c0424b82c9058e 0x181c1a684570a8e 0x125e29784790862 0x270c28789750a69) (w 0x200c4e84511897e 0x213c03d8835023e 0x5040b6817107ce 0xa3c29a84af0a1e)) (q (w 0x65c09f84bf0a22 0x32415682af004a 0x1cec4be82f30a8e 0x1b642a387010e32) (w 0x19ca287c70111fe 0x60401280431462 0x144435780568087 0x10a288c2b1005e))))) (q (q (q (q (w 0x14440128a31023e 0xacc36c897d027e 0x226c09f40438592 0x36c164897d0086) (w 0x1c6428780d901ba 0x151c380836105e6 0x1a340418a848087 0x161c00b86f10d7a)) (q (w 0x1cec08b84770c26 0x1c6420483ed0db2 0xf9442940d9802e 0x1c0402180d9044e) (w 0x14bc24b864108aa 0x181c21884790a8e 0x1cbc1a680b108ae 0x11c44564043869a))) (q (q (w 0xd3402184890c82 0x151c058c34d0e5e 0x10241f687d081b3 0x224c1c287fe81bb) (w 0x36438c865b01ba 0x10c41a680430162 0x10c1a6872e8087 0xedc1de88928087)) (q (w 0xd7c1ad880a8163 0x196c38380b108aa 0x366021811d0cee 0x3760a486e30d71) (w 0x1c02179c54701b1 0x364303834d8a8a 0x1d440a486f081b3 0xd7c40580d886c3)))) (q (q (q (w 0x19dc058845506b6 0x10e179865b0086 0x36600b87dd1509 0x45634881150cc1) (w 0x1b9a179c84b0e7d 0x5c42c4237846e 0x4561548114877b 0xaa602180b113ad)) (q (w 0xf964b689f911f9 0x9cc13a820d101d 0x3ca22bc1590f46 0x5c07b40f3802e) (w 0xf4e00b83d281ef 0x3d2238c01708ed 0x5c07c40f5802e 0x107600b841c81f3))) (q (q (w 0x106220dc0170835 0x5c1eb4419802e 0xf6600b83d887af 0x107a1eac01707a9) (w 0x5c1b7441f802e 0x11de00b87ca86df 0x1dda23cc0170f05 0x5c3fc4497802e)) (q (w 0x144600b87cc8a1f 0x223a297c01710d5 0x5c3c24607802e 0x150e00b85428c53) (w 0x221232ac0170ca9 0x5c3bf4677802e 0x195e00b86568d5f 0x225a371c0171115))))))) (q (q (q (q (q (q (w 0x5c4964707802e 0x1dde00b89a88ee7 0x245a27dc01709f5 0x5c167477f802e) (w 0x1e0600b8956859f 0x170a3c1c0171441 0x5c31545c3802e 0x193e00b864e8c57)) (q (w 0x2a523c2c0171311 0x5c3ef47cb802e 0x1f3e00b8aa08f9b 0x28323e8c0171119) (w 0x5c53e47dd802e 0x1fe600b8a988fbf 0x2b423ffc0171565 0x5c4434803802e))) (q (q (w 0x183600b860c9017 0x262407c0171509 0x18143574017802e 0x212e42382a88133) (w 0x1aa2427c5f907ad 0xf62044c6810112 0x148451145818b02 0x5041d9468181e6)) (q (w 0x216602080f690a7 0x1d6a410c19f1041 0xc4071486b8a8a 0xf9622583e4910b) (w 0xfde1fa83f70bbd 0x3d2443c5490eb5 0x1f6605d87d90ece 0x9bc1f382450771)))) (q (q (q (w 0xee605d80f4848b 0x282a445c07d0ab5 0x294c07b488d819a 0xeac03885d8911f) (w 0x2c0b181aa8757 0x3d40ec81d700d2 0x8d42c385a701ee 0x1a4005855a8357)) (q (w 0x1df440780f503b2 0x23aa11ac04b0eca 0x22460ab84bb050e 0x175417081ab05bd) (w 0x29403380f28357 0x169c54d406780fa 0x91429a48938baa 0xc944528270848b))) (q (q (w 0x102414583e9048a 0x9dc15a82da912f 0x51c0c185590262 0x169c0ec81d70286) (w 0x43c35f42db8baa 0x22c62b186ae913f 0x221c39e48b781f2 0x9c02d473d913e)) (q (w 0xd94013805e910f 0x22fe3f28676913f 0x1b8a473c135098d 0x1fac20f48eb8312) (w 0x12ce0ac84b291e7 0xef247bc42303c9 0xe3420f48fd871a 0x245e23f87589223))))) (q (q (q (q (w 0xba0cac195027d 0xd1c3d08a1100aa 0x23d631488f4923b 0x1d3c37e87cd0db9) (w 0x1d3e1c6841a8dfb 0xf623eac7d5053d 0x1a0437b492d871a 0x17e41ec46819006)) (q (w 0x3e41e8836e9007 0x261c33b43d18bde 0x10ec54f841e92af 0xc0417c87eb087a) (w 0xccc2f0867710b6 0x1254247877e887b 0x4ac09784d692eb 0x25d4171843c92ef))) (q (q (w 0x17144bb838d0bc2 0x3e2171c3330cee 0xdb41ec443d8096 0x150a07cc41f01f2) (w 0x114c557436d9172 0x178621b847088a7 0xbd23b3c76701e5 0x4e410348b990e6)) (q (w 0x18b432b4207826a 0x25de0af81e292eb 0x155a4bec06b0aad 0xccc20f42338466) (w 0x1b843778557871a 0x155c35f49818dca 0x155e35686b10d76 0x18ca35fc8bf0a81)))) (q (q (q (w 0x176c28e84e909ce 0x18a4323853f0a82 0x140c388128c67 0x158c38380f5053e) (w 0xa7e33b87d30d5e 0x261e1f783f10bbd 0xbfc427c84f0d5d 0x6bc11d88129313)) (q (w 0x19c05281670006 0xe07b80a705c2 0x163a033c2bb0d7d 0x24ea052c3810706) (w 0x29e1ba83770646 0x9ba0b3c1010c21 0x1d1c4fe8417048e 0xec31a41af82a6))) (q (q (w 0x218c2e6876501ea 0x1af4080826f04ea 0xb2435080b9054a 0x278c319423b835e) (w 0x151c1c2851f0e76 0x8343ae850b0a0e 0xb740b4827504de 0x186c31d85d50942)) (q (w 0x11fc32a85430a1e 0x1d1436887090eae 0x1a8415987510282 0x122c26f88010eb6) (w 0x6e4164823b1022 0x6be0ac81af038a 0x24cc392423b92aa 0x13ec47e83bd05ee)))))) (q (q (q (q (q (w 0x20843508757087e 0x50406780c90e5e 0x1d6c11d80b90ea2 0x6bc3d681590916) (w 0x27f43c442a58322 0x6bc0a98747054a 0x8ee13881af8476 0x78c4dc81bf082d)) (q (w 0x8ec0ce81af048e 0x7a401189548477 0x6be0d7819d0476 0xb72001c00305b9) (w 0x1d9c16f423b8ece 0xacc4d581eb0202 0x32435080b90d7a 0xa960d7807b0562))) (q (q (w 0x19cc35e810b08ed 0x78c01d804f03d6 0xacc152826b03d2 0x164a152c1af00f6) (w 0xa9415582af04d6 0x2a8a0d7c19d035e 0x102c23d896d0026 0xa9609f807308a6)) (q (w 0xb32155c34708b5 0x1ef405042cd8562 0xb3605982cd04d6 0x11cc1c680990831) (w 0x1ef428b8a4d0e7a 0x7a41668283047e 0xf041e1813f005a 0xaac423884505ea)))) (q (q (q (w 0xcbc218835b014e 0x29e15280530eea 0x102a152c5f90d5d 0x29c23d82ab867a) (w 0x25d426b40a78eea 0xe0e205847a8647 0x1dd2053c7a1014d 0x9d447a42ab8556)) (q (w 0xbd41e083c3059a 0x7a402d801312da 0x1e840538a110042 0x4fc3ba847b06b6) (w 0x14c0fc81eb0556 0x22a434b40a783fa 0x1eca155c6910d36 0x1072166c6f708e6))) (q (q (w 0xb34155841d817a 0x150c33b85d50fd6 0x11ca166c6bd04ea 0x1fac34082ab083a) (w 0x1ec2a186770b0e 0x27fc35e82cd0166 0x10c41e18a31037e 0x152423d896d05ea)) (q (w 0xcf402d840b0026 0x29c013802d0042 0x29e4448347065e 0xaae39780c30e01) (w 0x25fa166c2170dc5 0x170407a43c383fe 0x24413b8279056e 0x11e447a864f0b0e))))) (q (q (q (q (w 0xad42aa440b8a86 0xad607885c7053a 0x1c1c303846514e9 0x150c2b2820f056a) (w 0xd240d084e2841f 0x9e4023820e856b 0xb7c170840b056e 0x1ea2107c6290b9a)) (q (w 0xade0cf81e502da 0x9ba205c04b06dd 0x24d220ec2830442 0x193a229c0950b02) (w 0x228c0f589550566 0x13c08f802304d6 0x2a2444c81e288e7 0x151c23944d78442))) (q (q (w 0x1c5443f870c88e7 0x1606387871b0e2e 0x45c34281070d65 0x176c2b483d48b27) (w 0x24b2308c6550bee 0x67426b463385fe 0x2434487809e89af 0x1a16545805c8d03)) (q (w 0x1c944c4875307a9 0x19542fc863b0b02 0xf7445745818d5e 0xb7a1eec0cf15ae) (w 0xd0c270469b9522 0x1af44d087188d7f 0x203c3f7840a8dc7 0x151403d86e28e1b)))) (q (q (q (w 0x47c06488848e2f 0x7a238dc0fb0826 0x11ce135819d08e6 0x1cf623987170db1) (w 0x1d405585290a69 0xff429a40ab84ce 0x2ac04f8077078a 0x2a9a055c2670442)) (q (w 0x2ac24c8a0b02fa 0x15c00d80230e36 0x1cf420980fb08e6 0xaa404f40578a8e) (w 0x12fc0be8929016e 0x12642988a0b0982 0x1602055c2af0b6e 0x164a260c0230c92))) (q (q (w 0x122c4c884c10136 0x14d41f683df0962 0x104c02b89190156 0x8c157873d01f6) (w 0x1ec113820d004e 0x151c2a2826b04ce 0x1cd449d802e80af 0x104c08b871b01be)) (q (w 0x1b8a055c2af0dc6 0x1dc05580c90826 0x1ec04d840507fa 0x208c2c040ab8a8e) (w 0x1cd206fc48b019e 0x22bc49d86e30d6e 0x37c4c885810856 0x27c20684110746)))))))) (q (q (q (q (q (q (q (w 0xf7c258848b0156 0x1b642a3807b07da 0x1c5c1e2871a8157 0x1b642a38a7b0a52) (w 0x5e402c40df88e6 0x324505803102fa 0x126407d8413023e 0x45c37186d8822f)) (q (w 0x11cc2a2807b0a8e 0x2ac29a411780ae 0x89c1068057022e 0x151413582670442) (w 0x26c202bc0df08e6 0x19a400a817f111e 0x1b6408f8209106a 0x26845418710802b))) (q (q (w 0x28bc20940ab8d7a 0x1dc00a80ab01f6 0x160404d840507fa 0x14d425783ed07ba) (w 0x5624686d900f6 0x16607d8059023d 0x20d4334888f0d79 0x5f40bc805914ca)) (q (w 0xb400a8499027e 0xa9c0cb81a3003e 0x15c0c080250546 0x151c23986d901be) (w 0x1ec1108227041a 0x562a2826b04ce 0x248c09240579422 0x293404d881f0656)))) (q (q (q (w 0xcbc1a3872f08ce 0x251c1ba82f7064a 0x1af43ee867300a2 0x293202cc07b0eb6) (w 0xacc02c4077861e 0x16624687a1055e 0x2ae06780c91009 0x111439785af0d41)) (q (w 0x16439d8431086e 0xaba02cc6d90a8e 0xde409f8023038a 0x2b3424584a7097e) (w 0x15c02c834909c2 0x9ac11082270932 0x15e23980150a8a 0xdd402888350c9d))) (q (q (w 0x151423980150db2 0x10dc39740598566 0x146c45f853f0e76 0xcf43a386810a6a) (w 0x99c1598059068e 0x151400a80570a8e 0x16650882ae80af 0x15e02b80150f42)) (q (w 0x11cc2a282c91461 0xc400a805101f6 0x151c02b8413023e 0x15c20980c900b2) (w 0x264200ac0150a8e 0x10dc3e540579046 0x5bc328813e80b3 0x45e508881081bf))))) (q (q (q (q (w 0x170a092c843027d 0x22920bfc7070f6e 0x5413842098952 0x99e2a2871c802b) (w 0x99c08bc7a1022d 0x42608486ac84cf 0x16fa133c2670e31 0x20440dc80df13f6)) (q (w 0x37e123816f044e 0x23e208bc11704cd 0x89c137827301be 0x5600a826c81bf) (w 0x269a0b7c49b0379 0x81444841b98332 0x99e1af846a837b 0x2c2053c123014d))) (q (q (w 0x4ac0c640b185de 0x63608087d88247 0xe22136c2e70755 0xb4c2cd42a385ce) (w 0xcae04d889685cf 0xfc0f8876f01e9 0xe260678a5086f3 0x12d21d5ca671455)) (q (w 0xc9410442bd857a 0xc9641382b68413 0xf1620d860101e9 0xf7615d86db0f75) (w 0x1b921efc4f91165 0x3aa1fec6830106 0x1e0a00ec0d1003a 0x3d2068ca1f0faa)))) (q (q (q (w 0x1e7a075c783159e 0x8c410f432d865a 0x3ec0738412881b 0x106e02e89c88823) (w 0x1c62233ca2d0d65 0x1a5a235c6bd0096 0x392239c2bb058a 0x10dc387401d803a)) (q (w 0x7fe0ff88988933 0x39a1e9c2ff07a5 0x2664217449b8072 0xaec2be44b5885a) (w 0xb961a882e48983 0x1692294c58d0c41 0xdd436c81810076 0xcee19d89c709c6))) (q (q (w 0x5be26e816f09c5 0x219a271c347146d 0x14c602f805d0242 0x23a22becac30e31) (w 0xd2c3cb45818696 0x16be41b864e8b37 0x15522dfc93708e1 0x5942a089670366)) (q (w 0x48a300c2df05ba 0x6c2310c29b0352 0x152435e41b1863e 0x272c10086bc8c93) (w 0xfa425482708d2f 0x11a2138c09b0516 0x287c56740998132 0xf462b183d08d6f)))))) (q (q (q (q (q (w 0x10620c4c1890fa1 0x42c0d546db86a6 0x1d1438488350ce6 0xf4447946e38da2) (w 0x12c19986770d5e 0x70c0dd87ac87a3 0xb740d884708377 0x15e42e6860b05be)) (q (w 0x70e15c857f0eca 0x155238bc83b0085 0x9dc13c896903aa 0xd441aa84d083ab) (w 0x5ac0b184a08e6b 0x1cf62a4811e82d7 0x1d4e347881b119d 0x1242376c6ed0ddd))) (q (q (w 0x17bc1b744918c4e 0x1d6e2f686568c4f 0x1954267861b14e5 0xbfc3ad836f0b4a) (w 0x1d6e2cf818e899f 0x17623b3c8b101e9 0xc641c9838b0606 0x216c23f836f0e6a)) (q (w 0x195c31685ed0666 0x19cc08586bc8607 0xc2e18587988717 0xca61df832905e9) (w 0x107a126c0310499 0x6aa1c9c38d0186 0x5201fc1f1007e 0x27dc39143bf8a66)))) (q (q (q (w 0x1254247872b0e92 0x1a3c08386c08a67 0xfe01f85428bb3 0xb8416e81eb1559) (w 0x2be14180ae8e47 0xba14bc055052d 0x1e8419e80331422 0x1514350403380a2)) (q (w 0x1dbe27784e08e93 0x27a23a4c7490d45 0x24d20bdc4af02f6 0x161c2de82e10756) (w 0x1dc1bb43ab8baa 0x41608284de80ef 0x96437486df053d 0x7d4118812b00d6))) (q (q (w 0xdb43e885c30e0e 0xaba0fac2bb0ca6 0x10ac2318a010b96 0xf84231429f873e) (w 0x250c07444af895a 0x12043bf40e98452 0x156442f86150a3a 0x88c4fa45cb8666)) (q (w 0x1ce404c87108eeb 0x1e261bf873e8f07 0x3dc079803d08c9 0x10ec1c3885a807b) (w 0x10ee4b785c0870f 0x21f22e0c86b0ebd 0xdec1fb85db0866 0x7bc13f88f48ebf))))) (q (q (q (q (w 0x1c1c036841e8f3f 0x1eb635786050182 0x6c21cbc857072d 0x1abc405836d0af6) (w 0xa3412941b1888a 0x23407c425380e6 0x8fc3f140f9871e 0xe3e44583f6847f)) (q (w 0x15ee0f3897b06ed 0x17fe48a85ff0ee1 0xaec28884410149 0xdb414a8606814b) (w 0x88c0ff42958e0e 0x1702288ca0f1482 0x10d42c74771936a 0x73414d44338866))) (q (q (w 0xa4221ac2171316 0x1ece227844d121a 0x1c7230cc6190b81 0x286a020c6750082) (w 0x127455547b78106 0x146628c85c0893b 0xabc4f881bf1495 0x1eee3d08a6b12e6)) (q (w 0x1d721e1c3c30eb9 0x1d344b981e303fe 0xdb40f98a748f7b 0x1d2c38585c70c9e) (w 0x7ce08581610da6 0x42c0f985bb10b1 0xacc158820d0e3a 0x50437986c1055e)))) (q (q (q (w 0x57c0b689cb0cea 0x7ce3dd87bd1022 0x1d7418181ff01a9 0x1b4c3a5870b0a6e) (w 0x195431d85070e9a 0x11fc19984d1041a 0x28e206ac6570c5a 0x1d644138325032a)) (q (w 0x1eec38e874d01aa 0x17044b9848b0e62 0x204a06ac1f30eaa 0x193c006806d02d2) (w 0x1f7c27d894d034e 0x50409f86c10216 0x18fc26b8a810cea 0x142c283851f0eba))) (q (q (w 0x11fc32a861b0c76 0xacc06a83950eb2 0x8344b982af0e42 0x1d34369874b0e16) (w 0x17043dd87550e3a 0x35615881f30916 0x25cc15b89c113e1 0x9c4034195833e)) (q (w 0x67c4b982af13e2 0xf0c06a4195832a 0x1e220cac19f032a 0x7ce38e875d0a92) (w 0x1540f9804f0ce9 0xef4323850283e7 0x1d220ffc6290b86 0x151c20943038202))))))) (q (q (q (q (q (q (w 0xf0e2a48800864b 0x12c3b344d78826 0x14de085866e8a07 0x16ee33081070cb9) (w 0x16ec08d810b0cf1 0x4b409485a28237 0x30407c45a38256 0x235c2938a2881f3)) (q (w 0x85c13b86208a4f 0x13c43b45bb82ca 0xd1c4818aca8cbb 0x1d9e50e87a48e9b) (w 0x17023c4c7e90b81 0x88c2e0439f873e 0x89611285c08447 0x1702292c5250b81))) (q (q (w 0x144c2e045158a2a 0x145e28b85c08a27 0x1232243c4870b81 0x14342e0448d8a02) (w 0x8ae280822a8a1b 0x17021d2c5010749 0xe742e0439b8736 0xe8e28083a2873b)) (q (w 0x1702113c2270b81 0x140424547a59076 0x1ef642685c08917 0x17023e5c8ad0b81) (w 0x229c2e047d990f2 0x1f8e46b85c08fbf 0x17023f4c50111a1 0x1de42e047ef91a6)))) (q (q (q (w 0x190632085c08ef3 0x1702321c6430b81 0x1d842e0480791b2 0x204e49085c08ec3) (w 0x17023cac7950b81 0x1b5c2e0481b929e 0x8b6280822c8daf 0x241a30fc61f0b81)) (q (w 0x230c2e048218a02 0x1c8628087209077 0x1702125c24b0b81 0x17d42e0452b8a56) (w 0x210e50085c08beb 0x1702422c8750b81 0x247c2e0484d9202 0x118e23185c090af))) (q (q (w 0x170242cca190b81 0x289c2e0445988b2 0x14b629685c090bf 0x1702433c89d0b81) (w 0x25742e0486b93ea 0x21de52a85c090eb 0x99a43cca290b81 0x14043c842678a02)) (q (w 0x21b643685c08f23 0x1702150c5010541 0x1e5c2e040438086 0x21f647f85c08f2f) (w 0x1702148c2910b81 0x140412248119022 0xcae280832a848b 0x155a43fc9b70b81))))) (q (q (q (q (w 0x45c2e045578a02 0x37e06f85c0822f 0x2512444c50111e1 0x148c2e0488b8a02) (w 0x12d628084b48a47 0x17022cdc59b0b81 0x16042e047178e2e 0x6ee0dd85c08b03)) (q (w 0x17021eec3dd0b81 0xca42e047758eea 0x14ce28085328653 0x1702257c4af0b81) (w 0x14041f2429f853e 0x140628885c087cb 0x1702288c9b30b81 0x149c2e047b38f66))) (q (q (w 0x26621f80988a4f 0x4fa2e0c5451391 0x29b20fec1fd03f2 0x11fc524488f8052) (w 0x85c30348918cae 0x226610b88ea912f 0xe8a152c2a51295 0xec411b489d876a)) (q (w 0xb2e0df82ca846f 0x4c4b680390705 0x229610685168707 0x244a001ca7f0005) (w 0x2412453c23714fe 0xcfc50248a99472 0x22fe2438a38915b 0xdd42bd84f709fd)))) (q (q (q (w 0xec3e644f780a6 0x15ee0c98a4a89ff 0x25da461c1ef14b1 0xda0c8c1330322) (w 0x243437940378406 0x80e1cf88510dd6 0xdfc37886850cc9 0x151c3e546658dd6)) (q (w 0x9c01086650dce 0x1d8440d83270dc2 0x1e9442882f50406 0x122430f839f0f7a) (w 0x33c21542038dd6 0x80a332c39f0dae 0x21444868291140e 0x80e37586d7073e))) (q (q (w 0xa7a342c0cf0dad 0x1a14320820310b2 0x18c43cb42038cca 0x146c452429f873e) (w 0x1b7415f860d053a 0x20fc2278695046e 0x2e435480f300f6 0x184c2b28587073e)) (q (w 0x1bac41e86e708e2 0xa7c21883ed046e 0x24343bd88a68c1b 0xe7c36e860d10a2) (w 0x1b9c23886130baa 0xfb411b86eb107a 0x19f2306c29f0862 0x24343bd807b0006)))))) (q (q (q (q (q (w 0x1ba4212835b10be 0x161c2ea86df0d86 0x1b9c23886130ade 0xfb411b86eb107a) (w 0x22bc354829f0862 0x20ca001c39f0c1a 0xe7c45a84890f42 0x257a2b7c0030406)) (q (w 0x14bc272857f0fca 0x1b74354869509c2 0x1094503858110b2 0x1ec14f8431046e) (w 0x10961cf800308b2 0x191c23883f50369 0xd2c3d241b58c16 0x14bc35443f5884a))) (q (q (w 0x8dc29f864d0b0e 0xafc22c807b0862 0x122418689030d2a 0x1bac00187610406) (w 0x19435442bf853e 0xafc28d8517041a 0x1b7c36186e90dba 0x1b9c4818695073e)) (q (w 0x80c244830d108e 0xa7c37580030ec2 0x7a436a406587ea 0x216419780270e1a) (w 0x12ac03286a9115e 0xe7c11b83f50912 0x1ec3b082f70406 0x15bc370800308b2)))) (q (q (q (w 0x1962a286f28007 0xe343b942038de2 0x394121822a853f 0x1ec44940e5855a) (w 0xafe2d8873e8487 0x27521fac8030d5d 0x112c23d44258896 0x4ec2a289f088e3)) (q (w 0x4de3a38137027a 0x26c14584090489 0x4f6028811e8277 0x4dc4a0879b06e5) (w 0x15be31e84788957 0xae010802b01c5 0xfd2306c1211109 0x1ec5268631870a))) (q (q (w 0x19963cc83e105ee 0x104a342c9510a29 0x22e2015c0fb0056 0x144493833d0042) (w 0x151453f433d826e 0x1b760f887808dab 0x39a36fc3a50085 0xbd201ac03507e6)) (q (w 0x4dc3bd42f5826e 0x1bae09b884087e7 0x4fa3a3c1370fc5 0x4dc486413f826e) (w 0x1dee09b89028ee7 0x1e523c0c137121d 0x4dc4fe4795826e 0x1f8e09b8a0a8f37))))) (q (q (q (q (w 0x217a401c137107d 0x4dc4944833826e 0xce609b8338907f 0x211a148c1370521) (w 0x4dc4fc4841826e 0x217e09b896c908f 0x2232425c1371095 0x4dc4b14885826e)) (q (w 0x29e09b80a6911b 0x298221cc1370871 0x4dc09248a5826e 0x1a0609b8680824b) (w 0x138a196c1370659 0x4dc19444e3826e 0x1ece09b87b28653 0x149a1f2c13707c9))) (q (q (w 0x4dc2804527826e 0x1d3609b874c8a03 0x7f23b3c1370ecd 0x4dc1c141fd826e) (w 0x4de09b883c8707 0xe5a41ec07301c1 0x26241fa83a900e2 0x11e4383804705fe)) (q (w 0xe5e34b811e80e3 0x1c2a453c25b11e9 0xf042cd470b8a8a 0x1fbc471884305ea) (w 0x190443047ef890e 0x1c22320c39f0f96 0x13f425647098e16 0xbbc3a344ad890e)))) (q (q (q (w 0x12744d385470f2a 0x5cc24385130a32 0x1e5224ec7710ef2 0x1dd409f8547134e) (w 0x5cc24382ef0736 0x12b424e87710ef2 0x12f413586848a27 0xe8417a87d707d2)) (q (w 0x267c194849d0a26 0x1de43b884870f12 0xbb441d449d895a 0x219c32187d7098e) (w 0xb4403816f0446 0x1de40b98487093a 0x1d1a0b9c4ad0ee2 0xbd418683a10a8e))) (q (q (w 0x12760b98487133e 0x4cc26383490be9 0xe6c2a4834989f2 0xbbc4cf88750f12) (w 0x12b62a38487093a 0x131c13588a908c5 0xd2409983e713d2 0x21d43c4854909f2)) (q (w 0x190c177899f0652 0x12b42a38487093a 0x9ac016880684d7 0x12762a4883a8693) (w 0x9ac1a484d905e2 0x4d41118904895b 0x27640b74513890e 0x144e243887f0a26)))))))))) (q (q (q (q (q (q (w 0x131c0bd81350d4d 0x5ee24385130412 0x14ac43b813513c1 0xf8427e81a302f6) (w 0x13b42a387470622 0x13640b9848705ea 0x5ce256826b0692 0xd2426c82ed0939)) (q (w 0x121c450417b84d6 0x21820b9c17b02e6 0x1f4501417b88ba 0xe6417a426b8e12) (w 0x27044b9813e8693 0x200a0cfc19f056e 0x200a15bc455076e 0x1f5407943b78692))) (q (q (w 0x127613683d488ab 0x175c132840d1455 0x103638485870b7a 0xf5a256c4bf10fd) (w 0x1774526436b86d6 0x264a263c2f7061e 0x144a26cc2f50652 0x56a2fac22911ce)) (q (w 0x6842fa852b026a 0x1364176899f06ba 0x56e24384630736 0xca426c839b07cd) (w 0xd74566815a89b3 0x56e26c848709da 0x144c569817d0835 0x209c0b9852b027e)))) (q (q (q (w 0x1ebc075417d890e 0x223c38c804b03b6 0x50447782510822 0x4d411189e90a2a) (w 0x13b40ad89df02fa 0x228400f87170db2 0x6840cd81a3100e 0x6041788029005a)) (q (w 0x5cc24384d9133e 0x226c433813e81d7 0x5c420d415b890e 0x5cc09f84ad02da) (w 0x1bda0b6c487104e 0x1adc23580d1078a 0x277c402832508e6 0x5b4292851501d2))) (q (q (w 0x13b40ad8463070a 0x1fb438b84dd0db2 0xd0c0d0819b0346 0x6044118827003e) (w 0x5cc24384d9133e 0x13644cf885901d6 0x1ba40d5401f890e 0x12c0ec8129114e)) (q (w 0x195c2b085431342 0x1242a640d18e12 0x1c242e340498e12 0x1140e8840c81d3) (w 0x25423c854311ea 0x3dc53c80f281d7 0x24465415b8e12 0x1c1c1fa83f10182))))) (q (q (q (q (w 0x1c241c682a508f2 0x4bc55e86cc82db 0x1c243e241718252 0xec05c819e82fb) (w 0x29120cdc9350bae 0x67e0d18875090e 0x150202bc1a300ad 0x200454880f50ace)) (q (w 0xd6427542238d7a 0x1b4411180d712ce 0x15fc3f285791522 0x1a6c350886302ca) (w 0x1af407a87650b9a 0x173434d82230366 0x35e35e80f50eca 0xfe20d9c1cb0415))) (q (q (w 0x159416f82dd02ca 0xe41d3420b8baa 0x18c009877a8447 0xd8c0a6855884a3) (w 0x1c2404a876d04ca 0x43c212873a829b 0x1e121a1c6bd1002 0x195c2b0881714ba)) (q (w 0x269406b43598e12 0xd8e2a3873a86bb 0x17a1d3c47f0ead 0x18605380610706) (w 0x154a053c7091029 0x1c2400043838e12 0xf1638485588003 0x19121fcc7090ab5)))) (q (q (q (w 0x1c242c7441b8e12 0x136638485de895b 0x154226ec7090a99 0x1c2411e44eb8e12) (w 0x12de38484b6847b 0x2592276c70912d5 0x1c240c545138e12 0x51638481448317)) (q (w 0x1da228ac7091475 0x1c24232452b8e12 0xb9e38482e688cb 0x87a2a0c7090ae1) (w 0x1c240d5421f8e12 0xfde38483f68357 0x8d216dc70905b5 0x1c2410742358e12))) (q (q (w 0xbae38482ea841f 0x1322a6c709130d 0x1c242df404d8e12 0x70e38481c28aa3) (w 0x1d7a01fc709007d 0x1c2421d45538e12 0x156638485ca8877 0xf20d8c7090361)) (q (w 0x1c24052403d8e12 0x10ce3848432814b 0x6d21c7c709071d 0x1c2403841b58e12) (w 0x150c2de826280e3 0x156e37886d906c2 0x20ca2b3c0c91021 0x7f44364571819e)))))) (q (q (q (q (w 0xbdc38686d912e6 0xdfc1f9867307c6 0x1c6435e8343013a 0x216419783471022) (w 0x15c4217885100f6 0xd0e1cf873b019e 0x1b641c488f712a9 0x1c643868859004e)) (q (w 0x21041f1881b05ee 0x10bc215832f026e 0xd0c21286a10202 0x2e43834389873e) (w 0x109435081010712 0x1af403d839f0686 0x41c35e43438ae2 0x1d722b8c68d0713))) (q (q (w 0x217c26b45798a8e 0x16fe4f7873a8b1f 0x10dc42e84cb0479 0xcec3ab88710642) (w 0xd8425284a308fa 0x195436c87e50c36 0x1bc414b834f0cee 0xc2408b875105ea)) (q (w 0x1cbc3a283670f3a 0xbdc2df873b0686 0x1d5c199885c8643 0xd0c3978313003e) (w 0xe6c19087190e76 0xf9c2bc83e9070a 0x8f40d1814a8677 0x1f9419783310eae)))) (q (q (q (w 0x1d1433b885d10b6 0xc5c4388437070a 0x16fc39d872f0676 0xe141cd83210e32) (w 0xd0c2bc83e907ce 0xd0c438872e8297 0xfb42bc85bf0e76 0xa5c36c414b8296)) (q (w 0xd9c08b8296862f 0x146417b8aba852f 0x994204820d07c6 0x1d742af861b0d1a) (w 0x156c1b0865504f6 0x1ec3a882970db2 0x45c378814b0cca 0x180214bc79d06ce))) (q (w 0x255426e84370566 0x2e406080470e76 0x1d1407984790a8e 0x1c6403d872f0da2) (w 0x1abc2b182970d7a 0x150c2ea86770fca 0x190c14b0686 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220454363217926),(1,986406528108871734),(10,1121499123901980838),(11,1117019163707261025),(14,66498963705999737239085204),(15,1058472920454709362),(21,1008927276434358305),(25,13893214353),(26,61964384996721368115658894),(27,8892109854235006476424),(30,963203790936997240536834424849),(31,3689560502618242146321),(32,1117005966949474319),(33,995415378846400626),(36,14351922699557398528015),(38,23575750736072334194630662),(43,131957167767739),(44,3579078225698459222047),(48,68009715026031669142495374),(50,16174727222),(51,7248511035),(56,2312449737668424247267662166745110),(59,127007485706326),(60,65289816399338940839149704),(68,117659959230487),(76,481935193209544730),(82,960671697210010158556764176401),(83,264949393471234821048244518918),(85,123157852938333),(87,55315034689386229911437448),(88,1035949424760234190),(104,6714970653592272502815),(106,9150620991290315456666),(107,72541305038460888046321678),(108,195611453197918226425913270294),(110,8486186851289478258711),(111,842273745968218226),(114,544750443698991235197847158899),(116,1751930493898842135),(117,282276625233717865230715060255),(121,1288047087694594070),(122,1288047087694594062),(123,1288047087694561294),(124,856757880895007686586643243027),(126,85772108693537),(127,123155772473377),(130,1080993118353334442),(132,113259898847265),(134,15772278959),(136,1013428677844263113),(137,10470228001),(138,10470162465),(139,102816619053134),(141,10201727009),(142,2031841),(143,15033565217),(145,32040223802814887383883816),(146,824257699667894444),(147,103915862720668),(152,14905419600110310195234),(155,1013431426891849943),(157,9187523502030688821363),(158,123159195017249),(159,12081004712),(162,31133529438104465258635282),(165,1080982120619491442),(166,51509958133631061579194132508990234642),(167,10847144907794660253702),(168,10847144912192706764806),(170,1121523314097250473),(173,1002817873374779577945752330262),(174,126455515504777),(179,1441184320109928477),(181,1612345298024603689),(182,19109721485375612037220243545558081558),(183,1058470170803470504),(184,1612415116274950179),(185,1058472921126355058),(189,8265127749902600339612),(190,247614305093061503704348508178),(191,55617339480852335115362330),(196,481918149437284378),(197,2140029502325308669958),(198,2176931990524217401358),(199,1342130966965354539),(200,8486344547104082747565),(202,1117021912754938010),(205,708172733763010338040922243103),(207,1080993118688862322),(213,1072086298937728802744458010638),(215,131953946189999),(216,247617326522031693658044211226),(217,1035928531555762223),(218,8356639990833826428392205388611609),(220,1085496717980688557),(221,842273747243212914),(222,8892371075658583056529),(225,5821299173575732080023232848306202),(227,16108069005),(228,8892389092256384262289),(234,7870322672225898957079418149060642),(238,100067437764751),(240,792729753094307879),(249,16644432015),(250,55010072661427373574668305),(254,98967926202513),(255,4243165518150721036314),(257,1490998),(259,131953543487662),(260,131957033328807),(261,8782565638935489725668479102959648),(263,247611886318976968973818789919),(270,282280554095039643588122443794),(271,4206118886174890352646),(273,61964384938171274156474513),(274,102816485367922),(275,102816619585650),(277,100067639189619),(278,8486340044054076768371),(281,2312442301262406305528384630046738),(282,1022662088029581465168818470943),(283,12214255649),(285,2213861508018545573910),(286,940868888227695156322321924168),(287,8523229028602338467990),(288,103916131229862),(289,130872971697813208642543630),(290,616564265231618840321659682931),(292,15385665541237277081626),(293,1117016964818419826),(294,544757696257672149703024877713),(296,547235692546736558660801142924),(297,75264635128894884081279129),(304,11437499272096421175318),(307,1067473522573025395),(309,1841990941372784663),(310,247616118444883924500303011846),(312,75264229494199290384801945),(320,74955503988154381854113816),(328,69823546729544850863652978),(330,2176968032515577339926),(331,1080982121961971826),(335,6937391256114866212516770131591240),(336,986405980031377523),(337,284756435391235138336973930502),(338,517963990832963606),(340,69521389070625237620080840),(341,1080983769818849307),(346,129207784562863),(347,8265136760400725508246),(350,1711431637256331309),(351,136354476015709),(357,103916332548273),(358,517946396431958042),(359,53330005327897),(365,8782530964222715566986650928168974),(369,4243233072146943696927),(370,3911160149773885464648),(371,63140358268550226457282989915346690082),(372,3652689537967054798854),(373,30226429398166602210934808),(377,16644833313),(378,14228750536),(385,10469253151),(386,12027664488512367419398),(387,12027736546106405347334),(389,15503843529),(395,1035941726299537454),(400,75264487676542782677073952),(401,58830449360938),(402,16711385121),(404,1058472920589369458),(405,75264487744112170787610739),(406,4787223137138912663617736597930120),(410,4243215057748501389391),(411,1486246157188956235),(412,8302021240799134081227),(414,7822351841238105399441),(420,986406530055766216),(422,16711630906),(427,129207784661199),(428,17780452830676257372643791779796344850),(430,72542412068292992595918862),(432,1080990366620311591),(433,16712073312),(437,12617969311018599497743),(438,4026990624),(439,1504245711217672206),(440,1974302),(444,2213820975621899239441),(449,218255339962374),(451,481935193746874447),(452,16106397721),(453,16107307041),(455,2028481147634191950832189986496518),(457,104576326557677776622018591),(458,129207784661167),(459,1008909132612509726),(461,118211795902578),(462,120410819158130),(463,120410953375858),(465,117661972979827),(466,119860996235379),(467,1080992561147732067),(469,15975272211790069760031),(472,15100985398),(473,13283268078368901627942),(475,8154447287109207785622),(476,10551803340134145040398),(478,50583642456090),(479,1121524412870746278),(481,15100772385),(482,222653386473478),(483,73752592532275843088703636),(488,32342123373969347006685210),(489,12618036865563303231567),(490,1540279456911474710),(491,1540279456911376406),(492,1540278906820018198),(493,127001244287006),(494,4206294548001371447310),(495,1080993118353457324),(498,8523409193480435769459),(505,119311441690777),(506,47834259308566),(507,15052993577442018426905),(508,224852409729030),(510,8043600154838469697559),(517,12322780866295170981919),(518,71946777681972486200700469567958466566),(519,104576031436796394391986205),(520,8265132240304329556001),(521,15033663521),(523,131953476337832),(524,1558296054712647754),(525,123623216985037856403873806),(526,842273747780182166),(527,1558295504352788506),(528,123159127375905),(529,103915862761628),(530,1013430326775996573),(531,130306826453197),(537,14315123814493904920648),(538,6369444173129812637842476311650351),(540,98967926169768),(541,435578046205519662110949182453532078579718),(542,10551893420373029634070),(547,1053965465220816927),(548,123159932780577),(553,26297162157928485549760526),(554,18136064199188913963876374),(555,571983612963129055019895357466),(556,986407080079573106),(557,121510666248348),(559,63778184716348),(560,2029358041783033077782),(561,1017928976990388338),(562,14351832620417824284678),(563,1008919572671488015),(564,12765628834750780792858),(565,131955220144143),(566,120960977576123),(567,128657893703713),(568,1013430327178428573),(569,12483526717),(571,2213825479221526577166),(572,17594266599438),(576,194620672491619),(577,194621209362531),(578,194621209395299),(579,129208120270962),(580,15705358563),(581,15436898419),(582,15705333875),(584,224307419086888),(587,2066251526631850164238),(588,981897974974750798),(589,66498484090639526938230929),(590,465522895184273126349768142905644115214342),(597,118211728761030),(598,1747451636638908488),(599,571996610391591634844800704626),(601,1040455772025577647),(602,986405979695562867),(603,4317051569790144544820),(608,486439341250707488),(609,616567892894588971334980010152),(610,1117020816129196200),(611,8523328116583991533599),(615,32342566095827116572925966),(618,32644945066126123295170586),(619,1277985),(620,1837523629186318408),(622,213857293451270),(625,120410416414877),(629,216056316706822),(630,14942272545964605792262),(632,1058458625931436205),(633,1085495067303870637),(634,131957302050988),(635,596757828733772546724802691217),(636,131957301805228),(637,517972787932479526),(638,15772434607),(639,644071375254192175),(640,8892371076209278574706),(641,355810211233259546),(644,111833718681875605451677746),(646,134705409581170),(647,3221487645),(648,8671010163818981802098),(649,15089702383366206349318),(650,1837523630058872904),(651,134154512908402),(652,124258908258418),(656,10551947470165694996502),(657,1121520566325100658),(658,136905640812658),(659,9150643533480057020530),(660,2957639),(661,14942074387581001416719),(662,1017916332539568242),(663,10551803340134145040406),(664,60150553536432805996773516),(665,1666451723256750181),(667,1035907085977788447),(672,27202970916779489044348934),(673,432),(678,15052993577442018517068),(679,14698537102),(680,123323420558933362301591584),(681,123314123386406114666217497),(682,14315123789751604543522),(683,856725237389638826925274415130),(684,156546838469044241108743050036489664741382),(685,8855473083362115518486),(686,15089887040847405711394),(687,3449143),(688,3481903),(689,3514655),(690,3547451),(691,842273747042017394),(692,120406858768467),(693,118477903405421912725274630),(694,126450683093025),(695,932353976664580118),(696,16107372577),(698,3318043),(699,34457706651298201522634779),(700,1966305),(701,113811266068653),(702,1080990368231252039),(704,1058466323385000050),(706,1035946125889749142),(707,3547423),(708,14499591230488700059682),(709,123157785034785),(710,3187015),(711,123709890822177),(712,3186983),(713,15033630753),(714,3186987),(717,1058466873409724530),(720,2213825487468602064910),(721,247723820377620494),(722,463901001343385614),(723,3547439),(725,247603725700719154157431570448),(726,175925820325936),(727,1080959577744703520),(728,136354072371293),(729,3383607),(731,14832607381),(733,52174531574135881641439197620817240110),(734,3547447),(735,16107962401),(736,136904231731344),(737,32989308665882),(738,3416427),(740,13208332681418425950255),(744,2213825487468333629454),(746,3547457),(747,10551929453568162258970),(748,16644243489),(749,53332488683552),(750,396364600662482975),(752,1585320401255989280),(755,14698537158),(757,3383631),(758,3481935),(759,3514703),(761,11745411121),(763,3449175),(764,3514711),(766,8892109854235006476430),(767,29319808766374983864942618),(769,532359555005559852862892752910),(770,3514715),(771,30790016974870),(772,102266997989527),(774,8117274542246364086417),(775,3514721),(776,66194370657973198062354454),(780,1017933926738837618),(781,3449191),(782,3481959),(783,1017933926738862194),(784,52174349017582079009859655311515041832),(787,1932087675817869326),(788,413),(789,481918149437308975),(790,3481963),(791,1085494518957662409),(792,116004315774998),(793,103367400792108542871592982),(794,103915594293390),(795,3383667),(796,3416435),(797,3449203),(798,13893156879),(799,132502896590993),(800,1117016967100424306),(801,124259109585010),(804,1843230),(805,1842027227269890082),(807,4026925088),(808,102816753819802),(809,3959816224),(810,420),(811,424),(812,12618090910408166268998),(813,123160135155913),(814,7453272829182474403985),(818,14161666199),(820,113259361722383),(821,15975362285431414972430),(827,416),(832,136903761952919),(843,102816082436126),(845,1441283832623267872),(846,1085463728604979342),(855,428),(863,129758144340138),(874,132503366205497),(875,8338914727845095194738),(876,1425454),(877,1558295504352813130),(878,265738218685833233),(879,8154442783510117376206),(881,15975961310911032188942),(885,123709622509772),(886,8634112154473641828406),(894,747786514375157185341655736334),(895,103366643785885),(898,65889777844154731103141894),(899,17594266632214),(902,23879015370789649801011222),(907,8154429267762761384050),(909,1008927275360616481),(911,8043744286519219970071),(912,842273197621723251),(913,96722773211589328304013344),(922,199018786078797),(926,16174415905),(932,1277980),(934,986403781008228509),(935,12765664863547799822362),(937,11807033183451094679607),(941,1819512527466627115),(944,986407080079966322),(945,2039838),(946,3383583),(947,123709756727503),(949,15839617231),(951,1085496716369961130),(953,136903762043084),(955,3959832618),(956,1058473471284658290),(957,121510733349021),(958,3383599),(959,63779392733266),(960,136903761952921),(961,70730425516595134570651674),(962,26391433527334),(963,100954161428869262558674958),(964,1062978720179241074),(965,72538648572195291275821096),(966,1117015867252736089),(967,1058466873409683663),(968,8486484176836486152307),(969,127008023109834),(971,990912328974811250),(972,1695942),(973,842273747646120104),(974,15503909071),(975,25841274978329),(976,1695899),(977,1040432681274695830),(978,986406529451376754),(979,129206509478030),(980,1058448728514674830),(981,11142297321521979711530),(982,409868250168680467),(984,13892698183),(985,75264155662188648540119154),(986,136344676917263),(987,1013393482733314071),(988,10551947470165694996494),(989,1117006519592149162),(990,1017933926604423282),(991,11142315338119512449038),(992,91282533294896190184472590),(993,927841582420713487),(995,265738769112760346),(996,1044962122311065775),(997,1117016966630621298),(998,463901001410535438),(999,53332421484570),(1000,32989308600346),(1001,3416379),(1004,1058448729051447410),(1005,16711942240),(1006,270241818246037521),(1007,1121511768218574962),(1008,11745468561),(1009,6899906535768945041562),(1010,3416445),(1011,12617998514),(1012,8043753311868605218931),(1013,3416411),(1014,127008023109774),(1015,8892389116448727556210),(1016,203417369329699),(1017,1040432130981970062),(1018,1040443126635159694),(1019,963884133134033071),(1020,409860004838113311),(1021,30),(1022,131957301944492),(1023,517946946456313882),(1026,123159933321309),(1028,11585672299652530274351),(1029,53332219789341),(1030,120410080493651),(1031,10551893420373096783894),(1032,842273747041992818),(1033,69520134538887693346340978),(1035,11142315338119445266446),(1036,8265127745504016564378),(1038,1117021362932006955),(1039,1040455773166624934),(1040,837770147146154099),(1041,15772434587),(1042,129207314800782),(1043,15772434575),(1044,131953610391609),(1045,118211393175753),(1046,8523413693780991590574),(1047,96218677321870),(1048,11585073225236054728730),(1049,986406526230118514),(1050,131951059410991),(1051,131953073455153),(1052,16644972640),(1053,8855495628300301713522),(1054,56826191963904516446953612),(1055,986399382491603098),(1056,123709890977992),(1058,1099002566443196530),(1059,1013431426757615773),(1060,119311374598343),(1061,69521536658088626178605256),(1062,842274297670320242),(1063,48384350666774),(1064,120410617782426),(1065,13283268113553609736232),(1066,124807925784691),(1067,1121511768487010418),(1069,481935743771099215),(1070,53332421525578),(1071,123709890822301),(1072,14765744338),(1073,175925618802717),(1074,7505387856700126030729720984199195),(1075,1121520564311597170),(1076,247615514129579597174357114886),(1077,1017933376915914866),(1079,1040449725517127830),(1080,53332421574688),(1081,7416311777693990502540),(1082,1058472919582457970),(1084,1099007517198532722),(1085,1085494518957400233),(1086,103366643867762),(1087,1058473471284396146),(1088,720662261774008456),(1089,1085463727195299873),(1090,8080516178031825715357),(1091,914318695018365064),(1092,842273197286178931),(1093,119861331779699),(1094,103916399558813),(1096,517973337956999210),(1097,130872972157180921396854798),(1098,8486331036855090659496),(1099,517946396499173398),(1100,4243233054552609906714),(1101,1121523315976364201),(1102,119311374639219),(1103,71334740847990244883177612),(1104,15772434639),(1105,11812593830),(1106,842273747042107549),(1107,247724370401951767),(1109,1058466873409683661),(1110,8670960626971792859293),(1111,120410617757883),(1112,287),(1113,15839617250),(1115,17044175241230),(1117,1085496717511073962),(1118,136353267449953),(1119,8855495628299160641650),(1120,1080993118353596618),(1121,59485042147181789892837731798043901986),(1122,1080993118353457354),(1123,16617195862012337906097615151594356742),(1124,1666430276203339874),(1126,118761684885527),(1130,14905419605058649391138),(1133,972895730301067417),(1134,1044962121573015718),(1135,129207382007995),(1136,129207382007965),(1137,1085496717980950733),(1138,118761685434439),(1142,127008761258150),(1143,136355885252797),(1146,3758489632),(1149,1013430876867133593),(1150,517964540790104090),(1156,1121523315238314134),(1157,12618090908207934595091),(1160,12765664862997775466522),(1161,175925820325920),(1162,175925820260384),(1163,1117021358166696035),(1165,65288746528717261354746001),(1166,120410416210060),(1170,1040451924875927757),(1171,113813011087505),(1173,1666395090622799925),(1175,127007486197961),(1176,127008291610831),(1178,10551929453568162258958),(1180,129204428857489),(1182,14698537105),(1183,15772278929),(1184,14430101705),(1188,1058449279075868826),(1189,12618090910408166268950),(1190,13208386729564038815782),(1193,132506923163803),(1195,63779392602162),(1196,16711598134),(1197,1058448728716075162),(1200,13893189807),(1203,1711543786435682336),(1204,14315123789751940145186),(1208,14905419600110645796898),(1209,102816485294234),(1212,1035927981598785678),(1214,2312442300355490579888528234397719),(1216,7018293144695921571928420030791706),(1217,71334740847996841953042572),(1218,11031603344631304355874),(1220,463919145969901590),(1223,8855495625552529277082),(1226,1441184319505956881),(1229,8486511180284925698087),(1230,126458401571015),(1232,355810211233259542),(1233,7563957791726800871560),(1234,131953878859803),(1235,1085496717980573866),(1239,846779546095444138),(1244,101716571013289),(1245,121510666354899),(1246,1008919578712080442),(1247,131955220553745),(1248,842269349196808334),(1252,131956429406352),(1255,120960977551517),(1261,1121523315976298665),(1262,1040455772025569327),(1263,129208119345182),(1266,13892935822),(1267,11812593819),(1270,129208053096635),(1271,16106922017),(1272,136351522848936),(1273,13355924648408021327914),(1277,124806650757288),(1284,104580717400684026562592794),(1288,1695915),(1293,15100739608),(1298,1117019163639275559),(1301,11437373169657520111647),(1305,126454038577185),(1306,1067448230181216398),(1308,1080993118353318063),(1311,747805852612901954708832616486),(1312,127005875372207),(1313,123709554950237),(1315,16644964449),(1318,1753174),(1319,14698537135),(1323,15054155509445018583078),(1324,7261357683982152086525294183497762),(1332,1441182120080048145),(1335,1711431636585504828),(1343,136351656902713),(1347,824254950418817166),(1350,129758144454826),(1351,12765583798203945533455),(1353,1080983767805583387),(1358,91276150149420264703877134),(1361,932333094333194376),(1362,6235720156976579199116),(1364,770203506942509192),(1368,720655664368648241),(1370,66196547657538609962229900),(1372,65288783476248604570755222),(1375,7416311779893550653582),(1376,1080992565912002603),(1378,136349911621725),(1379,131951865110621),(1382,129207784521915),(1386,8855504637145870639246),(1388,109412029908202684592807978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2562666,get4 s2562666 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2562666 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc84198c5470b7d 0x268435e43218eba 0x1b640a5807b0b7e 0x151c14b87190642) (w 0x1b7c4dd414b8eba 0xc86011854e852f 0xfa19dc8b10771 0xd0e32f869f0d26)) (q (w 0x199c37d86c5007d 0xcee1a1833b069f 0x198435586dd0d21 0xcee36c84d70676) (w 0x198435581f10ca5 0x2a7416f43438db2 0x7c42a286748947 0x169c25180f48997))) (q (q (w 0x1abc2a185630baa 0xd0c265834f0947 0x4f436c8367022e 0xec02a833b0896) (w 0xd9c08b893d06ea 0x2afa1a1c347085a 0x112c08f8593027a 0xd3e07d84d709c6)) (q (w 0x247402e81b70349 0x249c0188327005e 0x1761a38051127e 0x1b642a186e30d79) (w 0x1742a7803b00aa 0x1761a18367022e 0x45c01d80550675 0x1742a7805106ce)))) (q (q (q (w 0x20dc56085a080bb 0xdd436c803b00a2 0x1fdc239835f0ed6 0x45c02e84e305ea) (w 0xd3c1a187a506ce 0xd1c216842f073a 0x42c355405d8642 0x1b6401f86aa834b)) (q (w 0x199c0d286c50df6 0x6961a38961127a 0x205c0a0881f0969 0x1742a7803b0046) (w 0x25842a185a70db2 0xf34285433b868e 0x1ce40e980a50532 0x20842a484810282))) (q (q (w 0x24c20d84650c2e 0xde43a186cf149a 0xaec3ee807b03e2 0x173431b877d0eca) (w 0x12aa052c10b132a 0x294187886f0732 0xec35d87dd00f6 0x127c19d82bb06ea)) (q (w 0x17424689610db2 0x1d32052c1a5068e 0x3c0058a4d0c62 0xf1440f88ed0cbe) (w 0x19844b881410176 0x198c01d87bf102e 0x150c2d3893d0cda 0x624109821b06ea))))) (q (q (q (q (w 0x29433882bb0c56 0x12344b086d9127a 0xa840d2834700ba 0x12d2007c05d1262) (w 0x7c43e040a58f42 0x8b20d2c6d90cc2 0x69439e80f700f6 0x1abc2a185630b4e)) (q (w 0x24f402e803b00aa 0x13ca0d2c54f001e 0x49c2118133098a 0x941db82af0562) (w 0x20ac1ba86650ef6 0x33c4578545085a 0xd1c00781a50542 0x24c4052400f80ba))) (q (q (w 0xd1c00788a10916 0x634339400f80ba 0x20d435e87010d42 0xec02880550db2) (w 0x1d32052c54f001e 0x8b2093c3471056 0x12d402e81270cca 0x49e065805d068e)) (q (w 0x32c02e83470969 0x293c0938793014a 0x16ba052c347014a 0x9409e82af0566) (w 0x3c1ba876700a2 0x33c1a3805d0542 0x3e1a38961014a 0x3f202ec13d0a9d)))) (q (q (q (w 0x17203cc0fb00f2 0xbbc193807908e2 0x3ec0288315133a 0x179c2a7800f0142) (w 0x10b4185884080bb 0x24bc2714079868e 0xd1c02e807901fe 0x1dea02ec54f00a2)) (q (w 0x14407f842d1282 0x1d9c1a3805d0a9e 0x20d434d405d80ba 0x14436c85430baa) (w 0x146527805d0a9e 0x150c2b285451011 0xc2427180511112 0x1e4c24588a10bce))) (q (q (w 0x9452786d9001e 0x1461a387a50a9e 0xdcc17b84530405 0x293402e854f0076) (w 0x10bc1c28051001e 0x3e19087fb068e 0x3da028c21904c9 0xe7c215405d80f6)) (q (w 0x13440d6818a80f3 0x195a050c33313e6 0x150a052c94d0c3a 0xd4c13640fd8356) (w 0x14c34e40ff8632 0x964383412782b2 0x121c231418b8b86 0xa3c3c080b6831b)))))) (q (q (q (q (q (w 0x69621888fc816f 0x6b616281b10c9d 0x1aba0d8c37b0a99 0x2a320e9c2ff0c4e) (w 0x8fc3d1421b8342 0x8fe1bf85aa845b 0x1c1c02380c107f1 0x1ba42a9826b08f2)) (q (w 0x30426e426d8d86 0xa8603e83c4851f 0x15aa162c7870e5d 0x1484023830b89d6) (w 0x7e408f430f8f72 0xc8627585e2862b 0x155423280e9116d 0x7640c18143028e))) (q (q (w 0x50e2a185a703ae 0x20fa0ebc30d05e9 0x19ac2a1433b8682 0xfaa1a1c7390df2) (w 0x1f2a1a7c3e91116 0x15b439b435f8912 0x7a40ba843886e7 0x273c209437983ce)) (q (w 0xb640a186d8876f 0x14fc44b865d0472 0x191c07780ed0302 0x85c31485c30eee) (w 0x1b2c39986b30576 0x50e08f858b0826 0x1f341b984b911b9 0x1b6401d81eb03ba)))) (q (q (q (w 0x3ec441805b00c6 0x164c00984130062 0x50c4f78255023e 0x291c1a186d88287) (w 0xec02781eb09c2 0x18c0db81c1006e 0x2d409f828b00b6 0x8dc04d80af1236)) (q (w 0xfcc21880fb0286 0x1dec0098031089e 0x3c38b811f0b26 0xde20980cb076e) (w 0xb2a057c87305e9 0xc430680e700e6 0xd0455a80ae8287 0x164c07d8031004e))) (q (q (w 0xdc065811f0826 0x3ec47d40378826 0x2182057c0370896 0xc4071824d0776) (w 0x112c06580af0236 0xde26b803701f6 0x150c2d38ab103b1 0x17c0bb8018815f)) (q (w 0xe6c1f1401980b6 0x11ec088885e82ef 0x47c08a8403036f 0x163a0eec0fb0236) (w 0xd0607d847b0222 0xbca1a1c0530db1 0xcc17a43418682 0xd040ee840707fe))))) (q (q (q (q (w 0xcc37581b68683 0x7741a085930226 0x93407141b781f6 0x6601c80190046) (w 0x23041ef80271469 0x1b6201cc47b1166 0x7ac37e81dd809e 0x220401d803100c6)) (q (w 0xe2c2a185a70072 0x1fa419387910136 0x212c05882ed08b6 0x3ec201847b0a92) (w 0x122c2ec81b7006e 0x8c0a1403985e6 0x1b62058c06300b6 0x7ac0fe803b0f9a))) (q (q (w 0x1cc054806300b6 0x23ec179424d8062 0x6dc2ec80390086 0x17a01cc03701f6) (w 0x7430682cb0046 0x93411b41b78062 0x2c2126c0fb0136 0x9341f440b18062)) (q (w 0x4f4011831301c6 0x4c018840906e6 0x47c2c984130162 0x93607d80390a8e) (w 0x2a40f48207036d 0xc4c46d83e902be 0x17c0a187a10052 0x2c40088013049a)))) (q (q (q (w 0x15142c98409006e 0x151c08f84130062 0x130a0a1c0fb0072 0xadc00883c1015a) (w 0xaa40198aa305ea 0x104c01b81430cb6 0x151c2c98409023e 0xce01c854501f6)) (q (w 0x11ec02183e50785 0xcc3ce803701f6 0x2b631f86d88073 0xa2c12282091041) (w 0x1ffc11b809b11b6 0x10c2c582f30a8a 0xe401980370f3a 0x162c15d84490186))) (q (q (w 0xbca0a1c039006e 0x50e01c81430ec6 0x57e14582710489 0x2cc00e8247036d) (w 0x26c1f383a500ea 0x47c209803701f6 0x1ffa0dbc1430072 0x38c00e80b90566)) (q (w 0x2a605480b0840f 0x3ec03a83a507ce 0x50c01c811f0826 0x6dc11b8207006e) (w 0xc42c5803701f6 0x50c01c811f0826 0x5de1e381768163 0x13540dbc2010db1))))))) (q (q (q (q (q (q (w 0xbd41b284e515aa 0x93c12380b302ee 0x6fc237813f0666 0x17c43a80110026) (w 0x8c01482b300b6 0x38c015801d0172 0xdc224858b01f6 0xc4019879d0842)) (q (w 0x50c01c811f0826 0x3ec054401d8162 0x104c00e8143023e 0x5d405a402b8072) (w 0x227a01bc01100c6 0xdc09f82cb038a 0xac1f4830d05ea 0x47c018803301f6))) (q (q (w 0x7403a80730286 0x260a015c0390826 0x4c09f82f50382 0x8c02d805f0022) (w 0x1cc03a802b0822 0x47c0188143003a 0x7607d80390826 0x74201840905e5)) (q (w 0x10044238018803b 0x46c01c86eb07f6 0x3ec00e85930226 0x4c01388808033) (w 0x33403c87a50ef6 0x47c209859301f6 0x10c073401d8032 0x3ec064893f0062)))) (q (q (q (w 0x524057402b8032 0x21d436c803b06e6 0xc407d865d005e 0x44443811f0826) (w 0xac16482c7027e 0xc400e859301f6 0x1f6411b81a3023e 0xae00c84130192)) (q (w 0x1f34196830d06e5 0x7ac0bc83f305ea 0x8dc07d806306ca 0xec32e86d90ace) (w 0x4fc008871b00ea 0x10c20882c9058e 0x32400e802f027a 0x164c00c84130062))) (q (q (w 0xb2401584f5023e 0xbc09e80430822 0x47c01880c9003a 0x18a015c4130032) (w 0x4fc008802b040a 0x10c20882c9058e 0x164c07d802f027a 0xc400c80c9003a)) (q (w 0x382015c11f0826 0x4fa017c073058e 0xbc0cb8025154a 0x104c064811f0062) (w 0xce07d80190b26 0x1d419e830905e9 0x39c07080350086 0x9c552813f0592))))) (q (q (q (q (w 0xc401780330056 0x6407d801d0192 0x7608f84130b26 0x104c00c82c90dfd) (w 0x16fc10289a28057 0x4fc00880fb07e6 0x104c08f85930056 0x324444801c8067)) (q (w 0x246a00ec0190826 0xac09f801d0136 0xcc07d8593023e 0x164c20980c9005e) (w 0x4455480fb0032 0x3ec064802f027e 0x47c20985930032 0x104c08f80310056))) (q (q (w 0x114408882968023 0x7623d885f0896 0x16c02180251111 0x11ec42f80130222) (w 0x7421283e70136 0x6407d80c90062 0x1b02009c0110806 0x151c00cc6750216)) (q (w 0xe2450d401d8022 0x442a4801d0026 0xebc25b401189ae 0x29bc0ff896706fa) (w 0x1f3c15d843710e2 0x18a42e686770fca 0x60c12b829a8027 0xb6c024855503aa)))) (q (q (q (w 0xb6413c827705aa 0x23341de401d8b4e 0x17a419b40258e0e 0xc641eb402b8706) (w 0xce22185150a9a 0x1c1a01ac0470a25 0x85c13240378182 0x10e4e086d88073)) (q (w 0x1cb2024c1550db1 0x1cc202dc6c900e2 0x66c36c405f9296 0x11e42fc836a80c7) (w 0x22fc36c40758d5e 0x241a9849c8153 0x11e42ed85f90632 0x1ca4357884f0e0e))) (q (q (w 0x2be15286c90e56 0x176c38986c701fd 0x1c1c23c800900ea 0x2c635785f907aa) (w 0xf5a059c39d0a45 0x26242fc87110162 0x1d438a40b18d5e 0x2402640b18162)) (q (w 0xa7c2c684328013 0x176c2fc86590632 0xa8c1e940e18d5e 0x24c2fb835306fa) (w 0x38e4c486550bb6 0x39e0a783c50b31 0x2ae207fc2d30b75 0x17dc02f4111851a)))))) (q (q (q (q (q (w 0xe604a803880bf 0x1534046809307f1 0x386070816d0f9e 0x244a089c1fb0321) (w 0x18a42e6865301fe 0x11ea07fc6770fa6 0xfd41f680ed034a 0x1abc2fc80fb0cb2)) (q (w 0x4a40ed411b871a 0x175c4c0413d8256 0x53e0f582de8287 0x9420aac3790f45) (w 0x25410141758242 0x1d54038871c82ef 0x7b410541798da6 0x12141fc86168307))) (q (q (w 0x66e0f286d88323 0x28aa0d2c2bb0311 0x8b40aa41bf85b2 0x1a74020415582b2) (w 0xec0aa41c18076 0x158c38380f500f6 0x30c38141e58d5e 0x194c0f58a4083f7)) (q (w 0x158c54780f4840b 0x1fac0fd873f0d5e 0x7ee17987310cee 0x121c00f86090495) (w 0x140425988ed0622 0x11da103c48702b2 0x115c0e0807b0be6 0xaec418420982b2)))) (q (q (q (w 0x15240fd422d8de6 0x9161008a4083f7 0x1ec04a801f1499 0x92e2a48448848f) (w 0x1c72126c79d1499 0x1cfa128c79d03f6 0x164373427180b2 0x29342a4827080b3)) (q (w 0x94639882510e06 0x162a138c5490841 0x624237428d8a92 0x49c36c82bb127e) (w 0x92c14680c30a92 0x9440fd82710e7a 0x1b640d2846e824f 0x8042fe84f6851b))) (q (q (w 0x3ec49f828d00a6 0x162c061812709ae 0x1cf40fd82710a92 0x1fca093c2510496) (w 0x79436c41fb8342 0x49c3ae41e58a06 0x946087873a824f 0xc404f82411079)) (q (w 0x1fcc0aa81fd0052 0xa6029815903ce 0x7ea029c1591041 0x14c03d84790076) (w 0x128c0f8867482ab 0x26f40aa86d90cd2 0x79e1fb855082ab 0x9061bd827d0aba))))) (q (q (q (q (w 0x9f40a889710ba1 0xe3c2a8428d84fe 0x244c2e9860f06f6 0x13ac1e28597051a) (w 0xa3615d808104d6 0x84c14bc2410501 0x84c2848966853f 0x244c14682810a3e)) (q (w 0x12c25181ef03da 0x2fc12286d91342 0x1c7439f81e50172 0x95424f874b0da6) (w 0x18a432385430baa 0x55438186770c72 0x3a401e4155824e 0xaa61e2859e807b))) (q (q (w 0x1bcc3a584c901fd 0x169c07481d4856f 0x26842a1836d04b6 0x1c7437982bb056e) (w 0x554381874b0da6 0xc429841558a96 0xd2c41386751032 0x5042e881eb03e2)) (q (w 0xbd425c88ed0ef2 0x121c43d88e30f7a 0x75405c81e483ab 0x81c36c82bb0096) (w 0x7560aa81270e06 0x1c1c02385130361 0x1b4c03ac47900ea 0x29340ea81770e96)))) (q (q (q (w 0x1c0c0aa81270fde 0x3c38e873f0a96 0x5563ae8549024e 0x5520bbc39d0319) (w 0x112c47041b185e6 0x55408081b10e92 0x202436c4155824e 0x193c2b281eb1482)) (q (w 0x6c60aa84730a86 0x159435180bb0459 0x6c60d887030a86 0x1c743ac804b102d) (w 0x1b642a185a70e06 0x12e447687c90282 0x25403a41d5891a 0x1d2c36986f30e7e))) (q (q (w 0x2934381871d040f 0x554246862f03aa 0x49c0d8877b0eba 0xcec1a441b185e6) (w 0xc2a0eac0cb0856 0xf84410422d8016 0x3dc03d8052856f 0xcbc1b785f10b0e)) (q (w 0xbdc0e082b70852 0x82425981590172 0x182c120891280a7 0xa3411641c18b9a) (w 0x1b6402589a1102e 0x79415d80bf00a6 0x1b4c38e873f0eb2 0x954246849f0e96)))))))) (q (q (q (q (q (q (q (w 0x6c41e485430b4e 0x1542029c155024e 0x82620d81b18a9a 0x79403a837b01e2) (w 0x1d2c369871d0e7e 0x1abc2b186290c16 0x14e3818053149a 0x59413b8187047d)) (q (w 0xaec489862b0eee 0x1bcc39f8217041e 0x1c743a586d30e06 0x55431485cd0eb2) (w 0x14ba029c75d00a6 0x111422b81c300f6 0x14a116c2bb0176 0x14e093800f05e6))) (q (q (w 0x16840f6820b0a85 0x91436c881d0096 0x1c0c3a582bb117a 0xbcc38e82550e7e) (w 0x3c3ae815500a6 0x62c0b3420b824e 0x18a42e680bb0572 0x1e4010817482cf)) (q (w 0x62c3a980b90f4a 0x173445e82bb1226 0x1b4c10781eb0c52 0x59c351871d0e96) (w 0x841038a4c8043 0x1c0c1798053024e 0x1c7410586f30e7e 0x14fc1aa84b68043)))) (q (q (q (w 0x18a432382bb00ce 0x12dc15e855c80a7 0xfbc02984430066 0x9e413b861107e2) (w 0xa5432385f90172 0x25431486af0e0e 0x49c00780208067 0xee421881c28043)) (q (w 0x1d1435089a510c2 0x3da029c04b0da2 0x20cc52641278122 0x11e401a870682eb) (w 0x1d742a48020806b 0x194c15d81828043 0x150c38087451582 0x81e19c87968307))) (q (q (w 0x1ca2105c3ab0a85 0x78436c423f8f06 0x916245839483c3 0x1c74009c0c30025) (w 0xa5639f87030e62 0x84c4b3856912ad 0x2e412082810a3e 0x91436c850303da)) (q (w 0x1c74489865302ca 0x182c2e6874b0da6 0x91612a86290c8e 0x9dc4d080e912d1) (w 0x1bcc489865301fe 0x18a42e6874b0da6 0xa5438182450e3a 0x3fe39f80210992))))) (q (q (q (q (w 0x1cc42d880c303fd 0x1c0c15d800f03ff 0xa562328554848b 0x3fe07f82450e7d) (w 0x1d2c15e829f0a0d 0x13a426942458da6 0x147c1404187830e 0x1b4c3a582450482)) (q (w 0x84c0a28358848b 0x20740c4862b017e 0x1d64369874b0db2 0xa7e007871c8427) (w 0x195431d8255048a 0x194c15d836d02ca 0x155401e85aa848b 0x72c12286f304ee))) (q (q (w 0x17140b281870426 0xdb42b1860f0c8e 0x11fc33b865303fe 0x1d543ac86af0c52) (w 0x1c0c15d874b0da6 0x152439f802101fe 0x3fe27e86d8807b 0xa8201ec03d0eb9)) (q (w 0xddc38e41ff8102 0x9162a487368427 0xa860e980f100e1 0x5d603d809502e9) (w 0x1bc20bfc27502fd 0x24e215cca4d0bae 0x12c02086d90402 0x1cc42a4873f07ba)))) (q (q (q (w 0xf4381875d06ce 0x1bcc0c5836c8083 0x1cfc3d080168403 0x10438e875d0a92) (w 0xaec39880c30402 0x1b62020c0210e06 0x5fc1b6410d821a 0x199a100c2bb02ff)) (q (w 0xb0c32742bd927e 0xb6e06187308597 0xc2638182bb02fe 0x10dc43883ed0049) (w 0x13418786e4804b 0x62c096806b000a 0x1c1c2e180f50312 0x29fc05182db03ea))) (q (q (w 0xf2438182bb1226 0x17343ac86af0ac6 0x1618480410c52 0x175c37283b100b1) (w 0x14526870305b6 0x1618486af0ac6 0xae1b783510055 0x1a8c226834b06bd)) (q (w 0x2e41cf87a500f2 0x3c4049802a8083 0x17bc38e817905fe 0xae3aa86d30d5e) (w 0x19c2ed83550a99 0x10b401d84310836 0x13240158345104a 0x158c05f80b9082a)))))) (q (q (q (q (q (w 0x1cfc369874b0d5e 0x3c420d854c8057 0x1c740bc837b07a6 0x1d2c35785f90ac6) (w 0x3c39f87550da6 0x12243de87cb070a 0x293405c84150056 0xa7a015c0bb0082)) (q (w 0x112c216832f0542 0x1b4c3aa86a30056 0x10452680b9082a 0x124c29e402b8176) (w 0x152438c4041892a 0xf4010802a809b 0xa5a015c703000a 0x245411881650352))) (q (q (w 0x1f4c2e6860b053a 0x8ec22a857f0eca 0x1b4c3a582bb01e6 0x16403d858480b3) (w 0xa7c1cf825506ce 0x166c218853e80b3 0x186428b84890a36 0x1f4c3f2829d041a)) (q (w 0xd9c2c240a3873e 0x2ec103871c8177 0x3cc03d8459026e 0x16439f80a30afe) (w 0x87202cc39f0576 0x23411881a90082 0x170c3e881650c8e 0x194c314836d0e0e)))) (q (q (q (w 0xaec0158059149a 0xf401082550e06 0x1604351402b800a 0xc36b81670912) (w 0x1d74019883880b3 0xec38e88250eb2 0x1bcc04a893500e2 0x158c20a86d30eaa)) (q (w 0x18a432380410d5e 0x1c0c15d8059149a 0xf400280210056 0xae0e180f4800b) (w 0x1201ec93f023d 0xbfc08d400585e6 0x29343aa87310e3a 0x47400240598022))) (q (q (w 0xf541f68470800b 0x2e4076842b070a 0x112c0088a4d01f6 0x2ee2a280048147) (w 0x4de2d3813d0355 0x1c0437882bb0ffd 0x4c38c41798556 0x49a009c72f0e02)) (q (w 0x2ec0094127808e 0x492009c0bb0e76 0x1c020c4c1fd0fc2 0xac35041ab8176) (w 0xd720e1c9a50057 0x35a0fac4310ef6 0x7540fec9a5158e 0x7d625e84c903ea))))) (q (q (q (q (w 0xec02581fb0db1 0x208c4c741f583ea 0x7d60fa8004840f 0x6d2027c04f03f5) (w 0x203c29a87650a36 0x2424258807b04d2 0x10c43bd8405061a 0x1a340fe88e10992)) (q (w 0x13c36c813b0096 0x13244e4837d0e8a 0x4c05d800503ea 0x10a401d87f4809f) (w 0x7ac065877b08ee 0x8b4451807b0d42 0x1b443a288210576 0x12cc15b8159097a))) (q (q (w 0x6d6002848d02b2 0x1b44218877b0385 0x2b1c01541c38e8a 0xae3a286d1134a) (w 0xaa03ec07d0519 0x1425e81c303aa 0x13c0da86d90096 0xae00981ab0176)) (q (w 0x7b440787650381 0xaec2d0807d03de 0x1b443a28ac10d1a 0x4ec025849f04aa) (w 0xac24687c90db2 0x2ec0d58005009e 0x24c28981b08057 0x1b443a2807506f6)))) (q (q (q (w 0x794314860b009f 0x2ec0d5802b149a 0xa42015c0bb0e32 0x1f617682ef080a) (w 0x226c433834b02dd 0x32c19d416f890e 0x8140c186d8836b 0x954002816f0a8a)) (q (w 0xae00981ab0056 0x13ea071c54d01c5 0x176c3ab83ed11ca 0x5a411c878a82df) (w 0x11040c3850505f6 0x13ec05286531226 0x18a42e6875708fe 0x5040b786550c76))) (q (q (w 0x16144108395070a 0x122c1bd847900f6 0x7dc23285a882df 0x244c0c3817f02ca) (w 0x1d5c23f82bb0ca6 0xdfc31485cd0da2 0x72c0b78047072a 0x1d4433b85c50916)) (q (w 0x4c01580bb0e02 0x1a34040843a82df 0x128c0f781ed0e8a 0x12c28189a1027a) (w 0x169c0b786d90656 0x1431485430b9a 0x20601580bb0e02 0x24c289874501c5))))))) (q (q (q (q (q (q (w 0x158c1bd847901ea 0xdec071416f8d5e 0x5bc02383f90e8a 0x1abc2fc82ff1216) (w 0x195430d81710ea2 0x2ec3808081149a 0x2ec38c40478056 0x622023c0470103)) (q (w 0x15144e4839f0fbe 0x38e00280470026 0x18a4305804f01e9 0x8020b7c6af0ac6) (w 0x5c43a8807101e2 0x1c040b786550c36 0xac20a80e3149a 0x1400980470a8a))) (q (q (w 0x1c3417b87608057 0x2144197807b0d02 0x38e1cf842f1066 0x38c2a280cb00a5) (w 0x5ba029c34d073e 0xd340298a4d0a8a 0x1401586d90096 0xae0408013008e)) (q (w 0xae01587db0009 0x25415d804100e9 0x83a023c6290c8e 0x2ec37840538e8a) (w 0xa52040c02b00eb 0x1ffc13c82770352 0x14c15d89130eee 0x18a42e686d10e8a)))) (q (q (q (w 0x85c3578563024e 0x2ec04080538356 0x11a040c0bb0e32 0x157c38080390252) (w 0x14c37840478caa 0x1ecc0ea40538e32 0x1c040b3807d0d42 0xac00980030a8a)) (q (w 0x1c02009c0050102 0x182c04a8707009e 0x2ec37887190c52 0x4e0158013149a) (w 0x13e0b1812901cd 0xf9c1f4839903ad 0x2fc027826480fb 0x15ba027c21704c2))) (q (q (w 0x25412640bb898e 0xbb40da40bf88f2 0x38e1f9807c8197 0x76a073c0ef1539) (w 0x23b40a082650532 0x3bc4c7833f05ea 0x19542af80950172 0x4452685430b4e)) (q (w 0xd2c065883a81df 0x10f423381030d32 0x1b6404a80ef116e 0x29343578563090e) (w 0x32e0bb82370022 0x1c62077c0c30e5d 0x11e44d0803b104a 0x19fa081c0b902ea))))) (q (q (q (q (w 0x10c43c788ab07e6 0x11641cf83ed0bb6 0x175c03d8083149a 0x158c08185030e0e) (w 0x4bc0c841038d5e 0x98c118821e825f 0x58e0a4804504ca 0x1f340d483c50eb5)) (q (w 0x22c04880f10b4a 0x3cc0b180f682cf 0x142a079c5870b7a 0x1b5c52641638902) (w 0x5c605c88fc82df 0x1b620a9c1530db1 0x78c36c41778342 0x60e0f486d882ff))) (q (q (w 0x1b620c4c19d0db1 0x77c36c415982b2 0x15602a86d88323 0x1b620cec1f90db1) (w 0x18d436c41938326 0x6ae41786d88343 0x1b620dac1cb1025 0x1c8436c41c192f2)) (q (w 0x75e0e5882c8387 0x1b620efc9af0db1 0x1ea436c41e39372 0x7a63f986d883cb) (w 0x22520fac7c90db1 0x2a1c36c41f78396 0x7ee4a986d883f3 0x1b620aec1cb02b9)))) (q (q (q (w 0x252436c41fd93b6 0x8164f386d88403 0x1b62107c95b0db1 0xad436c41af835e) (w 0x49609286d8843b 0x12ba10fc6970db1 0x28e436c422d8396 0x6560ca86d88463)) (q (w 0x1b6206ac0d50db1 0x1eec36c41f383e6 0x44e08986d88473 0x1b6211dc4f70db1) (w 0xe5c36c424d8af6 0xa360e5855a84d3 0x1b62148c3790db1 0xc5436c421b8436))) (q (q (w 0x32e0e580ca852b 0x2932014c0290db1 0x1d3c52641cb8022 0xa6600286bc852f) (w 0x60a14ec0050d81 0x123c28341838282 0x5e435e429f892a 0x122c12a83570543)) (q (w 0xad404086bc856b 0x19c2188410856b 0x137c08284e5038e 0x1ddc3ff81810172) (w 0x122c2c582170576 0xe440b14067856a 0x15742aa84dd0c2e 0xa742a3806682c7)))))) (q (q (q (q (q (w 0xaec155818a80cf 0x1af431485cd1226 0x295a0e3c701001e 0x1c640938035025e) (w 0x195430d85870ea2 0x85412c8257025a 0x150c2b282770c42 0x1734489865302ca)) (q (w 0xaec31486470082 0x19c0e384c90d7a 0x1fe439740358e02 0x1c0435e8103025f) (w 0x151c03380350e76 0xa742a385bf053a 0x19e172885c806b 0xd614e85450069))) (q (q (w 0x15ca038c09500e1 0x23c04b80c50002 0x25c2000c6070b86 0x10d42d6408f878a) (w 0xaec2ea85bd0aca 0xd40aa86c0818b 0x25c0a382648207 0x5560628542812f)) (q (w 0x596243822d003d 0xb9a0e3c48701fd 0xdb432383f107de 0xaec31488710ca6) (w 0x191c17382de842b 0x11c37a422d8b9a 0xf7a023c6ab0df2 0x81a12bc1030a8a)))) (q (q (q (w 0x81e12b88e3067e 0xb3428580b91019 0x95e32a863b042e 0xf8a040c0810d55) (w 0x146c1c28535094e 0x984283850b04ea 0x150c2de847d042e 0x81c38086550c76)) (q (w 0x40c3b9807d00f6 0x162c023407d806a 0x60426d8256808f 0x60c132425788fa) (w 0x96600986bc8307 0x7406242618e76 0x98421089ef0d96 0x85c285829f0722))) (q (q (w 0x159423e8035008e 0x3c32a863b0a86 0x1f452682070436 0x162c040401d89f2) (w 0x40c2a2801c808f 0x138412b8700803b 0x1f600e833f040e 0x18ec28582170101)) (q (w 0x4449283850caa 0xd403e8267084e 0x151400e820708fa 0x954150401d8206) (w 0x31617b83f480fb 0x40c2a2801d00f9 0x1514007807c803b 0x1cec01a82590206))))) (q (q (q (q (w 0x48a103c1030a8a 0x1ddc000827704f2 0x132435286b50576 0x43c08c84150396) (w 0xa6c09581628003 0x9dc13c8097053e 0x16f42b2863b05aa 0x42a1865502aa)) (q (w 0x1cec10b81cb0992 0x740d3849f0e02 0x40c2a28035040e 0x40c2a2807c8003) (w 0x608185470002 0x85200ec4870439 0x104368872f086e 0x1c0431486470576))) (q (q (w 0x740b28a4d0e76 0x412a8035001e 0x40e38034803b 0x9dc2ae81b080fb) (w 0x10436881ed03de 0xdec15d86531226 0x182c32387010e32 0x293439d86290b9a)) (q (w 0x400e807d02ca 0x40c2a38255006a 0x4e417883de803b 0x63443582290742) (w 0x3ba04bc487001e 0x1084123843d0196 0x161c26483db0b16 0x4404b807d0a86)))) (q (q (q (w 0x7412a80350002 0x40c2a281030a8e 0x1af412a80528003 0x9540bc401d801e) (w 0x53200ec6bd003a 0x150c2de80390252 0x61c35e82170396 0xe4428386770b8a)) (q (w 0x195431d847f0a16 0xdcc2c581cb042e 0xd6000801d08de 0xa72029c3a70ea1) (w 0x13a01ac0350a8e 0x25449a85d7000e 0x1e7404040078072 0x843604039806a))) (q (q (w 0xd401086bc809f 0x5b400786f68043 0xd9c01c8a4d012a 0x1b1424f86f9008e) (w 0x142a380350d56 0x4c39d40058d56 0x1af2009c6bd006a 0x4c3ce8a4d000e)) (q (w 0x127c2a185bd0b0e 0x13c2a38035000a 0x82002c5bf006a 0x1af2002c0050a8e) (w 0x226431582d701ce 0x169c38082170eae 0x7400080050a86 0xaac019816e800b))))))))) (q (q (q (q (q (q (q (q (w 0x1040c586d10eae 0x1412a82bb1226 0x191c2e684890e02 0x1e35e80010c52) (w 0x140c580330555 0x18a4323804106da 0x1d5c36887010576 0x1e7452686bd0002)) (q (w 0x1cec0038259000e 0x614c85470b7e 0x1eaa002c5470531 0x230a003c18503da) (w 0x173416e88f50582 0x4e32a861b0c52 0x25f200ec27914b1 0x97c13182c103de))) (q (q (w 0x18a42e682dd11ea 0xc8a010c5430b7a 0xa72019c375065e 0x600080358a8a) (w 0x1bc201cca1103d1 0x219448840418002 0x195431d86af0c0a 0x11e1c686770b8a)) (q (w 0x1cec39782ab0049 0x3c397404f801e 0xdd4197839300fb 0x293438086af0c0a) (w 0x13e35e8055009e 0x1302040c24d0249 0x10dc2ff87c7099a 0x1af43ab872f0556)))) (q (q (q (w 0x2040f587010e76 0x434244800f10ce 0x13e0208299009e 0x13c02080550071) (w 0x11c1a384488073 0xd0c23f8375065e 0x1060e5811f06e6 0x4fc14a89e50335)) (q (w 0xd0c0fc804110ce 0x11bc14e8489023e 0xe411b858b021a 0xa420940418002) (w 0x8dc00880fb023e 0x1401c80410002 0xfc15e4029806a 0xa436286fb0d56))) (q (q (w 0xa409786bc8073 0x151c01e8039001e 0x4bc3804039853a 0xf600786bd0052) (w 0xfe07080f102d9 0xa422480c30349 0xf401c846f0b16 0x1af414e8547001e)) (q (w 0x1af2014c29d0a8a 0x1d4354402b8056 0xa401540018002 0xa62000c0050002) (w 0x79a000c0010662 0xd4000400586f6 0x1c4440586988003 0xae14980008053))))) (q (q (q (q (w 0x201ac3170001 0x624000403993da 0x1060e18000807b 0x2023c2210001) (w 0xb1c000404f844a 0x2060cc800080eb 0x204bc1a30001 0x33400040c3819e)) (q (w 0x33615380008197 0x2064c0c90001 0xab400040cf855e 0x3be158800081cf) (w 0x31a081c02b031d 0x89c00040c78056 0x4660cb8000821b 0x2091c2c90001))) (q (q (w 0x237c00041258fce 0x4e60da8000825f 0x20a6c8af0001 0x794000415583be) (w 0x10e021800082c7 0x20b2c6510001 0x1f8c000416f8f36 0x616422800082f3)) (q (w 0x28fa0c3c84d0001 0x215c00041898056 0x63629680008317 0x1c120c7c4f10001) (w 0xac2a041978056 0x66e01585768333 0x20d1c1c90001 0x21f400041a588da)))) (q (q (q (w 0x6c65668000834f 0x20dac8110001 0x83c00041c38402 0x7264428000838f) (w 0x20efc88d0001 0x229400041af835e 0x45e08b800083cb 0x200ac0150001)) (q (w 0x222400040df81be 0x2ae055800083d3 0x20dcc1b90001 0x87c00041f9883a) (w 0x6ee0dd80008403 0x2103c2310001 0x654000420f877e 0x35606a8000832b))) (q (q (w 0x210ac9730001 0x39400042178472 0x44e089800081cb 0x210dc4250001) (w 0x9a4000421d915a 0x2a60548000843f 0x1032110c5670001 0xac07542258056)) (q (w 0x18e031800081d7 0x20cfc19f0001 0x52c000405780ae 0x28601580a08297) (w 0x59a000c02f0001 0xac119402f8056 0x3ce01580f282cf 0x4fa010c02b0041)))))) (q (q (q (q (q (w 0x1bb4285402b8356 0x1ae045806b00da 0x10e10a80430055 0x1d1439d81ad0d41) (w 0x10405c80cb0da2 0x782036c54b0662 0xc9c05b41ab8076 0x48c06d8761027e)) (q (w 0x16dc0bd877305ea 0x20cc03c8851013a 0x2cc061839f019e 0xe4244861f0c82) (w 0x1af205bc03d00da 0x6ac13240db8bae 0x16f42c38095126a 0x53e159814e82f7))) (q (q (w 0x53c35e817b0de1 0x53e06780ef041a 0x1b0c37481ad0d29 0x53c05c80cb01b6) (w 0x161c31485cd149a 0x1c438840db8a86 0x1b9c35987370d96 0x2dc526841501b6)) (q (w 0x1b6036803d001e 0x1b2038c0cb0e91 0x6bc036833105e6 0xa240a9801480db) (w 0x36e48b8754816f 0x3520a7c1b70475 0x1b42a28153807a 0x2b6438c406d8186)))) (q (q (q (w 0x5ee3ab87510e5e 0xae20d5c38d0e5d 0x2820d6c5430b0e 0x14c38c8757024e) (w 0x122c10380250182 0x195c31685430b0e 0xf641b480088143 0x25449a80c10832)) (q (w 0x2845268143071a 0x10dc4df817b0256 0x17e4302862d0e5e 0x1abc32b86f10b0e) (w 0x122c35e82070a86 0x1b401a814b0013 0x293445880628143 0x28637880a100c7))) (q (q (w 0x216a02dc05b0e1d 0x49c1bd843710d2 0x1b443a287190eae 0x25405883f100b6) (w 0x150c2c3814b149a 0x2435e80a10de2 0x87a004c06d006a 0x2639d8009021e)) (q (w 0x65402dc0b90049 0x1b0437980630e62 0x242a2873f00da 0x18c056811e80c7) (w 0xca031c00902ee 0x85c06d87590302 0x1362019c06303e6 0xcbc2ae885d0752))))) (q (q (q (q (w 0xc7c11e837509d2 0x21c44b3838114d2 0x1cc42d886750eb2 0x191c3a586d303e6) (w 0x53c2a186290baa 0x1b403180090226 0x242a286f30066 0x2862a2873e8067)) (q (w 0x53c08f80090066 0xce03180090226 0xea41be828f0959 0x49c1bd846910b6) (w 0x16c438e875910e2 0x161c398874b0da6 0x1bcc35786050a86 0x18c019806d0d82))) (q (q (w 0x18e00485450e7e 0xbfc2ee84750141 0xdcc08f84210402 0xcc03181cb046e) (w 0x122c07f40098012 0x6d40fd854a8067 0xce00481770066 0x352031c03d042d)) (q (w 0x103c0c086a30192 0x1cc438e875915b2 0x1abc30286c10eaa 0xcc03686570c5a) (w 0x69a031c73f00c6 0x4340c2864311de 0x24019848900c6 0xcc2a281ae8067)))) (q (q (q (w 0xa1400a40098012 0x2dc0c98191027e 0x894093871c8067 0x3d435e4063812a) (w 0x70401d86af0ac6 0x54c05c80090a92 0x175c1d8406d807a 0x2b606484d68143)) (q (w 0x802058c19500da 0x32c3a481150202 0x2542be83f48183 0x152406085570356) (w 0x1abc30280410172 0x1b411b81cb0012 0x60a01ac0b1006a 0xec435820d019a))) (q (q (w 0x16f435e8095116e 0x135c2a480cb0a86 0x122401a81530172 0x440e582370162) (w 0x242a3800900da 0x260048549035e 0x1bcc1c6809507e9 0x1ec401aca4d0e62)) (q (w 0xf40f9804280db 0x1a5405e80988163 0x1aa437786e10dca 0x1ac421f88fc8133) (w 0xae011802a817b 0x143a060c2050161 0x3243a480c103d6 0x2b605880ad0162))))))) (q (q (q (q (q (q (w 0xb440d081dd0b81 0x2f434840b1815a 0x6b435840a18142 0x284526880511fa) (w 0x1e7452686af0ac6 0x2e400480c90186 0x10fc50440a18082 0xd3a05ec6b10d22)) (q (w 0x3d401d816310aa 0x1abc383856300f6 0xa5c38f40c18172 0x19dc38380c10fd6) (w 0x201410380b90d7a 0x9439740c18a8e 0x2e42a38805047e 0x181405e85d7149a))) (q (q (w 0x2e404c86af0ac6 0x28406180c90182 0xc9204cc0ad0082 0x2b404c80410192) (w 0x1dcc38b83648083 0x78c28685351092 0x13d40fe8049097e 0x9c067812303be)) (q (w 0x10c07780550036 0x151c02a80b10012 0x10c06780a9015a 0x6e0208009007a) (w 0x6744e440278f42 0x10c05881548087 0x2b42a380c90056 0x6e013803d0036)))) (q (q (q (w 0x9e00d803d0429 0xacc12485cf05bd 0x81409280ab03d6 0xe1402785470186) (w 0x6c013818b0172 0x94a013c041015a 0x9c26b859300ea 0x151c00d804f0a4a)) (q (w 0x2b42a280ad0082 0x70c0bc84228037 0x83c0fa4027838e 0x2dc0bf8027091a) (w 0xa141488033036a 0x240568159002a 0xa1414880230036 0x6c0ac80ad002a))) (q (q (w 0x37430340098012 0x6e32a855f04be 0x8e23c802f01e9 0x97a013c9850311) (w 0x622015c21104ee 0x16744b8864f0586 0xcbc3d683830a56 0x3c3d3872f118a)) (q (w 0x8c01d846b008a 0x1d1435e86d10992 0x4a019c6570ac2 0x14c3ab8007003a) (w 0x18742af802b0066 0x195c32a85630ac2 0x1bc43a883610d5e 0x2424586d10e8a))))) (q (q (q (q (w 0x762a3846e8027 0xce3ae83310025 0x1abc2b1813d0045 0xb2a011c6570ac2) (w 0x129429582e912e2 0xddc19782f70f5a 0x584412873106ea 0x1b4c4f8871d0056)) (q (w 0xec022804b0e96 0x132400481490046 0x1874019848b0372 0x1d5432a855f0cae) (w 0x40c0ed402b8d82 0xae01586f2807b 0x2440b483f914ad 0x18ec23c87cd00d6))) (q (q (w 0x18740a484a10caa 0x12c10940418cae 0x172402082f70076 0x195c30e86d301b6) (w 0x10636080090eaa 0x1242015c02b0de6 0x3418e816907f2 0x10e27d80a503b2)) (q (w 0xae01985450055 0x1b2024c2d90f99 0xec0258271104a 0x157c13180110092) (w 0x5240e580950caa 0xac2a282370012 0x15b4122404f8066 0xac019804f00ab)))) (q (q (q (w 0x11fc0b583b2809f 0x14ac31285450eb2 0x99409682190092 0x8dc04a814904c6) (w 0x157c32b861d0396 0x13c02a80090caa 0xcc1b8802b0066 0xce0c082148057)) (q (w 0x4a024c1490f09 0xaa4081404f8a8a 0x1b6027875480d7 0x9e4161874b004d) (w 0x12409588f50c9e 0x132432b85610292 0x22c02840278012 0xba43da84a480a3))) (q (q (w 0x9c0f781ed00a2 0x8c022804b009e 0x524264802b045e 0x19542af86570c3a) (w 0x122013c00900da 0x13c36040338066 0x13c3794027804e 0x15140204027804e)) (q (w 0x4c03280270026 0x2401980548027 0x9e0158013046e 0x1954020c55f037d) (w 0x72c00480550292 0x442024c013046e 0x1cc36082230f02 0x2242a4841300ea)))))) (q (q (q (q (q (w 0x19842af826300f6 0x5240f882d90caa 0xac00480490d72 0x4c11b801101f6) (w 0xc40004027804e 0x14dc0808a330e92 0xac00980fb0d72 0x4c01982368003)) (q (w 0xae00080090056 0x157c11b81bf0395 0x52401586bd0caa 0x9c00982370002) (w 0x1fb438c40018012 0x12c01d85d7149a 0x1da013c5430b0e 0xae2a185870bae))) (q (q (w 0x98a018c04b0e39 0x75c004403383a2 0x13e45381d88093 0x1461a5809709c1) (w 0x293402ac09508f1 0xce2de803280cb 0x4bc3fe80970d7d 0x1a34071833f031e)) (q (w 0x1b623c807b0106 0x18544b884811255 0x1d14397807389da 0x244368804f01ea) (w 0x11e42d385870c76 0x293403685430caa 0x24264849f00aa 0x1aa02ac6bd0026)))) (q (q (q (w 0x1ae0ec81db0352 0xe140ed825d0a15 0x22ec428847d0302 0x18ec2a185a711c6) (w 0x38c347406d8caa 0x1b603d800900da 0x1b43a580730e61 0x3d4027813d0172)) (q (w 0x2442b185a70c76 0x1abc2a186550106 0x132424f800908f2 0x154009854500ca) (w 0x1b042a2805480db 0x1514235405580da 0xc4036c0550012 0x1b0202ac0550012))) (q (q (w 0x218a02ac05500da 0x664036c96904ee 0xbdc205833301d2 0x1d5c346840907d2) (w 0x1ec09e804f0e8a 0x17bc04880830116 0x24d452680f50baa 0x169c23c86af0ac6)) (q (w 0x1c6400480550a86 0x1ce3ae800908d6 0x1a8c090877b0935 0x17541b688630566) (w 0x29c0ed40778a86 0x28613b825b0133 0x13b4398807701c5 0x2841b682c112e2))))) (q (q (q (q (w 0x1d643a5868f0cea 0x20c045807b027a 0x158c07a80b90122 0x13c0f781f10d5e) (w 0x242a185a708f2 0xccc30185da809f 0x28639882bf0e7e 0x29343178545009d)) (q (w 0x12343578563126a 0x4c03985450062 0x1af4018c0550012 0x1aa018c03106e2) (w 0x11f41c2850b04ba 0x1b44526804910de 0x1ec04580950122 0x195423c85a70c76))) (q (q (w 0x13e26480090a86 0x13c246804900c9 0x4c3f68030809f 0x5b41b140558076) (w 0x154526872f0eba 0x9c07886d1104a 0xec1b3849f0012 0x1960098031009e)) (q (w 0x1cbc4ee838d0189 0x9c52680f1001e 0x13c032848d0092 0x9e00980310012) (w 0x126098809109d9 0xdc18387f10641 0xd4398831b0796 0x293432a863b015e)))) (q (q (q (w 0x4c05f8030806b 0x1374036850e809f 0xf641c686c9032e 0xbdc2998a4d1216) (w 0x3c431e882500aa 0xac2fc85d50c76 0xc435785430caa 0x13c022803b0026)) (q (w 0xd9c01a402b8012 0x15240228a4d012a 0x151424f8479001e 0x75c5268095004e) (w 0x4c018802b091a 0xdc435e80138012 0x1ff2009c2030026 0x25c02880cf038a))) (q (q (w 0x52013c12f0186 0x35a015c28902ae 0x794402846b1526 0x9c2648009012e) (w 0x9e009854b0056 0x12c2a182431341 0x55c040813e8063 0x9bc13980ef02ca)) (q (w 0x1af42bc8026806b 0x13e32581e6804f 0x9c028c48b00ad 0xfb40af868c804f) (w 0x1cec3a2855107ee 0x10c40ea8ac680ab 0x1542ae851f0a7e 0x1d9407b807b1212)))))))) (q (q (q (q (q (q (w 0x1b443a282dd0b9a 0x193400481ef03da 0x15e39d861306f6 0xfdc02a809b0d19) (w 0x1cec1bd87450aa2 0x147c537872e80ab 0x154325855d00ae 0x1b443a286130c9a)) (q (w 0x240f781ed0e76 0x19620a80c680af 0x1cbc162800d09d9 0x15d430585eb00ca) (w 0x192c034897100aa 0xb7407b80f50582 0x15c2ea858710c6 0x7bc38c86d10e8a))) (q (q (w 0x12a41f4400d8012 0x15e204813b0136 0x184c2c381ff01ed 0x1a3413e824112e2) (w 0x3413a801500ae 0x1d1400481ed03de 0x3639d87190da2 0x9fc00a80570d19)) (q (w 0xb7c170864b04ea 0x184c02a82350b9a 0x1d14004800d026e 0x822006c7190da2) (w 0x1abc1bd860b0ac6 0x1b443a287250c52 0x79a02ac71908d6 0x11e4346860f04d6)))) (q (q (q (w 0x3419586af06f6 0x1cec38c86d10e8a 0x11ac39d80550eba 0x3601380090026) (w 0x9e2c3805d1125 0x3635e85790019 0xdec120804f06d9 0xb72027c6af0c1e)) (q (w 0x7b40f782410c96 0x17343058055800a 0x16440a8809880af 0xc1202ec1ef12d2) (w 0x25341d9831d0a52 0x11fc02281d109f6 0x9cc28f88c880cb 0x1a40218141028a))) (q (q (w 0x19423c80f500f6 0x158c23f81ed03de 0x186c2a185a70d5e 0x214a021c6550c76) (w 0x5ac2c480150c46 0x23d416182c104ea 0x19632a861b0c9e 0xbaa035c5450019)) (q (w 0x141c2ed851d06fa 0x6e40d1847d158a 0x15c34781bd13e2 0x18a439f867506f6) (w 0x195431d829f03e2 0x11c2a185a7027a 0x1ec05c8035041a 0xf244d085030062))))) (q (q (q (q (w 0xf3c20540358096 0x1dbc562832f0bb6 0x7e44f880810346 0x1cfc33a868f037a) (w 0x21403d86af0bde 0x7c401a8a4d1342 0x4f404740358062 0xd601a8008808f)) (q (w 0xa04218851f0a7d 0x38c03b81a505a6 0x19d405080570d1e 0x9543ac874b0e7e) (w 0x169c09e86290c8e 0x7bc0f881ed0a86 0x1ec246862f0012 0x12c4d085030172))) (q (q (w 0x1b600480350062 0x1744b384450331 0x1cfc393809305c6 0x4f403487590e96) (w 0x191c018806d0096 0x268428185d50b4e 0x95401a85430c52 0x4c006849f00d6)) (q (w 0x2c01e40318012 0x1a44b480470b2a 0x1524018400b83da 0x1ac38e4031801a) (w 0x5c39f40318062 0x2428180b90a92 0x4c03580310e3a 0x14e41b6400d801a)))) (q (q (q (w 0x73400a889104ea 0x162431183b30282 0x7b432a861b0a3e 0x1b02018c06503de) (w 0x1cba006c00d00d6 0x117c56380810392 0x147c1608967082e 0x1d1439d800b045e)) (q (w 0x132423c80f5004e 0x191c2ea86af0ac6 0x150c2d386d10c52 0x1cec01f872e8017) (w 0x1fb44128a4d006b 0x127c015800b0076 0x24368854706ce 0x151402885450e8a))) (q (q (w 0x1c92005c013001a 0x259c02e879d0126 0x150c2d385d5086e 0x18a43a2849f0c8e) (w 0x1abc2b180f500d2 0x151c39d807d08f2 0x1b4412a80270eae 0xd2013c0090a86)) (q (w 0x1fb400787250a8e 0x1b443a280270076 0x2c2a2849f06ce 0x2322013c013001a) (w 0x1d4402981b30062 0x18ec23c807b0eae 0xae3a286d10caa 0x224417e84e70545)))))) (q (q (q (q (w 0x73c021877f09f6 0x14c032803103a2 0xac02287570ea2 0xd9c00486d10e8a) (w 0x4c00680270a8a 0x9e3ae800b8016 0xae39f85e10e61 0xe341f7831f00cd)) (q (w 0x183c39f87310056 0x293400785330d5e 0xd9c32a863b0f3a 0x3f2015c5490992) (w 0x23404980f100ba 0xafc0b680e112ce 0x150c2d385d50e7e 0x1cc436986290c8e))) (q (q (w 0x243ac87270a92 0x195431d8533093e 0xd9c12a879d001e 0x9c00580130056) (w 0x16c00b402b801a 0x3c2a4873f0e62 0x34005802b004e 0x5c400b40318026)) (q (w 0x1c9c39f82bf0e62 0xac018800f0a92 0x2c0068013004e 0x2c1b886bd0017) (w 0x2772006c3310017 0xbdc11580ef09b6 0x273c07283f500ea 0x152c10d844b070a)))) (w 0x25407d87490196 0x3400481cb046e 0x9c00b0202 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,126456052269171),(1,986406528108871734),(2,123323420558933361697226777),(3,11142315362309238022189),(4,46),(5,942112),(6,16712073331),(7,1794255),(8,1761313),(9,72544220187044316632211487),(10,136901547188390),(12,16644177953),(13,8486186851839771033647),(14,136904902000673),(15,1058472920454709362),(16,2312442299751138332531257260654624),(17,32040334496790677473714190),(18,7932536850888888934426),(20,8265069172312930631712),(23,262474420197709230964178378775),(25,130868286256344784326279183),(27,409845160357314579),(28,15772467419),(32,127242652495633466190471199),(36,16617195782774502693846629036859809815),(38,15101182030),(39,247617327222985453759539445785),(42,58492522433226794165311149378713681945),(43,8356600374031711222641873496834073),(44,614087781022193188672991666207),(47,127248593081348227167084566),(48,68009715026031669142495374),(49,71950266655085739370168068016483598367),(56,14698111004),(60,990912328974418034),(64,15772000427),(68,117659959230487),(75,1925291),(80,5030592244737604060049831534788622),(81,103371459598258596007370779),(89,1121520566727778418),(93,69823103431138356519755798),(94,104580717454789898615898138),(97,1794203),(100,1286299),(104,6714970653592272502815),(108,195611453197918226425913270294),(111,100615649935474),(115,12617924762),(117,34457595844717575797997599),(121,1072090532207275337998464704534),(122,1288047087694594062),(123,1288047087694561294),(124,856757880895007686586643243027),(130,1080993118353334442),(132,113259898847265),(134,12282388594),(139,12281856078),(140,1417387),(141,68006320514335243818508319),(142,2031841),(152,14905419600110310195234),(156,8486331036854419079215),(158,166029410197518),(159,12081004712),(165,16107888754),(166,14698561738),(173,1002817873374779577945752330262),(174,126455045496879),(179,282280554353289553171869614098),(183,100617327837352),(185,1058472921126355058),(186,8080367521303252688919),(190,247614305093061503704348508178),(194,134155586691186),(195,101167352037490),(198,124257230577778),(205,4206263018957299744795),(207,131957167808626),(209,1085496714423672977),(211,12617965682),(216,15772434634),(220,132506923581613),(221,100616924930162),(222,8892371075658583056529),(228,986388935117963421),(229,704545),(233,463918595677175822),(239,12684951709),(244,100066967896179),(251,8486331036855090610223),(252,100617461899414),(261,391843957598060575),(269,123709756686493),(270,1058466873409642653),(272,100616723734642),(274,8782565635006296249892509514383366),(278,560801957901843578461484892612726463152160),(283,12214255649),(293,132505781616673),(296,131956427989023),(310,450639494108667310295430193177),(312,132504976212001),(326,8855473083354196598806),(338,517963990832963606),(351,136354476015709),(357,3221594144),(359,53330005327897),(369,4243233072146943696927),(377,16644833313),(385,10469253151),(387,12027736546106405347334),(404,1058472920589369458),(410,4243215057748501389391),(432,1080990366620311591),(438,4026990624),(439,1504245711217672206),(440,1974302),(441,126458870415393),(451,481935193746874447),(463,120410953375858),(465,117661972979827),(472,15100985398),(488,32342123373969347006685210),(491,1540279456911376406),(506,47834259308566),(508,224852409729030),(510,8043600154838469697559),(517,12322780866295170981919),(521,15033663521),(524,1558296054712647754),(527,1558295504352788506),(528,123159127375905),(547,1053965465220816927),(548,123159932780577),(556,986407080079573106),(560,2029358041783033077782),(563,1008919572671488015),(565,131955220144143),(568,1013430327178428573),(572,17594266599438),(577,194621209362531),(579,129208120270962),(580,15705358563),(587,2066251526631850164238),(588,981897974974750798),(602,986405979695562867),(615,32342566095827116572925966),(619,1277985),(630,14942272545964605792262),(639,644071375254192175),(641,355810211233259546),(648,8671010163818981802098),(652,124258908258418),(659,9150643533480057020530),(661,14942074387581001416719),(665,1666451723256750181),(673,432),(684,156546838469044241108743050036489664741382),(687,3449143),(688,3481903),(689,3514655),(696,16107372577),(707,3547423),(713,15033630753),(721,247723820377620494),(723,3547439),(729,3383607),(734,3547447),(735,16107962401),(738,3416427),(746,3547457),(748,16644243489),(758,3481935),(759,3514703),(764,3514711),(770,3514715),(771,30790016974870),(775,3514721),(776,66194370657973198062354454),(788,413),(793,103367400792108542871592982),(797,3449203),(800,1117016967100424306),(804,1843230),(805,1842027227269890082),(807,4026925088),(810,420),(811,424),(827,416),(845,1441283832623267872),(855,428),(874,132503366205497),(877,1558295504352813130),(899,17594266632214),(913,96722773211589328304013344),(922,199018786078797),(926,16174415905),(932,1277980),(946,3383583),(964,1062978720179241074),(966,1117015867252736089),(972,1695942),(974,15503909071),(975,25841274978329),(985,75264155662188648540119154),(987,1013393482733314071),(993,927841582420713487),(998,463901001410535438),(1010,3416445),(1021,30),(1031,10551893420373096783894),(1044,131953610391609),(1072,14765744338),(1084,1099007517198532722),(1087,1058473471284396146),(1102,119311374639219),(1104,15772434639),(1112,287),(1115,17044175241230),(1123,16617195862012337906097615151594356742),(1130,14905419605058649391138),(1146,3758489632),(1178,10551929453568162258958),(1183,15772278929),(1196,16711598134),(1203,1711543786435682336),(1229,8486511180284925698087),(1232,355810211233259542),(1235,1085496717980573866),(1255,120960977551517),(1262,1040455772025569327),(1263,129208119345182),(1277,124806650757288),(1298,1117019163639275559),(1301,11437373169657520111647),(1313,123709554950237),(1318,1753174),(1343,136351656902713)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2562666 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0xc042ac8a430831 0xe3407c83f50636 0x17e42b180fb0e5e 0x1d1436886af0c0a) (w 0x25432a805f07da 0x5e2a587190396 0x2c11b800d0026 0xb40f44013893e)) (q (w 0x32c2a5844b139e 0x2c080800d0e92 0x10841718448801b 0x2c0e5801d0a8e) (w 0x8dc009800d002e 0xbca006c49f0016 0x2c2a480138a8a 0x231c36d400d801a))) (q (q (w 0x119a00bc30102fa 0x43c45b804b009a 0x2c0e58237012a 0x3400080b90012) (w 0x3ec44e847a8003 0x1d2410d844b0022 0x36005810104a2 0x2a00ac28b0029)) (q (w 0xeb420c401d8606 0xc6c18080170ab2 0x1abc30282a507ea 0xbe408d4017871a) (w 0x3b4049841f0ab2 0x1cbc1c680f9002e 0x18142fc8563093e 0x18ec29986d10d5e)))) (q (q (q (w 0x94400881cb0caa 0x3638c800b001a 0x724073811902dd 0x164c06581bd03be) (w 0x4fa013c5490826 0x111c03d81a303f2 0x164c0de82e3002e 0x158c07c849f0826)) (q (w 0x17e4302824b04e2 0x195431d85330d5e 0x4439e80270396 0x150c2d3813d0a92) (w 0x2400682710096 0x12d2006c0010016 0x32c02581d3065e 0x441b984130842))) (q (q (w 0xed423840178396 0x5c00e821b0746 0x34005801101f6 0x57405a40178012) (w 0x1ec1f6828b002a 0x1124319833505e6 0x3ec1b984210b26 0x560e586af0bf2)) (q (w 0x5c00a854700b1 0x240058001001a 0x2a006c00f0003 0xbdc08d40158b7e) (w 0x1cbc3cc800b0396 0x60008015001a 0x42a4800b0026 0x41b886bd0003))))) (q (q (q (q (w 0x2e04e801e8003 0x161c03187c301ed 0x50417b83d70bf6 0x121c4ef851113ba) (w 0x3652680010012 0x3d403d80b901bd 0x408b8009101e 0x408b80090096)) (q (w 0x15a00ac8b10027 0x1bc449a84970eca 0x1c6434687450da2 0x224526846b0e76) (w 0x19fc13d86e0802f 0x244148016803b 0x164c000800b13be 0x1e3400640178a8a))) (q (q (w 0x2c0448593002e 0x2684004400d8002 0x44ef8719002f 0x874194847a804f) (w 0x5cc07d84d70896 0x1524013402b8002 0x2c044800d0056 0x40a5400b8002)) (q (w 0x19e413d86a8801b 0x1a243a08054804f 0x125c06c899b0292 0x1d9430585cd0096) (w 0x15433e402b901e 0xac016c6e90dce 0x15842e6860b027a 0x125c40785830eca)))) (q (q (q (w 0x8c344402b8096 0xff2011c0090106 0x1b9c33e800304da 0xac02580010046) (w 0x150a001c4c90012 0x1c54041802381e6 0x4001867f0dc2 0x16cc02b40038012)) (q (w 0x13a018c46104c6 0x1ad435281ed03de 0xfe400240358012 0xd417085d30c1e) (w 0x524018807f010e 0x1ab435986a90d72 0xc35286b50cf2 0x164c00686d50012))) (q (q (w 0x3ac37040038016 0x1600480010056 0x1aa435c81490061 0x1ad433c86ad0d66) (w 0x1600480050d4a 0x1400e8017004d 0x164c0018a4d0112 0x15241b040038016)) (q (w 0xec2002c3b101b2 0x13400480050f6e 0x82002c00b0006 0x52400bc8f503da) (w 0x1a9435a86a90d72 0x2c0048001000a 0x142a38a7e800b 0x151c2ec40058006)))))) (q (q (q (q (q (w 0xe00180050017 0x93c08289a7027d 0x61c0d3809702ae 0x42438185031a) (w 0x76c0c08220800b 0x4d4099814105a2 0x409c8187034e 0x543fd40278012)) (q (w 0x1922015c0030b26 0x15c4001802b002a 0x22001c02b0a92 0xb3c370402b81a2) (w 0xae01587110cfe 0x4f401680830d1d 0x268430785d50b4e 0x151402586af0a86))) (q (q (w 0xb600080090296 0x20c01081d108f1 0x1c4c363867f0dc2 0x52c2a28a7f005a) (w 0x24000802b03da 0x7407540218b26 0x2400089a10dc2 0x8400eca4d0112)) (q (w 0x15c16740218b26 0x1aa435a86a50c52 0x8433c86ad0d66 0x52a010c0090b26) (w 0x84015c0010a92 0x120c39a401d803a 0x13b41b7861502fa 0x1a0c0a383870666)))) (q (q (q (w 0x171403780a31456 0x181c2f785f90b7a 0x150c33b84cf116e 0x41c343868b0d5e) (w 0x151c0258a7f0b46 0x135c11b81090112 0x400e80110396 0x192401080090006)) (q (w 0xb2c02740118042 0x19e4359879f00ae 0x158c00986a50d6a 0x45c00486af0c52) (w 0xac2c980110002 0x404f80de803b 0x45c28180088043 0xf44341402b8002))) (q (q (w 0x41c08080710d16 0x45c004802b0396 0x7401080b90002 0x2f2015c0030022) (w 0x1abc30280c90186 0x7401080b90056 0x67a001c0030022 0xd2c0d840118002)) (q (w 0xa00ec001090e 0x9ec07540218f3a 0x1bc434680090002 0x45c0108a4d0d7a) (w 0x1514000800306ce 0xb601780248057 0x1bc4346827b0519 0x45c0a580090112))))) (q (q (q (q (w 0xac000800306ce 0x82c379402b8a8a 0xac53f8021149a 0x40018367022e) (w 0x11e2010c02b0d82 0x242a188f50066 0x41b381170de6 0x1a1c33d8166805f)) (q (w 0x24041808b0036 0x7bc01786f30002 0x2447a836d03da 0x45c015802114fe) (w 0x1b04000800306ce 0x2c2c940038056 0x289400b40038006 0x4004874b0da6))) (q (q (w 0x401180088017 0x6e00e8038802f 0xfbc29588d50459 0xdc13c827707e2) (w 0x18a407580bb08f2 0x10dc04a80010012 0x8600b8750803b 0x29343788023812a)) (q (w 0x4635e8011001a 0x1cfc398802d002d 0xae00487550da6 0x4d4099822105a1) (w 0xa2c0d381f7012e 0x408680030012 0x46008854b000a 0x126429d402d8a8a)))) (q (q (q (w 0x17b43f2840b0e22 0x50413285b90b6a 0x83427284bb10fe 0x1e24197851b027e) (w 0x6c443c85270a32 0x277417b83e1012e 0x6e4004801f00f6 0x1c7200fc001090e)) (q (w 0x293404a802f9342 0x4400d8009003e 0x228401686f3005a 0xaa00fc001090e) (w 0x7c00d86f30992 0x5c3aa402b805a 0x29343798031812a 0xb400f802b0067))) (q (q (w 0x1c8a00fc02d0d82 0x27ec0dd808109de 0x9d41438283031a 0x1d942b085cd004e) (w 0x24009804b0b06 0x400281170006 0x1514360801f0022 0x462a380058022)) (q (w 0x16008811d0009 0x14008c5450b7d 0x882009c00505e6 0x4a00fc001012e) (w 0x5cc3a840278a8e 0x400985490036 0x195402087cc8057 0x1c640a481cb0096))))))) (q (q (q (q (q (w 0x4c2a480090056 0x1426b801f046e 0x5cc49f866e8057 0x182016c10b0002) (w 0x28ac00c82d909fe 0xb40a486550abe 0x8dc004801b0056 0x3ec00f80130396)) (q (w 0x9c001800509ae 0xe00985490d7a 0x32c00087b300f1 0x8940e8869a800b) (w 0x150c23c85cd008a 0x3452680950c52 0x4e2a280090002 0x7442f2864b0c9d))) (q (q (w 0x1d143688225060e 0x9e40cd804507ea 0x150c23c83f107de 0x268430880eb0e0e) (w 0x34c24f84150002 0x5d439d80090196 0x1452680010196 0x1172002c5450026)) (q (w 0xe7c430814d06b6 0x2932009c0010166 0x1424480130046 0x32c0ba80208027) (w 0x151400280010026 0x1cba002c9590006 0x193c161813102b6 0x1d14368822503a2)))) (q (q (q (w 0x9e413b8563008a 0x3ac357854308f2 0x40068a4d012a 0x25642a280050012) (w 0xa2002c5450d7a 0x2e406583ed0a06 0xbc03d817508b2 0x1e7400480050002)) (q (w 0x3c0178008801b 0x140068a4d012a 0x282006c0050de6 0x1ec3ac871d0096) (w 0x340028009005e 0x72007c79d0006 0x89439881290e96 0x11404a80010a86))) (q (q (w 0x1cfc004809508f2 0x3c5268095005e 0x1bcc00680050012 0x1904019400d800a) (w 0x3400184890002 0x9e40244001800a 0x5c003802512ce 0x1d6439882bf0016)) (q (w 0x1d2c3aa86d30e7e 0x195c2b086290b9a 0x1f940188a4d0012 0x3400180010cee) (w 0x1b0400286f3000a 0x63fd8015000a 0x600082f30022 0x47400040038a8e))))) (w 0x6 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h32 h40 h55 h56 h59 h60 h61 h62 h67 h69 h79 h95 h96 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2562666 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z1218,Z2254,Z3735⟩,⟨Z517,(R Z1418 u60 60),Z2511,Z3929⟩,⟨(R u32 Z780 32),Z1764,Z2912,(R Z4061 u56 56)⟩,⟨Z1023,(R u40 Z2026 40),Z3463,Z1023⟩⟩,⟨⟨(R u69 (R u65 Z227 65) 69),Z1262,Z2307,Z3793⟩,⟨(R (R (R Z564 u67 67) u73 73) u79 79),(R (R Z1473 u31 31) u61 61),(R (R Z2616 u55 55) u59 59),(R Z3957 u56 56)⟩,⟨Z814,(R u34 Z1813 34),(R Z2989 u60 60),Z4115⟩,⟨(R u69 Z1065 69),(R (R Z2112 u73 73) u97 97),Z3536,(R u69 Z1065 69)⟩⟩,⟨⟨Z309,(R u82 Z1319 82),(R u62 Z2341 62),Z3861⟩,⟨Z631,(R u62 (R u32 Z1513 32) 62),Z2693,(R (R Z3979 u60 60) u79 79)⟩,⟨Z917,(R u69 Z1887 69),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4141⟩,⟨(R u82 Z1115 82),(R u98 Z2160 98),Z3589,(R u82 Z1115 82)⟩⟩,⟨⟨(R Z404 u104 104),(R (R Z1364 u31 31) u59 59),(R u63 Z2388 63),(R Z3897 u79 79)⟩,⟨Z718,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z2750 u119 119) u125 125),Z4038⟩,⟨Z970,(R u98 Z1949 98),Z3335,Z970⟩,⟨(R Z1176 u95 95),Z2211,Z3642,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1232 u96 96),Z2259,Z3756⟩,⟨Z522,Z1429,(R (R Z2537 u81 81) u97 97),Z3934⟩,⟨Z784,Z1777,(R (R Z2935 u59 59) u61 61),(R Z4095 u56 56)⟩,⟨Z1038,Z2067,Z3488,Z1038⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),(R (R Z1282 u73 73) u81 81),(R Z2324 u111 111),Z3801⟩,⟨Z593,(R Z1494 u95 95),Z2630,(R Z3964 u79 79)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1839 98),(R Z3016 u126 126),Z4124⟩,⟨(R u18 Z1077 18),(R u34 Z2119 34),Z3545,(R u18 Z1077 18)⟩⟩,⟨⟨Z319,(R u82 Z1328 82),Z2357,Z3874⟩,⟨(R u69 Z652 69),Z1534,Z2700,Z3997⟩,⟨Z935,(R u69 Z1894 69),(R u128 (R u127 Z3298 127) 128),Z4147⟩,⟨Z1126,Z2170,Z3596,Z1126⟩⟩,⟨⟨(R u1 Z417 1),Z1375,(R u63 Z2396 63),Z3906⟩,⟨Z722,(R u34 (R u1 Z1669 1) 34),(R u62 Z2762 62),Z4042⟩,⟨(R u18 Z983 18),(R u40 Z1962 40),Z3385,(R u18 Z983 18)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2221 u111 111) u123 123),Z3665,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z184,Z1239,Z2269,Z3763⟩,⟨Z529,(R Z1446 u96 96),(R u34 (R u18 Z2557 18) 34),(R Z3940 u79 79)⟩,⟨Z788,(R (R Z1794 u67 67) u97 97),Z2958,Z4105⟩,⟨Z1051,Z2080,Z3495,Z1051⟩⟩,⟨⟨(R u69 Z275 69),(R u18 Z1290 18),Z2329,Z3816⟩,⟨Z613,(R (R Z1499 u95 95) u125 125),(R (R Z2645 u119 119) u123 123),(R Z3971 u79 79)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1854,(R u128 Z3114 128),(R Z4131 u60 60)⟩,⟨(R u18 Z1088 18),(R u34 Z2132 34),Z3560,(R u18 Z1088 18)⟩⟩,⟨⟨(R u69 Z330 69),(R u82 Z1334 82),Z2368,Z3881⟩,⟨(R (R Z667 u73 73) u79 79),(R (R Z1552 u96 96) u126 126),(R (R Z2721 u55 55) u61 61),(R Z4009 u56 56)⟩,⟨Z941,(R u40 (R u34 Z1906 34) 40),Z3319,(R Z4154 u56 56)⟩,⟨Z1135,Z2185,Z3617,Z1135⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z1392 u95 95) u123 123),(R u63 Z2402 63),Z3913⟩,⟨Z735,(R u98 Z1739 98),Z2789,(R Z4046 u56 56)⟩,⟨(R u82 Z999 82),Z1997,Z3445,(R u82 Z999 82)⟩,⟨(R u32 Z1190 32),Z2228,Z3688,(R u32 Z1190 32)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1251,(R Z2297 u61 61),Z3786⟩,⟨Z536,Z1464,(R u98 (R u82 Z2583 82) 98),Z3949⟩,⟨(R u32 Z793 32),(R u40 (R u34 Z1800 34) 40),(R (R Z2964 u123 123) u125 125),(R Z4110 u56 56)⟩,⟨Z1058,Z2091,Z3505,Z1058⟩⟩,⟨⟨Z288,(R u18 Z1303 18),Z2333,Z3835⟩,⟨Z618,(R u32 Z1503 32),Z2679,(R Z3975 u79 79)⟩,⟨(R u82 Z910 82),Z1880,(R u62 Z3195 62),Z4136⟩,⟨(R u82 Z1107 82),(R u98 Z2151 98),Z3577,(R u82 Z1107 82)⟩⟩,⟨⟨Z400,Z1344,(R Z2379 u126 126),Z3885⟩,⟨Z707,(R u32 Z1623 32),Z2736,(R Z4030 u56 56)⟩,⟨Z961,(R u34 Z1924 34),Z3325,(R Z4160 u60 60)⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z2196 u59 59),Z3632,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u32 Z1399 32),(R u128 Z2473 128),(R Z3919 u79 79)⟩,⟨(R Z750 u31 31),Z1751,(R Z2805 u126 126),Z4056⟩,⟨(R u82 Z1009 82),(R (R Z2010 u111 111) u119 119),Z3452,(R u82 Z1009 82)⟩,⟨Z1211,(R Z2247 u60 60),Z3722,Z1211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z1224,Z2256,Z3738⟩,⟨Z518,Z1423,Z2512,Z3930⟩,⟨Z781,Z1765,Z2922,(R Z4063 u60 60)⟩,⟨Z1025,(R u40 Z2029 40),Z3464,Z1025⟩⟩,⟨⟨(R u69 (R u65 Z231 65) 69),Z1265,Z2309,Z3794⟩,⟨Z565,Z1478,(R (R Z2619 u55 55) u59 59),(R Z3959 u60 60)⟩,⟨Z821,(R u98 Z1827 98),Z2994,Z4116⟩,⟨(R u69 Z1069 69),(R (R Z2114 u73 73) u97 97),Z3539,(R u69 Z1069 69)⟩⟩,⟨⟨Z310,(R u82 Z1322 82),(R u62 Z2343 62),Z3866⟩,⟨Z634,(R u62 (R u32 Z1515 32) 62),Z2696,Z3983⟩,⟨Z922,(R u69 Z1888 69),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4143⟩,⟨(R u82 Z1119 82),(R u98 Z2161 98),Z3591,(R u82 Z1119 82)⟩⟩,⟨⟨(R Z405 u104 104),(R (R Z1366 u31 31) u59 59),(R u63 Z2390 63),Z3898⟩,⟨Z719,(R u34 (R u1 Z1663 1) 34),(R (R Z2752 u119 119) u125 125),Z4039⟩,⟨(R u18 Z972 18),(R u98 Z1950 98),Z3337,(R u18 Z972 18)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2217 u111 111) u123 123),Z3644,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1233 u96 96),Z2262,Z3758⟩,⟨Z524,Z1430,(R (R Z2538 u81 81) u97 97),Z3935⟩,⟨(R u32 Z785 32),Z1778,(R (R Z2938 u59 59) u61 61),(R Z4099 u60 60)⟩,⟨(R Z1044 u5 5),Z2070,Z3489,(R Z1044 u5 5)⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),(R (R Z1285 u73 73) u81 81),(R (R Z2325 u111 111) u125 125),Z3803⟩,⟨Z595,(R (R Z1495 u95 95) u125 125),Z2636,(R Z3965 u79 79)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1841 98),(R Z3017 u126 126),Z4125⟩,⟨(R u18 Z1081 18),(R u34 Z2122 34),Z3546,(R u18 Z1081 18)⟩⟩,⟨⟨Z320,(R u82 Z1329 82),Z2359,Z3875⟩,⟨(R u69 Z653 69),(R (R Z1548 u96 96) u126 126),Z2706,Z3999⟩,⟨Z936,(R u69 Z1898 69),(R u128 (R (R Z3316 u96 96) u126 126) 128),(R Z4149 u60 60)⟩,⟨Z1129,Z2172,Z3613,Z1129⟩⟩,⟨⟨(R u1 Z420 1),Z1381,(R u63 Z2398 63),Z3909⟩,⟨Z723,(R u34 (R Z1729 u2 2) 34),(R Z2776 u56 56),Z4043⟩,⟨(R u18 Z985 18),(R u40 Z1965 40),Z3424,(R u18 Z985 18)⟩,⟨Z1182,(R (R Z2222 u111 111) u123 123),Z3680,Z1182⟩⟩⟩,⟨⟨⟨Z185,Z1242,Z2275,Z3764⟩,⟨Z530,Z1447,(R u34 (R u18 Z2560 18) 34),Z3941⟩,⟨(R u32 Z789 32),(R (R Z1795 u67 67) u97 97),(R (R Z2959 u123 123) u125 125),Z4106⟩,⟨(R u69 Z1052 69),Z2083,Z3496,(R u69 Z1052 69)⟩⟩,⟨⟨(R u69 Z277 69),(R u18 Z1293 18),Z2330,Z3823⟩,⟨Z614,Z1500,(R (R Z2646 u119 119) u123 123),(R Z3972 u79 79)⟩,⟨(R u82 Z906 82),Z1866,(R u128 Z3115 128),Z4133⟩,⟨(R u18 Z1089 18),(R u34 Z2137 34),Z3572,(R u18 Z1089 18)⟩⟩,⟨⟨Z336,Z1337,Z2370,Z3882⟩,⟨Z671,(R u32 Z1617 32),(R (R Z2722 u55 55) u61 61),(R Z4013 u60 60)⟩,⟨Z948,(R u40 (R u34 Z1916 34) 40),Z3321,Z4155⟩,⟨(R Z1150 u31 31),(R Z2191 u59 59),Z3618,(R Z1150 u31 31)⟩⟩,⟨⟨Z497,(R (R Z1393 u95 95) u123 123),Z2435,(R Z3914 u56 56)⟩,⟨(R Z747 u31 31),(R u98 Z1740 98),Z2795,(R Z4048 u60 60)⟩,⟨(R u82 Z1000 82),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3446,(R u82 Z1000 82)⟩,⟨(R u32 Z1196 32),Z2230,Z3706,(R u32 Z1196 32)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z1254,(R Z2299 u61 61),Z3787⟩,⟨Z548,(R (R Z1469 u31 31) u61 61),(R u98 (R u82 Z2586 82) 98),Z3951⟩,⟨(R u32 Z794 32),(R u34 Z1801 34),Z2965,Z4111⟩,⟨(R u69 Z1059 69),Z2093,Z3517,(R u69 Z1059 69)⟩⟩,⟨⟨Z300,(R u18 Z1305 18),(R u62 Z2335 62),Z3837⟩,⟨Z621,(R u62 (R u32 Z1504 32) 62),Z2680,(R Z3976 u79 79)⟩,⟨(R u82 Z912 82),Z1881,(R (R u62 (R Z3198 u61 61) 62) u64 64),(R Z4137 u56 56)⟩,⟨(R u82 Z1108 82),(R u98 Z2152 98),Z3578,(R u82 Z1108 82)⟩⟩,⟨⟨(R Z401 u104 104),Z1349,(R Z2380 u126 126),Z3886⟩,⟨Z713,(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2745,(R Z4032 u60 60)⟩,⟨(R (R Z964 u67 67) u81 81),(R u98 Z1936 98),Z3327,(R Z4162 u56 56)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2198,Z3633,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z512,(R u32 Z1400 32),(R (R Z2483 u104 104) u111 111),Z3920⟩,⟨Z777,Z1752,(R u128 Z2896 128),Z4057⟩,⟨(R u82 Z1011 82),(R u40 Z2013 40),Z3456,(R u82 Z1011 82)⟩,⟨Z1212,Z2250,Z3724,Z1212⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1227,Z2257,Z3739⟩,⟨Z519,Z1424,Z2513,Z3931⟩,⟨Z782,Z1768,(R (R Z2933 u59 59) u61 61),Z4083⟩,⟨Z1027,Z2064,Z3465,Z1027⟩⟩,⟨⟨(R u69 (R u65 Z232 65) 69),Z1268,Z2311,Z3799⟩,⟨Z588,Z1479,(R (R Z2620 u55 55) u59 59),(R Z3961 u79 79)⟩,⟨(R (R Z826 u79 79) u96 96),(R u98 Z1828 98),Z2995,(R Z4120 u56 56)⟩,⟨(R Z1071 u81 81),(R (R Z2115 u73 73) u97 97),Z3540,(R Z1071 u81 81)⟩⟩,⟨⟨Z317,(R u82 Z1323 82),(R u62 Z2345 62),Z3868⟩,⟨(R Z640 u5 5),(R u62 (R u32 Z1516 32) 62),Z2697,Z3985⟩,⟨Z924,Z1892,(R u128 (R u127 Z3295 127) 128),(R Z4145 u56 56)⟩,⟨(R u82 Z1120 82),(R u98 Z2163 98),Z3594,(R u82 Z1120 82)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z1367 u31 31) u59 59),(R u63 Z2392 63),Z3901⟩,⟨Z720,(R u34 (R u1 Z1666 1) 34),Z2753,Z4040⟩,⟨(R u18 Z981 18),(R Z1955 u104 104),Z3339,(R u18 Z981 18)⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2218 u111 111),Z3651,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1235,Z2265,Z3759⟩,⟨Z525,Z1436,(R (R Z2539 u81 81) u97 97),(R Z3936 u56 56)⟩,⟨Z786,Z1780,Z2947,Z4103⟩,⟨(R Z1046 u5 5),Z2076,Z3491,(R Z1046 u5 5)⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R (R Z1286 u73 73) u81 81),(R (R Z2326 u111 111) u125 125),Z3806⟩,⟨Z599,(R (R Z1496 u95 95) u125 125),(R (R Z2641 u119 119) u123 123),(R Z3969 u79 79)⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1850 u104 104),(R u128 Z3110 128),Z4127⟩,⟨(R u18 Z1083 18),(R u34 Z2128 34),Z3553,(R u18 Z1083 18)⟩⟩,⟨⟨(R Z323 u5 5),(R u82 Z1331 82),Z2362,Z3879⟩,⟨Z654,(R (R Z1549 u96 96) u126 126),Z2710,Z4005⟩,⟨Z937,(R Z1899 u97 97),Z3317,(R Z4150 u60 60)⟩,⟨Z1130,Z2174,Z3614,Z1130⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1389 u95 95) u123 123),(R u63 Z2399 63),Z3910⟩,⟨Z725,(R u98 Z1735 98),Z2782,Z4044⟩,⟨(R u82 Z997 82),Z1971,Z3427,(R u82 Z997 82)⟩,⟨(R u32 Z1184 32),Z2223,Z3684,(R u32 Z1184 32)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z1247,Z2276,Z3773⟩,⟨Z531,Z1453,(R u34 (R u18 Z2561 18) 34),Z3944⟩,⟨(R u32 Z791 32),(R (R Z1796 u67 67) u97 97),(R (R Z2960 u123 123) u125 125),Z4108⟩,⟨Z1053,Z2088,Z3498,Z1053⟩⟩,⟨⟨(R u69 Z282 69),(R u18 Z1299 18),Z2331,Z3830⟩,⟨Z616,(R u32 Z1501 32),Z2647,(R Z3973 u79 79)⟩,⟨(R u82 Z907 82),(R Z1875 u5 5),(R Z3121 u123 123),Z4134⟩,⟨(R u18 Z1094 18),(R u98 Z2145 98),Z3574,(R u18 Z1094 18)⟩⟩,⟨⟨(R u69 Z342 69),Z1341,(R Z2376 u126 126),Z3883⟩,⟨Z694,(R u32 Z1618 32),(R (R Z2724 u55 55) u61 61),Z4017⟩,⟨Z950,(R u40 (R u34 Z1917 34) 40),Z3323,(R Z4156 u60 60)⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2193 u59 59),Z3619,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z498,Z1394,(R u40 Z2453 40),(R Z3916 u60 60)⟩,⟨(R Z748 u31 31),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2801 u126 126),Z4053⟩,⟨(R u82 Z1007 82),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3447,(R u82 Z1007 82)⟩,⟨(R u32 Z1199 32),Z2236,Z3718,(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z1259,(R Z2300 u61 61),Z3789⟩,⟨(R (R (R Z559 u67 67) u73 73) u79 79),(R (R Z1470 u31 31) u61 61),(R u98 (R u82 Z2587 82) 98),Z3952⟩,⟨(R u32 Z796 32),(R u34 Z1802 34),(R u62 Z2971 62),(R Z4112 u60 60)⟩,⟨(R u69 Z1063 69),Z2096,Z3521,(R u69 Z1063 69)⟩⟩,⟨⟨Z305,(R u18 Z1306 18),(R u62 Z2337 62),Z3848⟩,⟨Z622,(R u62 Z1509 62),Z2681,(R (R Z3977 u56 56) u79 79)⟩,⟨(R u82 Z914 82),(R u69 Z1882 69),(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4138⟩,⟨(R u82 Z1109 82),(R u98 Z2154 98),Z3579,(R u82 Z1109 82)⟩⟩,⟨⟨(R Z402 u104 104),Z1355,(R Z2381 u126 126),Z3895⟩,⟨Z716,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R Z2747 u119 119) u125 125),Z4034⟩,⟨(R (R Z966 u67 67) u81 81),(R u98 Z1937 98),Z3328,(R (R Z4163 u56 56) u60 60)⟩,⟨Z1161,Z2200,Z3639,Z1161⟩⟩,⟨⟨Z513,(R u32 Z1406 32),Z2488,Z3923⟩,⟨Z778,Z1754,(R u128 Z2900 128),Z4059⟩,⟨(R u82 Z1012 82),(R u40 Z2016 40),Z3460,(R u82 Z1012 82)⟩,⟨Z1214,Z2252,Z3726,Z1214⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z1230 u96 96),Z2258,Z3741⟩,⟨Z520,Z1428,Z2525,Z3932⟩,⟨(R u32 Z783 32),Z1769,(R (R Z2934 u59 59) u61 61),Z4093⟩,⟨Z1032,Z2065,Z3467,Z1032⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),Z1274,(R (R Z2323 u111 111) u125 125),Z3800⟩,⟨Z590,Z1490,Z2623,(R Z3963 u79 79)⟩,⟨(R (R Z827 u79 79) u96 96),(R u98 Z1829 98),Z3001,(R Z4122 u60 60)⟩,⟨Z1076,Z2117,Z3543,Z1076⟩⟩,⟨⟨Z318,(R u82 Z1325 82),Z2356,Z3873⟩,⟨(R Z643 u5 5),Z1532,Z2699,Z3993⟩,⟨Z934,(R u69 Z1893 69),(R u128 (R u127 Z3296 127) 128),(R Z4146 u56 56)⟩,⟨(R u82 Z1121 82),Z2166,Z3595,(R u82 Z1121 82)⟩⟩,⟨⟨(R u1 Z411 1),Z1370,(R u63 Z2394 63),Z3902⟩,⟨Z721,(R u34 (R u1 Z1668 1) 34),(R u62 Z2761 62),Z4041⟩,⟨(R u18 Z982 18),Z1958,Z3341,(R u18 Z982 18)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2219 u111 111) u123 123),Z3661,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1236,Z2267,Z3762⟩,⟨Z528,Z1440,(R u34 (R u18 Z2551 18) 34),(R Z3938 u60 60)⟩,⟨(R u32 Z787 32),Z1789,Z2948,Z4104⟩,⟨(R Z1048 u5 5),Z2077,Z3493,(R Z1048 u5 5)⟩⟩,⟨⟨(R u69 Z244 69),Z1288,(R (R Z2328 u111 111) u125 125),Z3813⟩,⟨Z612,(R (R Z1497 u95 95) u125 125),(R (R Z2642 u119 119) u123 123),(R Z3970 u79 79)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1852,Z3113,(R Z4129 u56 56)⟩,⟨(R u18 Z1087 18),(R u34 Z2131 34),Z3559,(R u18 Z1087 18)⟩⟩,⟨⟨(R u69 Z329 69),(R u82 Z1332 82),Z2364,Z3880⟩,⟨(R u69 Z664 69),(R (R Z1550 u96 96) u126 126),Z2719,Z4007⟩,⟨Z940,Z1905,Z3318,Z4153⟩,⟨Z1132,Z2179,Z3615,Z1132⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1390 u95 95) u123 123),(R u63 Z2401 63),Z3912⟩,⟨Z726,(R u98 Z1736 98),Z2783,Z4045⟩,⟨(R u82 Z998 82),(R Z1984 u55 55),Z3439,(R u82 Z998 82)⟩,⟨(R u32 Z1187 32),Z2224,Z3686,(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1248,Z2283,Z3774⟩,⟨Z532,Z1455,(R u98 (R u82 Z2577 82) 98),Z3945⟩,⟨Z792,Z1799,(R (R Z2961 u123 123) u125 125),Z4109⟩,⟨(R u69 Z1057 69),Z2089,Z3500,(R u69 Z1057 69)⟩⟩,⟨⟨Z287,(R u18 Z1302 18),(R u62 Z2332 62),Z3833⟩,⟨Z617,(R u32 Z1502 32),(R (R Z2673 u56 56) u60 60),(R Z3974 u79 79)⟩,⟨(R u82 Z909 82),(R Z1877 u5 5),(R u62 Z3194 62),Z4135⟩,⟨(R u82 Z1103 82),(R u98 Z2148 98),Z3575,(R u82 Z1103 82)⟩⟩,⟨⟨(R (R Z351 u67 67) u79 79),Z1343,(R Z2378 u126 126),Z3884⟩,⟨Z695,(R u32 Z1620 32),(R (R Z2726 u55 55) u61 61),Z4025⟩,⟨Z952,(R u40 (R u34 Z1918 34) 40),Z3324,(R Z4158 u56 56)⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z2195 u59 59),Z3620,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u32 Z1395 32),(R Z2458 u64 64),Z3918⟩,⟨(R Z749 u31 31),Z1746,(R Z2804 u126 126),Z4055⟩,⟨(R u82 Z1008 82),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3449,(R u82 Z1008 82)⟩,⟨(R Z1205 u56 56),Z2241,Z3719,(R Z1205 u56 56)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z1260,(R Z2302 u61 61),Z3792⟩,⟨(R (R (R Z560 u67 67) u73 73) u79 79),(R (R Z1471 u31 31) u61 61),Z2594,Z3953⟩,⟨(R u32 Z797 32),(R u40 (R u34 Z1810 34) 40),(R u62 Z2972 62),Z4114⟩,⟨Z1064,Z2102,Z3524,Z1064⟩⟩,⟨⟨Z308,(R u82 Z1316 82),(R u62 Z2339 62),Z3854⟩,⟨Z630,(R u62 Z1510 62),Z2682,(R Z3978 u79 79)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1886,(R (R u62 (R Z3200 u61 61) 62) u64 64),(R Z4139 u60 60)⟩,⟨(R u82 Z1113 82),(R u98 Z2157 98),Z3582,(R u82 Z1113 82)⟩⟩,⟨⟨(R Z403 u104 104),(R (R Z1363 u31 31) u59 59),(R u63 Z2385 63),Z3896⟩,⟨Z717,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z2748 u119 119) u125 125),Z4036⟩,⟨(R (R Z967 u67 67) u81 81),(R u98 Z1948 98),Z3333,(R Z4165 u60 60)⟩,⟨Z1167,Z2205,Z3641,Z1167⟩⟩,⟨⟨Z515,(R u32 Z1411 32),Z2499,Z3928⟩,⟨Z779,Z1763,(R (R Z2908 u104 104) u119 119),Z4060⟩,⟨Z1021,(R u40 Z2020 40),Z3462,Z1021⟩,⟨Z1215,Z2253,Z3733,Z1215⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
