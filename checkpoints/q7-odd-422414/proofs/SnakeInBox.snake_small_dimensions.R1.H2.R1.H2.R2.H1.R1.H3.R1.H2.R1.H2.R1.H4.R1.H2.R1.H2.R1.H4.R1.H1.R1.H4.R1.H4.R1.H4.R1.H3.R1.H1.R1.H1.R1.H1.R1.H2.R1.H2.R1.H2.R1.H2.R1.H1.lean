import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 16443154611) (lf 1843409) (lf 85772107743256)) (node (lf 118209782161559) (lf 499741) (lf 1067481769849749676) (lf 126456051843126)) (node (lf 352291) (lf 14027432077) (lf 3547567) (lf 352291)) (node (lf 4094042157) (lf 12617996333166656798742) (lf 3359063) (lf 4094042157))) (node (node (lf 1663147) (lf 100617327796375) (lf 2007269) (lf 100066027552796)) (node (lf 32437673615379) (lf 125358554317000) (lf 133605898215603) (lf 117661569302606)) (node (lf 56628540203047) (lf 44535523123217) (lf 3195173) (lf 56628540203047)) (node (lf 26941189316623) (lf 119311441764505) (lf 3457383) (lf 26941189316623))) (node (node (lf 113810124972175) (lf 8120639513) (lf 66527500754985) (lf 117658348077086)) (node (lf 10478164998020038606868) (lf 7047028807) (lf 66528306077785) (lf 14630559834)) (node (lf 3825606697) (lf 63227757748243) (lf 3277107) (lf 3825606697)) (node (lf 3288670225) (lf 990912328639266970) (lf 3375481) (lf 3288670225))) (node (node (lf 29139004497941) (lf 846779546229620890) (lf 1630362445917274154) (lf 1966115)) (node (lf 87421510402190) (lf 129207314800843) (lf 2040049) (lf 16241279077)) (node (lf 10994736874783114616866) (lf 6241853525) (lf 3408193) (lf 10994736874783114616866)) (node (lf 133602945179827) (lf 1008927827197329612) (lf 3539327) (lf 133602945179827)))) (node (node (node (lf 4764852231) (lf 16443154581) (lf 106994141352965631956762658) (lf 102264782405656)) (node (lf 117659959230615) (lf 175925887434800) (lf 132507057660081) (lf 113262180548666)) (node (lf 1417385) (lf 12322848423588720623686) (lf 3375385) (lf 1417385)) (node (lf 11879686315) (lf 119311441649815) (lf 3359067) (lf 11879686315))) (node (node (lf 17043571204103) (lf 100617260679318) (lf 1612345848116068390) (lf 15033663516)) (node (lf 10671595675) (lf 98530627489893313900199942) (lf 133605831098546) (lf 126457662455886)) (node (lf 100617059377319) (lf 123709085573321) (lf 3326245) (lf 100617059377319)) (node (lf 1360112928808026126) (lf 136903762043081) (lf 3441003) (lf 1360112928808026126))) (node (node (lf 13892968591) (lf 1116994424494424216) (lf 132506789404873) (lf 15369224222)) (node (lf 12684861581) (lf 15638012103) (lf 1693419987324829752) (lf 1835109)) (node (lf 12416524455) (lf 102158438020455122562727954) (lf 3424567) (lf 12416524455)) (node (lf 132503030849681) (lf 1810525) (lf 3187075) (lf 132503030849681))) (node (node (lf 30238247673875) (lf 846779546229620890) (lf 129758144512170) (lf 119858445107246)) (node (lf 10671562897) (lf 1053962173398221003) (lf 3162371) (lf 128658296356966)) (node (lf 129204361732267) (lf 14832804051) (lf 3522881) (lf 129204361732267)) (node (lf 133053122248883) (lf 995415378645057692) (lf 9663963152) (lf 133053122248883)))) (node (node (node (lf 1269901) (lf 30239992635415) (lf 133056612303075) (lf 15033630744)) (node (lf 10330573028832560988168) (lf 581699) (lf 16174948529) (lf 126456320278586)) (node (lf 1876141) (lf 114912858300559) (lf 3490077) (lf 1876141)) (node (lf 12685025453) (lf 118761685827734) (lf 3318163) (lf 12685025453))) (node (node (lf 25840603750407) (lf 3825655833) (lf 127008828350631) (lf 128653330300956)) (node (lf 14698127515) (lf 127008023060679) (lf 7852679221) (lf 136353267253326)) (node (lf 100067236446375) (lf 123709085573265) (lf 3244331) (lf 100067236446375)) (node (lf 96768768688270) (lf 1794139) (lf 3309933) (lf 96768768688270))) (node (node (lf 1812111379) (lf 33539064422427) (lf 8855486620552901755048) (lf 133051511095326)) (node (lf 17044242358287) (lf 15638143177) (lf 1121530463204868280) (lf 1966304)) (node (lf 15637815465) (lf 133605361377491) (lf 3359035) (lf 15637815465)) (node (lf 63225878454323) (lf 12839352759550854397980) (lf 3416479) (lf 63225878454323))) (node (node (lf 30238650327059) (lf 4094124077) (lf 1941613) (lf 102266795671606)) (node (lf 15100780697) (lf 7315529805) (lf 3260675) (lf 136355146301546)) (node (lf 12550791339) (lf 16443449557) (lf 3260741) (lf 12550791339)) (node (lf 4094074931) (lf 6376087583) (lf 113259361976336) (lf 4094074931)))) (node (node (node (lf 1400975) (lf 1396146124410372118) (lf 958565) (lf 16107372568)) (node (lf 1269787) (lf 1679561) (lf 1666395641519816786) (lf 14630469699)) (node (lf 30239724216359) (lf 114363102478478) (lf 3473695) (lf 30239724216359)) (node (lf 8707709976289488486540) (lf 66526426865689) (lf 3342691) (lf 8707709976289488486540))) (node (node (lf 9961593105863934074886) (lf 3825639449) (lf 127558852591782) (lf 95668115193886)) (node (lf 120409073901723) (lf 126458200129735) (lf 134706483601589) (lf 128657222615126)) (node (lf 1384489) (lf 8855446076609772716176) (lf 3457327) (lf 1384489)) (node (lf 3288719405) (lf 12765570287405265141786) (lf 3391859) (lf 3288719405))) (node (node (lf 3422773267) (lf 1414163272302936090) (lf 59930565173291) (lf 13825064995)) (node (lf 10551960965571011592206) (lf 129206509478091) (lf 208914994790460) (lf 15436914790)) (node (lf 58827026571307) (lf 133055538446547) (lf 3506491) (lf 58827026571307)) (node (lf 92484965266054652776169490) (lf 121510733455517) (lf 3408255) (lf 92484965266054652776169490))) (node (node (lf 47832447049751) (lf 4094124061) (lf 132507057873101) (lf 119858981978166)) (node (lf 123155906789520) (lf 14832738507) (lf 3350935) (lf 123155906789520)) (node (lf 1053944579064430763) (lf 1761367) (lf 3457359) (lf 1053944579064430763)) (node (lf 7852236853) (lf 15101305049) (lf 126453501706256) (lf 7852236853))))) (node (node (node (node (lf 1006706695) (lf 12685090997) (lf 1859683) (lf 86871619387416)) (node (lf 118209782210711) (lf 103916399665309) (lf 1080994217999302828) (lf 128655075131446)) (node (lf 417827) (lf 15906611405) (lf 3383707) (lf 417827)) (node (lf 7315267629) (lf 12617996332616565440534) (lf 3424599) (lf 7315267629))) (node (node (lf 909820593553129612) (lf 101167352135846) (lf 1892455) (lf 102265050841116)) (node (lf 50029859659795) (lf 1630279) (lf 134156727894226) (lf 119860592590926)) (node (lf 56628003266567) (lf 123709085573325) (lf 3227941) (lf 56628003266567)) (node (lf 1360113478899417126) (lf 123709622509769) (lf 3309929) (lf 1360113478899417126))) (node (node (lf 113811198713999) (lf 101717107974297) (lf 13282128667113555558440) (lf 119857371365406)) (node (lf 10478164998020038606860) (lf 7047159881) (lf 1693419988130267224) (lf 126458467762266)) (node (lf 3288670217) (lf 63228026183699) (lf 3309875) (lf 3288670217)) (node (lf 11215841098488869093392) (lf 120960977617050) (lf 3408249) (lf 11215841098488869093392))) (node (node (lf 116560313385109) (lf 103366643826858) (lf 1630361895557480490) (lf 16643981347)) (node (lf 10671595673) (lf 14698537163) (lf 2040033) (lf 16242221170)) (node (lf 10994736881380184383522) (lf 7852499029) (lf 3440961) (lf 10994736881380184383522)) (node (lf 133603213615283) (lf 8265136760400524181660) (lf 83572547584016) (lf 133603213615283)))) (node (node (node (lf 2617434119) (lf 1499191) (lf 133606435250403) (lf 113259898847256)) (node (lf 117659959279767) (lf 21475328056) (lf 16175145169) (lf 119859250413626)) (node (lf 1482921) (lf 12322848423588720623630) (lf 3490073) (lf 1482921)) (node (lf 12684992683) (lf 118211661586583) (lf 3391835) (lf 12684992683))) (node (node (lf 25840603766799) (lf 1515577) (lf 1612345298024710182) (lf 10469810204)) (node (lf 102815008792731) (lf 98531217785703672605851654) (lf 2007157) (lf 128656685744206)) (node (lf 127005338443943) (lf 132505178595529) (lf 3162407) (lf 127005338443943)) (node (lf 97318524477583) (lf 119311441666201) (lf 3457387) (lf 97318524477583))) (node (node (lf 113811198828687) (lf 1531963) (lf 132506789404841) (lf 126454441230366)) (node (lf 14832607389) (lf 13490512009) (lf 16712114361) (lf 1876192)) (node (lf 11342766217) (lf 120410953392339) (lf 3473719) (lf 11342766217)) (node (lf 1080961228892078224) (lf 6241869909) (lf 3219847) (lf 1080961228892078224))) (node (node (lf 30238650343447) (lf 102816283967642) (lf 129758144315562) (lf 15033810990)) (node (lf 15100797081) (lf 5436448843) (lf 3187075) (lf 16108011622)) (node (lf 12550774955) (lf 16443416787) (lf 3547567) (lf 12550774955)) (node (lf 133053390684339) (lf 1008927826794610844) (lf 100065222246416) (lf 133053390684339)))) (node (node (node (lf 1400973) (lf 1396146674501828646) (lf 827491) (lf 10201374744)) (node (lf 10268893333) (lf 680003) (lf 1085497268139327664) (lf 128655343566906)) (node (lf 1876149) (lf 113813078204559) (lf 3359007) (lf 1876149)) (node (lf 15906250925) (lf 118211594469526) (lf 3514795) (lf 15906250925))) (node (node (lf 43432789794823) (lf 8120639543) (lf 127558852821190) (lf 16107405340)) (node (lf 120409073885339) (lf 127008023109831) (lf 8121131093) (lf 119861129461846)) (node (lf 126455515512999) (lf 132505178595473) (lf 3309867) (lf 126455515512999)) (node (lf 96768768655502) (lf 12765570287955625001034) (lf 3285391) (lf 96768768655502))) (node (node (lf 1812127763) (lf 32439015923739) (lf 9150634525732254580904) (lf 136350046027806)) (node (lf 1288081172555055126) (lf 1663051) (lf 7852630109) (lf 16242180210)) (node (lf 15637881001) (lf 119861130461395) (lf 3391803) (lf 15637881001)) (node (lf 63225878470707) (lf 123709890978005) (lf 3539325) (lf 63225878470707))) (node (node (lf 47830836371475) (lf 4094124061) (lf 7315742797) (lf 12214362166)) (node (lf 15100780689) (lf 7315628109) (lf 3285391) (lf 16242311282)) (node (lf 129205167055019) (lf 14564368533) (lf 3293509) (lf 129205167055019)) (node (lf 7852171315) (lf 6376054863) (lf 119856431841296) (lf 7852171315)))) (node (node (node (lf 1663119) (lf 101717107957927) (lf 1876195) (lf 136349643374616)) (node (lf 32437673631771) (lf 1745097) (lf 1666395641519816754) (lf 1835075)) (node (lf 56628003282983) (lf 114363102445710) (lf 3490079) (lf 56628003282983)) (node (lf 1433647) (lf 66526426767385) (lf 3359079) (lf 1433647))) (node (node (lf 10671497359) (lf 8120639541) (lf 127008761233574) (lf 100066161770526)) (node (lf 14698373275) (lf 1646665) (lf 1103514964915290292) (lf 16107880534)) (node (lf 3288670247) (lf 1728595) (lf 3522863) (lf 3288670247)) (node (lf 3288719401) (lf 121510733439179) (lf 3424627) (lf 3288719401))) (node (node (lf 5570256915) (lf 1414162721943142426) (lf 58830516477995) (lf 14630469667)) (node (lf 10671579287) (lf 13893214411) (lf 208914994659388) (lf 15704342629)) (node (lf 58827831877675) (lf 1744981) (lf 3522875) (lf 58827831877675)) (node (lf 92487031301390908245950482) (lf 121510733389981) (lf 3441023) (lf 92487031301390908245950482))) (node (node (lf 84023517546404981246148614) (lf 499765) (lf 132507057873069) (lf 15033876534)) (node (lf 123155906756752) (lf 15906480331) (lf 3449251) (lf 123155906756752)) (node (lf 1417261) (lf 48934106587207) (lf 3490127) (lf 1417261)) (node (lf 12416622771) (lf 15101305041) (lf 128652524994576) (lf 12416622771))))) (node (node (node (node (lf 1543626759) (lf 16443187381) (lf 63229100089443) (lf 10200834072)) (node (lf 100066162573463) (lf 103916399599773) (lf 16175177937) (lf 16107618358)) (node (lf 811043) (lf 1695823) (lf 3244303) (lf 811043)) (node (lf 7315365933) (lf 119311441748167) (lf 3490135) (lf 7315365933))) (node (node (lf 10537279629) (lf 101167352135830) (lf 1612345848116297798) (lf 113260167282716)) (node (lf 50031738740763) (lf 56630687948871) (lf 134156727894194) (lf 15034073166)) (node (lf 56628540137479) (lf 132505178595533) (lf 3260709) (lf 56628540137479)) (node (lf 1360113478899417102) (lf 136904298930391) (lf 3342697) (lf 1360113478899417102))) (node (node (lf 11745353871) (lf 101717107875993) (lf 13282196222757233557544) (lf 15033679902)) (node (lf 12684861595) (lf 14027399367) (lf 1693419988130267192) (lf 16107913306)) (node (lf 7046832169) (lf 102157552558725185994768402) (lf 3359031) (lf 7046832169)) (node (lf 132503030849709) (lf 120960977551514) (lf 3424633) (lf 132503030849709))) (node (node (lf 1237015) (lf 103366643826842) (lf 130307900137643) (lf 100067235512366)) (node (lf 10671595665) (lf 15772278987) (lf 1974497) (lf 16643981413)) (node (lf 102816082665643) (lf 7852433429) (lf 3473729) (lf 102816082665643)) (node (lf 133603213631667) (lf 1008927827197329564) (lf 85771570872336) (lf 133603213631667)))) (node (node (node (lf 4764917767) (lf 31339772796951) (lf 128658297356515) (lf 117657945423896)) (node (lf 1253401) (lf 21475328048) (lf 16175145137) (lf 15033909306)) (node (lf 1876137) (lf 12322848423038629232654) (lf 3244315) (lf 1876137)) (node (lf 11611234445) (lf 118761685926086) (lf 3490139) (lf 11611234445))) (node (node (lf 43432789811215) (lf 3825655861) (lf 128108608643271) (lf 15369207836)) (node (lf 120407194837147) (lf 118211393167559) (lf 8121131123) (lf 16107814990)) (node (lf 127005875314855) (lf 114912858284177) (lf 3309863) (lf 127005875314855)) (node (lf 792729753094504590) (lf 136903762043033) (lf 3539307) (lf 792729753094504590))) (node (node (lf 14027202705) (lf 33539064487979) (lf 136904835915977) (lf 128653464518686)) (node (lf 8117414155484147122316) (lf 14564335817) (lf 136905641238745) (lf 15436873830)) (node (lf 15637749927) (lf 133605092925651) (lf 3506487) (lf 15637749927)) (node (lf 1466419) (lf 6241869901) (lf 3375485) (lf 1466419))) (node (node (lf 47830836387863) (lf 1548349) (lf 1062978719843958954) (lf 16107552814)) (node (lf 15100797073) (lf 6241755211) (lf 3195139) (lf 136354877866086)) (node (lf 129205167038635) (lf 14295916693) (lf 3178821) (lf 129205167038635)) (node (lf 1482805) (lf 6376087639) (lf 102264245534736) (lf 1482805)))) (node (node (node (lf 1663117) (lf 1396146674501828630) (lf 860261) (lf 126454038577176)) (node (lf 12416393367) (lf 811075) (lf 1990771) (lf 16107651130)) (node (lf 125356406571176) (lf 114363102478534) (lf 3408159) (lf 125356406571176)) (node (lf 12684992653) (lf 1777753) (lf 3162467) (lf 12684992653))) (node (node (lf 43433863536647) (lf 66524279136297) (lf 127558852821158) (lf 136349911810076)) (node (lf 12550660251) (lf 117661570236615) (lf 8121131061) (lf 15034138710)) (node (lf 126456052383911) (lf 132506252353681) (lf 3359023) (lf 126456052383911)) (node (lf 96218677297294) (lf 12765570287955625000986) (lf 3482023) (lf 96218677297294))) (node (node (lf 3422740499) (lf 1414163272303001642) (lf 9150666052578913616040) (lf 12214255651)) (node (lf 1288081172555055118) (lf 58829979639883) (lf 7852630077) (lf 16644833400)) (node (lf 15637749897) (lf 133055269994707) (lf 3440955) (lf 15637749897)) (node (lf 63225610002451) (lf 123709890977997) (lf 3359103) (lf 63225610002451))) (node (node (lf 30238650327047) (lf 499771) (lf 7315742765) (lf 113261912113206)) (node (lf 15100747921) (lf 7315496973) (lf 3293443) (lf 16644964472)) (node (lf 15772016811) (lf 16443482325) (lf 3342661) (lf 15772016811)) (node (lf 4094107701) (lf 6376054815) (lf 15033565200) (lf 4094107701)))) (node (node (node (lf 1400987) (lf 101717107957911) (lf 1908965) (lf 86871887822876)) (node (lf 50029859676187) (lf 1745101) (lf 1666395641519685682) (lf 1966147)) (node (lf 56628540153895) (lf 113813011087502) (lf 3522847) (lf 56628540153895)) (node (lf 26941189349415) (lf 123709622509781) (lf 3408231) (lf 26941189349415))) (node (node (lf 11745239183) (lf 3825541145) (lf 1908841) (lf 102265185058846)) (node (lf 1286173) (lf 5436416071) (lf 1117027413064843444) (lf 136353804124246)) (node (lf 3825541159) (lf 63228026200147) (lf 3211569) (lf 3825541159)) (node (lf 3288719377) (lf 121510733373595) (lf 3539315) (lf 3288719377))) (node (node (lf 5570453523) (lf 103916399648923) (lf 1630362445917470794) (lf 1835043)) (node (lf 10671579279) (lf 129207314784459) (lf 208914457788476) (lf 1966181)) (node (lf 58827831894059) (lf 5973385299) (lf 3350935) (lf 58827831894059)) (node (lf 92487031319405306755432466) (lf 123709890928797) (lf 3473791) (lf 92487031319405306755432466))) (node (node (lf 100615985504407) (lf 4094009373) (lf 130307900154029) (lf 12214640694)) (node (lf 123155772539024) (lf 14832771277) (lf 3482023) (lf 123155772539024)) (node (lf 3288703019) (lf 12617996333166656897094) (lf 3162451) (lf 3288703019)) (node (lf 12685058227) (lf 1843421) (lf 16107307024) (lf 12685058227))))) (node (node (node (node (lf 2617368583) (lf 16443220149) (lf 106993846205060452603936802) (lf 100065759117336)) (node (lf 117658348617879) (lf 103915929829532) (lf 16175177905) (lf 136351656640566)) (node (lf 10773348927599370633250) (lf 43435743043599) (lf 3211543) (lf 10773348927599370633250)) (node (lf 7315234829) (lf 119311441748119) (lf 3539287) (lf 7315234829))) (node (node (lf 1171471) (lf 101167352037526) (lf 1612345848116297766) (lf 119857237147676)) (node (lf 10404369013426366930962) (lf 56630151012359) (lf 134156727763122) (lf 13825253454)) (node (lf 88859811120682653817520134) (lf 114912858316945) (lf 3309861) (lf 88859811120682653817520134)) (node (lf 1360113478899384334) (lf 123709622509721) (lf 3391851) (lf 1360113478899384334))) (node (node (lf 13892837519) (lf 136901614297241) (lf 136905372803303) (lf 10604027934)) (node (lf 14832345243) (lf 14564270279) (lf 1693419988130136120) (lf 136354072559706)) (node (lf 11879653543) (lf 102158438002440724053245970) (lf 3408183) (lf 11879653543)) (node (lf 132503030849705) (lf 120410617757850) (lf 3449251) (lf 132503030849705))) (node (node (lf 17044108140563) (lf 103366643761306) (lf 129758144512202) (lf 117659421818926)) (node (lf 15100797085) (lf 15772377291) (lf 16644964576) (lf 16644874360)) (node (lf 11745468587) (lf 14564368595) (lf 3506497) (lf 11745468587)) (node (lf 102266796671155) (lf 1008927827197264028) (lf 86871082516496) (lf 102266796671155)))) (node (node (node (lf 4765048839) (lf 31339772698647) (lf 133056343867619) (lf 119856968712216)) (node (lf 10330573028832560988180) (lf 21475295280) (lf 132506789224625) (lf 12483076154)) (node (lf 1482925) (lf 114912858300615) (lf 3375389) (lf 1482925)) (node (lf 15906218155) (lf 118761685926038) (lf 3244381) (lf 15906218155))) (node (node (lf 43433863553039) (lf 3825655849) (lf 128108608413863) (lf 126454307012636)) (node (lf 12550643867) (lf 127007486189767) (lf 66528306159669) (lf 133054732320846)) (node (lf 127005875364007) (lf 132506252353743) (lf 3162411) (lf 127005875364007)) (node (lf 96768768688294) (lf 9150593986187708924056) (lf 3244397) (lf 96768768688294))) (node (node (lf 7674638247921714299016) (lf 33539064487963) (lf 136904835915945) (lf 16107421726)) (node (lf 1302559) (lf 15638077641) (lf 16711884985) (lf 15705309290)) (node (lf 12416589993) (lf 133605361361107) (lf 3522871) (lf 12416589993)) (node (lf 63225610018867) (lf 6241869853) (lf 3391869) (lf 63225610018867))) (node (node (lf 47832447000599) (lf 4094124085) (lf 129207784521898) (lf 136351119769646)) (node (lf 10537345169) (lf 7315497035) (lf 3227907) (lf 16108044394)) (node (lf 15772000427) (lf 14832836821) (lf 3227973) (lf 15772000427)) (node (lf 3825639475) (lf 6376087631) (lf 9664225296) (lf 3825639475)))) (node (node (node (lf 1269903) (lf 1396146674501730326) (lf 893029) (lf 128653061865496)) (node (lf 14563877013) (lf 11953940565911115726914) (lf 64329148424243) (lf 136351925076026)) (node (lf 1368103) (lf 936862535504150670) (lf 3440927) (lf 1368103)) (node (lf 15906349229) (lf 66526426882073) (lf 3309923) (lf 15906349229))) (node (node (lf 43433863667727) (lf 66524279136281) (lf 1044962122311188646) (lf 10603487262)) (node (lf 14698143899) (lf 126457663258823) (lf 136905641320629) (lf 14362124374)) (node (lf 126456052433063) (lf 8265082710607389065360) (lf 3408175) (lf 126456052433063)) (node (lf 1450033) (lf 12765570287955624935450) (lf 3359091) (lf 1450033))) (node (node (lf 5570224147) (lf 1414163272303001626) (lf 1925227) (lf 12482723875)) (node (lf 1288081172555022350) (lf 120410416455883) (lf 208914994790492) (lf 15435874405)) (node (lf 1400875) (lf 133055538430163) (lf 3473723) (lf 1400875)) (node (lf 63225878437907) (lf 123709890977949) (lf 3383707) (lf 63225878437907))) (node (node (lf 47830836371463) (lf 4094124077) (lf 13429720636300764741676) (lf 117659958689846)) (node (lf 123155906789528) (lf 14027432139) (lf 3326211) (lf 123155906789528)) (node (lf 15772115115) (lf 16443416725) (lf 3211591) (lf 15772115115)) (node (lf 4094074901) (lf 6375989279) (lf 9664503824) (lf 4094074901)))) (node (node (node (lf 1663131) (lf 101717107859607) (lf 1941733) (lf 10469269532)) (node (lf 50031738724379) (lf 1876173) (lf 1666395090623021106) (lf 16643981379)) (node (lf 30239724199943) (lf 44535523155985) (lf 3178789) (lf 30239724199943)) (node (lf 26941189349391) (lf 136903762043093) (lf 3424615) (lf 26941189349391))) (node (node (lf 13892722831) (lf 8120639529) (lf 66527500755017) (lf 113260301500446)) (node (lf 51131384569883) (lf 5973286983) (lf 2039929) (lf 15034171482)) (node (lf 7046766631) (lf 63228026216531) (lf 3162419) (lf 7046766631)) (node (lf 3288702993) (lf 120960977617098) (lf 3252619) (lf 3288702993))) (node (node (lf 15944596496403) (lf 103916399583387) (lf 1630362445917470762) (lf 15435874339)) (node (lf 10671546511) (lf 15772262603) (lf 3129438) (lf 1966309)) (node (lf 10994520702001000833058) (lf 6241820755) (lf 3375425) (lf 10994520702001000833058)) (node (lf 102816619602099) (lf 123709890863261) (lf 3506559) (lf 102816619602099))) (node (node (lf 118208171548823) (lf 499757) (lf 132507057627309) (lf 15369420854)) (node (lf 319523) (lf 15906513101) (lf 3514795) (lf 319523)) (node (lf 4094009387) (lf 12617996333166656897046) (lf 3342675) (lf 4094009387)) (node (lf 12148170901) (lf 1843417) (lf 136349106503696) (lf 12148170901))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa8237bc3510719 0xb1418c46f9859a 0x175c2cd46fb863a 0x144e2eb85128b37) (w 0x175c2af46fd8abe 0x1c0637e828c8dff 0xc62381c0a501a5 0x14042b44705864e)) (q (w 0xa3c27f85668ad3 0x26413245678a36 0x17162e385c48e0f 0x1c2e26287098ac6) (w 0x10ca386c0a50d19 0xeac150470f8816 0x1c462eb85348757 0x13fc389c5df09bd))) (q (q (w 0x1c5e06b87158a36 0x175628185d509bd 0x175c2a847198b82 0x15cc2c885268e37) (w 0x131a38ec297020e 0x13f42d0471f8e32 0x892391c42b0e43 0x1bfc29a47258292)) (q (w 0x1bfe17083be8a6b 0xefa393c14d08a9 0xbdc37c472986a2 0xa82396c31b0e57) (w 0xa82193c327065a 0x1bec15c432d85b6 0x140428e472f863a 0x1cc60b981b48a3b)))) (q (q (q (w 0x98a399c1210345 0x16d428c473583ca 0x9cc31947378a72 0x1ad41f686be8e73) (w 0x1cf605280d48e77 0xf12396c72d0639 0xfc4322473f802e 0x5740d247418d7e)) (q (w 0x1d1631c863d0e87 0x147c29fc5c90a7d 0x3823a3c10703b6 0x8cc10947498106) (w 0x1d3613a82888e97 0xe423a7c2050979 0xa823a8c2c5059a 0x1d4e16282b7064a))) (q (q (w 0x1c1a3aac73701a9 0x7ec0f3470784da 0x1d6638d855e8eaf 0x14e40d3475b84aa) (w 0x35c28c875d89fa 0x163c2df856e8ebf 0x10d21e8c3d1052e 0x1bf406b456f825e)) (q (w 0x16d42bc458f851a 0x15ee2c9857a8ec3 0x158227dc4fb0a91 0x190a2a4c5cf0ba2) (w 0x175c2c4476387da 0x1d9627f85588b13 0x14543b3c5d10aa5 0x1d963b2858c8ed3))))) (q (q (q (q (w 0xc522c4c5890b99 0x176c26f476b8566 0xeae1d083aa8bb7 0x15923b6c4fd0a71) (w 0x11c35245658eba 0x1dbe1f986b48ebb 0x8a3b8c4150989 0xa823b9c6a505c6)) (q (w 0xfd435047758646 0xfcc32046a18c7e 0x1512350c6a107ee 0x1c2426347778bae) (w 0x1de63bb855e8e13 0x13fc2a6477b842e 0x1df628d82170a9b 0x145c2c1c5c70b05))) (q (q (w 0x16062eb85808eff 0x153628d854d0431 0xa343c0c5d50abd 0x14e42da85dc8f07) (w 0x1e160d3853989be 0x8a229dc5010a75 0x17442e74787825e 0x13fe27f851a8f13)) (q (w 0x157c281855104ad 0x154611986d48a37 0x12c0d8478b8cf6 0x77427985408f1b) (w 0x15b414b44f38a4a 0x41c27c85288a4b 0x14a600b81b489f3 0x59413382630436)))) (q (q (q (w 0x1e3e1fa86448437 0xc723c8c4210949 0x7413147938716 0x9aa3cbc2650f2b) (w 0x5c433547998032 0x1e7602280e08f37 0x5cc235479f816a 0x1e8e02580e08f43)) (q (w 0x162a3d2c40b08d1 0x1d8428c47a78ba2 0x18e41fa86668f53 0xc6c00d83148ccf) (w 0x1d8e3b186408f57 0x1d8c1fa83f10d65 0x1d8e17183be8d67 0x843d6c12f0369))) (q (q (w 0xc6c18c82b90f5f 0xa043c147b18092 0x159e2b380d68f67 0x19323dac78f0d69) (w 0x101436747b7880a 0x128a3ddc6d30f73 0x6c23dec41b0842 0x1f0602487bf82e2)) (q (w 0x11fe192847f0925 0x1afa2efc5930bbd 0x11aa3e1c629079e 0x120a3e2c18b032e) (w 0xce23e3c41f05fe 0x9623e4c29b053a 0xa3a3e5c27902ba 0x171c2dd47cd837a)))))) (q (q (q (q (q (w 0x16de2eb85b68b77 0xa1a2dec5010b79 0x152414545d78196 0xa823e8c4db0f9f) (w 0x80c13247d38696 0x1e242e147d583f6 0x1f5e2af828a8b87 0x1afa28dc51b0515)) (q (w 0x13a23ecc6a507de 0x428f87db8b92 0x1f7e0ac87dd820e 0x16e23f0c4ad0ca5) (w 0x5740d445b98ba2 0x69429a828c8fc7 0x13ac27480008a6b 0x13ae3b3859c89d3))) (q (q (w 0x1f5a2cec4ad0939 0x85c281c5450a06 0x154c2e885368a8b 0x1f5e06583ea8a6f) (w 0x186a3f2c36907d5 0x9623f3c2310466 0x1fae14587e98eb2 0x85a3f6c0b90785)) (q (w 0xcac15047ef8242 0x1fce0e9825a8fe3 0x156a3fac1210351 0x12b426d45018a02) (w 0x1fde090842a8ab7 0x1732207c41b081d 0x13f42a5471b8e36 0x7400f846e89fb)))) (q (q (q (w 0x1fee23884688ff3 0x643fec01b08dd 0x200606582648fff 0x1dbc39d82e10d49) (w 0x1a941fb86449007 0x201e3a082e1100b 0x852404c76f0d49 0x147a3bcc28b0ef2)) (q (w 0x202e083857d0b92 0x6c22d5c5b50b55 0x6c2406c18b0322 0x13f42d0480f828e) (w 0x10ac27587f289fb 0x13ae202812102ba 0x169a2d0c1d304ad 0x140412a45a78ba2))) (q (q (w 0x15f62e4857c8fe7 0x19b4408c1bd0bf9 0x20561fe83c49027 0xe3c156839d0541) (w 0xab41c848178726 0xf1a40dc3a31033 0x171c2cf481d86a2 0x171e39281328b3f)) (q (w 0xf12392c2b30639 0x5c18c481f87aa 0x208e1ea82a09043 0xa82412c3d5077d) (w 0x12c18c482786de 0x153c2de849e9053 0xc522dec219080a 0xb1c1c7482b855a))))) (q (q (q (q (w 0x20be17c83c2905b 0x20c61ce83a30541 0xa82419c1090491 0xf4c411483586d2) (w 0xc3e187838c906f 0x1dd241cc1750369 0x12c18e47758652 0x20f60a481329077)) (q (w 0x15b241fc5c70451 0x15b614b80010fb6 0x8a23edc4030949 0x794135484183ca) (w 0x1aec1f986ac9087 0x1aec1f686c487e7 0x103620d840c908b 0xf961f2829d07cd))) (q (q (w 0x128a1f3c351071d 0xd3c1e1884786ea 0x20b641683929093 0x1994425c02b0bd5) (w 0x13ce27981068ccb 0x21360db81b11025 0xd9417a81870e39 0x136c26e823b047e)) (q (w 0x173414580c10186 0xf1a061c55f0a1e 0x7942544187905e 0xd96218840e85eb) (w 0x1c7a287c5d10a29 0x1e9c2ec482f895a 0x214626f83b3109f 0x30e140809d0185)))) (q (q (q (w 0x214e16782c50871 0xefa42ac40b0945 0xa2a42bc3c3003e 0x1c2414548598502) (w 0x120618184808e13 0x94e2318253093d 0x98a287c50f0b15 0x34a2c5c201040e)) (q (w 0xacc1c9485b8136 0x203e40781b490bb 0xc6a410c01f1041 0x794252485f8082) (w 0x1c5638a80d290c3 0x210a431c02d0e2d 0x112c21a486582ee 0x29438a4867825a))) (q (q (w 0x137c2ef858490d3 0x21ae2ec84de8bbf 0x137c2e785d10bb1 0xa5a2ecc4d70b9f) (w 0x139433645758aea 0x21be02380e090db 0x137a2a4c54909b9 0x16d62da85dd8bba)) (q (w 0x2222c2c5930b09 0x14042f0487181d6 0x137212dc4df04b6 0x9e412b871b8e36) (w 0x17462e8886a90e7 0x17842a7c56b0a9d 0x204a2b5c4df042a 0x9e412b487581ea))))))) (q (q (q (q (q (q (w 0x21e62a7821890ef 0xc5243dc2b70719 0x4cc111487d8572 0x88c085813290ff) (w 0x220e03c80d29103 0x113c442c12d0869 0x12dc0f084a4910f 0x10cc393843a9113)) (q (w 0x154e2e885528e4f 0x81c13245d184b2 0x223600c83189117 0x2092447c2e508de) (w 0x534228482585ba 0x224e25584da9123 0x12f22b9c573052d 0x225625184a90402))) (q (q (w 0x11aa44bc2410515 0x164c2c6488d911a 0x226605d83c68b1b 0x8522bcc5b50af1) (w 0x154c12b45b580f2 0x226e01084668aa7 0x213c1da489d88d2 0xf4c37f484f89be)) (q (w 0x1e94205889a913f 0x2286159838c9137 0x352451c2410e11 0x108425d48a5805a) (w 0x1d3e210874e8977 0x114225ec4210979 0x107422a4451883a 0x120e20f848288ab)))) (q (q (q (w 0x582229c41d08a5 0x105422141618202 0x58e08081628887 0x772222c4150889) (w 0x40c0ed41dd8206 0x76608181d883b7 0xd2223bc41708ed 0xa4c1a243498526)) (q (w 0xd1e1498346868b 0x49a0afc10102bd 0xa44155412781fe 0xa4614882a88557) (w 0x101a154c1050811 0xfc43814407820a 0x1c0e02288388813 0x1f7a3a3c1030e8d))) (q (q (w 0x13d400047df8202 0x13de27b800089eb 0x2276c4ed0001 0x13c400044ef89de) (w 0x13c628f81068003 0x41a28fc521020d 0x149c08345218a46 0xa5e2b88296820f)) (q (w 0x142a26fc5e109bd 0x164c288450b8b26 0x148e2e485948a23 0x14ba293c5c90a55) (w 0x172c276452b8b92 0x147e2e5851e89db 0x1482277c5bf09dd 0x16cc00045218b7e))))) (q (q (q (q (w 0xa5e2d982968003 0x15ca27ac59109e9 0x157427b452f8b22 0xaa614a82a889ef) (w 0xaa2203c295080d 0x104c20342a98826 0x104620d8410880f 0x21da2aec3f51105)) (q (w 0x8743ab4571813e 0x1646139828a8ae7 0x1c722c9c2d510a1 0x150a2cac43f0882) (w 0xb5c43e45b389ea 0x17261b488468b7f 0x172e252836b0951 0xeda2f0c27f09f1))) (q (q (w 0xf3c04f84dd0b12 0x1e04147483984f2 0x15e62bc830a908f 0x129a428c4f70afd) (w 0x7343ed48778676 0x16262c483b48fb7 0x136a43ec7810515 0x162613c809f0b12)) (q (w 0x136c2b884970769 0x15c60c78482892f 0x229e233888388de 0x16c623b852f0b61) (w 0x1622454c01f0785 0x9d43c14589879e 0xf3c04f84969157 0x2741e783b4892f)))) (q (q (q (w 0x22be03f838e915b 0xecc151833b0719 0x22ce1ab838c9163 0x10ca23bc5af08ed) (w 0x102c2d7c2b10892 0x22de2058894916b 0x76245cc40b08cd 0x1741a248bb841a)) (q (w 0x119a1a2c49b0932 0xf1245ec47905ba 0x117245fc2e70162 0x1692176c2f305da) (w 0x2c440e48c189f2 0x231617383c49187 0xb2421a48c78176 0x1d3c44048c98876))) (q (q (w 0x81c25e4881897a 0x99c0fe81e89197 0x1c2c14548cd84d6 0x233e2af828e8e17) (w 0x5dc468c0af04cd 0xdf6152837c91a7 0x22ca061c3cf0185 0x215a46ac29b0562)) (q (w 0x79411148d786aa 0xf6c1ec82a091b3 0x11bc181857087b7 0x14c40b0457188ce) (w 0x4c421a41618a42 0x89c0fd81ea91b7 0xd9c39548dd8452 0xd0403983828e57)))))) (q (q (q (q (q (w 0x237e23c84668683 0xea61d4839f0541 0x1be61b782fd0df1 0xa32470c2750515) (w 0x20407b48e384ea 0x13c4295815e81ef 0x176c2dd849891cb 0x12ee10384ba91cf)) (q (w 0xdf62ef833f06f9 0x9922efc2fd0541 0x2e413348e983ca 0x23b613d828a91d7) (w 0x125a477c1e510fd 0xacc219449784f2 0x23ce1b386fe91e3 0x70e0e1851f0a79))) (q (q (w 0xdae1ba836b0dfd 0x1dac28fc01b0635 0xf1247ac2b30a7b 0x73c24d48f787b6) (w 0xdbc47948f98962 0x237e16c88de91e7 0x1daa47dc8210789 0xcec1c948fd85c6)) (q (w 0x110408e842691ff 0x240e03c80d69203 0x209a482c1ef0e8d 0xb9418c490785f2) (w 0x1c1616c87049213 0x20aa3f8c3250fe1 0x1e4204482b8656 0x243615687aa9217)))) (q (q (q (w 0x892487c1fd03cd 0xbe441a491180fa 0x244e2a081d8906b 0x1de248ac15708c5) (w 0xd9c1ab491783a6 0x246e07183ae9233 0x247621982d10e4d 0x4c248fc27304b1)) (q (w 0xbfc1504921828e 0x249619f837e9247 0x962493c4ad0e11 0x21b433547658eca) (w 0xd44156838c90db 0x132638c84c89253 0x120a38cc40b0e4d 0x6c2495c4bd021e))) (q (q (w 0x99a496c46b090e 0x1384342492f82e2 0x24ce27286849263 0x9cc3c149358cf6) (w 0x24e61208686926f 0xa32498c9310d0d 0x102c237493b84e6 0x24fe13c84dc927b)) (q (w 0xc624a0c0e50c41 0x8ec47649438092 0x6e40dd84f091db 0x9d43f488e2928b) (w 0x251e05184f48fd3 0xf761ef83dd0541 0x9be13782390515 0xf7e0dc81bb020d))))) (q (q (q (q (w 0x9aa4a4c0b9078d 0x2536133894b83fa 0x128a0d5c1ab1241 0xdc6205837106ce) (w 0xc72490c1c50361 0x4d40da494f8092 0x1743a34951901e 0x208e1b7882292a7)) (q (w 0x220a4aac14d0269 0x6ba441c8b90816 0x27c3e549578256 0x2741f880d492b3) (w 0x257615782a092b7 0x5c1e283db01f1 0xab43a086cb007e 0xc4e3da88050626))) (q (q (w 0xc7437c80170781 0xe344afc2e3062a 0x1d0440287b50d96 0xc4e189831892c3) (w 0x22824b1c2ff111d 0x1ed436582b312be 0x20824b2c741100a 0x61c1df896785fa)) (q (w 0x1d04402896985ae 0x1a34238887292d7 0x73400e80bb08d6 0xf6425380990c52) (w 0x1bfc1b5881d0792 0x25ac1508741100e 0x1ed44028961055a 0x17243b1436b8d96)))) (q (q (q (w 0x25ac150836b081a 0xab44b287410d96 0xdae3da880512c2 0x18a227ec4fd0855) (w 0xf6426d86ff84f2 0x138436848738792 0xf041ec862892d7 0x202a4b6c0990136)) (q (w 0xd140ad81d10882 0x16dc12c8257084a 0x173413c85010b36 0xf6443986290ba6) (w 0x1b243a083b10f1e 0x1d8c256835b0cba 0x1a344b6896b0daa 0x1b3c3dd82e31132))) (q (q (w 0xa8c4b286cd0e82 0xdac369880512c2 0x741e3459b8c8a 0x1d042cd880708de) (w 0xdae4b2836b081e 0xab41b589690541 0x1d0440286cb12c2 0x67422f436b8f6a)) (q (w 0x174e29d81a48b37 0x1b4239fc73f0639 0xd2c1508805064a 0x1b2c3a087b506d6) (w 0x1e3e3a0880511f6 0x20143c782ad0e7d 0x1b4239fc7410f6a 0x1cfa195c2a10656)))))))) (q (q (q (q (q (q (q (w 0x1cfe3a0880505c6 0xeec40283130629 0xc4e3a0836b0e7e 0xd2c39f82fd0655) (w 0x1b2c3a087b506d6 0x114189c8050626 0xc4c05b87d88657 0x1b2c1ed86fe86d7)) (q (w 0x8c43bc46ff8fb2 0x1d060fe82868e7f 0x9d439f47798322 0x20c33d80650f1f) (w 0xdac070807f0c22 0x1ed618988090656 0xf2411882750fa1 0xd4425383c30956))) (q (q (w 0x1ed40e681d30da6 0x18443ec80830cf6 0xcac1b580e100fe 0x1cfa3dac3131012) (w 0x9ac13687bb839a 0x1a343cd880584ce 0x1fc33d86110f6a 0xdac07080650106)) (q (w 0xcac189819b1012 0xc04248833886d7 0x1f043b988290df6 0x66c074879b05c6) (w 0x9aa180c0b9060a 0x66c39f81cd0f36 0x384180861100ca 0xcac1b5868d0172)))) (q (q (q (w 0x88413543018626 0xc0449a879b036a 0xcac0cd80b901c2 0x9aa180c3130d1a) (w 0x19ec3cd86110f76 0x19406d808300fe 0x38239fc3130336 0x1cec39f8773816a)) (q (w 0xc4c346832b0602 0x1a343b983128603 0x36c3cd82668e7f 0x1a34195819b0e7e) (w 0xc06180826d0626 0x177a39fc77b051d 0x177e1e383c506d2 0x20ec4148773858a))) (q (q (w 0x1b2c18982e3016e 0x12443e4477b86d6 0x128c10081e68f37 0x2dc07047b58952) (w 0x20ec3a986d08f77 0xc4c0708821003e 0x201e365832b06d6 0x201a405c01d0369)) (q (w 0xacc02684910f92 0x7c00e883b0362 0x1dec39d836b1042 0x201e195831301c2) (w 0x1cae18d872b0721 0x1b4a439c47509b1 0x8540e681d30952 0x8c4147855f0eee))))) (q (q (q (q (w 0x20ec159838b081a 0x6d438181b70042 0x1fc30880650366 0x1cec18980830cf6) (w 0xdac18088070ef6 0x157c470432b8656 0x19411882170eee 0x20c33d807f0c22)) (q (w 0x201c3bd873b0626 0xc0619581170602 0xe4c1c782c7056d 0xdae1a884a88657) (w 0xd4425182010951 0x201e0bf87dc8ef7 0xd443bd81e70951 0x25860b888cc8ef7))) (q (q (w 0x89a4b2c0450e91 0x1f9c2a24969825e 0x25b61c583c68a8b 0xc64159802112a1) (w 0x8c439f496f8636 0x101427e821892e3 0x10ec0a6813089fb 0xccc2fa44338866)) (q (w 0x25d60de86d112e7 0x9524bbc3030905 0x25e60d285378a6e 0x1faa4bdc2b30875) (w 0x2e4346815d04e6 0xc623f5c3130132 0xa823b9c31d0ee6 0xacc219497d8562)))) (q (q (q (w 0x260619d849e92ff 0x42c0a481eb0449 0x11aa4c1c8dd0266 0x7c00e8485890a) (w 0x9e438d49859042 0x19ea38dc959079e 0x264369898309d6 0xc04335831301b6)) (q (w 0x46c3ee44eb8d1a 0x1654214811b8246 0x1444060806100be 0x11cc36a86110e42) (w 0xe842ab855908ea 0x256413c871b073e 0x13ac1a687c3071e 0xa8c1ad89850d9e))) (q (q (w 0x1b44410831d0ea6 0x18a434687250d9a 0x1b2432e866b0d7e 0x2a400f80b50d36) (w 0x36c05b86cb0132 0xc4a02fc3130602 0x1272030c05f01c2 0x14ec0d140c18b72)) (q (w 0x13ae0e9821286b7 0x106c20e88f10db1 0x1566180866a8a23 0xacc392872b10b9) (w 0xd9c1c2872c8b2b 0xa5420987dc870b 0x16e61598438852b 0x156408b81210d9a)))))) (q (q (q (q (q (w 0x1c6c0de89708e37 0x1564199848b0bea 0x1c6e133868c8917 0x4842a2826d04ea) (w 0xc6415980210d9a 0x1844270848b0636 0x1b44030806500fe 0x17c3a4867b0ab2)) (q (w 0xb241c8405f8626 0x3a4308406185a2 0x6f412085f50917 0x1f643dd83128a8b) (w 0xac437b472b80be 0xdd426382a1072a 0x8540e684a70956 0x19436586d50aa2))) (q (q (w 0x61c1e180830cf6 0x1cac06d805f0fb2 0x1d5c26847538626 0xac41508375094e) (w 0x1d4c1d486f7085a 0x16b42d4854f0b8a 0x1dec201840d08c6 0x61c1e180830d96)) (q (w 0x19ac0ae824b05a6 0xf1c17386cf0602 0x1f64189872b01b6 0x1ce412a45a980be) (w 0x8c410a85470ece 0x1f6415883db09c2 0x57403f861100ca 0x1b4c0e983010cd6)))) (q (q (q (w 0xc4c39580830cf6 0x17c36583a9071a 0x1b3409084fc8b5b 0xea41c682a30b5a) (w 0x19436583010cd6 0x20c33d86d303a6 0x10ca27ec3130e56 0x1b3437f85ad8562)) (q (w 0x1d9c2318255080a 0x8542a585470b56 0x10440e984fd0aa2 0x19ac0ae85a90da6) (w 0x20c33d80650602 0x1b3c16981870786 0x1cac06d83c705ce 0x13f602f87d90626))) (q (q (w 0x8427e88050d19 0x36c03287d9078e 0x1fc30880830cf6 0x13f602f83130e56) (w 0x1b322a3c1210b79 0x1b3c20885470866 0x7a40fe826702ee 0x194180866b039a)) (q (w 0xc4c041867b01b6 0x1b4c395838b0676 0x17c3ec84fd06a2 0x140e136850283d3) (w 0x12b42ad85c30989 0x85c08b8437087a 0x9b436a85510a06 0x1fbc36644378792))))) (q (q (q (q (w 0x19ac2a884370a06 0x114426844378602 0x10cc143810b0406 0xfac14c843709c2) (w 0x10441e280cb0976 0x9940bb802102d6 0x19418081e904d6 0xc4c041867b01b6)) (q (w 0xd2c395838b070e 0x1f6427e83510da6 0x74c3c741e980be 0xd4436981e90d1a) (w 0x19ec03287d909fa 0x1cac03f86110106 0x1b5202fc05f0626 0x12b4113838f099e))) (q (q (w 0x127c24d81170676 0x15543b685bb0352 0x37c01382550aae 0x19ac0ae831300be) (w 0x20fa0f4c2750602 0x37c18081e9039a 0x1b34202831300be 0x1fd40e9853683d3)) (q (w 0x57413a81e90cf6 0xc04335805f004e 0x25ac36a41e98d9a 0x6c1e283c90ab6) (w 0x1f6402f831301ba 0x1a3406e826704da 0x127c2db85cd03d2 0xc4c06f832b0676)))) (q (q (q (w 0x1b4c366840500be 0x1e6221bc05f0032 0x1a3421b8451839a 0x17c06e86d303d2) (w 0x37422841e98626 0x17a21bc05f0626 0x1fec26c44518032 0x12b424e85b70b9a)) (q (w 0x10dc20786d30676 0x1b3c228826704da 0x37c195835103d2 0xc4c02f80dd0fb2) (w 0xf14181846c886f 0x65c241446d85ba 0x138423684690977 0x114413384370daa))) (q (q (w 0x7a4367840f01ba 0xc4c06f832b06a2 0x1b3a21bc7d900be 0xd4420781e90ffa) (w 0x17c06f87d90656 0x14dc0d441e98626 0x4840e981e902ae 0x1a3413a89830cf6)) (q (w 0xc043358027086e 0xcac1a886d30d9a 0x1f6402f831301be 0x9b4471871a83d3) (w 0x6f400c80dd051a 0x19ac189803b0bea 0x7342ce44378602 0x226413586d50676))))))) (q (q (q (q (q (q (w 0x57421a868d088e 0x16dc0d381a5022e 0x6f421b855f0e22 0x207436984110bea) (w 0x9c01d801b0032 0x7a4180866b01ba 0x1b3c189805f0fb2 0x1e2425684d683d3)) (q (w 0x158436983c908e2 0x10dc40e83c508d6 0x138436a801b0032 0xc4c02f80dd03d2) (w 0xac41c841e98fb2 0x7a60f486d08603 0x7a221bc7511219 0x17e189805f008e))) (q (q (w 0xf120f4c2e30ee5 0x114644c835506d2 0x1b321aac36906a9 0x7a439d446d8242) (w 0x7a6365805f1012 0xc4c0f4876f0eb9 0x121418c41e980be 0x17c40486d11006)) (q (w 0x1fac2a287e8890b 0x1a3404c855902ba 0x1cec05686290172 0x1fa2267c31300be) (w 0x121418c815712ea 0x1a3426786cf1006 0x7a404c80dd0172 0x1cec2ac83130daa)))) (q (q (q (w 0x1b4402f880909c2 0x17c272884480bf 0x7a6202849a81bb 0xc4e23482fb08dd) (w 0x121601780370bcd 0x121431f802b0be1 0x133e29c81a8890b 0x1e12268c0370e2d)) (q (w 0x11b433d44fd8242 0x140e03c837e88db 0x207a29bc2810c51 0x26c319454585ba) (w 0x18a22a3c6950c9e 0x11ec23445518136 0x11a425d82668aab 0x1fcc26f44bb8626))) (q (q (w 0x14ca2acc2750aaf 0x6c20afc15f09ea 0x16f613385a9802e 0x4522e1c4e50c9d) (w 0x172c3a7466b8c92 0x232415a46ff894a 0x1c6e205843a8e23 0x98a395c40b0869)) (q (w 0x5240d7473b8406 0xda41a9474f829e 0x59440682668ea3 0x1cee0fd873a8ea7) (w 0x114a3abc0b50d19 0x139434a406180c2 0xaa23c2c68d0edf 0xf12154c4f90b32))))) (q (q (q (q (w 0x2d43a445998036 0x12762db849c8f1f 0x1eee041801901c1 0x1a02357c4ad0d5d) (w 0x5cc23747d9880a 0x1fae25588768fd3 0xfa614c829b07d1 0x16a23f7c085071d)) (q (w 0x1fce131826b0322 0x6ca19bc29d066d 0x53c0a4874f0032 0x7bc02a88ba8feb) (w 0xfbc16a85788ff7 0x1ff601381b08af3 0xf0a401c2d5076d 0xb1c38740b38166))) (q (q (w 0x4b40f3480585a2 0x22e420589629013 0x9b4066481f85ca 0x27c12a88458c3a) (w 0x18f4435825b0ece 0x55c0bb801d0026 0x190c35982e508de 0x7342e4834f06da)) (q (w 0x10d243bc40b0b96 0x5dc335844b1012 0x22e42378883031e 0x112c24948bb8816) (w 0x25c622a88da92b3 0x128c25c82e51175 0x207c15085cb10ee 0x102c32482b3055e)))) (q (q (q (w 0x207e0a98226855f 0xac444a82e706a5 0x21de20586490536 0x135c26c83cf1089) (w 0x12ac1bb85d50b9a 0x7c15a834d0946 0xb9c32183ef002a 0x11c443b82a10b92)) (q (w 0x192401084690626 0xdde157863f0816 0xd3425184b91175 0x135e205829d0b96) (w 0x784422c6ff0449 0x21de085845511b6 0x79c096881f0869 0x21dc25e866b094a))) (q (q (w 0xa8423c88950716 0x5d40bb82b509ae 0x22e40c782af0c92 0x135e205837708de) (w 0x68c24281b7009d 0x1394322481f8352 0x18e429c881e90ef 0x55c3ff81750026)) (q (w 0xb2c162837708de 0x45c15882af0d42 0xabe20584d71192 0x193a162c22703cd) (w 0xa82157c2af09c2 0x220a1bbc4790892 0x12dc1bb84550532 0x19ac0f084a50b96)))))) (q (q (q (q (q (w 0x5d40b788b90866 0x10ec0a686490042 0x135e157870f0816 0x33231cc53f09e1) (w 0x20e430e8015003e 0xd341a786430d66 0x7f40ff84a30c7a 0x17242e584b903c6)) (q (w 0x193c2aa83770cd6 0x1c3c21d814d0c92 0x11c423782d3055e 0x7f620584d708d2) (w 0xc62157c2e10631 0x211a021c3310086 0x1c8c2ee44d78462 0xe5c3044649880a))) (q (q (w 0xe5c303466b8d2e 0xb3c22a46a18d0e 0x1ace1cb8610859f 0x207e35a87238daa) (w 0x20e61c682c910f5 0x88a45dc019035d 0x1244b741eb83d6 0x22ee45d81b292df)) (q (w 0xcd619783350909 0x6c24c2c1fd0ca1 0x261e410801d0922 0x19d24c4c0450f7d) (w 0xe8c411498b806e 0x26361bc80dc9047 0x2242240c41f0901 0x1acc35a4891883a)))) (q (q (q (w 0x140e1fa85028d67 0x22b21f6c3ed1249 0xfdc45248ad87e2 0x1cf61f8873c914b) (w 0x240a1a0c3f50681 0x41414a490387ea 0xdde20f8376852b 0xdf244ac7bd1129)) (q (w 0x4040af437d87de 0x16fe14c85be82bf 0x164a08dc0ff0235 0x141401c459387de) (w 0x12f4252403989de 0xad438744bd8b96 0x249620284268a0b 0x1cba4c7c2b70721))) (q (q (w 0x742d449918042 0x10d446484549327 0x265e250840e932b 0x120a4ccc133044d) (w 0x4524cdc4690626 0x1c4421d499d8dce 0x267e172872e8e23 0x268635f83ed0d69)) (q (w 0xb5423149a38da6 0xc264588308934b 0x1bfa458c0810449 0xcfc24c49a783ca) (w 0x1b9c25686e29353 0x26b620d81149357 0x1bca4d7c1df0229 0x5fc47249b1895a))))) (q (q (q (q (w 0x2396256868682ff 0x19da4d9c01f04cd 0xd4425146a18d42 0x26de410826a936b) (w 0x6c24dcc2e71131 0xb1c41349bb8392 0x1eb2163c38f0726 0x64c2344827802e)) (q (w 0x4bc11141939336 0x640108318937b 0x173e2e7855a937f 0x17341da87eb09b5) (w 0x1fae38985d50b1a 0x7f632881fd0c99 0x194639d874f1359 0x17a445c88b10c1))) (q (q (w 0x15ec18649c189ca 0x8440e49c38e26 0xff402f49c5803a 0xa262b28288938f) (w 0x159635481210ce9 0x1cf44e4c09b0c4d 0xb5435f49cb81aa 0x2944e449cd8d4a)) (q (w 0x1e4035860c9393 0x19c40ae86828c1b 0x27c052861c939f 0x274e04e862293a3) (w 0x1834303806d0ced 0x1836365811480db 0x137a33bc6d90229 0x484376435b86b6)))) (q (q (q (w 0xb1c1e146d98d0e 0x1bda4eac351030e 0x20e2168c2c905a2 0x172437b842d05c6) (w 0x207416882a1120e 0xb461a883c3030e 0x68a216c079042d 0x265c1354839900e)) (q (w 0x226405d817708de 0x109c25587da920f 0x13ec2cf84c50e96 0x132c43047db8b8a) (w 0x8c414544cb934e 0x11a42438192932f 0x121e01b86a48327 0x110a4d3c03701ad))) (q (q (w 0x16144d149d78586 0x6f401585669347 0x15262a4874c93b3 0x129a423c233108d) (w 0x43c41949db83ca 0xede3b283b69067 0x16f22f0c27b0bc1 0x11a44cd8193032e)) (q (w 0xb9c237476582e6 0x68e0b181a293bb 0x79425e81770b15 0x4bc45d458b90c2) (w 0x2786476894493bf 0xaa625684b50551 0x22ea25ac1710fe5 0x15bc097899502a2))))))))) (q (q (q (q (q (q (q (q (w 0x278e013831a8fe7 0x13624f2c03f1211 0xf43df47cf8f9e 0x27a62d5845e93cf) (w 0x5d44f5c0490361 0x241e173890693db 0x1ad24f7c03f133d 0xc624f8c6bb09ca)) (q (w 0x11da4f9c03f05c6 0xb7423544778a42 0x172c1a9452188f2 0xc8c2df49f58952) (w 0x27de03a84e88b7f 0x11124fcc1d30aa5 0x27ee213842b0582 0x13c44fec0a109d1))) (q (q (w 0x27de03889f693ff 0x101a2abc15d0aad 0xc427a45238a46 0x280e03686409403) (w 0x1dca502c40b0e21 0x281e23787ff003a 0x96412a80591209 0x22160a9888484ab)) (q (w 0x101443585a708c5 0x27ee2d289fa920b 0x28041ef4a0989f2 0x283611986209417) (w 0x23422d9c5b303b9 0x62c14348d182e2 0x29a507c26504d6 0x6a2053c4ef0a1a)))) (q (q (q (w 0x16ca286c0d70e6e 0x137a2d9c10300b2 0x12440745d38ba6 0x284e00980cc9423) (w 0x11aa50ac02b0b1d 0xa04312447d88fa 0x286611684f0942f 0x11f250dc033014d)) (q (w 0x6f450a447d82da 0x287601585e4942b 0x287e06580c704c9 0x28862ea855f0f99) (w 0x181a4c5c98b0c75 0x29a49cc7e71272 0x1bc3014a238cb6 0x1552512c37900da))) (q (q (w 0x1ef43714a2782da 0x6f401785348dc7 0x17fc11985ea9453 0xa3414581bd1457) (w 0x28be119887c945b 0x1b12518c2810c65 0x194a519c633013a 0x154a517c63b145e)) (q (w 0x4b40f54a35839a 0x13fc0cf873c83d7 0x9d438988ab0ba2 0x10542614a37814a) (w 0x8ac1134a398832 0x9440d24a3b822e 0x69c51d828e84a3 0x28f6518828a9477))))) (q (q (q (q (w 0x662100c2010229 0x294338419984da 0x1ee283807a947f 0x141e12181e11161) (w 0x29064a28527024d 0x10aa521c0650ad5 0xa942154a458806 0x28365068634948f)) (q (w 0x292633a82330d61 0x198436e869d0e39 0x292e0c481148e3b 0x1bc2526c1211249) (w 0x2652527c69702ba 0x26c3e541318262 0x294634b86350ca6 0x294e34a815d0ddd))) (q (q (w 0x1baa52ac6df0229 0x63c45c4a57854a 0xac2f64a59927a 0x29763ff899e94b7) (w 0xe422c5c40b0b15 0xbf41f04a5f923a 0x17cc05285ec94c3 0x298e06b80d30056)) (q (w 0xf02528ca510de1 0x20bc3794a658162 0xacc2888a5e94cf 0xb3c47e88d494bf) (w 0x1444478891d0e4e 0x297a167c4230566 0x42c0f548d58846 0x23f653386f483d7)))) (q (q (q (w 0x11ba48ec2b30721 0xacc3964a5f82ee 0x188c04e868a94cf 0x1bbc4d881e894d3) (w 0x102431341e98de6 0x54421a462790b6 0x1d540d24a6b825a 0xb8c02383188eab)) (q (w 0x29be023890894db 0x2752538c0470b29 0x29ce1a880b70f7a 0x2892168c41d05a1) (w 0x77c4454a258416 0x5fe080817e9117 0xaa22d8c4170b61 0x105c23b42a9820a))) (q (q (w 0x288e34c8a2288ef 0x270a268c3f709a1 0x1244c349c387de 0x200e1f78802930f) (w 0x1522154c4190551 0x6c228454984ea 0xcde14d833694eb 0x7a637a81e90dd5)) (q (w 0x173a0c7c18f0229 0x29de36a86d30f86 0x26524cdc1971335 0x44894a79825e) (w 0x29ee1cb86189227 0xb3a53ec049133d 0xb3e478897b029a 0x29fe13c809b04ad)))))) (q (q (q (q (q (w 0x2252540c53b0e85 0x2a0e1a888570b92 0x22ea3a2c7450c99 0x2dc1e24a858252) (w 0x12f2544c2e3150f 0x794432840d1116 0x7942e388409517 0x210613a88968b8f)) (q (w 0x129a44bc6950c32 0x2c447b4a8d86ea 0x2a3e01d80e091ef 0x18624eec17513b9) (w 0x7fc0664a9181de 0x2a56170872e9527 0x263a54bc07d01f9 0xcac1ab829b06ce))) (q (q (w 0x40c082849e86af 0x26ee01e89ba9533 0x6c254dc1c50229 0x1d0a0c9c7ff0326) (w 0x12242354a9d837a 0x5d417289ed1286 0x27b60e38a848913 0x178a0c9c1750325)) (q (w 0x6ba30bc617153a 0x114254ec1c70252 0xc5254fc8eb0042 0x5f43a34aa18fe2) (w 0x7c00b872e9547 0x5c00e892c954b 0x200c31f492d803e 0x10144d24aa78c9a)))) (q (q (q (w 0x2aa62e483e0934b 0x23aa555c3330635 0x27ca3ddca9f0f76 0x207439748eb8666) (w 0x1ae24f9c2e30092 0xfca35cc64d07ea 0x1dca54fc05f09ca 0x27043274aad85c2)) (q (w 0x25e2557c9f107ea 0x193a4bcc15d04ea 0x20c2558c9f107ea 0x1ab2559c05f0dbe) (w 0x17a1fbc64f07ee 0xfc436243ff87fe 0xfbc35643f18c9e 0x1d6c49d43ef8d8a))) (q (q (w 0x18f430e815d04e6 0x3d44f8881107ea 0x88c0e6805f01e2 0x12f23adc08711b2) (w 0x4cc110810b09c6 0x17c04380950eb6 0x2a944f940958cce 0x103435c80950267)) (q (w 0x1d6e1718814812b 0x25402f8815816e 0x204c4bc863c812b 0x1cbc1fa8027007e) (w 0x734171866713e2 0x1ae409985c7107e 0x2dc4374133812a 0x25604a81330d73))))) (q (q (q (q (w 0xfca099c17104d5 0x152431e4095812a 0x27c4115881107ea 0x11c1e4866710fe) (w 0x11ac23884830212 0x641e383c50942 0x2a944328a5d13de 0x16fc1708a950092)) (q (w 0x2561f9805f012a 0xfd602f84e31505 0xf4c15082ad07ed 0x20c37b82e7077e) (w 0x10344128831071e 0xd443de805f07ea 0xd3440b4095812a 0xfc21fac3230eea))) (q (q (w 0x20843a44549812a 0x152404a80dd008e 0x16fe200805e8a93 0x25604a83ef0a92) (w 0xefa228c0bb08a1 0x4440e5430f861e 0x250c02185a90eea 0x743c98983101e)) (q (w 0xf141a580bb002e 0x2ac404a805f0ec6 0x25b418a404385c6 0x2ac402f83fb1042) (w 0xa82088c04305c6 0xf4c088881b0dbe 0x2ac402f804307aa 0x1fe41e2404387ee)))) (q (q (q (w 0x10e02183f08223 0xefe05b859901c1 0x2a2402143fb8106 0x26622a4c3f3138e) (w 0x1eec3a081091066 0x39c4b28983107e 0x152404180b701d6 0x138c021809500be)) (q (w 0x166606e854980be 0x7c4c184011051 0x20c02387490f1e 0x10c04a805f0b32) (w 0x10e4e0854907de 0x2aba04ac2e311f5 0xfcc06e89c71512 0x10a06ec05f09ca))) (q (q (w 0xfdc021c0dd11ea 0xfcc1fd80dc87e7 0x1e6206ec05f07fa 0xfce3c781e5016a) (w 0x270402180dd07dd 0x22140f540438b7e 0x170419d849c81bb 0xe5441884c7104a)) (q (w 0xcec2ce41eb80be 0x1942af838f0b6e 0x9d40f589170516 0x7ae11984ad03a6) (w 0xfde02f84e507ed 0x1cfa1fdc2d71061 0xfda24ec2330242 0x1b7c3ba4095812a))))))) (q (q (q (q (q (q (w 0xcbc559830f0696 0x17c1fb80950646 0xc8e1718450861f 0x17c04a832f1561) (w 0xfc204ac30f07ee 0x280a04ac0951382 0xff404a430f944a 0x20d42b8409580be)) (q (w 0x1c221f8c5c9112a 0x25407389b11462 0x3ac49c43f780be 0x254021805f08a3) (w 0x73409986948a93 0x19b43a584eb016e 0x11642218a29027e 0x15f42d18345080a))) (q (q (w 0x1f3c17985250a5e 0x17f44d8855b098a 0x1ab434e86dd0dde 0xec41bc80950de6) (w 0x1ddc2db87890b8a 0xa042af85610ac6 0x73c3a5413f90b2 0xe641cd813e868b)) (q (w 0x17c04a80ed07ee 0x17c04a80eb0c32 0xe6606d83c2827f 0x18cc09f835107ce) (w 0x17c272893501ce 0xffc2a480950086 0xa044d587d0827f 0x108431689b50737)))) (q (q (q (w 0xf4c1eb82a10836 0x17c09f83c907aa 0x139437a413f8a92 0x4fc22cc05f07ef) (w 0x15143e983c2827f 0x1bcc0f586950172 0x7ae04a805f0dbe 0xe6604a8399071d)) (q (w 0x139402181eb1269 0xe641a8813f00be 0xe6c31641eb87fe 0x22dc43d439b8542) (w 0xf5c1cd83510f7a 0x7ac1e483d507a6 0xffc2a4813f00be 0x13941f7413f88b2))) (q (q (w 0x2a7c09f81eb80be 0x1d2c09086ea827f 0x3ac49c88588737 0xf5604a804300be) (w 0x1f421f7c39b0d09 0x19b21ffc9b11462 0x12940e6839b12de 0x1f442af84ab0eee)) (q (w 0x28c436283d5079e 0x1f9c07384e50c66 0x10c04a893501d6 0x1bd402f88f5081a) (w 0xe6e09f805f09ca 0x18cc36283cf07fd 0xe6c37a805f09ca 0x139407380eb0fce))))) (q (q (q (q (w 0x17c0218095126a 0xe6c53780948737 0x20dc544439b827e 0x17c1cd809507ab) (w 0x17c27286df027e 0x26341ea805e8737 0x25409f839b13e2 0x4fe02f84e50dbe)) (q (w 0x263409f890d13e1 0x1b6439f41eb83d6 0xe6e02186870cde 0xe6c336849d0dd5) (w 0x1cfc08b88c9036a 0x37c1e28021109a 0x24e4076806501b6 0x25449a84e501d6))) (q (q (w 0x104402f83fd0086 0xe641a88095077e 0x10e02f83a307fa 0x10c06dc0b71189) (w 0x4fc0f5809507fa 0x7aa021ca9f00be 0x254021805f102a 0x2561f7866c8087)) (q (w 0x10a09fc97d0ded 0x10e2df805f09c6 0x28ba02fc17112a1 0x20c4c741eb8086) (w 0xcde19b8a608733 0x10c04f8279076d 0x28d43f5439b85aa 0xede04f83a38086)))) (q (q (q (w 0xe8a1cdc15d0735 0x10c45543bf84ea 0xa6414d83e087ab 0xffe27286a487df) (w 0x10c49c878111c1 0xf9406380e312ca 0x17d222cc4e109ca 0x21b41ea81bd01ca)) (q (w 0x116627283e508b2 0x133a24ec0a50745 0x2aa2267c0430242 0x13ae44d840b0606) (w 0x127613a849d0c89 0x1afc27284590792 0xfa41cc445989ca 0x22bc44b439981ce))) (q (q (w 0x164c19d864f0dea 0x15a405286ad0dde 0x10c12584df077e 0xefe22c86c50792) (w 0xc221dbc279076d 0x60c2d882ef05e2 0xe6434282330e9a 0x11c4259864f1136)) (q (w 0x137426d82bb014a 0x18cc13a83dd0746 0x1ab422b86df0d3a 0x15a41e483b7077e) (w 0x21ac3c487a709be 0x10c22c87130af6 0x294073865285df 0xbbc31a82750746)))))) (q (q (q (q (q (w 0x225a177c3c9076e 0x294125864f01c6 0x10c26f85690746 0xbbc1f286f504ea) (w 0x12f2177c4590792 0x85a089c1130836 0x1b1211ac235023a 0x1b42177c2ef08b2)) (q (w 0xbbc22c830989c6 0x246a1ccc3f905df 0x1afc1e4849d06de 0xe6417783ef07ca) (w 0xbbc1cc896a85df 0xe6602185d485df 0x236a1d1c5930d9d 0x43620d810d083a))) (q (q (w 0xede021877d01a5 0x1e0a1dfc40b0b59 0x79444043dd8086 0x10c43e43e990c2) (w 0xf961fe83e487f3 0x10762fc81210bd5 0x1f9c00c8a4301c1 0x99c1328935039a)) (q (w 0x10c34683f309c2 0xdbc27083ae88b3 0x38c22c449d87de 0x139406380cb05de) (w 0x2344346445987ca 0xf9427280cb05de 0x13761b48a8c8967 0x10c43681b70ba5)))) (q (q (q (w 0x12044ac81148a5f 0x794086852f02d6 0x99c132815703c6 0xbbc19b84850d1a) (w 0xf9427280c70196 0xe8a19bc45910da 0x1fbc1d1c6a50676 0x3bc346826503ca)) (q (w 0x32c17783c9066e 0x11641f284e5018e 0xcde27286bf0966 0x17d2240c0430a71) (w 0x55c0d2852f837a 0x21b4346848104ce 0x3bc259886d090a 0x32c1778337093a))) (q (q (w 0x11641f284e5018e 0x1cd400e88e8818f 0x32e06588d0866f 0x139420683a31129) (w 0x31c20685c90792 0x61431c43a389c2 0x176426d81dd0882 0x12f425581ed098a)) (q (w 0x85c0e68055094a 0x1e242e084fb0e96 0x17542ed82330242 0x19a41f4867910d6) (w 0x12541e486c70196 0x1a2c32d86c10b92 0xe8c27080430d86 0xf9417780c7081a))))) (q (q (q (q (w 0x31c1fe84e6818f 0x269a063c0c70612 0x1a14327861900d6 0x139434640cb8086) (w 0xbbc34a82ef030b 0xda41b7887a83bb 0x6dc13685bc8747 0xbe43d043e98516)) (q (w 0xe8c1f044418606 0xff41f784eb0882 0xfc2220c1dd018e 0x436205810d077e) (w 0x13f40358a911021 0x8cc0908037042e 0x10c37586850c9e 0x10c2ed84fb0d5a))) (q (q (w 0x8cc3ed43bf8dea 0x21b407383be87e3 0x31c22084e5021a 0x2bc545410d87ca) (w 0x31c1f2810d0b16 0x264400410d83ba 0x21ec19d84a1076a 0x10c43587a70792)) (q (w 0x124c0db8846877f 0x10c11984c9087a 0xefc1ca867b0daa 0xbf418182f908ce) (w 0x7741f283a307c2 0x31c08684eb07de 0xf92086c10d09ce 0x77408681e5143e)))) (q (q (q (w 0x1a520eec4e3021b 0x43608682ef09c2 0xefe37581210d09 0xbe423581770219) (w 0xfbc1d183e10606 0x43606381dd09d6 0xc0c17c817708d5 0xfbc27583a307c2)) (q (w 0xbbc34580c707fa 0x10c2ed40c7821a 0x10c3be89a6821b 0xbbe021884683bb) (w 0x213a17cc3e9051d 0x1abc35843e18086 0x8ac0e6851a87cb 0xfa609789690452))) (q (q (w 0x35a069c04301a5 0x10c06a40d78086 0x36602180d881ab 0xeca1dac0430769) (w 0x10c1c043b38086 0xe0e02183828703 0xee21bfc04306fd 0x10c18543b98086)) (q (w 0xc36021830c8617 0x1c5a1f7c0430b1d 0x10c3af43fd8086 0x116602185668883) (w 0x20ba240c0430f65 0x10c42d449d8086 0x1326021856a8967 0x1c7a275c0430b11)))))))) (q (q (q (q (q (q (q (w 0x10c26f451b8086 0x14e6021886a89bf 0x17722a2c0430e25 0x10c12d45498086) (w 0x158e021871484b7 0x156224bc043092d 0x10c32445598086 0x15ae02188e68acf)) (q (w 0x176226bc04309ad 0x10c4e5457d8086 0x162e02185ce8b13 0x155a2a9c0430aa5) (w 0x10c48245578086 0xd6e021835a8b1f 0x174227ec04309f9 0x10c50a45998086))) (q (q (w 0x16b602189d88b47 0x24da2d8c04310c5 0x10c51b45b78086 0x173e02189f88b7f) (w 0x23f22e8c0430ea9 0x10c53b45d38086 0x1436021850c8bab 0x298a2ecc0430c4d)) (q (w 0x10c51045db8086 0x189e02188688bbb 0x1512021c043134d 0x16141c0462d8b1a) (w 0x1b4187863a8c73 0xc3e3bf838280db 0x274a324c955035d 0x35a333c0d30812)))) (q (q (q (w 0x26cc2374669805a 0xb5c3b5466d82e6 0x24ec37e80d48cdf 0xfc18d46af8136) (w 0x1c2604d80d48d87 0x1c4e1af805b0ad9 0x14c005813d100d 0x35c06a81a7034a)) (q (w 0xa340fa851d0a76 0x34a09ec569051e 0x146033808f00a2 0x19e2b4853b1475) (w 0x3640fac51d09bd 0x1c5e2b484de8e2b 0x18a38fc10b08a9 0x3341b981ff012e))) (q (q (w 0x2bc13382650026 0x25e0db83dc80c7 0x10b20ffc15d04b5 0xe0212dc51709f6) (w 0x1d4c08a43738b02 0x10ea2c0c171101e 0x1de40d8443b825e 0x1d3619f83e08e7f)) (q (w 0x17fa3aac33f0771 0x1bc23afc61b01ea 0x143c1dc4763880a 0x1dfe07a85fc8efb) (w 0x5a608a81691241 0x18623c0c0191321 0x98c34a478381d6 0x26fc02480228f1f))))) (q (q (q (q (w 0x233a3c9c2e31042 0xac06a47998732 0x1ece01383fc8f43 0x158a3dec76904b1) (w 0xac43647cf8132 0x1a342c886288fa7 0x1764333868a8fb7 0x199e2dd810c8bb3)) (q (w 0x15123f5c17305f1 0x3c431247ef8b0a 0x20063f783828c4b 0x158a403c54f09bd) (w 0x13fc06a481580f2 0x206e01b88178a8a 0x34a060c0c10a71 0x16ac2a448258dfa))) (q (q (w 0x20be11885dc9053 0xc6418d82d712b9 0x1542794833864e 0x211e0f884f2906b) (w 0xf7211bc2370a35 0x6ac18d484f837a 0x216e13683f88357 0x1f72431c71710b1)) (q (w 0x35412c800502b6 0x1d9c2a284ff0ac6 0x9c40b42598a72 0x21ae139859890d3) (w 0x12b4275487b813e 0xa9431c854489d7 0x6040fb87dc8c73 0x14404781430006)))) (q (q (q (w 0xe06b8091051e 0x15aa028c4ad0af9 0x80c112408f880a 0x4a436f89af14aa) (w 0x89411588628123 0x244142863304ba 0x73418481e88287 0x15a4145822b044a)) (q (w 0x9b408684df0b76 0x50c421840f08d2 0x4bc04881970316 0x1aea0a1c92f0123) (w 0x1d341f082a311fe 0x18cc37783cf0ace 0x2ec05786c50cda 0x50c04c86eb022e))) (q (q (w 0x1cd4097840f0de6 0x1e520cbc1650122 0x4a436f8197135e 0x89c048c1430122) (w 0x1d3c0c88a548287 0x2440cbc203035e 0x24ba0a1c14302e2 0x5c40a181b5002e)) (q (w 0xc14540918122 0x50e05a81328007 0xff401381710359 0x24410f80650c9e) (w 0x5c13541ad829e 0x8740a181ac83ef 0x1cea0d6ca550122 0x98a0d6c1ad02e2)))))) (q (q (q (q (q (w 0x8740d68165032e 0x14a20b2c091043e 0x8840a141978442 0x5c402281b50122) (w 0x24bc13683ee8287 0x6bc0cb8027036e 0x2440328223036a 0x50c327817102ca)) (q (w 0x8840b881f682cb 0x65e3df81650122 0x9ac14680991049 0x1941368197036e) (w 0x244110864f02e2 0x5c4131814302ca 0x2460b280910442 0x1a5a0a1c82908c5))) (q (q (w 0x29434a41658466 0xbcc23b41978d8a 0x7de43c84de835b 0x29fa10ec4ad0935) (w 0x71c4ab421f8ed2 0x97616683388447 0x1cf2166c71711c1 0x60c0d6433983ea)) (q (w 0xfbe1708a0687c3 0x5cc0d881470e61 0x15f601b830c8a53 0x892336c02b0881) (w 0xf1a398c24303be 0x154a39dc3c50fca 0x6ba3a6c225039a 0x1d3e0ef8a9d1536)))) (q (q (q (w 0x1d3a3cac7b90d99 0xa042d147b982e2 0xc223dfc62f0bf2 0x204c1ee47e589c2) (w 0x20a6518828c904b 0x1ab243cc2df08d5 0x15f243ec64f09a2 0xf723d4c0430f52)) (q (w 0x21f443648819022 0x1c94172841090fb 0x158c322488592f6 0x226e14085e4912f) (w 0x1d32455c1b70f31 0xe6c314474d80ca 0x1a3435f86cf0d4a 0x34c327439b8f86))) (q (q (w 0x5243ea8114915f 0x233e0978710918b 0x29f4468c1750f59 0x2a92473c04b0106) (w 0x208247dc01d0f5a 0x452026c993009a 0xbdc18d48fd950a 0x87c25942f7863a)) (q (w 0x1d363a68562843f 0x124a217c42f1121 0x71423d87c50622 0x184306821b101a) (w 0x12f4122883f081a 0x79428388b10102 0x2a943c0884280c3 0x18630884e100c2))))) (q (q (q (q (w 0x21b210dc9bf136d 0x12442fa87c10b46 0xcdc136821b0666 0x794032807d0c8a) (w 0x2d401586448623 0x25d413585f50512 0x86c0b5826d0666 0x45411581e5066e)) (q (w 0x1cc44368117025a 0xc443c38229044a 0x794089861100c2 0x216c19b406189c2) (w 0x18427086d50482 0x1ab4030c4e507fe 0xcdc115885a8227 0x25d4436416b91b2))) (q (q (w 0x6dc42689930662 0x157c00b801d051a 0xa2428988ae8513 0x2d404c833704da) (w 0x86e03281e50436 0x1cbc206838b05e9 0x108408a4289863a 0x4b421884a51116)) (q (w 0x64010831d0512 0x86c42188650316 0x5ae19b81e502d6 0x62c46289ad0f21) (w 0x80c0a481e51086 0x26b425a883c8317 0x5c18e84cb0862 0x524101818b003e)))) (q (q (q (w 0xcdc0b58229044a 0x186030811303ca 0x894114818b11d1 0x97c2d4411383ca) (w 0x5ae20f818e8293 0x5820c5c29b0745 0x5c47d41618202 0x80e05a87ba831f)) (q (w 0x160210dc2930e25 0x2ec53a425f816a 0x97e022825e8513 0xac0de870101a9) (w 0x4ce05d81328527 0xc6217ac2330c75 0x21ca188c6fb1246 0x27c314427784ee))) (q (q (w 0xb26164842e8747 0xfe220fc0e50bf1 0x1ffc294442f8462 0xed428780d48923) (w 0x1a8c0528688876b 0x1ef42c444b58c7e 0x29a406a450f9392 0x7bc2d945818b12)) (q (w 0x168e10c82170b13 0x19c2306c2f50ca5 0x8cc37a416582ca 0xbbc37a47018d0a) (w 0x20442e847138d0a 0x8cc47045d1890a 0x19123c0c6c70e63 0x135c3054487890e))))))) (q (q (q (q (q (q (w 0xdc35647918cea 0x188a3dec64f0f77 0x2a6a3e0c2750502 0x1240da41c7838e) (w 0x20f601f80f8901b 0xd561e28355078d 0x203609781751019 0x5ae233816b08dd)) (q (w 0x26fa426c2e311ed 0x295c356485b865e 0x21ce17388c290cb 0x1ca2448c0270619) (w 0x5f40b048af85ce 0x180c120865282c3 0x1fc428f882a9163 0xaa422f451f855a))) (q (q (w 0xf4617983d088bf 0x22841b487750a79 0x18b440143698566 0xc2e16a830a9187) (w 0x1a2c04e89d10c45 0x6f42db48c59392 0x23ee0ae859891ef 0x4f247fca3f0cf1)) (q (w 0x198436e869d1022 0x2436380828a920b 0x1cd248bc8c50ac5 0x31a0c6c195031a) (w 0x9043004195903a 0xbac178845c8c03 0xd341d0838e85d7 0x246e3f3828a85e3)))) (q (q (q (w 0x21ba3ecc7d90d05 0x169422248219042 0x248e2bd830c9243 0x15b249bc53302c5) (w 0xaf41a1833d054e 0x164c202830d05d6 0x16ac3b082d50616 0x201415042bd8a92)) (q (w 0x7340ff42eb86e2 0xac09e430b8132 0xa043174371837a 0x1b844d486b68adb) (w 0x18be20c84130d82 0x1ade2fe802b0c9d 0x1e62370c9a30a89 0xdc426f48059026))) (q (q (w 0x238437e840886e3 0x213e13a884e9277 0xa3c14581b70331 0x250e0f289f48333) (w 0x2232359c6b31145 0x12402f488d85ca 0xbf4181849280bf 0x228e03c88008927)) (q (w 0x5c405a894d04bd 0x18cc272862892ab 0x1236246843492b3 0x54e21a81531329) (w 0x962234c99b08d1 0x154106867d0ce6 0x158c0e081ef0202 0xf541fc85990aa6))))) (q (q (q (q (w 0x5c44a5425984ea 0x6aa339c92f04be 0xacc478897b091e 0xbde17b82a08357) (w 0x252e20d804714cd 0x243e0f3890f1525 0xbde159851105ed 0x27d2288c8a1069a)) (q (w 0x102c3fc495d83c2 0x9be13789fe92db 0x25be0dd823d0f31 0xee2369c4e50da5) (w 0x1634051856300ae 0x21441a449798a8a 0x1da63b487088693 0xc72428c1fb0f0d))) (q (q (w 0xd94237497d8042 0x1b4c37943659076 0xfe412784c888df 0x7840e3424f8ac6) (w 0x2382369c9bd13be 0xa6c28f46f38ad2 0x20ee0e689bc8a3f 0x4fa4c6c4e50c31)) (q (w 0x31e1b480c707a6 0x11ba1b4c71b08dd 0x1bc342436b86d6 0x26c52d471b8c32) (w 0xff450e856307fa 0x2646035898c931f 0xeda100c4210401 0xcbc18c4421813a)))) (q (q (q (w 0x12a6254846e9333 0x11ba25ec4bd08dd 0x7c4a744a5894a 0x9f4279499b8566) (w 0x8bc116833f00ba 0x157c10c8383051a 0x145c28984fb0b06 0xa8c03c855d076e)) (q (w 0x6d418e8687022e 0x63c35e86c70c6a 0x2ec0578049003e 0x1b9405a899b0ca6) (w 0x6dc12580990cc6 0x1fa4378427d8b52 0xa8c237840f0ace 0x6d44a78061022e))) (q (q (w 0xc14024801f00be 0x27aa13ec27d0dda 0x2534133899d0322 0x1bd20c8c27d1422) (w 0x9f609786e70f72 0x99c1368097035d 0xfe40df8a18876f 0x1b9434f89f707ba)) (q (w 0x19a20dfc1390cc6 0x73435881bf0a9a 0x194c133826d04d6 0x1a1c373894d04be) (w 0x51c4f385ff022e 0x6441db8843026a 0x1bc42bc86c6826b 0xaf40e387fc837f)))))) (q (q (q (q (q (w 0x1b9434f84d30dea 0x16ec24d86e70cc6 0xb5422e81cd021a 0xaf62a485ab080a) (w 0x1ffc24881690ec9 0x1ac437382bd0de2 0x253420786c70322 0x5a609a86ed08de)) (q (w 0x3402b81450fb9 0x159c492817b07ba 0x45c08a86530b62 0x1ee44f6825f0bfe) (w 0x126c25886f51376 0x4342cf85bb093e 0x5a44ee86f1080a 0x2534133896104da))) (q (q (w 0x198c372869f039a 0x64437686b10dce 0x9ac09a840f08de 0x14a43a9899c826b) (w 0x1f120b4c173129a 0x2534133899d0036 0x25820b4c16902e6 0x4ac0a8872b04fa)) (q (w 0x4d4135816912ae 0x26440b415182e6 0x194c04c886882d3 0x22620a8c151016a) (w 0x25820c8c3510036 0x1b5420884e50fe6 0x151427f88a50132 0x194c35881510322)))) (q (q (q (w 0x64601e85ff008a 0x2640c881710269 0x194c2a284ff114a 0x11401e85ff0d62) (w 0x1a1a12fc2890323 0x16c403280790226 0x64435e825f02d2 0x194c013803d0bfe)) (q (w 0x26420b4c6b1008a 0xd8c047419181e2 0xcf421d85930dda 0x1a1c089846f0822) (w 0x26427485250322 0x2294151800d0c6a 0x19436a830d12b6 0xc8418f876109fe))) (q (q (w 0x15242a285b112f2 0x198c372869f037e 0x9c37886c705aa 0x54435880450ca6) (w 0xf42ff408f82d2 0xf7201ec049011e 0x1a22047c6950e72 0x54640d86a30b7e)) (q (w 0x5a6052827504ad 0x64645b84b910a9 0x6fe17183db14c9 0x11ba12fc7a508dd) (w 0x784237427d86a2 0x78e0f1846e83c3 0x11ba15ec4b708dd 0x129c237430d8946))))) (q (q (q (q (w 0xc86205846e863f 0x11ba1a8c4950821 0xd3423743638942 0xd3e1a7846e869b) (w 0x11ba1acc49506b1 0x207423741e583ca 0x102e24a840e876f 0x11ba207c84908dd)) (q (w 0x22dc2374411912a 0x124624a88b288bb 0x11ba250c8b508dd 0x172423744a38e1e) (w 0x12de2e5846e894f 0x11ba25cc8b908dd 0x125446b44d38dee 0x145e477846e89e7))) (q (q (w 0x11ba292c71908dd 0x1dec23745799252 0x16c624a89828b27 0x11ba2e4c49511b9) (w 0x12544b045cb9106 0x1a8e37f846e8d3f 0x11ba282c50508dd 0x218423746e7936a)) (q (w 0x1bfe39a846e8def 0x11ba387c8d908dd 0x1ed4237471993b6 0x1dee4e2846e8e6b) (w 0x11ba3d2c88b08dd 0xb4423743e787ce 0x1ed64ea846e85a3 0x11ba265c4cb08dd)))) (q (q (q (w 0x27d423747b99112 0x1fa649e846e8fbb 0x11ba3fec84508dd 0x296423745078a0e) (w 0x174e24a85d2903b 0x1752167c495059d 0x12540f445d5892a 0x2116539846e83d3)) (q (w 0x11ba144c4950511 0x12541ab43f587ea 0x80e24a820286af 0x11ba06ec49501b9) (w 0x125419143f387e6 0x1ca6394846e8647 0x11ba19bc33708dd 0xfc4237413f827e))) (q (q (w 0xf9624a83e487e3 0x11ba421c84308dd 0x23a4237472b8e56 0x186030846e9093) (w 0x2332089c11308dd 0x125448c4855892a 0x21a624a888490c3 0x11ba1aac49506a9)) (q (w 0x6542374883915e 0x21ce439846e832b 0x11ba2e3c5c708dd 0x2574237418d831a) (w 0xbae175846e910b 0x18ba444c96d08dd 0x1444237462f892a 0xbc6178846e8a23)))))))))) (q (q (q (q (q (q (w 0x1b82445c94308dd 0x12541b246e1892a 0x1256369846e86cb 0x11ba369ca0508dd) (w 0x31c23744dd89ba 0x6460c8846e818f 0x230a237c7390d29 0x1b8c3394739879e)) (q (w 0x2d44b2869f04fa 0x1d4c4d681928dc7 0x5c44a680450a52 0x72c0d582e8912b) (w 0x2544407841b053e 0x225437189551312 0x8c14280e512ca 0x11405a82670192))) (q (q (w 0x9ac022873f02e2 0x32605a817104ce 0x72e022817512a1 0x2632054c0a90f39) (w 0x13843c5429f81d6 0x106e403821685d3 0x6dc4c9879d00ca 0x22ea371c1170f32)) (q (w 0x1e62371c6e31156 0x259434248959272 0x22be1188618914b 0x1e7403f8799114a) (w 0x18240e981f6914b 0x23a0fbc06500fe 0x264c17481b70192 0x7dc07080a9053e)))) (q (q (q (w 0x1b8c21a8231022e 0x7de064820b008a 0x6d40db801d1149 0x201c10c81171176) (w 0x1140fb81d3088e 0x19411889390c12 0x1b8c064808300fe 0xa7e00e8a1283ef)) (q (w 0xba62a4840513d1 0x7fa06cc54d01b1 0xf4426c443583a6 0xfb21e8c4ad0ab6) (w 0x73418f43ed8fde 0x153649c85dc888f 0xa2a2adc76511b5 0x59c4f546e38466))) (q (q (w 0x201e0dd8a0882cf 0x1c2a1d1c3a30d7d 0x27440d470b8466 0x19ec2718410914b) (w 0x26e4206827d081e 0x9f40c383a9027e 0x164a09fc67f0b26 0x4fc20848b38176)) (q (w 0x4fe459827d094e 0x164c09f80bb0785 0x22a4394413f84fa 0x12ac22348a984fa) (w 0x19fc411867a888f 0x20dc33d48b39152 0x14543c4893e916b 0x188423584b308e2))))) (q (q (q (q (w 0x21cc3bd86710c76 0xf241de89b9016e 0x22cc1f380651152 0xb9c1db43bd84fa) (w 0xac445a43bd877a 0x22cc269813f081a 0x4fe1de88a90cfe 0x184433d882f0be9)) (q (w 0x11c60328066877b 0x2562269c33f0181 0x139436f467f81ce 0x1d36115874c8dbf) (w 0x1b2a059c3d70165 0xcbc32746cb8dbe 0x1841918358865f 0x1fbc1bf4359860a))) (q (q (w 0xa8c19787aa8dbf 0x190408685830706 0xcbe32280650676 0xcbc04085c301f5) (w 0x160c19986c28b07 0xcbe327832f0716 0x1b2c28f832d1541 0x147e19386c2865b)) (q (w 0x160e01f8327062d 0xff2320c7b30639 0x9c19786c380ca 0x20be01583fc8fdf) (w 0x1df23f7c7ef0639 0x17b42ed877d814a 0x8e414748a98be6 0xc42af87df033e)))) (q (q (q (w 0xe644b789790286 0x17ec030840507fa 0xb8c17285f31152 0x17dc2f785e30bf2) (w 0xcec41782d3060a 0x21a442985108473 0x6f433645118846 0x178c13588a88bc7)) (q (w 0x7c28881170442 0xcec11c82e30042 0x2043f7831b05a6 0x8e6032832f070e) (w 0x17b42f1c77d0811 0x17cc1ee826d04c2 0x3ec1b687748cdb 0xecc46283c9019a))) (q (q (w 0x18b4365833b0772 0x8f4014826e86db 0x147414780d701a6 0x1a2c13884df0ad2) (w 0x1a6432d86c10c1e 0xf74136826106da 0x884336831b002a 0x7c0d881b7036a)) (q (w 0x8e443682e30042 0xcbc3f782d30102 0x1fbc00d80650676 0xcc419986d08053) (w 0xa6014803f0636 0x1a3211cc9e307f9 0x245a11ec6bf0bc6 0xcec032823d01e2)))))) (q (q (q (w 0xa41ac832f010e 0x7d42ed426185a6 0x3bc4a7826f90da 0x1941ac8261122e) (w 0xa61978029010e 0x1fba130c6cb0b05 0x2002014c02905c6 0x27c415182718676)) (q (w 0xa4197c38b00ca 0x7d435b80d68053 0x22a1b6c86d0c9e 0x24ac252408b8052) (w 0x191417286408b07 0x178e045838b00ca 0x2a84130894f06d9 0x22c1a5838b00ca))) (w 0x1b6c2e30d96 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134342),(1,435608955238972847604703857335122933260310),(20,950373333110866071),(28,193138595101796551330933891078),(30,1116995523670302840),(33,1288072927291629590),(38,113811198795921),(40,66528171884636),(47,1035941726299537583),(48,102816619053134),(49,990911227651121309),(51,15975704609030874193934),(54,963870386419859479),(61,118477903405421912725274630),(69,963886332626845847),(71,131953878859824),(72,131953946189999),(74,93700606493217123155779634),(75,1450044),(83,222849156487367541195838472198),(84,96217939026070),(89,1013430326775996573),(96,63779392602162),(97,8356652368420498398775396960296989),(99,571997215223593968314986627186),(100,118210050777247),(101,86447051359343370377486383),(105,157232243359766),(106,157232243359758),(107,157232243326990),(108,16624574865262352122691598),(109,129207382007967),(110,8523413677836462268531),(123,8265109719557682200727),(131,14905419600110310195234),(134,420),(136,1058470172011749578),(137,842273745968218226),(141,255045873673483133110347685906),(147,10847144912192706764806),(152,74962256293718160368320680),(153,120409074057391),(154,74961887160650264221007992),(158,1072086299601816100144589037582),(159,986406528108871734),(161,58830449360938),(164,851283145722814619),(168,8043708259918338580506),(169,9150666051479267647654),(175,19949416053143706691321862),(176,32040223802816536785543208),(177,1342130966965354539),(178,1116994974383554617),(179,113811266068653),(180,1414180314733232159),(181,1058470170803470504),(191,30225396254380090710122536),(194,16174759994),(195,120410617782426),(197,1035949424760234190),(198,842273747243212914),(199,963884131993116827),(200,74962071826278524663537778),(201,15772434607),(202,8154429267762761384050),(203,1080983769818849307),(204,11806979151805337927736),(209,747805852612901954708832616486),(213,72846304045475188767637681),(214,32947139713105627036581922),(223,8412701701392563765405),(225,247603725700719154157431570448),(227,1085492866602901679),(229,1058472368484507807),(236,11289668611578937106450),(237,11289920813158069854226),(238,23878351220449002249248790),(240,100617462112370),(241,102816485367922),(242,102816619585650),(244,111834788980406327463272498),(245,1116992773749702686),(250,287),(251,571996610391542082602972110903),(254,1040418382992457758),(255,481917599077490714),(256,134702188298408),(257,8080520683831348682867),(269,247616118444883924500303011846),(270,1666398390298886194),(271,265739867886166038),(273,1085494515534741673),(282,11437526317883373985814),(283,544999332492271641),(284,936862535234347030),(286,67707889516549986782011414),(295,265743168031678486),(296,91276150149420264703877134),(297,7505387856700126030729720984199195),(298,52174511276858908223245567086349860904),(300,6715096760428079038481),(301,10588822942266880737311),(302,8855446081008154804368),(303,1062978720179241074),(304,954876934013632657),(311,8043618181335230963734),(312,116004315774998),(315,1711431637256331309),(318,120410953375858),(324,986405978688839795),(328,12027664488512367419398),(329,270241818246070289),(330,3652689537967054798854),(331,14794739153262386675778),(335,990895283591422100),(340,4464639043075850993704),(341,12027736546106405347334),(343,1058466322915647630),(350,136905640812658),(354,6863017556719449718934),(355,8412710711340798935190),(356,131957033328807),(358,483384),(359,74962256293718162583183475),(360,1049459124130234482),(372,517973337956999210),(373,8671010171516301705330),(374,1630361895557636173),(375,8120623152),(376,968391028141899890),(378,819742001720664094),(379,69823399137573463825432678),(380,1441254696841199672),(384,1040450275608436886),(388,2040048),(389,806229552631603247),(390,134155586912370),(391,1292580927314640918),(392,8744783628215493673102),(393,129207784546474),(399,134154512908402),(400,129208120270962),(401,986405980031377523),(403,1026937277300465809),(405,1035946125889749142),(406,1085485721925050566),(407,14161600663),(410,8892344068353730928655),(411,103366643867762),(412,50031738740750),(416,12618090908207934595091),(418,11437526324480443850790),(419,12470512451469814947858),(420,282277532887434871271873200134),(422,118211795902578),(423,120410819158130),(424,15705333875),(426,986405979695562867),(427,8486484176836486152307),(428,963886332627083447),(429,26391433527334),(433,124808731189362),(434,581894387828566615445524963443),(436,1058472919313989746),(437,1017933926738837618),(438,986404330763698327),(440,3689646078158121984017),(441,1860035030454681622),(443,8892398125847945208020),(446,4243215057748501389391),(447,1540279456911474710),(448,1540279456911376406),(449,1540278906820018198),(450,8412692696942356586638),(460,413),(461,70730425570698809547391023),(465,1008926173767884827),(468,1121521666105204940),(469,1026940026482163865),(473,1558296054712647754),(474,3394610782210705539086),(475,986406529451376754),(476,1558295504352788506),(478,1008906382290845743),(479,1080990366620311591),(488,63140784256101981316972237160154890268),(490,483376),(493,1026942225773822109),(494,491568),(495,14905419600110645796898),(496,32947139713105627372126242),(498,1117005965138223182),(499,986407080079573106),(500,69822218379288214724108314),(502,517963990832963606),(503,1058471271926030543),(504,127243907139973097386860582),(505,968376736504078450),(506,68917073721255864999002226),(507,16644841592),(508,491576),(509,68917073739274662092333259),(510,2080555022),(511,16174923854),(515,194620672491619),(516,1288079525166702614),(517,15436898419),(518,15705358563),(519,1017933926604423282),(520,1117016966630621298),(525,30790016876566),(526,8486322008206566809616),(527,1035915336006549520),(528,27505128679287941501263894),(534,11437373169657520111647),(535,4026982425),(537,1040455772025569454),(538,4243233054552609906714),(539,118211393167510),(541,1040455772025577647),(544,1771099121151404851214),(545,1621353597059530792),(546,1621361843598065704),(547,115456573587507),(552,1117016414861123641),(553,1117020816129196200),(554,1117024664621220008),(556,252227969492369422),(558,74962071826278524797993074),(559,7342531893376476957884493351698472),(564,1080993118353334442),(566,1035951071811723303),(567,131953878859837),(568,15975704552955713871886),(571,32947139636544433371283490),(574,1058458625931436205),(575,8892375592454766067885),(576,393245),(577,131957301805228),(578,927828394320977935),(579,1008919576832237583),(580,132506923425967),(581,123155973808152),(582,1085494518957351078),(584,8043753311868605218931),(585,1085495068377850032),(586,72846304054465343981478002),(587,114860719424482289627127837),(590,66528171720760),(592,8892389116448459006066),(593,1058473471284658290),(594,134155586650226),(595,124259646742642),(596,124258908258418),(601,1288061931101593622),(602,8043708259925788049435),(603,124259109585010),(604,1062978720179503218),(605,8855495625550381531290),(606,1117016964482875506),(612,30790016974870),(613,1017916332539568242),(615,463901001343385614),(616,43433863667734),(617,522480784801194034),(619,3691380761),(622,121510330515570),(623,432),(628,1751936541212688390),(629,4464630029828141572125),(630,1769950939722170374),(631,1787965338231652358),(632,14315123789751604543522),(633,990912328907784307),(634,1823994135250616326),(635,1842008533760098310),(636,15089887040847405711394),(637,3449143),(638,463901001410535438),(639,3514655),(640,3547451),(641,12617969311018801094687),(642,71032952232058840738758770),(643,968374537346556018),(645,3514649),(646,1734183115005848895502),(647,65892212823396703455666190),(648,69823436044573510108233870),(649,3383583),(651,69520134538887693346340978),(653,66528238829624),(654,3547423),(655,1026937277166174353),(656,1085496717511073962),(657,213862125977699),(658,614090803705735665615608791154),(659,3186983),(660,1058448728514699406),(661,3186987),(663,123154966388783),(666,270242369075757070),(667,15033663549),(668,416),(669,3547439),(670,1040449725382910150),(671,3186995),(674,428),(675,1080966175754780699),(676,424),(678,1116992773346942993),(679,3547447),(680,1008892082397634587),(681,32989308665882),(682,1085496717980573866),(683,481918149437308975),(684,3959832618),(685,594282251809214597388112937128),(686,1288077325875011610),(689,2080587798),(690,8486430115490425069607),(691,517972787932479526),(692,3547457),(693,63779392733266),(694,126454307012669),(695,1044962122311065775),(696,1080993118353596618),(697,102266997989527),(698,15052993570294320398402),(700,8080646800015688802418),(701,3514703),(702,12322780866295170981919),(704,10552519497145680912398),(705,614090803779500115116485394546),(706,3514711),(708,34456821090474779031592966),(709,66528171753532),(710,3514715),(711,517972787932512298),(712,175925820325917),(713,8338914727845095194738),(714,8523422700980246069390),(716,32989308600346),(717,109411771653782901061181479),(718,1666398390298755122),(719,3449191),(720,11585073225236054728730),(721,6287829247410390991799128628051974),(723,3416427),(724,96768768688283),(725,3481963),(726,252227419736555537),(727,1085494518957662409),(728,8486340044054076768371),(729,34456821090472030252523526),(730,11437373169657520209951),(731,3959816221),(732,1044962121573064870),(733,3449203),(734,846779546095444138),(735,50031738871839),(737,15100788766),(738,3449209),(739,8486344547653704138866),(740,837770147146154099),(741,8855495628300301713522),(743,517946946456313882),(744,594273484366512356833978736666),(745,1117024656701456440),(746,9150593986733705945148),(747,121508719919276),(748,10552519497145680912406),(749,86446239720610822038478870),(750,3758481425),(751,8412701700842472407194),(752,1842027227269890082),(753,8670978636972389810327),(768,702645112874147868),(774,1116992773749678110),(779,747786511497275891038583717902),(786,1013423176124317724),(787,50031738740758),(791,1666451723256750181),(796,463919145969901590),(804,8597218666330316988586),(808,8375664084311025746090),(818,6715398548333900587023),(819,371),(820,1288072926217814033),(821,9150422813659485626426),(823,8523382168583667310797),(825,1026923531123024026),(827,1035926881885814886),(831,15100796956),(847,842273197621723251),(848,9150548930945954291766),(849,1117016964818419826),(855,265738768374538254),(857,67707741789496453070553113),(859,1080950781651574799),(860,120410416078998),(865,10133692430),(869,229),(873,8671010163818981802098),(876,9150620988537844391975),(879,48384350765078),(880,8265123247396108304406),(881,175929981108279),(883,1099002568590942322),(889,29058621496),(891,1099002566443196530),(892,125359158403281),(893,113813011112078),(894,2629919),(895,846779546565165170),(896,136355549462585),(897,129204361674911),(898,1058459725644046478),(899,102816283074587),(900,1288061931101593614),(901,544999333566054455),(902,1008908577219534875),(903,842274297670320242),(904,1040455773099507878),(905,136355549462576),(906,17044175241230),(907,321),(908,1098993770350174322),(909,1080963976328306711),(910,72538648572195291275821096),(911,1117024664621220021),(912,3481959),(913,1117015863091470423),(914,1040449725315760270),(915,74962256293719262832951494),(916,990912328974811250),(917,1058473471284396146),(918,8412692695292820635790),(919,1035945575932575886),(920,175929981100087),(921,11142297321521979711530),(922,1017928976990388338),(923,2482463),(924,481935193209544730),(925,8265127745504016564378),(926,1288079525166702606),(927,6973675500414187045006),(928,103915862720668),(929,11142315338119512449038),(930,747786512751789650465547075598),(931,282280554095039643588122443794),(932,968374535870169230),(933,1396182408629731366),(934,6751778579394756599834),(935,596756014607177867081553363110),(936,121510666354899),(937,842269349196808334),(938,12765664862997775466522),(939,123155973890106),(940,2629947),(941,123709756661914),(942,123155973791822),(943,1117016410699268112),(944,3481935),(945,9150638968851158327395),(946,1080993118353318063),(947,3416379),(948,1418666320295337998),(949,1040449725382910154),(950,3481903),(951,15101018170),(952,1693419988130242616),(953,8412701699742960402574),(954,1026944424327389391),(955,3383607),(956,103915862761628),(957,120410953048178),(959,131956496080912),(960,11807033219734508625975),(961,131956496130072),(962,1523770),(963,1040432131183337622),(964,3416445),(965,136354475720761),(966,932341891634380959),(967,1080967276608700474),(968,927841588997636144),(969,986402681496395916),(970,1053968771675218019),(971,12617998514),(972,458800),(973,1008923428546551952),(974,96217939001494),(975,102816082550934),(976,1288055334031802385),(977,932341340804694166),(978,8338770595064497520754),(979,3416411),(980,2914918868504595914774),(981,13960339654),(982,1040432130981970062),(983,1040443126635159694),(984,7896143326083057901743),(985,9596821526),(986,8412701704137785655410),(987,8633787858466026315806),(988,1121520564311597170),(989,1080977163420950543),(990,1080977170870165519),(991,69518990660566599514447894),(992,12483526717),(993,123159933321309),(994,129206173802669),(995,131957301846188),(996,1080987070167130256),(997,11585037195888474431514),(998,175925618925585),(999,10402127894),(1000,63777848918072),(1001,95659592130575),(1002,102816753819802),(1003,1008927826794610877),(1004,8634112154473641828406),(1005,1441275038544396344),(1006,1017933376915914866),(1007,2170465435547780508135207559380998),(1008,1116979576859156510),(1009,11142315338119445266446),(1010,249),(1011,136349642858551),(1012,1058472919582457970),(1013,1441281085925613624),(1014,990912328639144095),(1016,1085492868750647503),(1017,9150666051479267631279),(1018,12416573609),(1019,13208332681418425950255),(1020,15772434587),(1021,1378133375638200343),(1022,9150602974692983881842),(1023,15772434575),(1024,47834259308566),(1025,12765628834750780792858),(1026,131953073455160),(1027,487304289940056460222226387314046782455842),(1028,8523233530552564129959),(1029,96218408771726),(1030,1058472919918108847),(1031,96218677321870),(1032,131951059410991),(1033,131953073455153),(1034,47832447049754),(1035,2080587790),(1036,972895730905194646),(1037,43433863667738),(1038,1058472919582482546),(1039,1117015867252736089),(1040,114363102126230),(1041,8412728729038447386839),(1042,131953073455164),(1043,1040432130981970075),(1044,175937967849520),(1045,1085485721589465289),(1046,118211594494102),(1048,1026944424662982860),(1049,69823878784447326914224270),(1050,2312442300355490579888528234397719),(1051,1026944424931451080),(1052,3367548648892260790728930442054176270729756678),(1053,1040432681274695731),(1054,1008920126588944527),(1055,1035928531555958934),(1056,175929981100057),(1057,842273747041992818),(1058,986406526565662834),(1059,2312442301262406305528384630046738),(1060,846779546565034098),(1061,6715263390866586460175),(1062,1026941125456887965),(1063,3959808017),(1064,8523229028602338467990),(1066,842273197286178931),(1067,14765744338),(1068,21475295261),(1069,132506252337323),(1070,1040449725517127830),(1071,936862535235395729),(1072,119861331779699),(1073,458781),(1074,1080990368231252039),(1075,1085494518957400233),(1077,32438411829274),(1078,1425454),(1079,113810125045910),(1080,1013427576117649559),(1081,1058466323385000050),(1082,1080987617305239601),(1083,16174530590),(1084,129758144340138),(1085,50031738830877),(1086,1080977171944816662),(1087,8486331036855090659496),(1088,131951059501103),(1089,1058466873409724530),(1090,8338910223695510675570),(1091,1121523315976364201),(1092,129208119681138),(1093,8338910223695779127410),(1094,129758144364751),(1095,129207784571087),(1096,1504280895925338182),(1097,208923651702844),(1098,136351656902704),(1099,123155905724438),(1100,120410617757883),(1101,85771571142672),(1102,15839617250),(1103,8670983144970466771151),(1104,1040450275608510671),(1105,391858252256043039),(1106,409870999954382877),(1107,1080993118353457354),(1109,1450040),(1110,1558295504352436253),(1111,131951596347447),(1112,1116979579207491614),(1117,11812593830),(1118,1085496717980950733),(1119,129207382007965),(1120,13318999609771288756258),(1122,8043618172539943247899),(1123,129207382007995),(1124,127008761258150),(1125,136355885252797),(1127,8523413693231168676015),(1128,1058472918307430542),(1129,129205234262173),(1130,74962256293718162583183510),(1133,8560329705972183711912),(1135,1085496717980852429),(1136,21475319864),(1137,21475319856),(1138,1116992770998689846),(1139,8670902060383414247575),(1141,132505849684113),(1142,21475827765),(1144,1044962122311327951),(1145,1058466323519676623),(1146,127008023118031),(1147,32438747373585),(1148,1666395090622799925),(1149,481918149437284378),(1150,8412539555311223431340),(1151,8043618185727237677083),(1152,13208413748962376736809),(1153,1288077325875011598),(1154,15975961310911032188942),(1155,129208053096635),(1156,129206576603278),(1157,10551947485560669921311),(1158,1441288236308021308),(1159,66497783087353573571510412),(1160,828762948696793241),(1161,163425616602537183590800834566),(1162,1630397080533745738),(1163,8043618172539943247894),(1165,1441288230401441847),(1166,1040450275608486038),(1167,1414162721406165018),(1168,1837534625711849512),(1169,1932087675817869326),(1170,13208386729564038815782),(1171,544998782736498744),(1174,132506923163803),(1175,103366643802266),(1176,12214796342),(1177,15100985398),(1178,1490998),(1179,1819512527466627115),(1180,136351656902713),(1181,409860005442084886),(1184,819742553087066140),(1186,14315123789751940145186),(1187,122407096840658888262115334),(1188,986403780672577695),(1189,69823841881953629843873951),(1190,102816485294234),(1191,113813011087535),(1192,1035927981598785678),(1193,282280555164959807612756787240),(1196,1277980),(1199,8412701705241055846598),(1201,1067482319471370445),(1203,121509928083611),(1204,1040432681274695830),(1205,2040032),(1207,3154452505),(1208,614090803558139179633424580776),(1209,1085490669526048784),(1210,1008921229388029999),(1211,131957301944492),(1212,50032745373715),(1213,1040455773166624934),(1214,113812742430862),(1215,8523413693780991590574),(1216,1666447868322136114),(1218,1058472916629209118),(1219,132505044115611),(1221,7600878300365559554063),(1222,15100739608),(1223,6862891436129814568982),(1224,1013393482733314071),(1225,11812593819),(1226,9150666051479267508390),(1227,175925887426585),(1228,1085491219147604110),(1230,1116991675178483832),(1231,1058472370632253582),(1232,103371422700298190545682454),(1234,109412029908202684592807978),(1238,124806650757288),(1244,129207314825403),(1245,132502896590993),(1246,1040432681274720431),(1247,13960339627),(1249,409871001766641678),(1254,1008926177123721291),(1255,8633913996085943459883),(1259,1621353597059670056),(1262,129207784661167),(1263,127005875372207),(1264,117277610963816737841471522),(1266,129206576603281),(1269,113811266068650),(1270,132503433502889),(1272,1753174),(1275,14351864157160289329175),(1277,123323642009937538569273382),(1278,117570471193471488694116358),(1280,122406174417886809864421391),(1284,59485386955573298366970991795922845730),(1285,2028404384168196360188290884845583),(1286,1116992773615460380),(1287,842272098311438490),(1291,113260167282749),(1293,14955417426364607916704153666395979791),(1297,65889777844154731103141894),(1299,1085496717980688557),(1300,355817359065563153),(1301,1116992772810154000),(1302,11807033199946923212847),(1305,1080983767805583387),(1308,206716307021912),(1310,175937967849528),(1312,16949685320931284633034605010952142854),(1314,1612413468081176614),(1315,13208332681419566997542),(1316,1117005969499996217),(1317,1026919682966642856),(1318,108203104088588605979025455),(1319,9150639005135377129515),(1320,777501306705948902544131424303),(1321,1080992565912002603),(1327,129207784521915),(1328,1008927827197329617),(1333,1040455771018895529),(1334,120410483581087),(1336,8523422700980246143126),(1340,74962256293718160435437736),(1341,1080947481573531735),(1344,15975362285431414972430),(1347,120960977551519),(1351,87421510402193),(1355,8264965591175332552848),(1356,203417369329699),(1360,8892357580805170086086),(1361,2312442299146564760276648040136722),(1362,126458200187035),(1363,856725236946700783730016108570),(1365,1085481322938507406),(1366,8670996655768945770638)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27aa316c97d0369 0x25fc0d5804912fa 0x25f44a841ab86a2 0x6ae0d581370092) (w 0x245c34f897f026d 0xfc18e801f01de 0x2143d581ab0f92 0xd44322802900ca)) (q (w 0xe1c1c584910bc6 0x18b209bc36d0116 0x3bc2ec41ab8092 0x21b42a284ff0bb6) (w 0x191403280850356 0x22c09b836d0716 0x8442a41378052 0x9c18e85630132))) (q (q (w 0xa4032813707fa 0x4de322808b0716 0xc42f7841d0b45 0x17c43686650056) (w 0x4ac3e941ab8496 0xa0c14281150bea 0x1c942888015019a 0x153c01381ab0a7a)) (q (w 0x2bc26f856307fa 0xe1c03280ef0d96 0x214045838b0c8a 0x6aa00ac1370052) (w 0x137c2b183fd0a9e 0x3e4365851e819b 0xe2c09b834d002a 0x9b441240158116)))) (q (q (q (w 0x21404980148257 0x4ac13340158052 0xc5c02f80210127 0xcb453080af11ea) (w 0x4ae07787b3069a 0xbf413088f50199 0x5409583e305b6 0xd34322836d00ca)) (q (w 0x214045838b026e 0x19411c40158052 0x253c169823c8053 0xa4193826f0676) (w 0x19141b68065002a 0x22c1c58137069a 0x10043d540158d96 0x5600a808b0716))) (q (q (w 0x11c18d838b10e1 0x2092014c401002a 0x39c14d87c10f62 0x29b41ac835301da) (w 0x54014808309ca 0x5404189f08053 0xa620080288117 0xa8c40040cd8da2)) (q (w 0x90437985868257 0x138439186d506fe 0x33430883590d1a 0x19403e80830116) (w 0x22e01480150676 0x1d42066c3790111 0x22c06641378776 0x12bc0e0817e819b))))) (q (q (q (q (w 0x22541fc84c9049a 0x1e542ee81430ad6 0x1b3c30882310d92 0x10ca0a1c6d50cf6) (w 0x17d4270814303ee 0xc6c1a6833306a2 0x1d7417286d1065a 0x19ec06689f10716)) (q (w 0x5419d8065060a 0x22e169808b0052 0x21b2066c4e11271 0x2fc1dc414392a2) (w 0x6f42c683dd0766 0x1afc2fa86290a8a 0x1eac3cd878c817f 0x200405f82a310da))) (q (q (w 0x19407480e30676 0xd4c4f882d30052 0x54045807f0042 0x37c18e402985c6) (w 0x5600a8029065e 0x1b2c1c483a10e59 0x22e36582a08053 0x1dd205fc6cb0755)) (q (w 0x1b2c41840df8d96 0x6ae365872682ff 0x11720e0c6cb0e59 0x1b2c08a41f78d96) (w 0x8e636583a8822b 0xf6a11ec6cb0df1 0x1b2c292426f8d96 0xa86365895e8507)))) (q (q (q (w 0x177a16dc6cb0b29 0x1b2c3b943178d96 0xd663658384865f 0xb1a1b6c6cb0fe1) (w 0x1b2c3da42c78d96 0xe163658a7086ff 0xfd21c3c6cb1541 0x1b2c1fd43898d96)) (q (w 0xeae36588368753 0xc9a1d9c6cb1495 0x1b2c1f743278d96 0xf6e36588fc8777) (w 0xc421f1c6cb0e9d 0x1b2c42643118d96 0x71e36581c687df 0x2ab21fac6cb1065))) (q (q (w 0x1b2c17543fb8d96 0x1176365867285d7 0x642063c6cb018d 0x1b2c24a41918d96) (w 0x6fe36581be8923 0xd2224ac6cb1045 0x18e4400835d00b6 0xff42b18033054a)) (q (w 0xd7610787988693 0x12be45080151239 0x12ba288c4e50d35 0x23cc1c3451f8472) (w 0x22c1ba88828a4b 0xc8425088bd0dce 0x12bc15985248943 0x144434e452585c2)))))) (q (q (q (q (q (w 0x14f619083ba8a23 0x2112088c2e70221 0x8f43b545958106 0x218442e423d895e) (w 0xe740e045a3895e 0x10ca0e0c2b3095e 0x7da1cec3210326 0x155427182830536)) (q (w 0xc8418684a90402 0x8061b484a3029a 0x45427185550505 0xc8414d834d110a) (w 0x8041b484a3029a 0x8842c14283873a 0x22c1bb8391089a 0xbac100828306a6))) (q (q (w 0xda4190825f0626 0x172a100c39d0946 0x12dc1bb84550532 0x12e40b581e10f72) (w 0x53419082010042 0x5361ce83690946 0xac41a984e303ed 0x53419083130116)) (q (w 0x115417285048403 0x1394141c4830212 0xc4c3f4825f069a 0x138c19082010536) (w 0x8842ad8734861b 0x4241c7899508aa 0x97c27284830506 0xa6c18982eb0fd2)))) (q (q (q (w 0x138c1908201096e 0x8425c4201861a 0x13942e5425f8402 0x97c232829d0507) (w 0x78446d430d8402 0x5aa1a9c3210216 0xc8439583531012 0x54c08582c486a7)) (q (w 0xc841a982c908aa 0x1ff4085897082a7 0x64c0bb8153097a 0x138c0fb82b50716) (w 0x534190808b08f2 0xc34100825f08ca 0x119414c8282829b 0x22a0a9c20104be))) (q (q (w 0x54c0a6832112c6 0x1bfa0a6c30d04be 0x1bf414540c5818a 0xf0a100c0d302a7) (w 0x22a0c5c34b0316 0x253408a425f8696 0x5ce0b985290ea6 0xb1a141c2e1076d)) (q (w 0x1624216425f84be 0x14742a7855d0432 0x113c39542c58a22 0x22c17583008593) (w 0x1bd4398869485c3 0x1c7c1a943018d0a 0x42c098430d83ce 0xbec0ba830d097a))))) (q (q (q (q (w 0xd3417082990626 0xe3a098c3210e6a 0xb8617582e1069a 0x11e417d8a5f0261) (w 0x1742098c2e10642 0x55402782fb832e 0x12f408a835314d6 0x261443683210ffe)) (q (w 0x6a439b858082ab 0x82414f86ad006e 0x265425281171196 0x26140aa810b03c2) (w 0x21b423c81310e92 0x223c3ff8013032a 0x5bc0bb84b905fe 0xa7400e802102ea))) (q (q (w 0xc84170831302ae 0x221c3dc81148263 0xbec4c241558642 0x51c0a580e1009e) (w 0x1ffc3fc81150592 0xed434541478642 0x1f0446287bd0a1e 0x38448789850f86)) (q (w 0xcec0a382bd094a 0x11e417f81550e6a 0xb6c0ca846710da 0xb7c0ba816f02ee) (w 0x55c3fc87ff0026 0x53419082e10626 0xb84189877b0262 0x157c48640138642)))) (q (q (q (w 0x19f409e41318732 0xdc0d380ff06ba 0x15243b684df09a2 0xd427441478a22) (w 0x14444fb40358a22 0x55c126878e8297 0x251401a81a902ab 0xbbc0e6805503e2)) (q (w 0x1bd438082170426 0x1b743308685077e 0x1db408684fb0d5a 0xd6098826d0a92) (w 0x5560e6826d02a9 0x554267800509d1 0x1c0410b80550dd6 0x2540f88945077e))) (q (q (w 0x1b74098810d09f6 0x1bd4342819b05de 0xb6a04ac5110cc2 0x240c03289f1007e) (w 0x151427f868507fa 0x27dc0f884f082ab 0x5540d082170426 0x13ec0dc88110376)) (q (w 0x1b74086813105de 0x1c0437a86850cc2 0xb6a098c511012a 0x5be4f8815580ca) (w 0x1e6401881a10589 0x65603c83fd09be 0x7e60f881f909a5 0x130a104c0f30bf9))))))) (q (q (q (q (q (q (w 0x93621f8425057e 0x197a14ec0ed1025 0xa7e07f8105148e 0x1f6a15ec74d07f1) (w 0xc9c4f242c98482 0xfc0bf825c85bf 0x5fe18e8315071a 0x97625783ad059d)) (q (w 0x1fa4190801f0975 0x11bc1fc42e182ee 0x13fc0cf870885f7 0x193c2a2808f0b32) (w 0x23e23786330d2a 0x50412a430d8132 0x15a4280828d0516 0x1e24449831e84ab))) (q (q (w 0x12cc10f8515039a 0x110a13cc27900f2 0x1ac32743138b4a 0xd4e3f5886c862b) (w 0x1db43f18a0b06b5 0x13421adc5110a92 0x1014377436980ca 0xe7640884d686ef)) (q (w 0x1c521dac2750579 0x1f7a21fc64f0f7a 0x144406144438a22 0x113628884ee8187) (w 0x13d2000c5110001 0x144427b444f8a22 0xa5e288829688ab 0x13a2232c5110ae9)))) (q (q (q (w 0x144427644678a22 0x129628889468907 0x46a0afc51102bd 0x144441c411b8a22) (w 0x12e62888a008967 0x29a25dc51113f9 0x14442d940a78a22 0x13a62888a1a89a7)) (q (w 0xa09ec5110279 0x144401c40038a22 0xdc628883708073 0xf42276c5111225) (w 0x14441a443d18a22 0x117605a845c8693 0x1a1443683bf0835 0x7c40c081c28837))) (q (q (w 0x193c33489970f32 0x106c090811d0192 0x198436e8217042a 0x151427f86ad0dd6) (w 0x137c2a783990abe 0x28f20e1c6850462 0x21b42ee85fd01ca 0x70c035864f0192)) (q (w 0xe642af86850462 0x31606288428387 0xcdc286828702ae 0x45c085810900ca) (w 0x8ac38785170b8e 0x54a277c09110da 0x19419b804304da 0x1ef4277883f02a7))))) (q (q (q (q (w 0x70c04881e510da 0x352277c64f0d5a 0x44c2af80990a26 0x8920a9c1530516) (w 0x9b40a9822b06d2 0xfcc3de83370c9e 0x1ab404881e510da 0xda605d837e82a7)) (q (w 0x24ba27ac0650ac5 0x6c43681330e7e 0xa8c35687a90ef6 0x12541d5838d0af2) (w 0x2cc1e383c305a6 0x1943e7827d0da2 0xb8c06381c28167 0x25240c38619092a))) (q (q (w 0x20c05a807f0fda 0x1b4413e80b30c9e 0x1ac34240b386d2 0x15a41368003066e) (w 0x137c1fc850b09fe 0x31e33086dd0a8a 0x1e6432780c90539 0x1bd41208395018e)) (q (w 0x31e1d38619074a 0x4ce0e183f309dd 0x201420d80ed0629 0x184342805f0462) (w 0xbe2099c133060a 0x32a0e1c1710e2e 0x15141ce84ff01da 0x21b4065c6190d0a)))) (q (q (q (w 0x1ab434282310386 0x186409984af02a6 0x70c43a4133818e 0x1bd4342870105de) (w 0x8a421884bc82a7 0x138c0a981e50a0e 0x54e09980c70722 0xe6432780c30c65)) (q (w 0x138c37a80eb01e2 0x1b740a982b70576 0xe4405986c50cc2 0x252061c133018e) (w 0x18402f886d09c6 0x31c0618305095e 0x17c43640958da2 0xc14030805e8187))) (q (q (w 0x12a41518a4480bf 0x8641d681cd071a 0x1c0427d859f0c32 0x106c1df810d0462) (w 0x194375805f10da 0x1843428095002a 0x4c4327405f860a 0x18404a83ad00fe)) (q (w 0x31e02f84af060a 0x16e411b84cd0de9 0x85c18f81170956 0x43426484fb039a) (w 0x186411884af072a 0x54032886d018e 0xc140308685012a 0x12401440c780be)))))) (q (q (q (q (q (w 0x12bc06380c9010a 0x254182806100be 0x146c22384c880bf 0x34c38383f8818f) (w 0x151426484ff039a 0x1a1404a80650e02 0x4ce18480c90c9e 0xcec0f984d30771)) (q (w 0x31e26480c70a36 0x7cc2d289d70989 0x54e02c84d308aa 0x54c21f807f0195) (w 0x53437782d5018e 0x1bd4362824b0cc2 0x17142a2858d0992 0x46408f841b0846))) (q (q (w 0x2cc08684fb042e 0x254032805f0d5a 0x4cc43686850e02 0x21f2059c3090da2) (w 0x17c05980910106 0x231202fc09500ca 0x80c19b4095819e 0x264058808e8167)) (q (w 0x1ae400a83c6818f 0xf1a065c2e3016e 0xc1403082e3018e 0xc3443640c78196) (w 0x18406580b1031e 0xc6208fc27d060a 0xb8c00b811f06da 0x7d4384411f869e)))) (q (q (q (w 0x18ac30f83708267 0x195c1b841538bca 0x4cc0e1c5ed0d1e 0x23dc30e413382a6) (w 0x21b409985e70c7a 0x179c427863c8267 0x944146415390da 0x15a429d80d503e7)) (q (w 0x80e2a284df09fe 0x1840a9852f0386 0x4cc1eb886d060a 0x23ac19780270092) (w 0xf14065830500c2 0x6240bc415385c6 0xb2c0118793009e 0xc9c16f8261004a))) (q (q (w 0xcba011c2e3007e 0x2414327402585c6 0x9c024886d09be 0xc140308023004a) (w 0xb8c1e3834f02a6 0x20f401240238196 0x14d2011c0cb0046 0x9c01f881314a6)) (q (w 0xc0c446832f10da 0xfbc04587b10f82 0xc140308023062e 0xf1c1a78153076e) (w 0x4ca011c2e3078a 0x94013803f0092 0xb8c1e2802307ae 0x8e065830500c2))))) (q (q (q (q (w 0x8c00b82e30df5 0x47c4b388568267 0x3dc16341538046 0x22c253840d133e) (w 0x4cc1d5801702a6 0x8c08f80b110ae 0x31c43640f78196 0x5c07b801d0f5a)) (q (w 0x17ea063c023023e 0x1a320a9c64d0526 0x31c475815303fe 0x22c1ba831f039a) (w 0x1eb418c886d05fa 0xeac3e080f70fd2 0x5c08f88570266 0x8c04c801d0162))) (q (q (w 0xb8c18280610196 0x1bec00a81be8047 0x188c31e80470d72 0x21b40de848106e2) (w 0x31e32b868f05c6 0x15bc45d848f0631 0x17b207bc12f0092 0xd4407b88eb018e)) (q (w 0x21b2063c2e30046 0xd4417180f7109e 0x6fa08fc0c70046 0x3c00589f104e2) (w 0x113c4bd88c90bca 0x179c1ef81170136 0x9c02387430fc6 0x14ec47585f70bd2)))) (q (q (q (w 0x26642fa400f89be 0x23ec0e881d7001e 0x47c2fd82750aae 0xd4407b886d11d6) (w 0x3e06382e30046 0x12bc19683670541 0xc8c00740c78566 0xd52007c023018e)) (q (w 0x8c1718379154a 0x179c0de874481ef 0x1942d8411f90da 0x13fc29d811f01ae) (w 0x11c024854509be 0x3c4758023004e 0x1b541648610823f 0x1a32099c2390742))) (q (q (w 0x20c32288970aa2 0x15a4099838f00ca 0xd2c0df834b09be 0x266418c836d064a) (w 0x3c07b89f11056 0x11fa07bc11f05c6 0x1d043bc810908a6 0x6412f826704d6)) (q (w 0x20ac197801504de 0x2ec44c84e1078a 0xb8c00780f70646 0xa4c322400f8046) (w 0x1f044cc886d0bea 0x2640588017031e 0x102c063832306aa 0x23ac00783bb0196)))))))) (q (q (q (q (q (q (q (w 0x264a007c02305c6 0x3c04740c7812e 0x31c43680b70132 0x1abc31940c78f82) (w 0x21b4408864f0d2a 0x9c01f80470092 0x31e0638025001e 0x16c2065c2e306a9)) (q (w 0x8c17183c7002a 0x47e024832e81ef 0x4ce06380b105c6 0x6fc14c82ad02fd) (w 0x2c407b415385c6 0x2c4065802281ef 0x97407d40cb818e 0xd9c45f80df06a2))) (q (q (w 0x1dac0a9803f008e 0x32c39284af047a 0xb8c063813301ee 0x24a011c00f0046) (w 0x3c197803f0032 0x47c01180bb05c6 0x3e17180230176 0x2c418c832701f1)) (q (w 0x8e1718049016e 0xc64011804d0f91 0x10041718049130e 0x8e17180490632) (w 0x24e03c830f0ab9 0xb8c0248023065d 0x1a4c39886f08047 0xe1c36840c78d06)))) (q (q (q (w 0x32e3ad82e30696 0x137c2b488111051 0x8c012803f10da 0x37e3e0858a807f) (w 0x14041e484e114a2 0xfbc01f885509be 0x102c1dd80cb055a 0x21b400783c5047a)) (q (w 0x9402380190046 0xb8c1e382e3076e 0x32e03c83fc807f 0x1d6c01280270cf6) (w 0x1914007803f13e2 0x963ad8025008e 0x17d4236802b01b1 0x43c3e388eb0c8a))) (q (q (w 0xb1c0e681e700ca 0x1ca413e889f09ba 0x102c18882ff027e 0xeec23582af133e) (w 0x8c436800f05c6 0x2ec00b801d0132 0x17e201fc025016e 0x1e842fd841d0ace)) (q (w 0x164c2a284ff0c8a 0xc744cc872f0546 0x26400782e311d6 0x9405b80bb002e) (w 0x8c436803f081a 0x17ec21a85ec81b3 0x13fc06a87a10cca 0x35207bc86d0a8a))))) (q (q (q (q (w 0x3ee27f80790cca 0x164c4f88545131e 0x2c404c800f01ee 0xfc20680250176) (w 0x16da07bc02310da 0x13c3108671036e 0x158c15c82cb00f2 0x1cd41a7832704c2)) (q (w 0x264171859313e2 0x3dc00880170162 0x9405d803f081a 0x247c3384011801e) (w 0x2c404c89cf0c42 0x9405d84df0a02 0x8c436803f001e 0x3de21a8694809f))) (q (q (w 0x1a4c31882730b9d 0x264008804f01ee 0x364011886d0162 0x193c01280bb007e) (w 0x4601280b701b2 0x127c19d889f0c89 0x11ac20183110cce 0x10d40e9864d0776)) (q (w 0x7404c802310da 0x5c171800f0c76 0x9405d80b70c7a 0x7f413988fa807f) (w 0x21b430e863d007e 0x2ec05880990046 0xfe0128011016e 0xfd42a280fb0ac5)))) (q (q (q (w 0x1c944f880990046 0x9400b82e30022 0x18c2027c03f001e 0x1a340ff868304f2) (w 0xeac1ba831f039a 0x13c1a788570792 0x2c404c802310da 0x1c944f886fb0176)) (q (w 0x1fa401f800f002e 0x44012801d05c6 0x18844358670809f 0x8c40a886d139e) (w 0xfc05d80b10132 0xb8c008872513e2 0x3660078025002e 0x18a434681d3043d))) (q (q (w 0x1e4049833b113e 0xa8c05d80b10132 0x27c4027803f063a 0x7423583110e4a) (w 0x9400b82e301b2 0x199440b40118022 0xfc008867b0662 0x9404c80170632)) (q (w 0x3e171800f0046 0xf0a008c06501ad 0xbc0d2401784fa 0x1c842a44023837a) (w 0x4f426f4025924a 0x9fc11f84f0805f 0x157c47683dd0f32 0x3cc2f3403f8732)))))) (q (q (q (q (q (w 0x23e2a3808e809f 0x24e2a9820d0ac5 0x5aa06cc46709e1 0x248c2a240f7935a) (w 0x21444b440fb854a 0x16843ac86e2821f 0x4ce4ef886c823f 0xcc03dc48300f5)) (q (w 0xc7a0a9c73d0812 0x18420b5c20503f6 0x120c2bb4179931a 0xb6c01484ae82ff) (w 0x626158808a8053 0x1b3c3468a8109bd 0xe444308392831f 0x70e2068410837f))) (q (q (w 0x6cc0da814f0765 0x5600a838c829f 0x21b20e8c4f908c9 0xd641c941d39376) (w 0x28c2b141e78722 0x1c004856683f7 0x26312860a800f 0x21b20ffc4a507bd)) (q (w 0x1d4c43641c5838a 0x83613a842e840b 0x21b210fc2f910d9 0x18e4366417382e6) (w 0x8e6227852c846f 0x29e211ec70d0d7d 0x3c404a40dd81ba 0x40407f81a8812b)))) (q (q (q (w 0x19ec11e855c81ff 0x4064f8854509fe 0x25a2128c33f09d5 0x8cc127414f829e) (w 0x97e03c893484bb 0x95212dc25b1205 0x6c443642618372 0x9c651c86e48363)) (q (w 0x43e097810f029d 0xfe20a7c2410b21 0x124411582798f82 0x194013810e8527) (w 0x151427f856301aa 0x19ea150c23d053b 0x15a434686d50e62 0xade15082af89be))) (q (q (w 0xadc436823d1035 0x4c2b986a2856f 0x10ec46482b50642 0xae6190812f0922) (w 0xaee34382750b41 0xfa20b0c67d02c1 0x139415b42c780ca 0x5a4115883a856f)) (q (w 0x102428a87671276 0xb2613a811e82d3 0x29413a82c702d1 0x7260e489de82d3) (w 0xc620aac02702a9 0x27c43aa82d312e6 0x194013802b05b6 0x14e431383390f4e))))) (q (q (q (q (w 0x54443642cb814a 0xadc06784b5053a 0x21b4165868c82a3 0x54627281510542) (w 0x1a2435887310ce9 0x1a5c0b2849c8543 0x189c0aa83388597 0x55625783950596)) (q (w 0x242c31180f10cd5 0xcfc49988ad0a06 0xa840aa89f10202 0x1e9c27f85850ad2) (w 0x54429c854509be 0x5a44364101856e 0x29241fc41518b7e 0xadc344827502a2))) (q (q (w 0x221440e80f682ab 0xbac257832105ca 0x3de190886711be 0x126024897d0f59) (w 0x24ea0a8c1510309 0xd3449c885d00ca 0x23d4192836d017e 0x5540808185095e)) (q (w 0x1e449d410182a2 0x139436a867b0466 0x4040c2815113e2 0x54627286be8203) (w 0x542024c2b30091 0xa7443641018202 0x40436841519036 0x5a6080869482ab)))) (q (q (q (w 0x21b404780f30d6d 0x2940678339053a 0x1b14080816902aa 0x7044f8408f8202) (w 0xce4313802700f2 0xb43bf89908383 0x54419c86270d0a 0x1a540cb86c502aa)) (q (w 0x21b2016c1010d5a 0x704499410f821e 0x23c016816902aa 0x1722016c1010d8a) (w 0x9c468408f825e 0x23e047806507fa 0x21b4242852f0405 0x23e067868d011e))) (q (q (w 0xf52080c19f0b31 0x1a9c32c84bb13c2 0x13620aac0370062 0x12b4476858b035a) (w 0x7cc0dd81b904ea 0x14ec2b4815501fe 0x5a61cc85cd09be 0x35413a810107a9)) (q (w 0x1b540e4886d02d2 0x23c26f851d0d1a 0x113c299408f88ae 0xb0c3c483d08203) (w 0x206a0d6c56106c2 0x26c0d6416982d2 0x1cc4493870b0fa2 0x1e2c13a84ad0592))))))) (q (q (q (q (q (q (w 0x1a3436486d50cf6 0x139c01683b1011e 0x6b604c8150811f 0x1dc25d823b1289) (w 0x134440d820307f2 0x1e2c1fc41c1806e 0x70443682b903e7 0xb425089f104ea)) (q (w 0x1b2432e868d011e 0xb42047c6d10daa 0xdac110872b0ff2 0x1a92110c3210026) (w 0x23e016800f011e 0x37e1e483d701bd 0x1a2406f81ad0789 0x6b6272808e81bf))) (q (q (w 0x1ab44ac809b02a1 0x209a15bc02d07ae 0x206c356401d803a 0xf1404c801d10da) (w 0x6b437a80df056e 0x1a5200ec02d011e 0xb9c00e40df835a 0x26c27a401d805a)) (q (w 0x125415889590722 0xade01683ab07ae 0x1f0404d811f0d09 0xadc01688bf12b2) (w 0x6b437a808f01be 0x75427440df803a 0x158c1fe84c9017a 0x19c40b2807904f2)))) (q (q (q (w 0x47e1d886570d12 0x47c342807904b9 0x6b437a80df13e2 0x7da00ec02d003a) (w 0xc841e98571026e 0x23c11081ad0222 0x37e00e8321005a 0x1a5437a825d1265)) (q (w 0x164c4f8825f09ca 0xb400e80df0642 0x76016800f011e 0x277c436858b14a1) (w 0x137c1ee8501036e 0xf2400e87c1019e 0x37e2a38150811f 0x283404d858b0575))) (q (q (w 0x1f0426f83f90a02 0x23e04783c90d1a 0x1a3436784870fc5 0x45c43684df0a76) (w 0x33c22488c90ade 0x44600e82af06a2 0x47e1cc855f0601 0x23c13781110da1)) (q (w 0x16bc279408f805a 0xe2c2e441118536 0x2c11c8126826f 0x2843a180ff0276) (w 0x54401b84d10fc6 0x14ec105842302d2 0x2c1fe413b89be 0x75c0aa84bb06b6))))) (q (q (q (q (w 0x23b42ac8599128a 0x1aac0ae827507aa 0x157c09d86a70cb2 0x22443d7413b8732) (w 0x4dc35283c105a6 0x10ec09780990546 0x1b5409d886d053a 0x15ec016808f06a2)) (q (w 0x10ea09bc01d0a8a 0x1b5409d886d056a 0x743468351026e 0x741a8802d0222) (w 0x23e36882af011e 0x49a088c00f0059 0xc425c84b30a5a 0xd6a09bc20307ba))) (q (q (w 0x8fc11d81371482 0x444047413782ba 0x9cc0498590811f 0x4ee1cc855f0136) (w 0x8ac4ac809b0401 0x2c41bf41518922 0x1fd40b582490102 0x542058c27d0922)) (q (w 0x1da43e54151858e 0x26c0a8886d090e 0x54613a80cf0c52 0x10e403281170a19) (w 0x57422482b1105a 0x215c436826f090e 0x9f436781510162 0x23c016801d019e)))) (q (q (q (w 0x724436408f8d1a 0x7040db81328163 0x1b24352827507aa 0x1b5404789f10cba) (w 0x35a047c4e70d1a 0xdfc4f8413380ea 0x44404782ae82a3 0x158a0b4c4e5011f)) (q (w 0xe642af80d702aa 0x1f8a0aac54509fe 0x1bbc47081370016 0x35407f80a10dba) (w 0x1bd434a81550f76 0x14ec0b480dd10da 0x151426f855f09fe 0xd4410584230732))) (q (q (w 0x37c35640dd803a 0x1e1a067c0cf07ae 0x1ebc1b180270d86 0x1fcc04c83c50786) (w 0x9d412a40df853a 0x80c0dc86dd14a6 0x37c43686950f76 0x7426f84e5019e)) (q (w 0xb406e820b011e 0x9d4130401d8222 0x5a408f402d87aa 0xea4394401d803a) (w 0x33e316886c811f 0xf8206ec14b1289 0x23b426d84d9047e 0x12b413a88e107aa)))))) (q (q (q (q (q (w 0x1734346865d0daa 0x37e22b83990abe 0x742088c00f0d61 0x9dc0a082ed06be) (w 0xfe42c588ed049a 0x17042e6859f0b4e 0x9d41ea856b0abe 0x12b41cc810d0a72)) (q (w 0x197436486d50d9a 0x37c3ca86cf0d1a 0x47e272801d01bf 0x11da09bc2410c31) (w 0xfe411d81410cc2 0x13640c1858b05e6 0x12b413a83990b9a 0x1c720aac3d50dea))) (q (q (w 0x10142b5824d06be 0xbcc0c181550dd6 0x167c0a0823b09b2 0xfe42c585c10b9a) (w 0x12b41cc810d07aa 0x47c37a869504ea 0x6cc436411f803a 0x47608e874a82ab)) (q (w 0x1e2c33d8079049d 0x3ec068834882d3 0x19403c815081f7 0x3be077863482a3) (w 0x5ae1a384550afd 0x1bd40c1c4e50da9 0x8f42728196835b 0x65c1da8784832f)))) (q (q (q (w 0x264407887c08367 0x157c338868d0dc6 0x8fc0b041c98732 0xf5447087310b32) (w 0x115c40d81c904ea 0x158c1cc855f11da 0x5860d981ad032e 0xb6418c83890d19)) (q (w 0x1ac30482f10116 0x1940f382ad0ce2 0x195402a807a8393 0x238439885530482) (w 0x58415081c904ea 0x158c06a8027000a 0x15142af84ff032e 0x47c1bc81b30732))) (q (q (w 0x9fc1ee407b835a 0x16d409284d282c3 0x19c40b2855d085a 0x49608f801d0d22) (w 0x154c2cc80731545 0x8fc47f867d0ac6 0x9d41ea88e10e62 0x13ec47681b3024a)) (q (w 0x1514086855f09fe 0x6b403d89f10732 0xf2c0b5407b823e 0xb5440189790772) (w 0x13fc06a80050b1a 0x8f20b5c5630a8a 0xfe4120860f012a 0xaf413a80a50d8e))))) (q (q (q (q (w 0x85204ac78504ea 0x13c20cbc235108e 0x1d40a584d3023a 0x1a32051c0a3032e) (w 0x158c035860901e2 0x1b8c3e0827f0146 0x1a2c338816511da 0x1a3c32b86970d22)) (q (w 0xe642af810d09f6 0x47608f8095003a 0x29647f80a50f01 0x1401c81530cf1) (w 0x23ec049810300aa 0x9642b1855301aa 0x238449c808d014a 0x13fc1bc811d04ea))) (q (q (w 0xe642af80c70a8a 0x49201cc09500f6 0x24d203dc69711da 0x27c403d80a50aba) (w 0x157c27f84fb0072 0x2541cc8545021a 0x119c1ef803e8073 0xe642af88ed0972)) (q (w 0xf6417381c2807f 0x9041fc407b8c6a 0x5c040807b02f2 0x26413e837f076e) (w 0xb4c07d811080f7 0x18d436a83d7078a 0x2641d886630dda 0x9d404d807b13e2)))) (q (q (q (w 0xa7c1a486cc8103 0x41a049c10d0b3e 0x76c2ac817d0d92 0x1dc000844f0a82) (w 0xf540a0829f0126 0xfe411d810d0b3e 0x3c10586a504ea 0x2044f880a10762)) (q (w 0x613a809b00f6 0x24e20c841709b1 0xa7c1d883490dd5 0x45204ac10d0b3e) (w 0x4a40f084f102f6 0x1dc11382250976 0x21b4272809500ca 0xf540a0829f0382))) (q (q (w 0x8ec115810d0b3e 0xe642e6809307f2 0x3c004409584ea 0x2041208001012a) (w 0x26c03d89f107f2 0x9d401c811f003a 0xf2426d40018f0a 0xc7c20684ab1106)) (q (w 0x1e2412b81cd06d6 0xcaa004c27d0ece 0x23c358407b860a 0x1941f3849500f6) (w 0x1b54004851501a6 0x1d1a004c27d04ea 0x15403dc17d0126 0x16640a085cd0476))))))))) (q (q (q (q (q (q (q (q (w 0xe641fc85630aa6 0x9d4105800907aa 0x1cc0f7807a8013 0x154c2cc81410b9a) (w 0xf541cc83f90ac6 0x9d4000800913e2 0x47c00e820b0f0a 0x16427440018072)) (q (w 0xfac05e84c907fa 0x1a2403286710cae 0x1034141818b0ede 0x164c1bf8017030e) (w 0xe41d8801d04fa 0x2640008165023e 0x16411a88468013 0xfe426484fb04fe))) (q (q (w 0x27c403c8017821a 0x195c347811f0012 0x19c400e86910d2e 0x158c004c00102ca) (w 0x18241d3868c80f7 0x1ec032806b07ce 0x43388039023e 0x1ec40a89f080f7)) (q (w 0x2600086710012 0x4ec20688731419 0x9d41fc813f0b26 0x1c04272816880f7) (w 0x9d41fc807b13e2 0xe400e80010012 0x20640454001823e 0x3fc09e4009817e)))) (q (q (q (w 0xcc099401d8a76 0xe441a581888067 0xe7c17b4039871e 0xe203dc423095e) (w 0x104c2134081817e 0x5fc148408f882a 0x24e03c807500e2 0x86410b81ef09a5)) (q (w 0x24da04ac1210062 0x133c27e817d089e 0x26e038807501a2 0xab405f80150011) (w 0x25406b40098116 0x5628e854f01a6 0x19bc16b82fd0e51 0x2dc1738354812b))) (q (q (w 0x1a5c24b86c68143 0x2f60ba886c814b 0x21b2063c1af10d9 0x5c443640d3836a) (w 0x446097886c81f7 0x21b2022c04510d9 0x1ec4436404b8096 0x47e381886c823b)) (q (w 0x145a092c80f10d9 0x66c41f41298336 0x4ce34f886c825f 0x25fa09fc19b0865) (w 0x16f443641538336 0x5a62d4886c82cb 0x21b20b8c8bb10d9 0x261c43641758f46))))) (q (q (q (q (w 0x5ee2b7886c82f3 0x21b20c4c19b10fd 0x1e74436418b8ca2 0x6be497886c835b) (w 0x21b20d9c92d10d9 0x27b443641b58912 0x64e0c9886c8383 0x21b20e1c79f10d9)) (q (w 0x264c43641c98c92 0x75e39f886c83a3 0x21b20edc78d10d9 0x88c43640918122) (w 0x136026886c83c3 0x21b20a4c14910d9 0x26f443641ef87b6 0x8061f1886c83ef))) (q (q (w 0x21b2101c8e710d9 0x71c4364215901a 0x66e0cd8804838f 0x21b2110c8cf10d9) (w 0x1d94436422388ba 0x4d609a886c844f 0x21b211ac36510d9 0x1244436403d807a)) (q (w 0x59e0b3886c8473 0x21b20e5c1cb10d9 0x2a443640c98192 0x8f6405886c8153) (w 0x21b211fc9dd10d9 0x12443642498526 0x28400c87e88093 0x4327424f85ce)))) (q (q (q (w 0x26178800884af 0x96611982cd0d19 0x97620c84130935 0x7c05e8235023d) (w 0x97e4088712846b 0x1b52130c33310bd 0xddc375425984b2 0x9de4a584ae84df)) (q (w 0x18ca13cc33b0dbd 0x1b4434a813b01e2 0x83610686188277 0x4ee34a864f0276) (w 0x1b4434a80eb0419 0x8f40ba413b8276 0x139409d420d8096 0xa0e4608444847b))) (q (q (w 0xa460ac81b90e65 0xa2c3cc827b100d 0x4342cf83990abe 0x8be1178a088527) (w 0x85c13d81bb1069 0x157c14587990426 0xa6e26f854f0732 0x8f409d84e104b1)) (q (w 0x8f62f083128277 0x191212cc13b0d09 0x4ec49a429d8002 0x16341298754853f) (w 0x169c08685bb0a8a 0x7ba129c33f0a72 0xa6403d416782ce 0xc2412b407b8a3e)))))) (q (q (q (q (q (w 0x25640a780a483df 0x14042c685cd131a 0x137c2a283990ad2 0x3ac34a80e7001e) (w 0x1b4427181ef0da2 0x20c1c48820814b 0x8404b81da8533 0x39c3e082990e5e)) (q (w 0xa7c05281ef0096 0x10044df40218da2 0x4440f7804b01a6 0x8601086d1053e) (w 0x296010800110ed 0x29605284e10041 0x1e5435f82530d9d 0x27c439782d30d1a))) (q (q (w 0x1afc128862883b7 0x8d40ba42518daa 0x80e14f80a50406 0x3c0ed81790e91) (w 0xa7c010820309ca 0x59a0edc0a50096 0x840e08115038a 0x2a402680fc82cf)) (q (w 0x12c04187490a0e 0x13940078167110a 0x29401081b5081a 0x854026c29f03b6) (w 0x123c08e40a9853e 0x5ec4bd88c902e2 0x44401080a906a2 0x157a054c29f009a)))) (q (q (q (w 0xa8c40f828f06e6 0x216c032807d036e 0x34c1068155019e 0x1244f880a50096) (w 0x2a411c822b0222 0x138414f8021009a 0x16dc30040218042 0x3b434a88110336)) (q (w 0x8436880e701d6 0x12e37a804984ae 0x20c3a4830b025d 0x22c42ee804e809b) (w 0x179a027c00101e2 0xa3430181bd01ea 0x13c30e8273029e 0x157c31e86530042))) (q (q (w 0x432280010732 0x38c2a685ea809f 0x181a052c13b01ca 0x9cc0a78a2d01d2) (w 0x1a1c33880a50c42 0x841cc855f0276 0x61402540a5809e 0x238c4ba89088153)) (q (w 0x2a41cc855f0042 0x13c023804b09ca 0x9d423a8254808f 0x1cbc16984610b1e) (w 0x1b34364815d009a 0x14e42d384df0d9e 0x2a4025813b09ca 0x8402780a5008e))))) (q (q (q (q (w 0x136297818e8097 0xe642af814f12b1 0x17fc0de81a4814b 0x3ac30b40cf949e) (w 0x13406780e7014a 0x2a402580270082 0x11c02784df0a76 0x42e140418042)) (q (w 0x20c1c24047853a 0x1842025c0470082 0x9d425680e30d66 0x12c34689f104a2) (w 0x1b5414f800f008e 0x10429e80f68097 0x106368829f0096 0x1b3c26f815d0059))) (q (q (w 0xb609d868d0d92 0x8602580410042 0xc6a020c3970f05 0x122025c1ab0652) (w 0x841fb802109ca 0x82024c4e10043 0x124368402189c6 0x2dc0d640218042)) (q (w 0x172408883570106 0x6c2024c0210106 0xf540db8045017a 0x13e022810e809b) (w 0x296041827d0655 0x2a3a026c04d0d29 0x29ec31c40a9816e 0x45c2e4806500fa)))) (q (q (q (w 0x219405086ef0ace 0x95c12c804913e2 0x1bd437580210d5a 0x27c4020837c819f) (w 0x1bd406786c50092 0x96412b86ad0dd6 0x2002020c0210da2 0x138c02040cf80ca)) (q (w 0x1f40d640418da2 0xbec1208619016e 0x4ec34286f501ce 0x1b4427181ef0da2) (w 0x154c0ad895281a7 0x27c43d823b0772 0x1bbc146814105aa 0x1a5435686c50dea))) (q (q (w 0x11bc31982fb0dba 0x137c2b4813b01ce 0x8402685450b1a 0x1b4402081ef01a6) (w 0x3b40f740418612 0x39c237404d8da2 0x136368804d1102 0xbea020c1ef0082)) (q (w 0x13c03e86190482 0x95c14f80e70dea 0x10618480410da2 0x104000804d0c9d) (w 0x10627080018612 0x12b43594047808e 0x1b543088275009b 0x2104308409f8d1a))))))) (q (q (q (q (q (q (w 0x34e2af868d0daa 0x11a075c13b0cf5 0x88207bc111023e 0x3ac07b83510092) (w 0x12606f80470042 0x3a404f80830151 0x17d204fc047053e 0x27c054c68d109e)) (q (w 0x9cc2ea409f8092 0x27c072868d0c52 0x38c069409f808e 0x12404f80a881a7) (w 0x12427280008093 0xe6406940498082 0x29414f409f808e 0x2960248021008e))) (q (q (w 0x1f440f82370d49 0x27c405b81ad00ca 0x84023829f014a 0x17d40a7848a814b) (w 0x6f436a868d0c52 0x157c3e080a507ba 0x29604f80470732 0x154c30881cd1221)) (q (w 0xe8c139814f0456 0x1a3404f86290fb6 0xa7c1cc855f0daa 0x427280a5008e) (w 0x8ac4558170814b 0xa7c00082390222 0x382054c049014a 0x128c12782a3019e)))) (q (q (q (w 0x1044045833b0892 0x27c419088bd081e 0xa7c2ca80ad0002 0xb40238049014a) (w 0x13a045c0490152 0x11c00080b1152e 0x1fe4173873a809f 0x1240458321117a)) (q (w 0x13c0168001014a 0xa7c05280490116 0x2940248248805b 0x13e04f829f0002) (w 0x1d2423d88850229 0x222443387ff113a 0x11c02480010642 0x29404f80210736))) (q (q (w 0x1394027802d053e 0x92c000c0410002 0xb606180008043 0x2020c0910001) (w 0x1c0410f4047920e 0x12600083990abe 0x2027c1330001 0x77c000408b81f6)) (q (w 0x27e0f180008123 0x2052c16d0001 0x2ec00040a982ee 0x2c605c8000815b) (w 0x205ac0b50001 0x2ac00040af815e 0x2de13180008157 0x205cc2670001))))) (q (q (q (q (w 0x99400040bb84d2 0x33e13580008187 0x762069c02102c5 0x79400040df8042) (w 0x3de142800081d7 0x207dc7d50001 0x231c00040fd8f2e 0x4764698000821f)) (q (w 0x208fc1290001 0x840af41299132 0x4ee01087568267 0x1fea0a0c1650001) (w 0x814000414f8042 0x56e4dc800082ab 0x20aec6f70001 0x840d1415f8e1e))) (q (q (w 0x59638c800082c7 0x20b3c7a50001 0x62c000416d8996 0x5de23e800082e3) (w 0x29a0bdc0211445 0xa2400040a78042 0x62e0d78000830b 0x20c7c1c30001)) (q (w 0x283c00041a3866e 0x6ae52f8000834b 0x20d6c8430001 0x2124000406380c6) (w 0x1860308000835f 0x20a4c1490001 0x44c00041b58402 0x70642a80008227)))) (q (q (q (w 0x20e1ca270001 0x63400041d986a6 0x76e1118000831b 0x20efc02109d9) (w 0x222c00041e3844e 0x7be1f9800083cb 0x209ac1350001 0xf40004201929a)) (q (w 0x2ce0598000807b 0x2064c0c90001 0x5cc00040c5818a 0x80e01082c482e7) (w 0x20cac0210329 0x17c000420585c2 0x5e01080168003 0x26a02fc021032d))) (q (q (w 0x84051409b8042 0x65e01088468147 0xa6a00ac0210029 0x49408a40218042) (w 0x15c3ec849e824b 0x492106c07100aa 0x5a092c20102aa 0x1bd4380855d00f2)) (q (w 0x1a1433086dd0dd6 0x126200bc4df0a3a 0x1bb20aac7d911ca 0x25c0a442158ec6) (w 0x25e05b80cf04da 0x2de04580ad0381 0xf141a784930fad 0x6c40e4801b0252)))))) (q (q (q (q (q (w 0x27c0e381690282 0x1b4404580b7012e 0x6b4205823e812f 0x87204fc0ad017a) (w 0x4d406781cd0f2a 0x138408685bb0116 0x59c25e40b7813e 0x103405b84e101d6)) (q (w 0x25c04fc6d1013e 0x1b8c34240b7815a 0x506177863a8253 0x1e2c26f856903b1) (w 0x30a0a4c6d109c2 0x28c0b540c3839a 0x269402f807904f6 0xbbc01981810266))) (q (q (w 0x25e428e854f0b56 0x273426f85490f16 0x1a9436786d503e6 0x1b34364865d0d7e) (w 0xb405b867b0c8a 0xb636884e10292 0x139a02fc40b0325 0x2f402f81ad0366)) (q (w 0x11cc028405f805a 0x37c2a08297079a 0x126c126833d0686 0x82c25688ed0ad6) (w 0xe642e084df0ad2 0x4342dd85490e42 0x1b3c35f86c90d9a 0x2dc02f86d50f2a)))) (q (q (q (w 0x232c0d14051805a 0x144075815d096e 0x146016805f081a 0x14402fc4e10081) (w 0x9b40c5402d805a 0x7cc29b80ab03e6 0x2c404f4051805a 0xfb204fc051005a)) (q (w 0x5d4032807d103e 0x18435f86b50276 0x5ca051c0c9060a 0x13042b540b1808a) (w 0x1c8419f837d084a 0x1b3c2a481e5080a 0x1b3415286bf081a 0x4ec05840b78d6a))) (q (q (w 0x28c36a86a5016e 0x14401680c9013e 0x11407181d680a3 0x224064808b0fba) (w 0x324027818b031e 0xb404b81cb081a 0x142016c02d016a 0x78a016c02d00be)) (q (w 0x7a2022c40b09ca 0x9b405d804f839a 0xe642af81350252 0x114045810d0b76) (w 0x11601684e5005a 0x2922028c1410ca5 0x153c21682030066 0x114000403380f2))))) (q (q (q (q (w 0x17c00b89f080bf 0xb4272864f008a 0x3540138142802f 0x1394327854509fe) (w 0x5c0458099005a 0x256200bc02d09c6 0xb4073845110c6 0x5e01684e3002e)) (q (w 0x11650b842f0c15 0xb42728041002d 0x3540028562802f 0x228a002c54509fe) (w 0x27c435f867b067e 0x9b4094803c805b 0x15a404580b9024a 0x27439c403d89be))) (q (q (w 0x1a0c33a86790c42 0x8cc12d405f8c76 0x3dc0e980f8812f 0x78405c8201022a) (w 0x5c01e84e50116 0x1260458048807b 0x27602481b30079 0xf204fc0ad0079)) (q (w 0x5e401e40a383a2 0x1ce431a40498092 0xbbc37886c70d62 0x28c0db80af00be) (w 0x26404e8049013e 0x106020803d807a 0x7140fb81710919 0x44404580c7036a)))) (q (q (q (w 0x5e00b803d0082 0x190c30e83cf154d 0x13841848016807b 0x14dc2ea4017802e) (w 0x5e0ed80168083 0xd632781310069 0x26c06a4049802e 0x8b4109405f87fa)) (q (w 0x9fc0b1408b839e 0x12e429883df07ba 0x229c1698979089a 0xc400787050d8a) (w 0x115c02f80270f7a 0x193c33083710bfa 0x26e2a4876d0dba 0x1bbc148822f0525))) (q (q (w 0x22c04d809d84de 0x13fc3b6872109f6 0xefc2a28549021a 0x198436e86850dd6) (w 0x12425f80170816 0x22c06e82168093 0x3fc02f409b85de 0x15243b6854509fe)) (q (w 0x1054082803e80bf 0x79c15184290856 0x1524390806500e2 0x85c01880270242) (w 0x48422b805f0466 0x27e00b810d09f6 0x292435386590135 0x26e01b810d09f6)))))))) (q (q (q (q (q (q (w 0x27c4f882330859 0x48408684fb0136 0x27e00b845700be 0x12e414a83df02c1) (w 0xb4c15189790856 0xccc36383190636 0x17fc045813907f6 0x1b94331899d0d62)) (q (w 0xc401b802b013e 0x5c090805f004e 0x12420581c308ae 0x43427d85490e42) (w 0x27e161823c8117 0x1b8c09c849d098a 0x1bb433b84ad0466 0x1704045865f0dae))) (q (q (w 0x1240e183990abe 0x27c263408b8816 0x157c2e086e3098a 0x30c3a5409f8466) (w 0xfe4086826d09f6 0x192c32982f50242 0x46a045c0170116 0x34c0d440a38cfa)) (q (w 0x251429580a30163 0x35400e80530372 0x19f432a845707fa 0x1db42a284ff09be) (w 0xb4c4bc401d8a92 0xfec19986790632 0x9c018898b007e 0x157c2f588ed003a)))) (q (q (q (w 0x18ec343839906e2 0x22c32a867d0d02 0x41a00ec049002e 0x29342278901082a) (w 0x83403a8159080a 0xff407f84cf00be 0x16ec2a487210eda 0x43427d8121068a)) (q (w 0x51422a89fa8117 0xff427e820d00ea 0x484213810d0b76 0xfa051c5490e42) (w 0x170410682330ee2 0x12b408685bb0732 0x84c081808b0062 0x43427d8233042e))) (q (q (w 0x2aac358408b8242 0x17fc1518027006e 0x8541b887f70146 0x1c8404586e50cc6) (w 0x6ec04f408b8a92 0x1b5c37684ad05de 0x5c1cc808b0cbe 0x1c23a80d88147)) (q (w 0x85a003c4cf05d2 0x1c221800d0c1a 0x1fdc24d834503aa 0x19343db81211202) (w 0x191c32587e10ca6 0x152439080a30c6e 0x5c08685bb09f6 0x1364179821a800f))))) (q (q (q (q (w 0x1740ef81f10b16 0x48c006856680bb 0x13fc1fe80d500ba 0x16ec24d85cd0a8a) (w 0x1524390824d021a 0x19ea02ec3990b82 0x12400e800709ca 0xc6c19a8972803b)) (q (w 0x2e601380170147 0x133c0a281590505 0x115449040bb89fa 0x69c00682c1028a) (w 0x72012c567004a 0x80200ec04909c2 0x24a024c01d0152 0x1b7404e40938582))) (q (q (w 0x48401a84bf0cc2 0x1524390876d03da 0x5c02486850dd6 0x4040694035803a) (w 0xd42708006813b 0x245410040078092 0x212c199831905a6 0x15242d580271316)) (q (w 0x17205ec6830c76 0x1384343815511ca 0x195408685bb017a 0x1f6431d86810cfa) (w 0xd402480070d06 0x1fe2003c01d002e 0x27a00ec0070816 0xfc2ff4035895a)))) (q (q (q (w 0x12601585e90bee 0x9bc3fb8093084d 0x4842a487210cc2 0x185407a86cc8127) (w 0x13fc00b87a10bf2 0x2642b1806b0a8a 0x2f4270808a817b 0x24c0038017003a)) (q (w 0x26440d8563017a 0x22e00b801d000e 0x240424d81d50885 0x23e426780bb095a) (w 0x159c160810d0b76 0x15243908a4d0242 0xbd400682168127 0x18dc27d80bb0126))) (q (q (w 0x4342dd88f90c8e 0x293409085670582 0xc72049c5490e42 0x1384028401f803e) (w 0x18fc1838463033e 0x16ac0498027003e 0x159c15185490f6e 0x193c32581210c9a)) (q (w 0x5c00e80070116 0x195401f8930803f 0x1406a820d0cfa 0x16ec00f863b0ac6) (w 0x26426f810d0a3a 0x1600b8007003a 0x1944f882db0d59 0xdc01385630aba)))))) (q (q (q (q (q (w 0x1b42003c4df0a3a 0x5ba00eca3301e6 0x137c28e85630aba 0x26c0d082ee803f) (w 0x85a045c0370d62 0x54c00b40938342 0x2ee1ae81a68137 0x24a05ec0cb13e1)) (q (w 0x137c44a80c38a9e 0x134400b40c78fce 0x25dc05488788193 0x20416e8177021e) (w 0xff4032806b0c32 0xf7c20388f881a7 0x1b1406cc4a50b2e 0x198405d80d50dba))) (q (q (w 0x14ec28e85bb00ea 0x34c26f810d07fa 0x115c21180cb13e2 0xd437a40cb802e) (w 0x51c0dd86610dba 0x12069c6ad0732 0x272065c64f0196 0x2760d381a902fa)) (q (w 0xcec0d48211093d 0x14840c3840302ae 0x16ec26f853b117a 0x127430d40dd821a) (w 0xe404083950fce 0xe6032801701ba 0x20637280d90d8d 0x8cc25687710069)))) (q (q (q (w 0x6ec2e0808101b3 0x2ec07f80990072 0x13fc29d85bb01aa 0xe64086806b00ea) (w 0x5c1fe854509be 0x138405e84570846 0xd60dd80348073 0xe606580390009)) (q (w 0x142040c4e10195 0xe643238637006a 0xe404080358ca6 0x2060028423002e) (w 0x5c04084e10f79 0x20400b808b0197 0x20406580348103 0x2060028423002e))) (q (q (w 0x32e4a2822d10b1 0x15f416a814b014e 0x18641d683910546 0x3fc05d86dd0dde) (w 0x1d4035807100ca 0x27c406a85690af6 0xff42a284ff1206 0x5c04084df0a76)) (q (w 0x29e00b87bd0d5a 0x29c00b842301a5 0x216407740a7800a 0x6a2069c4df0ad2) (w 0x8b410780dd8886 0x1b9430d85ff01a6 0x1d403580710de2 0xff405d81bb037a))))) (q (q (q (w 0x36400b84df0a76 0x170421180bb0376 0x5c07f83fd0732 0x22c27084df0a76) (w 0x5c00280a709c2 0x22e32780818102 0x22c01ac4e10069 0x20400b80050846)) (q (w 0x127c108809c8103 0x26c42e84030676 0x1e403a866113e2 0x14ec2dd806500e2) (w 0x5c26f810d07fa 0x26c05e408b88ae 0x31a045c08b06a2 0x20400b807b0052))) (q (w 0x1ada014c027000a 0x1c04c83fb003a 0x2040458027002e 0xcfc095401d800a) (w 0x34400786c5027e 0xd4404d800713e2 0x20400b808b003a 0x7800a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16107888754),(1,53174921293819927686076028243750887446),(2,126456052301939),(3,8855256897381902770207),(4,7933032308978427805810),(7,1794255),(8,157240296464398),(9,1058472920454709362),(10,130870426294833415283007510),(11,46),(15,8523328085245695352858),(16,282280554168840128482819489826),(17,1360130521329647633),(18,411081039993172492321773273191351543021582),(20,64986478130761115151548431),(22,67707889642705754681557023),(23,3689565013364829315086),(25,71950266655085741879046876824248565791),(26,596742110890034855456977313822),(28,71031107228834261025153038),(30,856725237389638850569404923930),(31,299611714386699474614622478342),(32,1117015867521204339),(33,1288072927291629590),(34,927827295346475063),(35,15772467419),(36,74958713690086463307374598),(37,614090803558139193378997846158),(38,67707741789496453003444249),(39,111834788980406327463796851),(40,1116992773749604382),(46,11053899732084137392468698867753224795577919987726),(47,3911173644627768238094),(48,12281856078),(49,120960843219101),(51,15975704609030874193934),(54,963870386419859479),(64,927841589400592439),(71,196819494412326),(72,12282405043),(73,93693817303194937204064271),(74,8523382168583600185458),(75,4464503909244412878862),(79,1020099166657300736291293691938),(80,1058466323317907571),(81,596749668152340649559755718671),(82,15772000427),(84,1925291),(85,10671595675),(86,1794203),(87,1286299),(88,91284894117779835560706062),(89,120409141207199),(90,1302683),(91,579425459885309057231007719503),(92,8892262997513124053007),(95,119311441690777),(96,63779392602162),(97,130868286256344784326279183),(98,100616723734642),(99,74960116115527222192947215),(100,5301854230),(101,960738188240620803318301868061),(102,132503366205497),(103,11946770586),(106,157232243359758),(107,157232243326990),(109,129207382007967),(110,50180527306311890557759231846288310278),(111,1378131176279400466),(117,12282388594),(125,12416622746),(126,1540274),(127,166029410197518),(131,14905419600110310195234),(134,420),(137,100615649935474),(138,12081004712),(141,31133529438104465258635282),(142,15772123293),(143,8486331036854419079215),(147,10847144912192706764806),(151,1035928531555762223),(152,9150666038282174193695),(155,131951596871737),(158,130869909538296972991258638),(159,1040455772025569327),(160,819742001720590366),(163,819698566112337951),(166,1058472921126355058),(167,168229104672791),(168,8080367521303252688919),(169,8523413693780991590447),(173,15772377298),(174,134155586691186),(175,101167352037490),(178,134154512949362),(181,282282671080436168423507222554),(182,124257230577778),(189,8043185755498802724870),(191,179772432990214),(193,16644972664),(194,120410885709939),(196,8486331036855090610223),(198,100616924930162),(200,9150643533480057020530),(202,4206249492763375951903),(203,282280554353289553171869614098),(204,11806979151805337927736),(205,131951059468335),(209,12617965682),(210,98967993155738),(213,15772434634),(215,103366375194738),(223,981902929555538035),(224,100066967896179),(225,132506923581613),(238,23878351220449002249248790),(239,1992482575181083197446),(245,1116992773749702686),(247,118209782210674),(250,287),(252,517963990765641781),(253,50029859618835),(254,1040418382992457758),(255,2028466281170160629202035841130502),(258,131957167808626),(260,131956496113680),(266,9150639029324633497699),(270,1666398390298886194),(302,203417369485362),(303,1117024661198209071),(304,1085481322938622097),(312,206724829847640),(315,8523418197380954710175),(316,116004383023126),(318,120410953375858),(340,4464639043075850993704),(341,12027736546106405347334),(359,74962256293718162583183475),(375,8120623152),(400,129208120270962),(406,1085485721925050566),(416,12618090908207934595091),(422,118211795902578),(424,15705333875),(440,450385803542257681),(448,1540279456911376406),(449,1540278906820018198),(460,413),(478,1008906382290845743),(495,14905419600110645796898),(498,1117005965138223182),(504,127243907139973097386860582),(508,491576),(509,1058466322848104590),(510,2080555022),(511,16174923854),(517,15436898419),(526,8486322008206566809616),(527,1035915336006549520),(528,27505128679287941501263894),(535,4026982425),(539,118211393167510),(544,1771099121151404851214),(551,222653386473478),(556,252227969492369422),(559,7342531893376476957884493351698472),(563,213857293451270),(564,1080993118353334442),(566,1035951071811723303),(568,15975704552955713871886),(576,393245),(578,927828394320977935),(594,14942272545964605792262),(596,124258908258418),(599,127008090284239),(612,30790016974870),(616,43433863667734),(619,3691380761),(623,432),(637,3449143),(639,3514655),(649,3383583),(654,3547423),(657,213862125977699),(658,8892389116448727556303),(659,3186983),(661,3186987),(663,123154966388783),(667,15033663549),(668,416),(669,3547439),(671,3186995),(674,428),(679,3547447),(682,1085496717980573866),(689,2080587798),(690,8486430115490425069607),(692,3547457),(693,63779392733266),(694,126454307012669),(701,3514703),(702,12322780866295170981919),(706,3514711),(709,66528171753532),(710,3514715),(717,109411771653782901061181479),(718,1666398390298755122),(719,3449191),(721,8523377664983972364403),(723,3416427),(726,252227419736555537),(733,3449203),(737,15100788766),(745,1117024656701456440),(747,121508719919276),(750,3758481425),(774,1116992773749678110),(791,1666451723256750181),(831,15100796956),(848,9150548930945954291766),(859,1080950781651574799),(873,8671010163818981802098),(876,9150620988537844391975),(880,8265123247396108304406),(881,175929981108279),(896,136355549462585),(904,1040455773099507878),(909,1080963976328306711),(917,1058473471284396146),(932,968374535870169230),(933,1396182408629731366),(943,1117016410699268112),(944,3481935),(950,3481903),(955,3383607),(965,136354475720761),(968,927841588997636144),(970,1053968771675218019),(972,458800),(990,1080977170870165519),(991,69518990660566599514447894),(994,129206173802669),(998,175925618925585),(1010,249),(1032,131951059410991),(1037,43433863667738),(1039,1117015867252736089),(1044,175937967849520),(1070,1040449725517127830),(1079,113810125045910),(1083,16174530590),(1088,131951059501103),(1094,129758144364751),(1101,85771571142672),(1106,409870999954382877),(1110,1558295504352436253),(1111,131951596347447),(1130,74962256293718162583183510),(1142,21475827765),(1144,1044962122311327951),(1156,129206576603278),(1165,1441288230401441847),(1170,13208386729564038815782),(1177,15100985398),(1178,1490998),(1180,136351656902713),(1184,819742553087066140),(1186,14315123789751940145186),(1196,1277980),(1205,2040032),(1207,3154452505),(1216,1666447868322136114),(1218,1058472916629209118),(1221,7600878300365559554063),(1222,15100739608),(1224,1013393482733314071),(1232,103371422700298190545682454),(1238,124806650757288),(1249,409871001766641678),(1254,1008926177123721291),(1272,1753174),(1291,113260167282749),(1300,355817359065563153),(1301,1116992772810154000),(1302,11807033199946923212847),(1305,1080983767805583387),(1310,175937967849528),(1316,1117005969499996217),(1347,120960977551519),(1356,203417369329699)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x7ec1558a9902fd 0xb435f82bf06f6 0x27c408685bb0dc2 0x119c0658480803b) (w 0xe0c19f865b02f6 0xa8c31789f10682 0x34405c83fb0052 0x16142b485bb0132)) (q (w 0x151426f810d003e 0x9c0028081000e 0x5c01c802b0062 0x1e4182801c803f) (w 0x12200ec03113e2 0x31c07a85f303f6 0xc4015800f003a 0x1c270842307fa))) (q (q (w 0xd440a989f100f2 0x5c0028081003e 0x1c01a864f000f 0x24d40028423002e) (w 0x1e3f284e6800b 0xdc26f847109a1 0x4b40528114803b 0x89411480cf01f6)) (q (w 0xa647681fe803f 0x4628e801100cd 0x174a016c0f3142d 0xe3c1ca83a7026e) (w 0x1dc22740358dea 0x167419d80350d76 0xf7c4a2853f01be 0x16ec032805311da)))) (q (q (q (w 0xbc1fe881b0ad2 0x138c37a84df021a 0x198436e80170416 0x1742b540358d5a) (w 0x1b443de80348073 0xd63278017000a 0x49c06e404989c2 0x1760dd89450a4e)) (q (w 0x12b44a285230935 0x73412e86d511da 0x19404c80ff003e 0x742b4853b0b76) (w 0x137c08684d11036 0x19e22b80370846 0x1ee07f844f07bd 0x126a033c067002d))) (q (q (w 0x37c2be81a908b6 0x17429f800d0016 0x1b24367800d928a 0x82c36a88ed095a) (w 0x15a42a2857b0846 0x206c029810d0b76 0x137c29d80ff09a2 0x5c033801d006e)) (q (w 0x2c200ec0050092 0x251403d852b0016 0x72005c1b900a6 0x3200ec03509ca) (w 0x4342dd85450af6 0xdc26f853b01fe 0x176136811c801b 0xfc02d80590b39))))) (q (q (q (q (w 0x16ec2b183fd0062 0x15c0604059821a 0xc401f405580aa 0xd400e83fe80af) (w 0x4f4476800a803b 0x3fc2b486d70dda 0x3cc36a400b8a76 0x1b1c452805b8c6a)) (q (w 0x1b941b885ff008e 0x137c01b853b01fe 0x14ac0584067802e 0x4f40dc89450236) (w 0x77a040c53b01fe 0x104c12e8425054e 0x19c4768081082a 0x206c07f80530016))) (q (q (w 0x15a4105803709a2 0x16ec2cf84df0a76 0x2e22b8017021a 0x137c2b488ed0101) (w 0x15c033c05900aa 0x1ac41f2805900aa 0x2c35486a70cb2 0xfe2005c01708ae)) (q (w 0x9ec2a1849b029e 0x48c08d844f0962 0x85409e81b9004a 0x16ec37286f10dda) (w 0x14ec01b80ff021a 0x134440d805309be 0x1ba4006813c804b 0x14ec01b80ff0dae)))) (q (q (q (w 0x134440d805309be 0x19c2028038801b 0x12b426f853b01fe 0x249409181de8073) (w 0xe420a86db04ba 0x9425688ed001a 0x134440d80ff00a6 0x137c29d8569006e)) (q (w 0x3608685bb0b3e 0xe402c805500ad 0x1a9c32c86b107ca 0x74005800d0d52) (w 0x1410580170092 0x2c43b80348017 0x100c0e689808017 0x3646a801f10ba))) (q (q (w 0x4403d88ed0de9 0x27c403b800f0c5e 0x35404c8053001a 0x15a429d85bb00ca) (w 0x137c08683fd09fe 0x143f280170a8a 0xcc4484400d8016 0x3401386d10d6e)) (q (w 0xfe2006c00b002e 0x1294083823b03f2 0x1b140dc81bb00ee 0x18bc01786f50d76) (w 0x13fc1fe80d5001e 0x198408685bb0a8a 0x15401f4011802e 0xc435e84ad00b2)))))) (q (q (q (q (q (w 0xd0401f86f4803b 0x74368804b0546 0x9c018800f0c5e 0x16142dd86610022) (w 0xd441678545021a 0x1f940058017001a 0x4617281aa801b 0x3cc2b6401d8816)) (q (w 0x194027812e804b 0x17f40798a330ac6 0x16ec36e83710da2 0x3c00b8661021a) (w 0x2c3f2800d003a 0x1942d1400d800a 0xd6292801700b2 0x12608181050439))) (q (q (w 0xe5413886d5006a 0x16ec1cc85c1095e 0xba01ac4e5021a 0x1cc03b803f00f6) (w 0x15a4476853b00b2 0x1b54024802f89be 0xd44f8800f0c5e 0x139400b810d0b76)) (q (w 0x170425684c2806b 0x60c25783950732 0xd41a888f1087a 0x17fc456805a806b) (w 0x1af43638371067e 0x15142c680170cc6 0xfe08685bb0c5e 0x124317802f0d69)))) (q (q (q (w 0xfc272810d0b76 0x1f9400b8035001e 0x74017c00b001a 0x77c24d400b8016) (w 0x12b402c803100aa 0x1b34364803911da 0x82c36a865d0f2a 0x4342dd84df0ad2)) (q (w 0xbc006801709ca 0x1600580050fca 0x1600288770c9e 0x382005c8770c9d) (w 0x36074803b0112 0x20a200ec26d1101 0x137c40880e30ad2 0xc64578a3c805f))) (q (q (w 0x73407e826d1235 0x19403f89390992 0x70400c893501c2 0x25ac26f8569000a) (w 0xd607285368033 0x3435280230be9 0x1400b81c102ae 0x8e00c84df0a76)) (q (w 0xb9c06d87c50bad 0x20c00f80910166 0x2840118005008e 0x1741fc401f800a) (w 0x10407186110482 0x1427086d5003e 0x162c36a401f8da2 0x2a1c13683c909c2))))) (q (q (q (q (w 0x6e3a4801b0166 0x1f9436a804d0c21 0x2cc070826d00fa 0x1b44002801b030a) (w 0x27344e1401b8046 0xa8c35286cf0d7e 0x1d240138083037e 0x8c00f801b000a)) (q (w 0x1f440f89a08073 0x15142c2800500ca 0x45c29781a68077 0x2dc352403f8e22) (w 0xd4401f40478daa 0xfe02384df0a76 0x9c01f80e50081 0xe44b5803b01c2))) (q (q (w 0x7c00d8005002e 0x34002401b8046 0xa040718628801b 0x137c2b48017145a) (w 0x224002896b001a 0x6c002886f0032 0x138440f86e0801b 0x14032808300fa)) (q (w 0x3400d800f0da2 0x2d400d800510de 0x226c1fc400d800a 0x120433f40198bba) (w 0x3427280ed1022 0x4a002c017000a 0x262c06b400d810a 0xe042c3851d0066)))) (q (q (q (w 0x1b4c09f81170546 0x1400b8321130a 0x264089401b93e2 0x5c02180d500ca) (w 0x5c01b800500c2 0x7d400fc00500c2 0x182c11886748047 0x25ac40f801a8067)) (q (w 0x6e002800d00da 0x144c280c90d59 0x1b400d84e50073 0x2006c005001a) (w 0x8c431d401b800a 0x11b40ee403b8c06 0x17c30a403f8cf6 0xdc33d801700d6))) (q (q (w 0x10622b8017007e 0x1ac023c01509bd 0x10430586750d52 0x3343228017000a) (w 0x19d2020c00d0036 0x5c002803f032a 0x32401d403f8c8a 0x27c4036803f0066)) (q (w 0x107201fc00d0082 0x24cc0ee8121004a 0x16b4289855f0516 0x264449940258086) (w 0x9600b80250083 0x17c42af802d0515 0x264410b85ad0eee 0x5c01286750aca))))))) (q (q (q (q (q (q (w 0x82012c00d007e 0x10e3cc802d8372 0x191c31d864b0242 0x5c00280250c6e) (w 0x104064400d801a 0xec01f800d0066 0x155408a400d801a 0x2a4096820708d2)) (q (w 0x5740b6815f0346 0x312012c0050642 0x45c14381a902ae 0x57c0d1810b0212) (w 0xee00b8005023e 0x3401fc0230c89 0x1f341048a3c8083 0x1db42af803b0456))) (q (q (w 0xdc00f85190a26 0x170c0028061002e 0x3402084e5004a 0x19d40198194801b) (w 0x51c00b40338192 0x1ac30840418f22 0x12600b84d10cf6 0x1ac01081a107f9)) (q (w 0x1a9c32c860b0cea 0x427089390092 0x5c00280410372 0x5c00280328083) (w 0xce02089f100da 0x106217827f0041 0x1342019c0330c89 0x3cc02240499322)))) (q (q (q (w 0x8c402485ad0be2 0x263400b89331322 0xce01985c30066 0x8c019403f807e) (w 0x142728000808b 0x44a01fc03f0093 0xf2025c005010e 0x15142c680af015a)) (q (w 0xfc0258099008a 0x812006c00d0066 0x107c2b64033800a 0x40c0478196807b) (w 0x48410b821300d2 0x25bc21781b9007a 0x5c11884d70bba 0x167c26f854f000a))) (q (q (w 0x8c4020403d821a 0x1b24308867b08da 0xfe00280170cba 0x185413f81210041) (w 0xf41fc86130c0a 0xfe401a83bc807b 0x5c006896b1272 0x97a020c4e3006b)) (q (w 0x3400b803501da 0xd601a84e50082 0x7ba00ec0ed0039 0x9e40b24041800a) (w 0x44c0d28065040e 0x1405a80eb035e 0x17d2022c04113e2 0x6bc0ab826d1452))))) (q (q (q (q (w 0x11405580c501ca 0x3402084e1103e 0xd4003801700c2 0x740d74007800a) (w 0x3405a8017000a 0x1a006c007006a 0x652003c00d09ca 0x186400b80050462)) (q (w 0x6c4f8864f0d0a 0x14003830500c2 0x9c051400d89c2 0xd3427283ae803b) (w 0xff4032885d086e 0xacc2ee8001003a 0x60028017095e 0x157c284851d0005))) (q (q (w 0x195433e86070d42 0x1b40ca839909be 0x24e400b800113e2 0x1c1828061001a) (w 0xaa42cd4001800a 0x27c2d3802109aa 0x25bc1cc85390372 0x7f4329805103d6)) (q (w 0x18dc32386030c76 0x24e400b84230002 0x1c1828061001a 0x30c1fe4001800a) (w 0xe00b84df0f32 0x5c09884e5007d 0x4002830500c2 0x50200ec007001a)))) (q (q (q (w 0x5c3238637005a 0x484010c63b000a 0x18ec013c64b0ca6 0x3449c8001003a) (w 0x1c1828061002e 0x18c00c4001800a 0xfe4130836f04da 0x12bc159801b04ee)) (q (w 0xc14030801702a6 0x9b407e400d800a 0x1394308401987f2 0x734264871b00de) (w 0x24e400689f10032 0x141828061126a 0x3600380010fca 0xc407288af0335))) (q (q (w 0x18449a83990abe 0x400b8005060a 0xf200cc4e1000e 0x400680191272) (w 0x5c002830500c2 0xa044a0400d800e 0x342ee83f90bd6 0x18400b80191272)) (q (w 0x40028007060a 0x134400a86a88003 0x1e00b800509be 0x360028047002d) (w 0x56002827d02b5 0x1baa00cc00d0d99 0x27c43428079001a 0x3632780330036)))))) (q (q (q (q (q (w 0x27c200ec0790071 0xa1a016c701032a 0x2a40858109018a 0x5c12381a30312) (w 0x9400280eb0002 0x1384006c00d09ce 0x1d842be86a48063 0x1cac08b82190a96)) (q (w 0xb4c08a81cd0896 0xe2c0d581910952 0x4c032813f0546 0x1419081c3002e) (w 0x1e426886a48027 0x3400b801313e2 0xc84008867b0062 0x40c0cb4011800a))) (q (q (w 0x4841f8874b082a 0x6e40dd86cd0027 0xbbc1fc84fb00e2 0x1b54119810d000e) (w 0x4433d8005002e 0x11e444640078062 0xc0328009064a 0x1400086d50466)) (q (w 0x1c018800d0cf6 0x19ec03c80188007 0xe008800313e2 0x18ec3068985004d) (w 0x1400b80310006 0x29423d81988007 0x90c0b689ad031a 0x157c01d822b048a)))) (q (q (q (w 0xdc28c85130eda 0x1840008017003e 0xc0068005004a 0x1e27180038c8a) (w 0x1394007801d0d09 0x26001801513e2 0x25c22081bd0ebd 0x3d424287bf0242)) (q (w 0x4046807901e2 0x27c40078933002e 0x1c0018009002a 0x110411986d88013) (w 0x10842f2400d88b2 0x462f9841d1456 0x4401581bd0019 0x460248002801b))) (q (q (w 0x3200ac0f50001 0x27c403c80f101ea 0x1c00080170022 0xc0028009029a) (w 0x1832003c0031266 0x192c090804309c6 0x18dc323863b130a 0xc0028017000e)) (q (w 0x1394011864e800f 0xb2001c003000e 0x25ac00280170036 0x24c17740078d0a) (w 0x13441fe86b11492 0x1a92004c10d09f6 0x240a880991036 0x3600b896b000a))))) (q (q (q (q (w 0x342578095017d 0x5a006c001000a 0x27c403c800f0012 0x3633d896b001a) (w 0x1afc352802902d5 0xbbc364865d0d9e 0x157c00480750daa 0x144b580170732)) (q (w 0x261bc8003001a 0x12bc15983a10659 0x1e00380010012 0x1c4f8878b0329) (w 0x19ec4b58005002e 0x2604983fc800f 0x13ec0028013002d 0x6ec00480710d9a))) (q (q (w 0x8cc17786e30372 0x13ec1cc855f0daa 0x25ac0038017021a 0x135422f40078cf6) (w 0x6740dc85a7013e 0x14e41cc81190242 0x18dc010814103d6 0x183431d80170c8e)) (q (w 0x1c001864d0ca6 0xe322802312d6 0xa003c4e504bd 0x138c0014009802a) (w 0xc00b8009000e 0xba001c00b0046 0xc000801701d2 0x3a41408a2c800f)))) (q (w 0x400b83990abe 0x138400080e312b2 0x44a003c003000e 0xc003807d016a) (w 0x1000a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z194 := (m.sepC 4 (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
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
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h31 h32 h48 h55 h56 h59 h61 h62 h69 h80 h95 h96 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R u82 Z1323 82),(R u128 (R u80 Z2481 80) 128),Z3918⟩,⟨Z548,(R u62 (R u32 Z1516 32) 62),(R Z2804 u126 126),Z4044⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1944 98),Z3339,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u18 Z1087 18),(R Z2195 u59 59),Z3716,(R u18 Z1087 18)⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),Z1381,(R u98 (R u82 Z2587 82) 98),Z3944⟩,⟨Z630,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2958,Z4103⟩,⟨Z935,Z2018,Z3489,Z935⟩,⟨Z1135,Z2253,Z3789,Z1135⟩⟩,⟨⟨Z335,(R u32 Z1413 32),Z2656,Z3970⟩,⟨(R Z694 u16 16),(R u34 Z1802 34),Z3085,Z4125⟩,⟨(R u18 Z981 18),Z2080,Z3559,(R u18 Z981 18)⟩,⟨(R u32 Z1199 32),(R Z2324 u111 111),Z3858,(R u32 Z1199 32)⟩⟩,⟨⟨Z471,(R Z1494 u95 95),(R (R Z2724 u55 55) u61 61),(R Z4009 u56 56)⟩,⟨(R (R Z776 u95 95) u111 111),Z1892,(R u128 (R u127 Z3295 127) 128),Z4147⟩,⟨(R Z1046 u5 5),(R u34 Z2128 34),Z3615,(R Z1046 u5 5)⟩,⟨Z1265,(R Z2376 u126 126),Z3886,Z1265⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1334 82),Z2512,Z3924⟩,⟨(R (R Z562 u67 67) u73 73),(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2901,Z4053⟩,⟨(R u82 Z906 82),(R Z1979 u55 55),Z3432,(R u82 Z906 82)⟩,⟨(R u82 Z1103 82),Z2205,Z3733,(R u82 Z1103 82)⟩⟩,⟨⟨Z305,(R (R Z1393 u95 95) u123 123),(R (R Z2619 u55 55) u59 59),(R Z3952 u48 48)⟩,⟨(R u69 Z646 69),Z1768,(R (R Z2964 u123 123) u125 125),Z4108⟩,⟨Z948,Z2042,Z3496,Z948⟩,⟨(R (R Z1155 u31 31) u55 55),Z2257,Z3805,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u69 Z342 69),(R Z1446 u96 96),Z2679,Z3974⟩,⟨(R u80 Z711 80),(R u98 Z1828 98),(R (R Z3096 u59 59) u64 64),(R Z4133 u48 48)⟩,⟨(R u82 Z998 82),Z2089,Z3575,(R u82 Z998 82)⟩,⟨Z1218,Z2329,Z3866,Z1218⟩⟩,⟨⟨Z515,(R Z1498 u125 125),(R (R Z2748 u119 119) u125 125),Z4024⟩,⟨(R u80 Z808 80),(R Z1899 u97 97),Z3317,Z4153⟩,⟨Z1053,(R u98 Z2148 98),Z3619,Z1053⟩,⟨(R (R Z1285 u73 73) u81 81),(R Z2380 u126 126),Z3898,(R (R Z1285 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z1355,(R (R Z2539 u81 81) u97 97),(R Z3931 u48 48)⟩,⟨(R Z590 u16 16),(R u34 (R u1 Z1663 1) 34),(R u128 Z2905 128),Z4059⟩,⟨(R u82 Z912 82),Z1988,Z3456,(R u82 Z912 82)⟩,⟨(R u82 Z1113 82),(R (R Z2221 u111 111) u123 123),Z3756,(R u82 Z1113 82)⟩⟩,⟨⟨Z317,(R u32 Z1400 32),Z2636,Z3956⟩,⟨(R u69 Z653 69),Z1780,(R u62 Z2972 62),Z4112⟩,⟨(R (R Z964 u67 67) u81 81),Z2046,Z3521,(R (R Z964 u67 67) u81 81)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2276,Z3816,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z411 1),Z1455,Z2696,Z3978⟩,⟨Z735,(R u98 Z1839 98),(R Z3121 u123 123),(R (R Z4137 u48 48) u56 56)⟩,⟨(R u82 Z1009 82),Z2102,Z3589,(R u82 Z1009 82)⟩,⟨Z1242,(R Z2351 u48 48),Z3875,Z1242⟩⟩,⟨⟨Z524,(R u32 Z1502 32),Z2753,Z4034⟩,⟨(R u80 Z816 80),(R u34 Z1917 34),Z3323,Z4160⟩,⟨(R u69 Z1063 69),(R u98 Z2157 98),Z3637,(R u69 Z1063 69)⟩,⟨(R u18 Z1293 18),(R u63 Z2398 63),Z3906,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),(R (R Z1367 u31 31) u59 59),(R u34 (R u18 Z2561 18) 34),(R Z3936 u56 56)⟩,⟨Z618,(R u98 Z1735 98),(R (R Z2933 u59 59) u61 61),Z4083⟩,⟨Z922,(R (R Z2008 u111 111) u119 119),Z3464,Z922⟩,⟨Z1126,Z2239,Z3774,Z1126⟩⟩,⟨⟨(R Z323 u5 5),(R u32 Z1406 32),(R (R Z2645 u119 119) u123 123),Z3963⟩,⟨Z660,(R (R Z1796 u67 67) u97 97),Z3001,Z4119⟩,⟨Z970,Z2063,Z3540,Z970⟩,⟨(R u32 Z1184 32),(R Z2302 u61 61),Z3835,(R u32 Z1184 32)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1471 u31 31) u61 61),Z2707,Z3993⟩,⟨(R Z750 u31 31),Z1881,(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4142⟩,⟨Z1027,(R (R Z2116 u73 73) u97 97),Z3595,Z1027⟩,⟨Z1256,Z2362,Z3882,Z1256⟩⟩,⟨⟨Z531,(R u62 Z1510 62),Z2782,Z4040⟩,⟨(R (R u80 Z827 80) u96 96),(R u98 Z1936 98),Z3328,(R (R u80 Z827 80) u96 96)⟩,⟨(R Z1071 u81 81),Z2170,Z3684,(R Z1071 u81 81)⟩,⟨(R u18 Z1306 18),(R u80 Z2474 80),Z3912,(R u18 Z1306 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R u82 Z1325 82),Z2488,Z3919⟩,⟨Z557,Z1532,(R Z2805 u126 126),Z4045⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1948 98),Z3341,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u18 Z1089 18),(R Z2196 u59 59),Z3719,(R u18 Z1089 18)⟩⟩,⟨⟨(R u69 Z244 69),(R (R Z1389 u95 95) u123 123),Z2594,Z3945⟩,⟨Z631,Z1746,(R (R Z2959 u123 123) u125 125),Z4104⟩,⟨Z936,Z2039,Z3491,Z936⟩,⟨(R (R Z1151 u31 31) u55 55),Z2254,Z3799,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z336,Z1423,(R Z2670 u56 56),Z3971⟩,⟨(R Z695 u16 16),(R u34 Z1813 34),(R (R Z3092 u59 59) u64 64),Z4127⟩,⟨(R u18 Z982 18),Z2083,Z3560,(R u18 Z982 18)⟩,⟨(R Z1205 u56 56),(R (R Z2325 u111 111) u125 125),Z3859,(R Z1205 u56 56)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R (R Z1495 u95 95) u125 125),(R (R Z2726 u55 55) u61 61),Z4013⟩,⟨(R u80 Z804 80),(R u69 Z1893 69),(R u128 (R u127 Z3296 127) 128),Z4148⟩,⟨(R Z1048 u5 5),(R u34 Z2134 34),Z3616,(R Z1048 u5 5)⟩,⟨Z1268,Z2377,Z3895,Z1268⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1341,Z2525,Z3928⟩,⟨(R (R Z564 u67 67) u73 73),(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),(R u128 Z2902 128),Z4055⟩,⟨(R u82 Z907 82),(R Z1982 u55 55),Z3437,(R u82 Z907 82)⟩,⟨(R u82 Z1107 82),Z2211,Z3735,(R u82 Z1107 82)⟩⟩,⟨⟨Z308,Z1394,(R (R Z2620 u55 55) u59 59),Z3953⟩,⟨Z647,Z1769,Z2965,Z4109⟩,⟨Z950,Z2043,Z3498,Z950⟩,⟨Z1161,Z2258,Z3806,Z1161⟩⟩,⟨⟨Z346,Z1447,Z2680,Z3975⟩,⟨(R u80 Z713 80),(R u98 Z1829 98),(R u128 Z3110 128),(R Z4134 u48 48)⟩,⟨(R u82 Z999 82),Z2091,Z3577,(R u82 Z999 82)⟩,⟨(R Z1234 u96 96),(R u62 Z2335 62),Z3868,(R Z1234 u96 96)⟩⟩,⟨⟨Z518,(R (R Z1499 u95 95) u125 125),(R (R Z2750 u119 119) u125 125),(R Z4025 u48 48)⟩,⟨(R u80 Z810 80),(R u34 Z1906 34),Z3318,(R Z4154 u56 56)⟩,⟨(R u69 Z1057 69),(R u98 Z2151 98),Z3620,(R u69 Z1057 69)⟩,⟨(R (R Z1286 u73 73) u81 81),(R Z2381 u126 126),Z3901,(R (R Z1286 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R (R Z1363 u31 31) u59 59),(R u34 (R u18 Z2551 18) 34),Z3932⟩,⟨(R u80 Z592 80),(R u34 (R u1 Z1668 1) 34),(R Z2908 u119 119),Z4060⟩,⟨(R u82 Z914 82),Z1997,Z3460,(R u82 Z914 82)⟩,⟨(R u82 Z1115 82),(R (R Z2222 u111 111) u123 123),Z3763,(R u82 Z1115 82)⟩⟩,⟨⟨Z318,(R u32 Z1401 32),(R (R Z2641 u119 119) u123 123),(R Z3957 u56 56)⟩,⟨Z654,Z1789,(R u62 Z2977 62),Z4114⟩,⟨(R (R Z966 u67 67) u81 81),Z2047,Z3524,(R (R Z966 u67 67) u81 81)⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2297 u61 61),Z3823,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z417 1),Z1464,Z2697,Z3979⟩,⟨(R (R Z747 u16 16) u31 31),Z1852,(R u62 Z3194 62),(R Z4138 u48 48)⟩,⟨(R u82 Z1011 82),(R (R Z2112 u73 73) u97 97),Z3591,(R u82 Z1011 82)⟩,⟨Z1248,Z2356,Z3879,Z1248⟩⟩,⟨⟨Z525,(R u32 Z1503 32),(R u62 Z2761 62),Z4036⟩,⟨(R u80 Z818 80),(R u34 Z1922 34),Z3324,(R Z4162 u56 56)⟩,⟨Z1064,(R u98 Z2158 98),Z3639,Z1064⟩,⟨(R u18 Z1297 18),(R u63 Z2399 63),Z3908,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z1369,(R u98 (R u82 Z2577 82) 98),Z3938⟩,⟨Z621,(R u98 Z1736 98),(R (R Z2934 u59 59) u61 61),(R Z4085 u48 48)⟩,⟨Z924,(R (R Z2009 u111 111) u119 119),Z3465,Z924⟩,⟨Z1129,Z2243,Z3784,Z1129⟩⟩,⟨⟨(R u69 Z328 69),(R u32 Z1407 32),(R (R Z2646 u119 119) u123 123),Z3964⟩,⟨(R u69 Z664 69),Z1799,(R Z3016 u126 126),(R Z4120 u56 56)⟩,⟨(R u18 Z971 18),Z2064,Z3543,(R u18 Z971 18)⟩,⟨(R u32 Z1187 32),Z2307,Z3837,(R u32 Z1187 32)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z1473 u31 31) u61 61),Z2719,Z3997⟩,⟨(R u80 Z751 80),(R u69 Z1882 69),(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4143⟩,⟨Z1032,Z2117,Z3596,Z1032⟩,⟨Z1259,Z2364,Z3883,Z1259⟩⟩,⟨⟨Z536,(R u62 (R u32 Z1513 32) 62),Z2783,(R Z4041 u48 48)⟩,⟨(R (R u80 Z828 80) u96 96),(R u98 Z1937 98),Z3333,(R (R u80 Z828 80) u96 96)⟩,⟨Z1076,Z2172,Z3686,Z1076⟩,⟨(R u82 Z1316 82),(R u128 Z2475 128),Z3913,(R u82 Z1316 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u82 Z1329 82),Z2499,Z3920⟩,⟨(R (R Z559 u67 67) u73 73),Z1534,(R u128 Z2899 128),(R Z4046 u56 56)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1958,Z3385,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u18 Z1094 18),Z2198,Z3722,(R u18 Z1094 18)⟩⟩,⟨⟨(R u69 Z275 69),(R (R Z1390 u95 95) u123 123),(R (R Z2615 u55 55) u59 59),Z3949⟩,⟨Z634,Z1763,(R (R Z2960 u123 123) u125 125),(R Z4105 u48 48)⟩,⟨Z937,Z2040,Z3493,Z937⟩,⟨(R (R Z1153 u31 31) u55 55),Z2255,Z3800,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u69 Z340 69),Z1428,(R Z2673 u56 56),(R Z3972 u48 48)⟩,⟨(R u80 Z700 80),(R u98 Z1826 98),(R (R Z3093 u59 59) u64 64),(R Z4129 u56 56)⟩,⟨(R u18 Z983 18),Z2086,Z3572,(R u18 Z983 18)⟩,⟨Z1212,(R (R Z2326 u111 111) u125 125),Z3860,Z1212⟩⟩,⟨⟨Z512,(R (R Z1496 u95 95) u125 125),Z2736,Z4017⟩,⟨(R u80 Z805 80),(R u69 Z1894 69),(R u128 (R u127 Z3298 127) 128),Z4149⟩,⟨Z1051,(R u34 Z2137 34),Z3617,Z1051⟩,⟨Z1274,(R Z2378 u126 126),Z3896,Z1274⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1344,(R (R Z2537 u81 81) u97 97),Z3929⟩,⟨Z565,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R u128 Z2903 128),(R Z4056 u48 48)⟩,⟨(R u82 Z909 82),(R Z1984 u55 55),Z3445,(R u82 Z909 82)⟩,⟨(R u82 Z1108 82),(R (R Z2217 u111 111) u123 123),Z3739,(R u82 Z1108 82)⟩⟩,⟨⟨Z309,(R u32 Z1395 32),Z2623,Z3954⟩,⟨Z648,Z1777,(R u62 Z2966 62),(R Z4110 u56 56)⟩,⟨Z952,Z2044,Z3505,Z952⟩,⟨(R Z1176 u95 95),Z2259,Z3809,(R Z1176 u95 95)⟩⟩,⟨⟨(R u80 Z399 80),Z1452,Z2681,Z3976⟩,⟨Z722,(R u98 Z1836 98),Z3111,(R Z4135 u48 48)⟩,⟨(R u82 Z1000 82),Z2093,Z3578,(R u82 Z1000 82)⟩,⟨Z1235,(R u62 Z2337 62),Z3873,Z1235⟩⟩,⟨⟨Z519,Z1500,(R Z2751 u125 125),(R Z4030 u56 56)⟩,⟨(R u80 Z812 80),(R u34 Z1910 34),Z3319,Z4156⟩,⟨Z1058,(R u98 Z2152 98),Z3632,Z1058⟩,⟨Z1288,(R u63 Z2394 63),Z3902,Z1288⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R (R Z1364 u31 31) u59 59),(R u34 (R u18 Z2557 18) 34),Z3934⟩,⟨(R u80 Z597 80),(R u34 (R u1 Z1669 1) 34),Z2912,(R Z4061 u56 56)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R (R Z2005 u111 111) u119 119),Z3462,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨(R u82 Z1119 82),Z2223,Z3765,(R u82 Z1119 82)⟩⟩,⟨⟨Z319,Z1403,(R (R Z2642 u119 119) u123 123),Z3959⟩,⟨(R u69 Z658 69),(R (R Z1794 u67 67) u97 97),(R u62 Z2978 62),(R Z4115 u48 48)⟩,⟨(R (R Z967 u67 67) u81 81),Z2057,Z3536,(R (R Z967 u67 67) u81 81)⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2299 u61 61),Z3830,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1469 u31 31) u61 61),Z2699,Z3983⟩,⟨(R (R Z748 u16 16) u31 31),Z1866,(R u62 Z3195 62),(R Z4139 u48 48)⟩,⟨(R u82 Z1012 82),(R (R Z2114 u73 73) u97 97),Z3593,(R u82 Z1012 82)⟩,⟨Z1251,Z2357,Z3880,Z1251⟩⟩,⟨⟨Z529,(R u62 (R u32 Z1504 32) 62),(R u62 Z2762 62),Z4038⟩,⟨(R u80 Z821 80),(R u34 Z1924 34),Z3325,(R Z4163 u56 56)⟩,⟨(R u69 Z1065 69),(R u98 Z2160 98),Z3641,(R u69 Z1065 69)⟩,⟨(R u18 Z1299 18),(R u63 Z2401 63),(R Z3909 u48 48),(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),Z1370,(R u98 (R u82 Z2583 82) 98),Z3940⟩,⟨Z622,(R u98 Z1739 98),(R (R Z2935 u59 59) u61 61),(R Z4095 u56 56)⟩,⟨Z926,(R (R Z2010 u111 111) u119 119),Z3467,Z926⟩,⟨Z1130,Z2250,Z3786,Z1130⟩⟩,⟨⟨(R u69 Z329 69),(R u32 Z1411 32),Z2647,Z3965⟩,⟨Z671,(R u34 Z1800 34),(R Z3017 u126 126),Z4122⟩,⟨(R u18 Z972 18),Z2070,Z3546,(R u18 Z972 18)⟩,⟨(R u32 Z1190 32),Z2311,Z3841,(R u32 Z1190 32)⟩⟩,⟨⟨(R u1 Z426 1),Z1479,(R (R Z2721 u55 55) u61 61),(R Z3999 u48 48)⟩,⟨(R u80 Z752 80),Z1886,(R (R u62 (R Z3201 u61 61) 62) u64 64),(R Z4145 u56 56)⟩,⟨Z1038,(R u34 Z2119 34),Z3613,Z1038⟩,⟨Z1260,Z2368,Z3884,Z1260⟩⟩,⟨⟨Z544,(R u32 Z1514 32),Z2789,Z4042⟩,⟨(R (R u80 Z829 80) u96 96),(R u98 Z1942 98),Z3335,(R (R u80 Z829 80) u96 96)⟩,⟨(R u18 Z1077 18),(R Z2191 u59 59),Z3697,(R u18 Z1077 18)⟩,⟨(R u82 Z1319 82),(R u128 (R u80 Z2477 80) 128),(R Z3914 u56 56),(R u82 Z1319 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R u82 Z1332 82),Z2511,Z3923⟩,⟨(R (R Z560 u67 67) u73 73),(R (R Z1552 u96 96) u126 126),(R u128 Z2900 128),Z4048⟩,⟨(R u18 (R Z900 u2 2) 18),Z1971,Z3424,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u18 Z1095 18),Z2200,Z3724,(R u18 Z1095 18)⟩⟩,⟨⟨Z300,(R (R Z1392 u95 95) u123 123),(R (R Z2616 u55 55) u59 59),Z3951⟩,⟨(R Z643 u5 5),Z1765,(R (R Z2961 u123 123) u125 125),Z4106⟩,⟨Z941,Z2041,Z3495,Z941⟩,⟨(R (R Z1154 u31 31) u55 55),Z2256,Z3803,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u69 Z341 69),Z1430,Z2678,Z3973⟩,⟨(R u80 Z701 80),(R u98 Z1827 98),(R (R Z3094 u59 59) u64 64),Z4131⟩,⟨(R u82 Z997 82),Z2088,Z3574,(R u82 Z997 82)⟩,⟨Z1215,(R (R Z2328 u111 111) u125 125),Z3861,Z1215⟩⟩,⟨⟨Z513,(R (R Z1497 u95 95) u125 125),(R (R Z2747 u119 119) u125 125),Z4023⟩,⟨(R u80 Z807 80),(R u69 Z1898 69),(R u128 (R (R Z3316 u96 96) u126 126) 128),Z4150⟩,⟨(R u69 Z1052 69),(R u98 Z2145 98),Z3618,(R u69 Z1052 69)⟩,⟨(R (R Z1282 u73 73) u81 81),(R Z2379 u126 126),Z3897,(R (R Z1282 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1349,(R (R Z2538 u81 81) u97 97),Z3930⟩,⟨(R Z588 u16 16),(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),Z2904,Z4057⟩,⟨(R u82 Z910 82),Z1985,Z3451,(R u82 Z910 82)⟩,⟨(R u82 Z1109 82),(R (R Z2219 u111 111) u123 123),Z3745,(R u82 Z1109 82)⟩⟩,⟨⟨Z310,(R u32 Z1399 32),Z2630,Z3955⟩,⟨(R u69 Z652 69),Z1778,Z2969,Z4111⟩,⟨Z961,Z2045,Z3517,Z961⟩,⟨(R (R Z1177 u95 95) u119 119),Z2275,Z3813,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z402,Z1453,Z2682,(R Z3977 u56 56)⟩,⟨Z724,(R u98 Z1837 98),(R u128 Z3116 128),(R Z4136 u48 48)⟩,⟨(R u82 Z1007 82),Z2096,Z3579,(R u82 Z1007 82)⟩,⟨Z1239,(R u62 Z2339 62),Z3874,Z1239⟩⟩,⟨⟨Z522,(R u32 Z1501 32),(R (R Z2752 u119 119) u125 125),Z4032⟩,⟨(R u80 Z814 80),(R u34 Z1911 34),Z3321,(R Z4158 u56 56)⟩,⟨(R u69 Z1059 69),(R u98 Z2154 98),Z3635,(R u69 Z1059 69)⟩,⟨(R u18 Z1290 18),(R u63 Z2396 63),Z3904,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R (R Z1366 u31 31) u59 59),(R u34 (R u18 Z2560 18) 34),Z3935⟩,⟨(R u80 Z604 80),(R u34 (R Z1729 u2 2) 34),Z2922,Z4063⟩,⟨Z917,(R Z2006 u111 111),Z3463,Z917⟩,⟨(R u82 Z1120 82),Z2233,Z3773,(R u82 Z1120 82)⟩⟩,⟨⟨Z320,Z1404,(R Z2644 u123 123),Z3961⟩,⟨(R u69 Z659 69),(R (R Z1795 u67 67) u97 97),Z2995,Z4116⟩,⟨(R (R Z969 u67 67) u81 81),Z2059,Z3538,(R (R Z969 u67 67) u81 81)⟩,⟨Z1182,(R Z2300 u61 61),Z3833,Z1182⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1470 u31 31) u61 61),Z2700,Z3985⟩,⟨(R (R Z749 u16 16) u31 31),Z1880,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4141⟩,⟨Z1023,(R (R Z2115 u73 73) u97 97),Z3594,Z1023⟩,⟨Z1254,Z2359,Z3881,Z1254⟩⟩,⟨⟨Z530,(R u62 Z1509 62),(R Z2776 u56 56),Z4039⟩,⟨(R (R u80 Z826 80) u96 96),(R u98 Z1932 98),Z3327,(R (R u80 Z826 80) u96 96)⟩,⟨(R u69 Z1069 69),(R u98 Z2163 98),Z3644,(R u69 Z1069 69)⟩,⟨(R u18 Z1305 18),(R u63 Z2402 63),Z3910,(R u18 Z1305 18)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z1375,(R u98 (R u82 Z2586 82) 98),Z3941⟩,⟨Z628,(R u98 Z1740 98),(R (R Z2938 u59 59) u61 61),Z4099⟩,⟨Z934,Z2015,Z3488,Z934⟩,⟨Z1132,Z2252,Z3787,Z1132⟩⟩,⟨⟨(R u69 Z330 69),(R u32 Z1412 32),Z2655,Z3969⟩,⟨Z681,(R u34 Z1801 34),Z3071,(R Z4124 u48 48)⟩,⟨(R u18 Z974 18),Z2076,Z3553,(R u18 Z974 18)⟩,⟨(R u32 Z1196 32),(R (R Z2323 u111 111) u125 125),Z3854,(R u32 Z1196 32)⟩⟩,⟨⟨Z460,Z1481,(R (R Z2722 u55 55) u61 61),Z4005⟩,⟨(R u80 Z755 80),(R u69 Z1888 69),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R Z4146 u56 56)⟩,⟨(R Z1044 u5 5),(R u34 Z2122 34),Z3614,(R Z1044 u5 5)⟩,⟨Z1262,Z2370,Z3885,Z1262⟩⟩,⟨⟨Z545,(R u62 (R u32 Z1515 32) 62),Z2795,Z4043⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1943 98),Z3337,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u18 Z1081 18),(R Z2193 u59 59),Z3706,(R u18 Z1081 18)⟩,⟨(R u82 Z1322 82),(R u128 (R u80 Z2480 80) 128),Z3916,(R u82 Z1322 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
